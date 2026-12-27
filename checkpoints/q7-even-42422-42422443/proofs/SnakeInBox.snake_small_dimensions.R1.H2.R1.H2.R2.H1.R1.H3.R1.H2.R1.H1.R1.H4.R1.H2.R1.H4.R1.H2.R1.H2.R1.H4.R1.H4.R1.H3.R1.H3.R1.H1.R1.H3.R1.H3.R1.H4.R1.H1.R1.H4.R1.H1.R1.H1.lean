import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s41944 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359007) (lf 882793498230161434) (lf 155653)) (node (lf 11879653543) (lf 1135009369000722437) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 8855247898978539700270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1022418280818081818) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3211601) (lf 936853186835775550) (lf 1646761)) (node (lf 34637770711055) (lf 131950321729636) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 9371864822732938641460) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 124807858847814) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 3391869) (lf 999920075367219248) (lf 1812111379)) (node (lf 31339638579237) (lf 98962757812252) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586579) (lf 9298086866831360507980) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 882808890453426188) (lf 2056439) (lf 2056439))) (node (node (lf 1279072873654468628) (lf 94566926286892) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105016045559963) (lf 7895990184446622285868) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043081) (lf 9372062999808240975958) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756268) (lf 720658413683654676) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204359) (lf 3391789) (lf 122058408411162) (lf 1204359)) (node (lf 3959775243) (lf 1117004866700378188) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 9150503890549486485550) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 124806919094328) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3359067) (lf 990906277968969808) (lf 1155085)) (node (lf 105015105904783) (lf 1135033558995271782) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920481182758551566) (lf 8855473082258443518004) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735087) (lf 124809469689944) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 94560953008133) (lf 122060556173404) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 927853678659469340) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449493) (lf 1135019264605716556) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 6051207674188580175886) (lf 8389566517) (lf 8389566517))) (node (node (lf 2886000675) (lf 837765197128482862) (lf 2886000675) (lf 2886000675)) (node (lf 1135011022429913260) (lf 7527109346167288709164) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810637) (lf 1080990361923141732) (lf 1810637) (lf 1810637)) (node (lf 17114783935) (lf 846773496901402644) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1613957) (lf 3309881) (lf 792724804620124198) (lf 1613957)) (node (lf 11068532859376786292748) (lf 117654455762949) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14564335817) (lf 1116988373153300526) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 127558583844968) (lf 909411) (lf 909411))) (node (node (lf 3154255887) (lf 3359079) (lf 8560081973902582349860) (lf 3154255887)) (node (lf 7583703087) (lf 1144052852273938439) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 7896134307331279798330) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 720658413146783756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893719) (lf 6040027141) (lf 7969930297422576746566) (lf 5972893719)) (node (lf 12013854871) (lf 1144027563506122780) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419007622332438) (lf 113256409284686) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130775) (lf 936836692953399310) (lf 16712130775) (lf 16712130775))) (node (node (lf 6641602578041397330052) (lf 837768490630152197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 9371864818334892130348) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 9298276037806919712880) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 738678309885607958) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3195205) (lf 882806692772347960) (lf 598041)) (node (lf 130304812884133) (lf 126450683035653) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 3506545) (lf 7674674293757002055728) (lf 5435957263)) (node (lf 1080961229026295952) (lf 837765192095219740) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 114912858316945) (lf 1116994970223149114) (lf 114912858316945) (lf 114912858316945)) (node (lf 8892402629997261095088) (lf 1044923083876270092) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946378259) (lf 138547525812252) (lf 1946378259) (lf 1946378259)) (node (lf 11511308765289616048152) (lf 136347495727132) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 1035945568885227606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114409) (lf 999895883829346318) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745419427) (lf 1135006071070359604) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 1035922479141126188) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 124805308383252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 999895884366217238) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3178789) (lf 990879889287249946) (lf 286727)) (node (lf 12416524453) (lf 1144016568389681159) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 7527109347266800336942) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1130512368456482842) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3342673) (lf 1044939577892864062) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 138546787418117) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 963869282344288308) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 138003474776156) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 3506557) (lf 7674728341350577111096) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 1135006070465789980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 999903580276637708) (lf 2056419) (lf 2056419))) (node (node (lf 1812127759) (lf 1035922481221517356) (lf 1812127759) (lf 1812127759)) (node (lf 105015911276699) (lf 9150368781461153497132) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388745191374922) (lf 136347495727194) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980549821) (lf 720660612706942996) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597579) (lf 3359023) (lf 999913476820959258) (lf 1597579)) (node (lf 11611234443) (lf 113258623959118) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 8855364992568851546158) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 138001461280830) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 122060287508568) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 1135039056419192944) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945543) (lf 9298239976024551850036) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194319) (lf 1044959922884509788) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147957909) (lf 95666571690012) (lf 999913479236878398) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 1035940071326973980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443285653) (lf 9298239989218691383372) (lf 16443285653) (lf 16443285653)) (node (lf 16712114357) (lf 999881590177972238) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013838499) (lf 95663551791109) (lf 12013838499) (lf 12013838499)) (node (lf 138551150149804) (lf 8486340038001930223660) (lf 138551150149804) (lf 138551150149804)) (node (lf 14967038159) (lf 1117024657037197412) (lf 14967038159) (lf 14967038159)) (node (lf 9408965512754617893054) (lf 999900282278576148) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3440955) (lf 990883188224786470) (lf 319495)) (node (lf 103915728511147) (lf 1080981567239487574) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1080959575597547566) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 124807187562532) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 3506535) (lf 7674728330355460833316) (lf 81605370723237347941498886)) (node (lf 7583703057) (lf 837764092583575580) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 9298086856935755857978) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 999883789067042828) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268893333) (lf 6711115781) (lf 8560262136579375169606) (lf 10268893333)) (node (lf 16577257623) (lf 1080981565829988380) (lf 16577257623) (lf 16577257623)) (node (lf 122610110881943) (lf 1135020364117262414) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089207) (lf 1044923084010487822) (lf 2089207) (lf 2089207))) (node (node (lf 810742502202318980) (lf 963869285229969460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 139650796044462) (lf 963864884297777196) (lf 139650796044462) (lf 139650796044462)) (node (lf 14832771233) (lf 1022399588180606988) (lf 14832771233) (lf 14832771233)) (node (lf 3178761) (lf 103364831658006) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3211591) (lf 990893083829436472) (lf 1253511)) (node (lf 8707709976289488486564) (lf 131950455947354) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 837768492777685044) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 3424627) (lf 990895283926433840) (lf 9731956877)) (node (lf 3959840803) (lf 95663551791132) (lf 3959840803) (lf 3959840803)) (node (lf 14027448465) (lf 9298194943326812946490) (lf 14027448465) (lf 14027448465)) (node (lf 958515) (lf 8560027917512914272268) (lf 958515) (lf 958515))) (node (node (lf 6107127827) (lf 810742494416699397) (lf 6107127827) (lf 6107127827)) (node (lf 16711622825) (lf 1117019159478976540) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1144031961552732246) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 7231979438893234110478) (lf 16711884985) (lf 16711884985))) (node (node (lf 1384489) (lf 918836587491065914) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 1144008871808630828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076771388835266596) (lf 124809469132820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 999906879482658838) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 7674593216869081333786) (lf 286739)) (node (lf 15637881001) (lf 112159112249420) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 837765194913890350) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 122056126259226) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3473751) (lf 122058945331268) (lf 11476770955)) (node (lf 105015240155303) (lf 139646433263623) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1035926877187555380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 936853182742134846) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3408255) (lf 999917876880801848) (lf 14161207443)) (node (lf 101716973740181) (lf 963872580610506780) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832787653) (lf 9371909871923351961676) (lf 14832787653) (lf 14832787653)) (node (lf 1859763) (lf 999917873928011788) (lf 1859763) (lf 1859763))) (node (node (lf 1288063580033433614) (lf 1116987273641295877) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 9224227824150619963546) (lf 7527082324569524437036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388194831515674) (lf 1117019159478976602) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 103364831641620) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 1044957169676255258) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1135020364117164037) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 963865984480493614) (lf 7047159881) (lf 7047159881)) (node (lf 1117024664621465768) (lf 124808529707088) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 112711552835723) (lf 3277149) (lf 127558248300648) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 1144046255808168048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439695047) (lf 9372080995515052818484) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911023) (lf 7674485122781442850828) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659603) (lf 102258473926663) (lf 7674737355146901635140) (lf 5838659603)) (node (lf 12416606375) (lf 1144026463994478620) (lf 12416606375) (lf 12416606375)) (node (lf 1098997070428668052) (lf 9372081008709192351820) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023543) (lf 999883789201260558) (lf 2023543) (lf 2023543))) (node (node (lf 55528357404707) (lf 1035923580733145134) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341883) (lf 7600977387255553949740) (lf 8523341883) (lf 8523341883)) (node (lf 139652943757518) (lf 1144050653250650212) (lf 139652943757518) (lf 139652943757518)) (node (lf 2089209) (lf 999906879348441108) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1368199) (lf 3350935) (lf 855780696961564720) (lf 1368199)) (node (lf 103915460059277) (lf 1135024762163740677) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521091) (lf 8855473078959908634670) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 124809469263908) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 3457387) (lf 6789194543922755797030) (lf 783705509597364358)) (node (lf 132503030849705) (lf 94564040146972) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226540220488) (lf 9150548933142830039098) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856689) (lf 828750301762093068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805780629) (lf 131948911755269) (lf 999920077514702928) (lf 10805780629)) (node (lf 1107986675349635222) (lf 6711623708) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122609976631447) (lf 9150621001731984375886) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 999889286759481358) (lf 2039929) (lf 2039929))) (node (node (lf 56628003266595) (lf 98962086723591) (lf 56628003266595) (lf 56628003266595)) (node (lf 21475344432) (lf 9150548925446248644652) (lf 21475344432) (lf 21475344432)) (node (lf 1777825) (lf 124807187365900) (lf 1777825) (lf 1777825)) (node (lf 3293449) (lf 936836693490270230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3457357) (lf 107764757299268) (lf 1253509)) (node (lf 8707709976289488437388) (lf 138547391594586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 9297996781644673400884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 1044959919931719728) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 3408249) (lf 8560145030894435418160) (lf 10805715085)) (node (lf 12148170915) (lf 1116988373152940060) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 9372026955618059157562) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 7231916387398939181068) (lf 811059) (lf 811059))) (node (node (lf 12483518610) (lf 918828887084204039) (lf 12483518610) (lf 12483518610)) (node (lf 1531963) (lf 1135039055815114780) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 8855473100950141190230) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040507) (lf 8560145012202737745934) (lf 1040507) (lf 1040507))) (node (node (lf 7046766631) (lf 102263507599418) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 9150666019036560490540) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 137999447932950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 999920073622388758) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 8560081968405024210970) (lf 1204357)) (node (lf 3154468899) (lf 1035940071326973957) (lf 3154468899) (lf 3154468899)) (node (lf 8486466157489772093574) (lf 9371783754641110941742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500754985) (lf 124805576917028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3227993) (lf 990900780410830918) (lf 13624270987)) (node (lf 131404458762415) (lf 1117019159478976517) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 1144013269855060020) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 124809469542470) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 3539327) (lf 972885284268736580) (lf 1220629)) (node (lf 103916265447589) (lf 1080966172666970140) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482329) (lf 1144026463994593356) (lf 16443482329) (lf 16443482329)) (node (lf 8389599349) (lf 7674512145478718750734) (lf 8389599349) (lf 8389599349))) (node (node (lf 1288063580033433614) (lf 1144008871808172037) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 139100906021045) (lf 8855247897879028072492) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605853) (lf 1144046255204073562) (lf 68725718605853) (lf 68725718605853)) (node (lf 1720444884832075838) (lf 972865490375082004) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 565253) (lf 3424565) (lf 855774099891798052) (lf 565253)) (node (lf 24741897609229) (lf 1144027564110495822) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 9371909855430677545006) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621220008) (lf 124809335013468) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 6789194542823244169252) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 1144050653250650117) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439662223) (lf 8855355991966666555450) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 113254932381701) (lf 8560226106682844512324) (lf 963853893275631750)) (node (lf 16577454265) (lf 1035941170838618140) (lf 16577454265) (lf 16577454265)) (node (lf 48934106587207) (lf 8855401038958056620110) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 103364831592462) (lf 8523800679) (lf 8523800679))) (node (node (lf 88253503491431971867082756) (lf 1135002772535476270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 8486421102795223040044) (lf 4228341807) (lf 4228341807)) (node (lf 14967054545) (lf 9372026979807314968678) (lf 14967054545) (lf 14967054545)) (node (lf 2072817) (lf 999917874464882708) (lf 2072817) (lf 2072817)))) (node (node (node (lf 335879) (lf 3473729) (lf 122057603153968) (lf 335879)) (node (lf 103915728511117) (lf 1144031962157006934) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 9150666020136072118318) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 936839988602601510) (lf 1958115) (lf 1958115))) (node (node (lf 927837190347636870) (lf 3408241) (lf 999903582021468198) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 1116987273641295900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226540187664) (lf 1080966172667232314) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175145169) (lf 936836692819181580) (lf 16175145169) (lf 16175145169))) (node (node (lf 14563942553) (lf 136348368306204) (lf 14563942553) (lf 14563942553)) (node (lf 3825639449) (lf 138546787336220) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 9298276019115222040654) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 999890386271125518) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10847144907794660253702) (lf 1035926879268028468) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13356277955) (lf 1080958476085837868) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 137999447867406) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1044923084547358742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384593) (lf 3440975) (lf 14899708064) (lf 1384593)) (node (lf 26941189349391) (lf 139646433181703) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 918833286741590068) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 124809469427768) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 3539321) (lf 8117504237917893689392) (lf 14027071633)) (node (lf 1466515) (lf 918833285130780700) (lf 1466515) (lf 1466515)) (node (lf 8855378520966094717072) (lf 7896134317226884448332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056437) (lf 8560081960708442816524) (lf 2056437) (lf 2056437))) (node (node (lf 15944730714125) (lf 963864887317676076) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 1144052852273938460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885015) (lf 9150666042126304673878) (lf 16711885015) (lf 16711885015)) (node (lf 2089211) (lf 999913476015652878) (lf 2089211) (lf 2089211))) (node (node (lf 3825606697) (lf 1080966174076698682) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 9372080991117006307372) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 138003608682518) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375389) (lf 792721505682587674) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 891800697484918810) (lf 286725)) (node (lf 12416524455) (lf 1135009369605242938) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 9150395804158429397038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 124807187480602) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 3244369) (lf 972881983854805054) (lf 7379454317793767374980)) (node (lf 91276186993368266130636814) (lf 131948912345095) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301325) (lf 927840485325258804) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980517101) (lf 124808529936464) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 3416479) (lf 8560280138883256778800) (lf 1812127763)) (node (lf 31339638464533) (lf 1035926877187244060) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 9371873843126332932172) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 990895281510514700) (lf 2023651) (lf 2023651))) (node (node (lf 1279072873654468620) (lf 94564711235591) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399648939) (lf 783720899202629676) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777865) (lf 9372081014206750490710) (lf 1777865) (lf 1777865)) (node (lf 1711436586065756252) (lf 6789077440436839301140) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1597575) (lf 3440941) (lf 999903581216161818) (lf 1597575)) (node (lf 11745468587) (lf 1135019265209892940) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 9298077843139431333934) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 15235252384) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42333143965709) (lf 3391835) (lf 122059750637648) (lf 42333143965709)) (node (lf 105015105872015) (lf 1144040757645852677) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920480632667160590) (lf 9150620987438333214772) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 1044959922616074328) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931263069331460) (lf 94560953008135) (lf 1044956072446328924) (lf 10182836931263069331460)) (node (lf 6936804533563976614036) (lf 963882476215304220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482309) (lf 1144026463994675276) (lf 16443482309) (lf 16443482309)) (node (lf 7852564533) (lf 6124994650483552600078) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422871587) (lf 918829990421299246) (lf 3422871587) (lf 3422871587)) (node (lf 138551150198964) (lf 7896044227642150830124) (lf 138551150198964) (lf 138551150198964)) (node (lf 2072797) (lf 1117019159478976612) (lf 2072797) (lf 2072797)) (node (lf 17114718431) (lf 7674638249566820237332) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1105927) (lf 3326265) (lf 828753601639153702) (lf 1105927)) (node (lf 11068532857727317475340) (lf 117656670470230) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638077641) (lf 1135002771931217966) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 1022408385884373028) (lf 909387) (lf 909387))) (node (node (lf 5301739535) (lf 3408231) (lf 8117396144929766834212) (lf 5301739535)) (node (lf 3288702993) (lf 1144052852877934716) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 927843783860142138) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 8117243009348296425484) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410069) (lf 8926216220) (lf 8560226107782356140102) (lf 3825410069)) (node (lf 12819161239) (lf 117653784674332) (lf 12819161239) (lf 12819161239)) (node (lf 119311441748119) (lf 1035941170838716494) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040055) (lf 972865489972428814) (lf 2040055) (lf 2040055))) (node (node (lf 774711505958748292) (lf 837768490630152199) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325179) (lf 927836087949836332) (lf 17114325179) (lf 17114325179)) (node (lf 14832836817) (lf 9372063014101892137072) (lf 14832836817) (lf 14832836817)) (node (lf 3514795) (lf 747685509140365334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 3227973) (lf 891813892027105336) (lf 598057)) (node (lf 130303739076749) (lf 126452763508826) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 9372080992216517935150) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 124807187660848) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 3539313) (lf 8560118009296671146032) (lf 3288473613)) (node (lf 1080961228892078224) (lf 918829986595848220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027448521) (lf 1144016568390025274) (lf 14027448521) (lf 14027448521)) (node (lf 974965) (lf 846766899294666764) (lf 974965) (lf 974965))) (node (node (lf 3959660571) (lf 139646903238684) (lf 3959660571) (lf 3959660571)) (node (lf 12416622761) (lf 138546787418140) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 1080981565830021206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114361) (lf 8560081961807954444302) (lf 16712114361) (lf 16712114361))) (node (node (lf 15503515811) (lf 1135006071204577332) (lf 15503515811) (lf 15503515811)) (node (lf 14161633475) (lf 1080958476085919788) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 137999447916564) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 999900282412793878) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 122056529362970) (lf 548871)) (node (lf 15637749925) (lf 927853682350473292) (lf 15637749925) (lf 15637749925)) (node (lf 118211393151171) (lf 7600896323561772761134) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 1130517866014703642) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3359063) (lf 936856485370658884) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 138547391594596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 9150548929844295155764) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 15235530940) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 3539325) (lf 999907981276004408) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 1144013269854748700) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14430134419) (lf 8855401037858544992332) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 999906878811570188) (lf 2056403) (lf 2056403))) (node (node (lf 4228079639) (lf 1035922479140667399) (lf 4228079639) (lf 4228079639)) (node (lf 105015911211163) (lf 9297942734051098345516) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388745191374874) (lf 138546787418202) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980484285) (lf 999883789603913748) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335443) (lf 3408175) (lf 999917874867535898) (lf 1335443)) (node (lf 11745452195) (lf 1035941172919189582) (lf 11745452195) (lf 11745452195)) (node (lf 7047028805) (lf 9298086850338686091310) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 124807724400708) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 1044953871544025176) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1135039055815114759) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 9372026952319524274228) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 127558584352872) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 98964972404764) (lf 999917877283455038) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 1080976068271767580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854691524) (lf 9372026965513663807564) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 8559964868217642598414) (lf 2072821) (lf 2072821))) (node (node (lf 11476983971) (lf 95666437832750) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 8855274919476792344620) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1135039055815114852) (lf 17114587351) (lf 17114587351)) (node (lf 17114833145) (lf 122058408362004) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 581639) (lf 3473723) (lf 122056932065318) (lf 581639)) (node (lf 97318390292621) (lf 1080981567373705302) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1116988373153382446) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 1022424878559035428) (lf 614443) (lf 614443))) (node (node (lf 113809185431691) (lf 3309929) (lf 8117504231320823922724) (lf 113809185431691)) (node (lf 91882494582086001678942224) (lf 918828887084204060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434573) (lf 9371873833230728282170) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194289) (lf 738678309214519308) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780631) (lf 8926298140) (lf 999920076843614278) (lf 10805780631)) (node (lf 855785096216887446) (lf 1117010363385823260) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415303) (lf 1144027563506221134) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 6493992582353198022670) (lf 16577781975) (lf 16577781975))) (node (node (lf 1368103) (lf 963869285364187188) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 963864884968865836) (lf 4228325425) (lf 4228325425)) (node (lf 1810593) (lf 124805308317708) (lf 1810593) (lf 1810593)) (node (lf 3211529) (lf 855771900197453846) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3260743) (lf 122058140024888) (lf 1384583)) (node (lf 8707655931444491223180) (lf 136347495645189) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 8486340042399976734772) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 936845487771353136) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 3539315) (lf 122058408591408) (lf 10805715087)) (node (lf 3959840787) (lf 95664222879772) (lf 3959840787) (lf 3959840787)) (node (lf 14027432137) (lf 9371981919621785370682) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 7674593209172499939340) (lf 974947) (lf 974947))) (node (node (lf 6107389979) (lf 810742494416699399) (lf 6107389979) (lf 6107389979)) (node (lf 16711622809) (lf 1135033558256893980) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882121) (lf 1035945568885309526) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 7305766415188206534670) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2751782949) (lf 963872583764852794) (lf 2751782949) (lf 2751782949)) (node (lf 13490495683) (lf 8855473077860397006892) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 1044959918052671508) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 999907978994302998) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 999890387076431898) (lf 548883)) (node (lf 1400875) (lf 112156226453511) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 8855274920576303972398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 124809469181978) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3490135) (lf 1044942876427747396) (lf 13624254603)) (node (lf 97318524477583) (lf 139647037456484) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1080962874132348980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 138003609010238) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 3441023) (lf 999920075904090168) (lf 12013756563)) (node (lf 103915996995749) (lf 102260621656092) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832787605) (lf 1080976068271882316) (lf 14832787605) (lf 14832787605)) (node (lf 1728691) (lf 999920072951300108) (lf 1728691) (lf 1728691))) (node (node (lf 157234323734550) (lf 1116987274514333740) (lf 157234323734550) (lf 157234323734550)) (node (lf 9224218816401005428890) (lf 810742496966901804) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 1144040757645852762) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141422) (lf 855771900063236116) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 106501) (lf 3309873) (lf 792723705108496420) (lf 106501)) (node (lf 12550758539) (lf 1135020364721520718) (lf 12550758539) (lf 12550758539)) (node (lf 13490512069) (lf 8855401021365870575662) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110232232) (lf 138002669240400) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552868493) (lf 3318163) (lf 6789149506826970382372) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 1135043453861691397) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 7600977394952135344186) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 8117206980551277395980) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777027746147745798) (lf 102263641554972) (lf 999907982081310788) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 963883575726948380) (lf 12416606359) (lf 12416606359)) (node (lf 1098999269451923604) (lf 963883575995449422) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523817079) (lf 747685508603494414) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528357437477) (lf 1080959577006932014) (lf 55528357437477) (lf 55528357437477)) (node (lf 516143) (lf 7896125292435443646508) (lf 516143) (lf 516143)) (node (lf 14967087321) (lf 1144052852273938532) (lf 14967087321) (lf 14967087321)) (node (lf 2089201) (lf 999907978860085268) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1630343) (lf 3375425) (lf 936845490254381104) (lf 1630343)) (node (lf 103915728511141) (lf 1135024762768031830) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521035) (lf 9150620984139798331438) (lf 6107521035) (lf 6107521035)) (node (lf 2056429) (lf 1044959919126413348) (lf 2056429) (lf 2056429))) (node (node (lf 927820697673220230) (lf 3539307) (lf 999895885439959078) (lf 927820697673220230)) (node (lf 132503030849681) (lf 94564711235612) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396576851988690042896) (lf 9298122885732774887482) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175177937) (lf 103364831576076) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393365) (lf 131950321729564) (lf 1044957173300133968) (lf 12416393365)) (node (lf 1107989974287171734) (lf 126450683035676) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 118211661586583) (lf 9371981930616901648462) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 846767998940528654) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10846892702916925472774) (lf 98965106933812) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 175926021652528) (lf 9371909854331165917228) (lf 175926021652528) (lf 175926021652528)) (node (lf 1712289) (lf 1022431474018287628) (lf 1712289) (lf 1712289)) (node (lf 3326217) (lf 972865490509299734) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3539277) (lf 114361827065936) (lf 1384581)) (node (lf 1433647) (lf 138547525812314) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 9371783757939645825076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 124807187726392) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 3424633) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 12148170899) (lf 1135002771930857500) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 9298276008120105762874) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 7674638245168773726220) (lf 679987) (lf 679987))) (node (node (lf 12483518602) (lf 963864884028997637) (lf 12483518602) (lf 12483518602)) (node (lf 11585104751532957909034) (lf 1144046255204073500) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1549304248486395928) (lf 9150621006130030886998) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1007707) (lf 7674728318260832927758) (lf 1007707) (lf 1007707))) (node (node (lf 3288670245) (lf 102260621656071) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 9298239971626505338924) (lf 1630279) (lf 1630279)) (node (lf 108202919607636519910162470) (lf 124807187447830) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3162391) (lf 1044957169407819798) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 999900282681229338) (lf 1335429)) (node (lf 3959808043) (lf 1035940073407561804) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489704943750) (lf 7896125293534955274286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 124805711134758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3277145) (lf 122059079548998) (lf 11476885643)) (node (lf 131403519221903) (lf 1117019160351539302) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1080962874132430900) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1044959921408114758) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 8926298119) (lf 122059079778374) (lf 29139004497941)) (node (lf 103916265447573) (lf 1116994970222805020) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836757) (lf 1035940071327170636) (lf 14832836757) (lf 14832836757)) (node (lf 8121131109) (lf 8117234003248553295886) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805772432) (lf 1144008872278605868) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021037) (lf 9150395803058917769260) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718491165) (lf 1135043453861691482) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093884496544902529086) (lf 990879888884596756) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1155205) (lf 3473717) (lf 990882088713158692) (lf 1155205)) (node (lf 26941055082509) (lf 117653784674309) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 95664223240238) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 138003474546780) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3424613) (lf 846773497975144484) (lf 918828891447050372)) (node (lf 3288719401) (lf 1144050653720461432) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 9150503897146556252218) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 113258623778844) (lf 999917877686108228) (lf 1253401)) (node (lf 12416508055) (lf 1080977167783411740) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 9150548944137946316878) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 855771899660582926) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414891845003001860) (lf 1135002771930857479) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705583) (lf 8855355984270085161004) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827033) (lf 9298276032309361573990) (lf 1827033) (lf 1827033)) (node (lf 2040049) (lf 999920073488171028) (lf 2040049) (lf 2040049)))) (node (node (node (lf 335877) (lf 3506497) (lf 1044931881311469616) (lf 335877)) (node (lf 130304812916909) (lf 6711623685) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893198019) (lf 9298239972726016966702) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 1022431475763118118) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 3441009) (lf 7674728331454972461094) (lf 1187857)) (node (lf 1080961229026328744) (lf 1135001672419213340) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716465226405969936) (lf 1116994970223067194) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175145137) (lf 972865489838211084) (lf 16175145137) (lf 16175145137))) (node (node (lf 14564139161) (lf 136348502523932) (lf 14564139161) (lf 14564139161)) (node (lf 8120639541) (lf 139646433181724) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 9372062995410194464846) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130793) (lf 846773496498749454) (lf 16712130793) (lf 16712130793))) (node (node (lf 10847144907794593103878) (lf 1080962875541815348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713411) (lf 1116987273641672748) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 124807187382286) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 999889287296352278) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646737) (lf 3457359) (lf 127555966599272) (lf 1646737)) (node (lf 34637904994343) (lf 139647037456474) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 8486421107193269551156) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 1044959920468590648) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 999913478297354288) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 927840484519739420) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 927853679464792140) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 846777894411108364) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069845) (lf 94564040146949) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124557991190806554) (lf 6641611587432091074604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 9298239994716249522262) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 999917874062229518) (lf 2056379) (lf 2056379))) (node (node (lf 7046832169) (lf 1116994970222804997) (lf 7046832169) (lf 7046832169)) (node (lf 47834057990211) (lf 6862999539014284247086) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 124805308432410) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473693) (lf 828750302701617178) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 936836693758705690) (lf 548869)) (node (lf 15637749927) (lf 1135009369739460666) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 9297969756748374245422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 138001327013914) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 3260753) (lf 990896382364319806) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 136347495727109) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 9298086853637220974644) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 124809066807384) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 3441021) (lf 122058408656952) (lf 10134659219)) (node (lf 64324987297813) (lf 1080962874132037660) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 963882476483821644) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 122058408296460) (lf 2023635) (lf 2023635))) (node (node (lf 10478164980977407000588) (lf 94567060504620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648923) (lf 783720899873718316) (lf 103916399648923) (lf 103916399648923)) (node (lf 2040025) (lf 126450683117658) (lf 2040025) (lf 2040025)) (node (lf 1711436586065690716) (lf 8117243013746342936596) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1204363) (lf 3457325) (lf 7674737332057157451802) (lf 1204363)) (node (lf 11611234467) (lf 1144026464464650316) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 9371864819434403758126) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 16845865120) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217805837) (lf 3440987) (lf 1044949473497514064) (lf 42334217805837)) (node (lf 131403384938639) (lf 1144040758115811430) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 9371981916323250487348) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 124809469722716) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 94567060045852) (lf 999906882167013438) (lf 10268876947)) (node (lf 9002857885867424759972) (lf 112156226453532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832672917) (lf 8855473095452583051340) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 846759202847375374) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 927837189676056622) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198956) (lf 837764094731173932) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353229) (lf 1135033558256894052) (lf 16980353229) (lf 16980353229)) (node (lf 17114718399) (lf 999895884231999508) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 122887) (lf 3359035) (lf 855775199403425830) (lf 122887)) (node (lf 11068532859376786243596) (lf 1035945568885194757) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15638143177) (lf 1144009971320176686) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 1022413883442593828) (lf 909355) (lf 909355))) (node (node (lf 5301723147) (lf 3424615) (lf 122058408493092) (lf 5301723147)) (node (lf 7583703085) (lf 783720896249823260) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 8855364999165921312826) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 999881590043754508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893717) (lf 6040027143) (lf 8117540278809540624454) (lf 5972893717)) (node (lf 16577454247) (lf 117654455762972) (lf 16577454247) (lf 16577454247)) (node (lf 122610110881991) (lf 1080977167783510094) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 990879888481943566) (lf 17114783975) (lf 17114783975))) (node (node (lf 810740302977712260) (lf 918833288956182580) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 140200551866543) (lf 9150512896649229615148) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810649) (lf 9372081028500401651824) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 792721505414152214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3260741) (lf 936849888300892216) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 126452897726554) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 7527109350565335220276) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 1022425978875985968) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 3359091) (lf 891816092124102704) (lf 5435957261)) (node (lf 1466419) (lf 927837185984806940) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 8855473085556978401338) (lf 132505178595529) (lf 132505178595529)) (node (lf 958563) (lf 7231862344203410636812) (lf 958563) (lf 958563))) (node (node (lf 6107144219) (lf 139647037456412) (lf 6107144219) (lf 6107144219)) (node (lf 12416622745) (lf 139646433263644) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 1117010363385856086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712016089) (lf 999900281875922958) (lf 16712016089) (lf 16712016089))) (node (node (lf 15503581351) (lf 1144013270325116980) (lf 15503581351) (lf 15503581351)) (node (lf 8338874188302428700867) (lf 1116987273641754668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 124807187431444) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 122058408378390) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1044923084815794202) (lf 155659)) (node (lf 12416589993) (lf 963882479369502796) (lf 12416589993) (lf 12416589993)) (node (lf 127007486173379) (lf 7896044228741662457902) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 1022435873004388378) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9597722763) (lf 3408215) (lf 972885282389688388) (lf 9597722763)) (node (lf 105015240155307) (lf 139646433263621) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132676) (lf 9371909858729212428340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 16846143676) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 3359103) (lf 8117504242315940200504) (lf 10403111059)) (node (lf 11363716797751741415444) (lf 918836583665713180) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564352197) (lf 9150548943038434689100) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 999913475881435148) (lf 2056371) (lf 2056371))) (node (node (lf 4228079631) (lf 1080958477495304236) (lf 4228079631) (lf 4228079631)) (node (lf 9224227824150620029098) (lf 9371729710346070769708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388745191309338) (lf 139646433263706) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980353213) (lf 792721505279934484) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597587) (lf 3457327) (lf 8560262112390119358490) (lf 1597587)) (node (lf 12550791339) (lf 1080977169192976462) (lf 12550791339) (lf 12550791339)) (node (lf 5973352521) (lf 9371873826633658515502) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803241) (lf 124807858618438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017453136196747268) (lf 3195229) (lf 122060555944028) (lf 81000834017453136196747268)) (node (lf 8781442908838841073806) (lf 1135039056553410672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945487) (lf 9298276004821570879540) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 720654015100207116) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 98965106622492) (lf 999920076306743358) (lf 1237015)) (node (lf 9002857885867424645268) (lf 1117004865827602460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990910679371776148) (lf 9298276018015710412876) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 720660612304289806) (lf 16980549813) (lf 16980549813))) (node (node (lf 8338730055520019054755) (lf 95663551791111) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341807) (lf 9150422824656682041388) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 1144046255204073572) (lf 17114587343) (lf 17114587343)) (node (lf 17114833137) (lf 999903580813508628) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1171591) (lf 3506491) (lf 828759099197292592) (lf 1171591)) (node (lf 103915460059301) (lf 1117010364258517078) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107537483) (lf 1135002771931299886) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 936838889090973732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 3359083) (lf 999913477492047908) (lf 113811198713999)) (node (lf 97318524526761) (lf 927836086473162780) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434513) (lf 963872580879171642) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177961) (lf 747685508469276684) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416393367) (lf 126450682527749) (lf 999917878491414608) (lf 12416393367)) (node (lf 1107989974287270054) (lf 1135024762163740700) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441649815) (lf 1035941170838798414) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 7010501416418004992014) (lf 2023655) (lf 2023655))) (node (node (lf 25841275035683) (lf 98962086723589) (lf 25841275035683) (lf 25841275035683)) (node (lf 175926021652528) (lf 8486466138791496826924) (lf 175926021652528) (lf 175926021652528)) (node (lf 1777873) (lf 137999447851020) (lf 1777873) (lf 1777873)) (node (lf 3227913) (lf 882793497961725974) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3342663) (lf 1044936279357980728) (lf 1646727)) (node (lf 8707709976289488486540) (lf 136348368306266) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 8855274923874838855732) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1022435874480783408) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 3252619) (lf 1044938479454978096) (lf 11879456911)) (node (lf 1482931) (lf 1035923578652311580) (lf 1482931) (lf 1482931)) (node (lf 132505178579145) (lf 9150666026733141884986) (lf 132505178579145) (lf 132505178579145)) (node (lf 974931) (lf 6789194529629104635916) (lf 974931) (lf 974931))) (node (node (lf 102264984453258) (lf 837764092583575557) (lf 102264984453258) (lf 102264984453258)) (node (lf 136901614280873) (lf 1144040757645852700) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882073) (lf 1117010363385938006) (lf 66526426882073) (lf 66526426882073)) (node (lf 9187586568371679461560) (lf 7674701296663068655630) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288670247) (lf 963872580610506759) (lf 3288670247) (lf 3288670247)) (node (lf 13758931139) (lf 9150620983040286703660) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 1022401787874983958) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 999913476552523798) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 7010555466210603302938) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 112159112331340) (lf 3154485291) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 9150422825756193669166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 138003608715290) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403045515) (lf 3178841) (lf 936857584882286662) (lf 10403045515)) (node (lf 131403519221927) (lf 1080990361923141637) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1116991671688183860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 1044959920871243838) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 3473791) (lf 8560280143281303289912) (lf 14161240211)) (node (lf 103915996995733) (lf 102261292744732) (lf 103915996995733) (lf 103915996995733)) (node (lf 14161584277) (lf 1117004865827717196) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056518695862450) (lf 720657313769357326) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 157234323734542) (lf 1135001673023848492) (lf 157234323734542) (lf 157234323734542)) (node (lf 9224227823600260169882) (lf 810742497637990444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 1117024657037197402) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902529086) (lf 891800697082265620) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3375413) (lf 828752502127525924) (lf 172037)) (node (lf 6862972516324592599178) (lf 1135020364855738446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 9150548926545760272430) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129196200) (lf 124809066578008) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 774698310208405636) (lf 3514795) (lf 7674593222366639472676) (lf 774698310208405636)) (node (lf 1450033) (lf 1135043454465704056) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 7896125300132025040954) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 999877191997177868) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429659287) (lf 112159112134684) (lf 7969930296323065118788) (lf 14429659287)) (node (lf 12819308711) (lf 113255738097692) (lf 12819308711) (lf 12819308711)) (node (lf 1098999269854576788) (lf 963883576666538062) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121147495) (lf 792721504877281294) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894308389) (lf 1116988374025961518) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 918828888023990316) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 9150666050922397696102) (lf 1827037) (lf 1827037)) (node (lf 16980582641) (lf 8117504222524730900500) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 139271) (lf 3408193) (lf 972874287273410608) (lf 139271)) (node (lf 97318390243469) (lf 1135024762902249558) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 9298194936729743179822) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 1022413883576811558) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 8560081975002093977638) (lf 7600842263877932630150)) (node (lf 132503030833321) (lf 1035922479140667420) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901283135817486237712) (lf 102261293006906) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177905) (lf 855771899526365196) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877013) (lf 131950455947292) (lf 999920078051573848) (lf 14563877013)) (node (lf 1107989973884518550) (lf 131948912263196) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804653068487) (lf 9150666037728258162766) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 7305658328797149446158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88859811084653856798556166) (lf 98964972798004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 21475295280) (lf 94564711612460) (lf 21475295280) (lf 21475295280)) (node (lf 999920078052524192) (lf 1044959917515800588) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3178765) (lf 990879889018814486) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646725) (lf 3359055) (lf 118759873577048) (lf 1646725)) (node (lf 26941189349415) (lf 139646433181701) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 7896125296833490157620) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 936849884207251512) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 3449251) (lf 8117450194722365145136) (lf 14026940557)) (node (lf 1532083) (lf 1144009971319816220) (lf 1532083) (lf 1532083)) (node (lf 16174948553) (lf 9372062984415078187066) (lf 16174948553) (lf 16174948553)) (node (lf 111830139851395718072385586) (lf 8117360102938608271372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102264984453258) (lf 963864887183458348) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104751532957909018) (lf 1135043453861691420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777879) (lf 9298194958719975735382) (lf 1777879) (lf 1777879)) (node (lf 1007675) (lf 999906878945787918) (lf 1007675) (lf 1007675))) (node (node (lf 3825541157) (lf 102261292744709) (lf 3825541157) (lf 3825541157)) (node (lf 47834058006599) (lf 9372026947921477763116) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 1022438071759241238) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277079) (lf 738678310154043418) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 855787293628678170) (lf 1597573)) (node (lf 3154468875) (lf 1080976069681348684) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 918829987535618094) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 137999850668070) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624369291) (lf 3293529) (lf 1044943975939375174) (lf 13624369291)) (node (lf 105015105904807) (lf 1135033558256893957) (lf 105015105904807) (lf 105015105904807)) (node (lf 12322920481182758551622) (lf 1116991671688265780) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 124809469624400) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 126452763508743) (lf 990906279848018000) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 1135009369000722460) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449541) (lf 1080976068271964236) (lf 16443449541) (lf 16443449541)) (node (lf 8121131061) (lf 999880490666328078) (lf 8121131061) (lf 8121131061))) (node (node (lf 2617548835) (lf 1144008871808172039) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 9297969755648862617644) (lf 139100905971885) (lf 139100905971885)) (node (lf 1567303803656044572) (lf 1144050653250650202) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 17114783983) (lf 122056529313812) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1220741) (lf 3178809) (lf 122056797847588) (lf 1220741)) (node (lf 11068262641749675245580) (lf 117656670388310) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14564270277) (lf 1035923578652672046) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 15235530912) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 3457381) (lf 7010555471708161441828) (lf 918828891648401540)) (node (lf 62125695688745) (lf 1144052852273938437) (lf 62125695688745) (lf 62125695688745)) (node (lf 131406606491791) (lf 9298077849736501100602) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992464) (lf 7674512144379207122956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 113258757996572) (lf 8560262135479863541828) (lf 1677910037)) (node (lf 16577405079) (lf 1117005965339246620) (lf 16577405079) (lf 16577405079)) (node (lf 12618104419557713788998) (lf 9298122896727891165262) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 882793497424855054) (lf 7986798679) (lf 7986798679))) (node (node (lf 99517413499043) (lf 1135002772669693998) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 9150503889449974857772) (lf 8523341883) (lf 8523341883)) (node (lf 14967054497) (lf 9372063008604333998182) (lf 14967054497) (lf 14967054497)) (node (lf 139654890193136) (lf 720660612841160726) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 598021) (lf 3522881) (lf 103366442352696) (lf 598021)) (node (lf 130304007577741) (lf 8926298202) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 9372026949020989390894) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 1130524463889874982) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3457393) (lf 999907980068044838) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 1144008871808172060) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 1135009369000984634) (lf 14027448525) (lf 14027448525)) (node (lf 132506789224625) (lf 990879888347725836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 138546786828293) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639529) (lf 126450683117596) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 9372081009808703979598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 7010555459613533536270) (lf 16712130777) (lf 16712130777))) (node (node (lf 11745435815) (lf 1116991671687872517) (lf 11745435815) (lf 11745435815)) (node (lf 14161584323) (lf 1135001672419590188) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 936826794463068174) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384601) (lf 3490127) (lf 882809991307231294) (lf 1384601)) (node (lf 26941189316623) (lf 126450683117573) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 8855355988668131672116) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 124807321976894) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 3219847) (lf 8560226095687728234544) (lf 1204243)) (node (lf 12550824083) (lf 963869282075574300) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 8486430127586663841868) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7674674273965792755724) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 94566926204972) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559987) (lf 6862972516317008347180) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885015) (lf 9372026971011221946454) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 999920073085517838) (lf 2072701) (lf 2072701))) (node (node (lf 7046897705) (lf 1116994971095728186) (lf 7046897705) (lf 7046897705)) (node (lf 56630687883331) (lf 7600869301964008489006) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 137999447965722) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490077) (lf 103364831690778) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 972865490777735194) (lf 90119)) (node (lf 11879653541) (lf 1144016568860000314) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 9371756733043346669614) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 1130507970409906202) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739467) (lf 3293521) (lf 122058542678078) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 136348368306276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 9371873829932193398836) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 124809335242844) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 3473789) (lf 999903583229427768) (lf 10403094675)) (node (lf 11363716797751741530148) (lf 1116991671687872540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1728659) (lf 963882477154910284) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 7674701295563557027852) (lf 2023603) (lf 2023603))) (node (node (lf 1279072873654419468) (lf 1035922479140667397) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399583387) (lf 8855220876281263800364) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777817) (lf 131948912345178) (lf 1777817) (lf 1777817)) (node (lf 14020088513050675347548) (lf 999881590580625428) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335435) (lf 3522861) (lf 999907979262738458) (lf 1335435)) (node (lf 12550774955) (lf 963883579015348302) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 927837186790375470) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 124807321747518) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 990910676015480920) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 1135039055815114757) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 9150666023434607001652) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 138003609256028) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147925139) (lf 95666437472284) (lf 999907981678657598) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 112156897542172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482261) (lf 9371981929517390020684) (lf 16443482261) (lf 16443482261)) (node (lf 2040053) (lf 7305586271203111387150) (lf 2040053) (lf 2040053))) (node (node (lf 11476967587) (lf 963865986695086126) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 837764095402262572) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353229) (lf 1144040757645852772) (lf 16980353229) (lf 16980353229)) (node (lf 17114587327) (lf 8560081965106489327636) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 188423) (lf 3391803) (lf 972868789715271718) (lf 188423)) (node (lf 97318390292645) (lf 1035945570965700694) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 1035923578652753966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811083) (lf 1022418281489170468) (lf 811083) (lf 811083))) (node (node (lf 5301985295) (lf 3457383) (lf 999903581887250468) (lf 5301985295)) (node (lf 7583703081) (lf 810742494416699420) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 9150512904345811009594) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194345) (lf 720660612170072076) (lf 16175194345) (lf 16175194345))) (node (node (lf 5973155865) (lf 9060433948) (lf 999917877820325958) (lf 5973155865)) (node (lf 16577454231) (lf 1035945568885194780) (lf 16577454231) (lf 16577454231)) (node (lf 135804653084887) (lf 1117005965339344974) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 122056529264654) (lf 17114783959) (lf 17114783959))) (node (node (lf 810742502000967812) (lf 927840488210939956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325167) (lf 9371873825534146887724) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 9372081032898448162936) (lf 1810641) (lf 1810641)) (node (lf 3383707) (lf 828750302433181718) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3342661) (lf 972878685319921720) (lf 1187975)) (node (lf 6936768500368374268044) (lf 131950321729626) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140421) (lf 7600896326860307644468) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 936845486160740400) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 3391859) (lf 936852088397889584) (lf 5436219409)) (node (lf 3959857203) (lf 963865983540641820) (lf 3959857203) (lf 3959857203)) (node (lf 16174948559) (lf 9150620990736868098106) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 7674584201973245181964) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 783720902088310828) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1080990361923141660) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 1135024762163773526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712016057) (lf 122058408312846) (lf 16712016057) (lf 16712016057))) (node (node (lf 8486285992611741450374) (lf 1144013269854748679) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1135001672419672108) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 936830092997951508) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178773) (lf 999903580947726358) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3260709) (lf 999889287564787738) (lf 286731)) (node (lf 15637815465) (lf 112156226453509) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044291) (lf 837765194242801710) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 1130524463084568602) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403029131) (lf 3424599) (lf 990899680899203140) (lf 10403029131)) (node (lf 97318524510351) (lf 139646903238756) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 98962758123572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 127558584074344) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3383707) (lf 999913478834225208) (lf 12013723795)) (node (lf 103916265447603) (lf 927843783054671900) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564352149) (lf 9298122895628379537484) (lf 14564352149) (lf 14564352149)) (node (lf 1859795) (lf 8560226075896518934540) (lf 1859795) (lf 1859795))) (node (node (lf 4228046863) (lf 1080958476085460999) (lf 4228046863) (lf 4228046863)) (node (lf 9224227824150620029082) (lf 6862999537914772619308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 1080990361923141722) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9335178535360133824700) (lf 828750302298963988) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3522863) (lf 999920073890824218) (lf 1597603)) (node (lf 11745452171) (lf 1117005966212005966) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 963865983809404974) (lf 7047094345) (lf 7047094345)) (node (lf 1117024664621465800) (lf 138001998151750) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000834017453136398098436) (lf 3244381) (lf 1044956070567280732) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 1144046255673950320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967695) (lf 9372062981116543303732) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 7010402336126691033100) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838675991) (lf 102258473926661) (lf 1044957172092174398) (lf 5838675991)) (node (lf 12819308723) (lf 1135019264605519900) (lf 12819308723) (lf 12819308723)) (node (lf 1098999269854691476) (lf 9372062994310682837068) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007221) (lf 8117261024846317568014) (lf 2007221) (lf 2007221))) (node (node (lf 1351717) (lf 95666437914670) (lf 1351717) (lf 1351717)) (node (lf 516155) (lf 9371783753541599313964) (lf 516155) (lf 516155)) (node (lf 140202699579599) (lf 1135043453861691492) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089213) (lf 7674728321559367811092) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1237127) (lf 3522875) (lf 103365905481776) (lf 1237127)) (node (lf 95119232770189) (lf 1117010364392734806) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 1144009971320258606) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 1130524463755657252) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 3391851) (lf 8560280132286187012132) (lf 113811198697611)) (node (lf 132503030849709) (lf 963864884028997660) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 8855401027962940342330) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 792721504743063564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877015) (lf 126452897726492) (lf 8560262142076933308496) (lf 14563877015)) (node (lf 1107989974287270038) (lf 1144031961552699420) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122609976631495) (lf 1144027563506303054) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 7674584203072756809742) (lf 2023639) (lf 2023639))) (node (node (lf 56628003282983) (lf 98964972716084) (lf 56628003282983) (lf 56628003282983)) (node (lf 21475344440) (lf 8855401020266358947884) (lf 21475344440) (lf 21475344440)) (node (lf 14564335777) (lf 1022413881831981068) (lf 14564335777) (lf 14564335777)) (node (lf 3260681) (lf 891800697216483350) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3375437) (lf 104466222415934) (lf 1187973)) (node (lf 8707709974640019669132) (lf 138546787336197) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 9150422829054728552500) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 124809469362224) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 3375481) (lf 999903582692556848) (lf 14026940559)) (node (lf 12550840499) (lf 1080959575597105180) (lf 12550840499) (lf 12550840499)) (node (lf 16174948557) (lf 9298239979323086733370) (lf 16174948557) (lf 16174948557)) (node (lf 974899) (lf 846773496364531724) (lf 974899) (lf 974899))) (node (node (lf 10403070090) (lf 918828890909671468) (lf 10403070090) (lf 10403070090)) (node (lf 1116994424494424216) (lf 1117024657037197340) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1549287205854838808) (lf 1144031961552814166) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1024123) (lf 999903580410855438) (lf 1024123) (lf 1024123))) (node (node (lf 3825541159) (lf 963872583899070522) (lf 3825541159) (lf 3825541159)) (node (lf 13758963909) (lf 9371981911925203976236) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 124805308399638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 999917874599100438) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 999895884634652698) (lf 1138821)) (node (lf 3959791659) (lf 112156897542151) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 9297996778346138517550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1044959918455324698) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3211609) (lf 972886381901316166) (lf 11476787339)) (node (lf 105015240155279) (lf 1080990363332509798) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1135006070466101300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 124809469526084) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 936856487249707076) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1035930175722176540) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832836805) (lf 1135019264605634636) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 7010429358823966933006) (lf 2007157) (lf 2007157))) (node (node (lf 157234323701774) (lf 1135001673158066220) (lf 157234323701774) (lf 157234323701774)) (node (lf 103916399665325) (lf 8486313016404165951532) (lf 103916399665325) (lf 103916399665325)) (node (lf 51133398229021) (lf 1135039055815114842) (lf 51133398229021) (lf 51133398229021)) (node (lf 1720444884832141374) (lf 936836693356052500) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 303109) (lf 3391797) (lf 103365100175396) (lf 303109)) (node (lf 1417261) (lf 1144027563506122759) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 9298122879135705120814) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 138003206111320) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3375461) (lf 8560036937906308562980) (lf 918813498284261508)) (node (lf 3288719405) (lf 1135043454599921784) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 918836584605384762) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040714415) (lf 720657313635139596) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 112159246352412) (lf 999913479639531588) (lf 14429642899)) (node (lf 12819308695) (lf 113256409186332) (lf 12819308695) (lf 12819308695)) (node (lf 1761367) (lf 8486466157483194499150) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 828750301896310798) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 1135002771930857477) (lf 55528894341157) (lf 55528894341157)) (node (lf 1040447) (lf 918828888695078956) (lf 1040447) (lf 1040447)) (node (lf 14967087265) (lf 9298240003512342544486) (lf 14967087265) (lf 14967087265)) (node (lf 2072825) (lf 999913476418306068) (lf 2072825) (lf 2072825)))) (node (node (node (lf 204807) (lf 3440961) (lf 990888685782925360) (lf 204807)) (node (lf 130304007577765) (lf 1144031962022789206) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 9371981913024715604014) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 1022425978204897318) (lf 1941675) (lf 1941675))) (node (node (lf 927837190414786694) (lf 3375473) (lf 8560118003799113007142) (lf 927837190414786694)) (node (lf 132503030833297) (lf 1080958476085461020) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540220432) (lf 1035930175722438714) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507057660081) (lf 891800696545394700) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 136347495137285) (lf 1044957173837004888) (lf 12416458905)) (node (lf 1515577) (lf 136347495645212) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 9298239990318203011150) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 7674593210272011567118) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10847144904496058220550) (lf 1035926877187244037) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4765294659) (lf 1035922479141044268) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 124805308334094) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 122056529330198) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253521) (lf 3408207) (lf 120958896832604) (lf 1253521)) (node (lf 34637904994347) (lf 139646903238746) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082829) (lf 918833286070501428) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 1022435875017654328) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 3473785) (lf 999907980739133488) (lf 11879587985)) (node (lf 1466531) (lf 837768490630152220) (lf 1466531) (lf 1466531)) (node (lf 16174948497) (lf 9372080998813587701818) (lf 16174948497) (lf 16174948497)) (node (lf 2023669) (lf 999895883695128588) (lf 2023669) (lf 2023669))) (node (node (lf 102264984453258) (lf 963864884028997639) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104751532957843482) (lf 1144050653250650140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564384969) (lf 9371981935014948159574) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 999907978457432078) (lf 2072827) (lf 2072827))) (node (node (lf 7046766629) (lf 102263507681338) (lf 7046766629) (lf 7046766629)) (node (lf 56630151028807) (lf 9372062976718496792620) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563297027211302) (lf 124809469149206) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293463) (lf 747685509408800794) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 990895282450038810) (lf 1138823)) (node (lf 3959775267) (lf 1080976068271767559) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 8855355985369596788782) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 124806382223408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 972891879459455056) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1135033558861054054) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364581849158054887438) (lf 1144013269855141940) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 1044959922079203408) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182728842672787832836) (lf 139646903238663) (lf 122060287737944) (lf 10182728842672787832836)) (node (lf 134702591025301) (lf 1144016568389681180) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564237461) (lf 1117004865827799116) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 720658413281001486) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422855203) (lf 810743599364210734) (lf 3422855203) (lf 3422855203)) (node (lf 103916332548268) (lf 9371756731943835041836) (lf 103916332548268) (lf 103916332548268)) (node (lf 1567320846287601692) (lf 1144052852273938522) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 17114783967) (lf 1044923084413141012) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1044925284241702948) (lf 1351813)) (node (lf 11068532859376786292772) (lf 117656804606038) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15638012101) (lf 1080959575597465646) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 16846143648) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3539301) (lf 7674638258362913259556) (lf 1171471)) (node (lf 3288719377) (lf 1144052852743716988) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297862) (lf 9371864826031473524794) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992432) (lf 999880490532110348) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 117656804573212) (lf 999920076709396548) (lf 3825410071)) (node (lf 12819259543) (lf 1135020364117164060) (lf 12819259543) (lf 12819259543)) (node (lf 12618104419557713788950) (lf 9371909873022863589454) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 891800696679612430) (lf 16712130791) (lf 16712130791))) (node (node (lf 99517413531813) (lf 1144009971790233646) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 9298077842039919706156) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 9372081023002843512934) (lf 1827025) (lf 1827025)) (node (lf 3162371) (lf 999883789738131478) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3547567) (lf 855785095008075832) (lf 598033)) (node (lf 103915460010125) (lf 9060515930) (lf 103915460010125) (lf 103915460010125)) (node (lf 927853687049044106) (lf 9298276001523035996206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 1044959919260631078) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 3482023) (lf 7231952435987167510576) (lf 3288473615)) (node (lf 1080961229026328720) (lf 810743593928343580) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595533) (lf 1144016568389943354) (lf 132505178595533) (lf 132505178595533)) (node (lf 16174948529) (lf 122056529248268) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 138547391594524) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 131948912345116) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 117654455795798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130745) (lf 7674638246268285353998) (lf 16712130745) (lf 16712130745))) (node (node (lf 127005338443943) (lf 1116991672560844852) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729795) (lf 1144008871808548908) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 1022401787740766228) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 999890386807996438) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646745) (lf 3178833) (lf 891817190561988670) (lf 1646745)) (node (lf 34637904994319) (lf 131948912345093) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 9150503893848021368884) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 124807724630084) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 3375485) (lf 999917876343930928) (lf 1543675923)) (node (lf 1482805) (lf 98962086723612) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 9150512914241415659596) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 999900281741705228) (lf 2007219) (lf 2007219))) (node (node (lf 51129237020685) (lf 94564711235589) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559979) (lf 7527055302971760164908) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384921) (lf 9298276023513268551766) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347548) (lf 1044957168870948878) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11342766245) (lf 1116994970222804999) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 810743596478529582) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1130494776270176282) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522845) (lf 855771900465889306) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p41944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be429751fb80ca47ec44d52cb86360e8a964c5a109254b1696287cca58f2264962c8ed11051f3e03287cf11aa226c2b9480d91da2032961ca8f1526020a960d16507994afe0ad808282e715e42b0417182e600940b852bd859e4aee35582aea56b0ddc95a85908a6b0d541a6810d029a04e2296c52d0dfa14d295cc3e107b214aa95bc67f0f094ad6427885f11554ace10b821f0371223e47a888e919f1a54265864d119e127243ec8b510f94ac642f884e918f237c46352af8caa193c25f85cd0abd4ab62088602921b243442287958ee21e543778372a557467c47f52a98d7e0ad415552a791fe228648788451142468e3ba83af02d64a941ba864b23454a961d7916890eb243c43a52138bb2484a951c7390d321e4a950c1e505594a7e07680d2a53b0ffc2f75235a35248d294dc60b0d7d4a663189297841a0dba94ac55706a94a4e26f84c2a5230adc1e8528f88aa1232946c43f01054a2e8fd8064a513082c31b48cf919e240c43b484191662102943c4fd0a7d4a162ba9274a50717fc31a47c78f8e207a8d6c69323594a069058792a4ff1a4c3c948d191a21932480c76f0e761e5a3e0c7c1120149f626586c0a41716643b9890d12221f1c3e088ff1146482c31e8784a43f1dcc226867d243d49ee116866aa35b1dcc8d491ad246949c63d79270a4f30b6c80b527785b643aa93ac5030ac149ce37f87130a5d49c69258caca35b22843c987c70dc646b2937c90f114148d63b9858d0b16190c91a47998ee21e62936c41122b549ae34f8798a4d31dbc33f82b70f0a499e1e892659202240c42a51a98ede243448887c70f8223fc45191a8a2fb1dec8be5263817e0652930c10d02dd497e395852ea2e71dec8b942df8a0a141c01842db85be01e416d525d8ef60f0c8ac525b8ef60f0c3d445658e9e0d522afc5650e0a157a92cc6a90cd5495e22e845b00611dfe3b8877f24ab485c929c7710e721a643ca45f78bb217da928c4552441493e2ed85df03cd23363e388cd0c9922a632688ff121e23323e1c7c31151493633e85952491492e2cc8b06a4931dc4922877f248f23fc3e388a1121a465a922c44f0d3e1dc437186e70f2646742c452439206228a22bc45908ae00c28ced19d1145490622f923f805a05ba1f1c09d07c60454018523d87361a2c134523b85220b8291cc2c50d7d48de90a8912a46b1bb43c952338bba177c0185231876e4642917c77b05ea0e52916c73b0f2521c646f8870a457132426252298d7e489e480890311b148968b188d6a447140c2b152218d1a475290fc9110f82228c48687c711fe16543bf86e70b114876349921b8ee21e5290cc22d055d485e900890c905f1f1c47f87808f8b1f14417520f8ee2483a90ac8f5118945be8b7864ca4270ffc2fb521181e60b82907c215076a0adc3cdc79b23fe0a12906c64d114e237c468520b8ee616642c486e70f051e4e3b88792a40f481c4505209921a481e487886ea40b035c07580ed20a1480e4509201921e23fa416c8df105947fe41688df122947f606c80d7004a01dc09c51fb91aa1f3a8fcc2f90e2a04441a751f787b210522fdc0510bf60a540f3432d807e07fc0d281c486470c8c37f832c816b00ec12c80b4a3eb042c0848714a3e70bbc1c651f18e9e04e28f7c6ab017a02d43428093045e19aa8f6c2ed069d47a601e82ed05f204aa8adc74d22b5425e8f490970842427a8f5d1eb209a07f482d51eb83f207ec83651e9884610b484a51e7807a054c04151e58bb6180433551e3834a070a8f0c72f064d477e02983df08aa104a8eec20103fe09a2254c4a92126109c85251db9c5a108471851d989620f7c20944a9885e10ac845441b8836475c20c841709520f6424651d7886610d4246441b8962106a8eac77b044e19aa8e9c6af08aa19aa8e3c223238d40ce0fd81f72065474602882030105473e083812aa39b041c0a9812aa39715542a78714a393055c0cd51c78d620ab28e2c0530872020a8e1c25905c5470608a816ea37f176c3bc87450e2946f68d980b723771a3413451b9870205b28dbc0f1033546d622187670db218da8d9c03b0169202e47e880aa36313ac0414847908e240c40151af8ede46ac2c6837511421ba43e391ad91fe1e1a8d5c76f108a21343e387c311fe22a48d4c58b0b1a1b9c31e8786a34f0ee48d2c0c70329468e379858ea3431dc41de9195230e1e6a2c0c7410b0215728cfc90f108946763e08910a3031a048c0517b8bae1c8c33d917aa3370bbc19551998e9e1c528cbc7710d3e113c3c986ed0b1146563b883bd02c6464e10b8376a32324641e8885d8f8a21728c7c16b06f5463617a8714a3171c8433f8780a3131dec17a838ca3071dc48c187c711fe45dc42387c112221e5c3cc86e30c761e028bbc3750dd245da8c3c911230b240c42351838ee2211448683750dde1e5a8c0c0a5048545fe1738372a2fb0bd4116838ca2f706dc2f4517986b60f3a8bbc3770c7e1e028bac7711142228c3e387c111fe24443bf863b0f2545ce17a838ea2e31934488916f9206233a8b6c7190cfa1e028b5c71d06b61d628b4c77302d60dda8b3c2b70d420ed41e6879522cb214c8b1c90f12194586395878ea2bf0294769515d814a060a8adc5db0d620794303441b87be106a8acc7490f51353634886951a9918c603b807d05c518be31780810c61) (q (ReplayFast.packedGroup 6 0x22e607991c28beb17642fa45f38bb217ca1bbc77506ed178e2eb85e2823b00d408e45ef8bb217ba0ddc037037506e601b81b887d300e41f440ab806602aa056c0330159029e01980a6815300cc05440af806602ba099c0470265048601a81208193011406441d5809207520ebc04903ad074e02481d283b701240ed4123806a048a0ecc04903b1047e01a811e8807012c201440180961002202c04b08091e5e3b887968be317642f848219206208245ac90311711f4e48787d29117243c4604885921e222a400c90f1001219646a88649033235440c480f91aa203a3edc8d50fb521ae46a888490c72354435485f91da218a40bc8ed102d1fae47687ea904f217c413480790be201a3ffc85f0ffd224e45a8892900b22d440247fd916a1ff2468c8df11a1232e46f88dc917723d4479483991ea20e2433c8f5117521464288866913f214444f488990a22222436c85110d922ce45988ca906722cc419481b9166206a408c8b3102122b647e88ac90c323f4430401591f60052409c8fb10251bd647586f48fa7239437a464d91a61932032c7d300c91f463e880648f971f2c03247c98f9201929cac91924354e4e1de816b06ea1bcc3b883770c961bbc322921b1147244448188a30b2149ae3b8926a86e71dd41b9437b8eea0dea1bac77506e90de63ba83788f0f1dbc3c347858ede1e128b6c76f22d916363b9858c8b231dcc2c845898ee616222c5c7730b15163e3b9858e8bcb175c2f245e78bae179a2f4c5d70bd14dde0269376a53f013494f53058bb64c129b2c4df26c94cfe342933ea57b088c95e51f1809e47c22fdc2010bf502d607980b4a2c31ddc8b051f780a647da91ec22724794de634f922ca3e71dec8f951d980a647628f1c1ff23c5473601e91cca39f00f48e751b5842246d20f3c05103cd105e0298416882b014c20a441380a6104a20cc05308311ea63bc87a8a2b31de48ac41c3807e070a1cac77b072902ee01d80ba816f00ec05b41ad8bbe06b21f2c5dd07c904ae01e812a81ab013406a40d9809a0362303c5db0c0d04e6027813881af013406b40d1809a0342069c04d01a502e601d80b8817b00ec05e46058bb61812301c5db0c05070601f81c0839300fc0e441c5807e07120e3c03f038d0fc602083f0871b1dec1c6438f8ef60e3a1c8c77b07210e4e3bd8392a3171dbc8c5478f8eee1e3a9b8c04d26f14db63b79370a63b1dbc9b6524f8d0e4c723dfc051249d00563df8014a723039c9c7c42125e54e36068809727170264335538980ca04743f487caa70f4e1c16082c517154e1e62d82b717e54e1620b85dd07c21c529c1c663046608c438a93818a12142c018537f8cc6198404f9232a6fb00b4012845ea6f71a642f8537981de129c9bbc09901a54dd611683c1055d4dce026805105594cc62ed81e526614dc63b9877519b94dbe33d81b7047d4db63b987711b3d4ab63a086a90bb61894956536b8bbe198c0e2826a9aeb1ce439d8d74a6bf0dac9af536986d604d41a853678a0614c297cc72725f14d96354845509894d8e96e802b021a079c1aa53618e864b741aa834d0a6a04d49afc36901054d7681e8f9d060641aa9adcf971e2a126c7ca53599daa3e4c0bf90849f673edc78e849b1f654d5e7b791290936449a9aad07f1e76126c8404fcd9e5a3ab40bc8f149e7b3cf47e6818920014d4e8048fd503123d12991c01f004205ba427c84f10be4c8a417c76f105d4d468b188b6a69f086c9a0c3bb26814d362c98844a6831a84486c76f1219211601e804126811f1e3e38844a6971c7c33b87818ede1e029a4c5db26614d1e113826aa68b4c4c4f253439076209646f8824a6831614296533f807601042778496a67b37846e5933b82f237ea99cc71f0cee495299bcff91f1a05e476753358d52139c2635333a2ca0f3a3c1c76f0f0545fe10d917ea663189439f9304a65f0924335532d83960ad4142520189fa162a486c7812402243243dc8df10f54cae1da83b113414ca61db9254a64f3b4c0bc8ffc905f20bc4225325921621741e652558ede49543c0531b836e4c6a991c91924a54c8618388bd917a237c41d531f874a0caa98ec03b007e0b3c111826aa6371c8c2eb867b056e08542f2823f117623d4411531993c24c4e3949312a6030adc98053178eea086c1b98287105a212a98ac3a304dd4c4e01e803f05da4c4a414c90f10514c4e1b38328a62306dc724530f83d6397a970d2e100c94c36147829707294c2e03292e1015d4c26355822d07820aca983c06f00e60b62982c6a50c0940d601f8041206a41b42f09060a607467c4295301842a0a12462c8c511ea21e297fc2f506994bf62bc855ca5f7237c45e52f98b0a14c297bc7790ef60a5c1e452f58d3217ba3e6c8ed0f9a0192979c4d9258b4b1403252cf80ca4b3c0dc52f1865a0d42977c71f0cee175c19481af0bca1e04976c8bb11ea2412975c14d01054ba614881e6a5cf38fc6fe8dd90aae37c60c48df0a5cb22543f9c8fb0fe54b560ab92d491cf240c47386f4944f126c29d8a26a5c7225c3f4c8fd0fd14b863eb87caa5bf0ed460b52dd809e01441aa52db8e4623a647a88e90de94b6627b8082906f240c41b489991da22623f0c8fb0fc14b5e44087d791fa1f5a96ac0f701054b4e1d5834ca5a3013c028835094bf297c52e8082a59f202c3e552cd8e16) (ReplayFast.packedGroup 6 0x178aa7cc6ef06e522ce35484df08aa135c2628685116653c226bc8b30d0a137c35484d70dc253c426f86a908aa130c34284d70836539e19c83352609135e22a868509be1aa4a7384c30836137c22a86a929ce130c36d88b3081a17f42ff84d6a9ef037c82954ef82a60c6c1b751c381c23cd226bc4df08aa1aa42618053066e1e9c34294d709ae0f243bd832f0cd60e2c119823129f200c416f87150a52045a26bc4df08aa1aa426180530d0a535c156822f0456199c01882f909ae141c38a44d789be1a1422a86a9055a088c33385b509261cbca7791c289a3134402f84d6a9cf1aa425c94e7066a53ce3a68606a9cf08443b384df0d0a1154a7b48b388aa1a1426f86a90bb622cc3b382110c6a10e4a7d84be9167137c34286a911661b8293ac6a104362432459c5db08aa53cc93a94e6910f22cc44352758e06176c22a84b901da0a5c93a80d129ca023424854f388aa130c25f80ed052e034404694f2a9f71d9c10894f6a9f316d424654f78b6a1234a7ac43f0c6953ce2da8492a9e303b414b92f723f953be03c807701e60dbca76c7670dc153ae9c08560a9d31ce4929923711e5539e20d84c4a9cb10cc9745275841a014c22a94d7080e020c0a69274a9c71ce492993c529c322ec489441b8b6a16a420d54df833a06e2a6ec2550385536e14b80ed05b1536601491b2a9af010401d8490908f0ee410d91a7108e0ddaa6ac3f30a81534e3bd82f52331534637f8392a99f485c3c24187814a061aa56c2f52959533690b8782a99703c405e54c981d6035aa63c6af03c6181aa62c6af0cd5530e047816ea98302540b754bf81d202f2a5ec1891e7552ee41c83089043208442a54b985ea0d3aa5bc1f7251552d638c8782a9671f6c3f654b188d24002a57c07705c152b61e094ab845a0e52a54d2e50265528e94594a2a94f49bc3fc54a58e661e5aa51c89b0ae1528639d8796a93f07941aa543d82d650f2a4ec3b7291d526e07284db25ae02aaa28d451076e487c9268901167616a45a454998cfa1e12a4bc10d027147be8f781e7004e05ba934c3b324d152561d99493842a5102a48c1711ffd4ebe1b393aea91f245c48487990f2e18ec3718786a91b05ac1d79176a917086c952543d875e50f2a44c73328b9521e3978714a8f322ac3e192b1122e51e23cdc6a10f3552160d785e4a9071abc3a584110c0552062228638a8ff06dc39185e4a8fb192c1bd547b877e1e5aa3cc3bd0f321e5c32286ef06f551de1df94758d421e629d7c2ed275d51ce39a88e8a8e30bdc0f3546f8772086c487546d85da0d9c192546b844609b2a34c223055d519e111866aa8cb19dc33f8be2a8c71ad41e287a8a8c3113c35184a2a8bf0e1438a47c5a4ae19aa326c7c50c9951763c3945ba42e1e5aa2cc4dd08aa4ff635793fca8af1c8433f8786a8ab1cfc30354538d423142a28c5a11655513e3908786a89b19f49cd544b8e4245d491a54498e961812a23c42f258946a68d48796a5df1a8c97754458c121812a21c7210f05510606386a3050d50fe334826ca87b46ac1ba543b832a201c455543980f60fc2a1bc43307e150d61f8852ca867192c2c854318a0614baa17d2030b19452e29d914aa85b0fb4295542b82c60dd2a14c2ef064d509e83c9087201650961c08170a8470984335542187321e3aa0fc6b70cd55076113838ca8370bbc38a5419875e4faa962d2c509a9505e1db8796a82b1f0c48b8796a8271ccc38c93f8a8231f043c3540f8cee1c7c3c3540d812e0362a05c22723e55026118940784660b7aa02c0912365500e0de8268a803165c2c653ff88d224243fe8182a7fb104425f53fb8cfe1e029fcd1750b1218f43218787242e1e4a9fbd1870f2d4fd68b185890c861e4a9f9c60907e6180a9f8d2170f014fbe3588602a7db0f6420953eb8f024aac1ba53e98d5a1d1421b84450c054f9e35687450c0e180c9f2c2050c714f8e1f393e18a0614aa9efc3f10a554f7608691f0a7b7490c2c453d9814a3b7a9ebc3e910a201929eac71b0bc54f4e2d0848ca7a3224c8c953cfa3fa130a9e6c88b11dd4f2e1ab8324a793025406853c78f8223c29e2c71b0c1a1d5a9e1c2110c6d232645d88a49127113c27e88c31192490c43e88930b22128c0c48540a783168c29753bf82a604aa9dec22d07194eee9cd858ca7730b9c1ba53b79f7a4ed6801853b200d4ece04a80d8a76347d409553af8e520c9a9d6c13327571fcc3e453a9812a4a7a9d3c09501a54e9626e8455097d4e8e33e8786a743480c3c1539984364e629cfc719273b19f42ca938f2737480c3c353998f0e4e5e9558376a72303bc06b538f89fa16549c6c44d0b114dee1078632a6d3113c2c4536384360dea986c20f0c6d4c2e447853ca5eb03b406b52ef842a2342260c65d09814ba61ec8416a5ab18343aa52b7825e04c495ac0150f914ace0259390a55f012c9c7529d80664c2a907c76f25dd48063ba92b4919f112c467479b8ee21e6a8fec04d271947be17c93628a6b4b7429a51c3807647ba8dec03b237945de3b79176a2cf1dc48b351938e7a4a728c7c5a9255d45fe350920e8837014c20d490f8eea463a481c5d926f523f63a0936891f71dec98648f58eea45fa479c5d925e923b602892e891d7083496a48e58ee2480246fc037256523763ba919291ab1dbc95b48d3809e47f2460c08f2381))) (q (ReplayFast.packedGroup 6 0x2bd43d894c715ea1d1cac88af12ba6577c57686910c260bd41e187a90cbe19641c694d30f122bcc3388781120e241446388bb2bc317bc3aa83f30ad21572aefd4c715ea1d1cadb55d38e6a574aaeec61b15d5576e829908107964192aecc3f3099212faaebc88b11fd575648388cb0d79574eadb8aecab8b2b94359925aa98f565c57986712b221e0447f91632ba61a4cacb8af311fe458c9168ae72baa1c1449489270a16571448385a9119619c420894830c121af426493fd298e495aaead5c50d2623fc8b1922d15ce16a42ba95d12ba74a8c57655d188221d2c2ae55c5ab2e2bcc338959115ca57142818ae727e24de2ae4d2a326f22bb4ae48ae6ab971d0c8c655c5ab2e2bcc33895c52b22572c576873925462454489891125f622ec3e087870b26574cae8852aaba756442b4858515e2184c3aa55d1ab9e182c57555cf87ce5644ae6c5e315d5572e3a695c50bb64632ae4c5db29a5571e33895912b83570446155c5ab2e2bcc33886932b2256ecae1d3f10f2557063e08780ab7f186c3aa55bd8e5e2b7aaddc7330e4e2bc2adcc6890b4e4582adbc3c32a8d56d639395b38a06534a8e9c5db23a556c61f385e2a31b1dec8c655af922622ec3aa55ada5624e52ad5c67715d556a63978324ab4f182c3489238ab4b081c16c55a3ab2e2bca418c74f069d0b2e16587d710615686ab68754ab2f1cacacb559fa43619141b95597ab2e2ba2acec7571176236aacdc2c5047d565e3d78af5076e1ee4577959d158a0b143db8af10f5e2bd4acb8ae12b361a4c399921b123221742d1878f07320f341ad8adeab3b1edc57887b915de1ebc57a959715c2566c1cd9598a47319d491c559b8d261cccac886570cda1a2c3c58ac515d60b1430d86bf11b6235c43391630bca486c0db83ab23e62b7aaccc5a30f1d565e3d78af50f6e2bc439987b915de1a4cacac3b1243624448c29392ab27538490d48e786b60b9c47388f10ead5646575871f0e362bcc3db8af0ab1f10fc1f8558d8d260ec4a85558b87fe4de448a887b093956263d88af4ab0f0f0c1d25585a6060f32ac1c7790e921f72ac0c2c5079955fe10b8372aafb1d3438a555f8d261ccc30d955f2435501e3899551280e0e4a947c4dd251d55e69a59578a797245448992fb117617943ab81af2795559eab38914aaf70edc8c8921aaaf355dc2cc8c3aaaef19c43c25575916a2362459c8b3122555ce30d85e52ae355b43ab556f8c36178aab6c8b511e1521697d9484aad7209c47155698c16178aab3c8cb0d7d5596382876caac71d0c1b391ecaac3458c3c9555fa44a1af2a62c3030371477e20b841323be5312aaec111021e1c52aadc08d01d246cc05b951101a2556622a86b72a81555e0a4812b0e5e47c48f48714aaab1ac41555553804e03ac0f080d0aa9b03ac0cd5455aa9a1f2224bc0ff0241123e31994550c71122e24b8655091d11ee245847b0cd5554617d82310725553e2f681d4880b17b40ea8405103b21b440e554d9026074c13980d0aa97195c3348492898f1d9c1b744c18982131aaa4c04b008e3faaaa3c6ad0f5120ce3e88833059521461f488510fbd52be03e94aeaa8b1bdc382852eaa87193c32e8492aa831a34a33553fa33e54f642983ceaa77204c0e955398ed618da914c671245154de33895358e421e02a99c2ed29ad54c63a686b103ca1812a97c3d50d7e54b64658858aa5719543348268aa531a2c396878e890b11dc242866aaa4f01440a481dd01050d4e0fa8037008e04fc945434b86a61c1c1a55525842211143b58638aa47051407f853b0265547e286851d0e2911d684384750b76420aa8bc1130e2941fe357874d0c0941f607f811e8fbb0bb438a433d83520712031c3170255017e030805f00c606e440887ef0fba047400680a68023018402f800f002241f2199c33d06661c5283ec0a7208b52cc08f44e1820205e408f4475884641fc029842920fa10b484084312112547c02f841d08ea47dc24c84ab1e76548c230848109c23b549468087040a082c10790452072414413e823b2a26545c0555523884641fc214907d083a20561ec83f088eb10742169081084641fc214907d07b210c484485eb0bf217fc82286d92a4a11d427883f088eb1074211907f085241f4029842d210210c4844951f1c4e38a494684f90416083c230848108ea11fc81c90511daa19ac0ce823b102a3cec04b80d2902b017c031827d010e075405587d71029548604780b6aa3f161c841842920fa108c83f83d9085a4204218908900fa1074a8f95212a46549626e83f0aa470f6420985030a5e11f41f8552187b21c9c1f884ef0c71547e2c39083085241f4211907f07b210b4840841d029214541f884dd082610543a585bf0ac1547604d816eaa37075ca8cc8131011545e3eb87e2aa2b0be40185513810e03223fbc7f710360762a88c08d01d2034a3cad163233e1e52a87c85510a646148b18794aa1b1c443818350aa171dd437588d1109624543ca46eb8dd61bc4a84d21b2a0f461c1b95505840e0712914d2290f0d540692b94c4a9af1d0c1a6528d80824a329e9d28b00ca1fd4436813300261002964c08d236522ce45d875689af1aa426f845509ae131434284bf11661b8410894d7259203a48e281572a024f4aa81c72f05be14c2a80c4870ba953fe31d921aa9fb20841e654fba5da) (q (ReplayFast.packedGroup 6 0x6eab2bc5030af21c9c298486390c64a2c0028400863f0c7cb2ac76306dd594e01c842925155946134826f01e602da45ac8b5118547768ee88ed069d593e0589232ac9b0254919563dac7a39cab25c6bb1c614c3e1b396309c87390c9878e52ac931b6c3175647a5161fb408f564581d202340685643807e00ec137563f8cc61c442ef86fb04da09a473d963eaa0b177ca8256418b4e0fc2b1fc327038958f66f283031c91120e24180b69c8707dc0f88e429c9700e401b8e4aa59f0674967563b81da0a5c1705639866a51a2b1ac01f00ce02dab15c31d2c6131ee3458c7b0df65662afec70f0df614c26b8c08d01a9151621b854498f757f463d85bb1c7935ae03c807706dd31eeafe8c7b07360e74381870f0bb617743c687b70f7258cc6b5961f082e10542d48d710ac1587e03f808106dd35ae1ce8c7b2bfa1e343db87b92c660e6c381870f1ad6158c6b8d5f502e237846fd8e391c8205ec6534d6bac6638d438786fb1c8238b46b88e1b0bda35ac29d961f1bdd35c638786fb1ae1587eafa852e9ae3080ca77852e9ad7176c6b58d730c3635c2aafc66f2abd329e2ed8ca6abfb31ec1ce868b02ae57f40cd4c7b98f61744b0f56298296066aafec06f2bf9587e63d839d0e1e1bec345878d0a560104afe961d8e1e1bec29792e582a2066a670d2e50add31ee63d8e20994f5874b148c9d8c26186c5ae4c7b98f658d41ce85db1bc21e343db87b91c7258ac0bf8dcb04be0964b058e1f19c2328c64e860b194d33862ed87531c6a173471886bb193618346504c7bac6a0e6c1ce868b0f1a1edc3dc963919c21d4c71a85cd0a3e31ea670cdfb2c56176cb0f816719ce33843058cecac7357d46f7813f008e00f40fe91cf020e58e403481552466372c71a8095006610c43a985731bae226c06e928aac73473c0348e7aac5758acb0e5635ac6a3902afac1492be958de1008350ac6b176c3db87b90c5d58ce2ed82110c6a01fc1b756318bbe5832b17c70f0df614aab16c5e11c5558ae1ad9618ac53176cb13cb670c1a2d7a63dce311c7219842468e2b08ce0d6c2ed8c7b0c1a31e2b12c5df2c47082c0e245458bb617742a28416925724ac49680829253249c494808288fb11f4b10c43b07e1587e6fd960382c6336a968c7030e224b4273dc03d2c0537ae7298deb060639eab0ec5db2c372d845b7860b16d158662ed8b051606182c5805617922246141ba56158c6610fc29556139c72372c0be817f1bf656ac6f0561182b6020c106960f841209aab06c2090389582e7108e1906063782b04ce991d4214ec6fb560789364acab02c70f0df614bab01c107011e48cab00c5db2bff01fc03e8632abfb01e407b80f126d557ee98183d0abf31a4c399921aa50710e494155f7a3f615baafac1050255210e1b08843113e15ca941c20525052196432889a8aa7154c2ad8714abe706940e055cf81e646caae6c2f50e9a0d3aae4c1c5065a082c30255c185f608c41c655ab82aa473aab7c71b2add558678290c5047643aaa2ec75f0ec61c52279c68509e64ff60788492a7a303ac9e452ad8e4e572a353d5a32b9a2bd41db86a715ce1cec3cb89110f8256443c0863b2b9d2bb60af8aeb89fa1642353c6a715c64ab457446a7ab2e2bccad5959715e65644ae0956115ca51749e88aef0d52139c22a84bf07e61a9c57a93fd15da1eec578873311e6183457552ad8d4e2bd49e88aef2ac22b94acb8af328ba564433e85950f0e241445d92ad15da0edc3bf52ad8a064ab2addc21102ae131aab0c5030d4e2bd4acb8af32b8e1a7cae495bb0f254ab6ac892ad2906574457886090ad21ccc3aa53fd88aa137c9fe525baac223ba353d45d27a22bbc353874724b557c610481c8abdf2444af6c7c1269557ae1db94a4abcf176c3a59486abc714c4243852ea8bb4f4457787bb28ba2b9caf1959715e22bd4399959115e616a4572869f2b56570aaf1d45d0b562b9aa43c503290d57763a1834eaba716443e1891726f1573e3c995c792221f049a58aeaa8bb5174ae355cda7a21ecc577545dab9e565c57993d115de5644574939d15c613bc3d9959115d24e7457186850c76182429b8af50b621cec1db945d08aa1e5c2c9848d122a0f9c97d95ccab9f571c347959715e614dc9e88aef2b221dec574939d15c61a1427786e10b6a1ecc57a85b10d32115457684930bb6474c0799221046646caae3d59715e64f4457795910ef6571c57285ad15d22bd427e939d0e7648b457193f9122a2444342859325f61f0494793fb07ce1eec5758ac515e219dc11385e323a6183457655c78a6e4f4457784990f6616c28c9c5d923254f469e88ae8ab7b052c09c54c7a406163a9e8d3d10e0a531c57a95e72bd623fc93793d10e2613eca638af5124e24a4227859102be5024af155898f0e480c9b453d1ab122bc4aee93d115da5644ae98ae715d2565c579958915e24e7457195c70b421cdc33885bb2bd6241c48292fb1176573c3ab852b06b656f2af5d59715e619c4ac88780ab8f531c57a95b78e8a56daae2d3fb244e48e29e8d59715e6562457895d315ce1cdc57494c715ea1a4430993d12bd6571430986910bb2571c8c955eba98e1d2457a53d18bb216b457283ff27a157a63c393c70ea9579e57295e58d6616b492d5589a98e5622af1c3c30729577e3a4918caba7531c57a85ab298e) (ReplayFast.packedGroup 6 0x4d2c47f919f22c61c7c33b93eb06ee1bbcbbac64524355dce33b871f0bc953fe399871910aa214c3e0916329fe1e02b6ac6972da95dc60f181aca85f11342ca942f281d5dbe0de81aca36313c48d8576d8b32059491a464d889e1934a20576b8d0e089c1345769ae9e5542bb3c61b2ecb22ccafc559b842218e2ab3c6930cde57e430d9566aaff19bcacd87c72afd5d8e15b9761842a4dbaacdc1b7042e566abafc6b12a62079430492a8ae6323fc3229730aebb089c8c4575b84461a1c335575982d61e643cb86450c861bb49005757a2b654c4baac43908254a6e160929aaea71a8406396e124355d4617a8392ae9f009c015816eae9b1a84160974ba3221e629ddc44d0b2a4eeaaced59d0d7d3b8e0528ee2ae935384afc5747842a0ae48c59745a6de5d0e413890aae834fc490d52d989ea4b62b9fd535255623d2b89c2e7285555fe173957ea56f011c95b55018bb65402000c047000145c63b89170a86f140ca1b566383ea598ab64c4332d914f5e20f93d683af07c40eb563f8ca258fa9c1c77b27054e160299384919f19cc4675205809a4812b79c4312e255bbe33896f2adab19c4b7741d983e20762abec7bf2af9562e39996d4aaaf0414aab46eb8d3e562a320c6410dd5549e01e9526a6d719449b553d382824f4ab57c4312d5d5c2e0a1970a804710ec011567d886659f2b37c0e12cdd0c7e0a9831eaa9f07c4aa754c583ea5312a9cc2112a714f1639a93c4ae5703ccb95573d841653d2b9dc4ad27215c0621d97008e5b0e6439656d388b25b4aa81c1272a055a2e0a4968aaccb082cb3254df83d6537aab7c66f2add54ce1b39532a3271a6c8c9551381ba544aa6ec20729b953de07094f6a387039c8e154658ce25192481c739120523ce39c88f291db080447648b9841a22e2570c6a715c1218e0748862acd70234b354d7181d235c2aa3c7452a8d4fb621993eca3ef10cc8fb51e3807e478a8b8c5d922e2494ab9cc2c12b095cde16093252a6d5cd61e19188ae070bccb815585875a5614b33546b859e51aab99d2b112161e0ab98d19f06e556b61d881672b5a0ddab97d19d24355cb631d863f2a114a568ad81e525294afe10692beae57081c12a82e2ae53083c31c5727885a039c3e4572581ea02f2b91c6890f1d5ae628a85290e294f4e29d81030265218e04695110d6e0342000d3d310c60004b5c5721810201ec170571f808e05043e6538b8d520b82152c22f054a4e2ab8ec0ef095a4e9ab8dc6a90dc25c6632a84c4ae2f1adc2615715820205140bd811eae2707f4b88c1470f995c3e34386e0ad5f051cb5743e98072217c3e6800b07d15c3607996da80bf03b49e440118022017ab85c30302455c269f3862e8047010407a84810106008c1f85707813a026c3355705813a117ab55c0f52d555c0e1788030ae0311fc1f856ff805e070ab7ec6a908aa1a143355437aa8a14b4a1b856288e319f4226859508e12196213846710ca0fa2a0dc77b28355bee1ad934b278e4f12b7cc2f105e6495ab7bc0ed23f95bd62258470ade70b149fd96f1a44e1b02b77c2c10d7d5bb62ee85db0e1e1c0c2ae82b1886a1052154c2b10cbe0aa2143c697050d1cb68f9872d2dd7195c3c756cfad9e1232b74c0c71eb95b9e3a78562adcb241c97d85e8adc35b840ca55698cde55a2b71c0eb274d5b864028916adbf1bfc1a756dd81e25b6e04791b2adb33c240bf8facadaf1a1410786dd251a1232b6ac7192b855b4e0588229013d5b467bd914d0936451ab67c68d2366122ab66c6a50c055b2e0db90baa0fb04f483e56c9a3964fb28f8d1f12cbe1c52b63c55702715b1637b8530880b034c068849904e61012b61c2f9022d5b06209967b082d545e08a9516ad7f11ac0bf96bd810e5af20ecc28103b15af606e80a8ad77093c33556b98fea04cab5bc19d03a55ad601280d2ad67121405b56b18932104ab57c7530ae55ab621a84ab08255aae24080b6890703d424141d98bda0762b54c48107e109c625580d284cf099c32b8270ad4f10e42ff8416aa07009401080190056540ab52c74d0c6955f601581e705f255f2b30d661092d2196432856e99c3338409956a382f25a5ab50c439082d5a7e24380b6ad3b03c405b569b81e246cab4cc0e508d202a2b4bc089015116be3a385af2cd15a56aae8138ad270cfc1a38714ad2310dc209568f88ce0fa2b46c08d01d202dab45c10502710cbe19c832f0e295a2608394c2a37b023c8de5687803200840414851802e007c041401380260034236885101515a161ed83f0ad0704ac39391f4ad031d0439f8416a7af012c1eb93d6acff084431a567d87b25394209967b8d5e1812b3cc31b277d59de08a8174aceb0c6c8e656738122024c33545498a9259b2af9c1ff2be5591e01a9646ace300d40a2842d2c8d59be0438469015559b60a79496acd703a48d94869807603c404144a7894e12bc3354861883e0f5c20083e910c221a2b34c6b30f51599e1d688f4aa531c643c047958762085c3ca4477873a54a214dc4b3097619aa147c28f053619aa122c0f508ee024c05c423d847a18fc1225665887e18e2b31c19d10362044b31480b833a01243e587d11016206cb31c1b9056e074a0ebc049084a17b43e8881b03ad5986971856eacbf15440888138acbb12d49bb565b8972104ab2cc1e7004e03420ddc1eb033a)))) (q (q (ReplayFast.packedGroup 6 0x63ae1ad873322cd0c4e1898714b1d31bc48b758e7a2c6207ac72c73328f5638e01f803d0655638634b9574a92b0adca4a58df8d52137c37046418ee21902c6ed41511c9636e350921ab163137cc589810b1b30d6ca7fd4ff079d53f63e093fa91d31a4c33897408deb5d8c15b94fc8c93212432446418c821bd447492b10c93244cacf46418c921902b99d73311e9533635083b5299a486a93dc6ab24f5635e04380dd01555d6e355975ab09f080416c45098ac2157c385870f0a161424029984eb1ab2174c03573786b65cdac53d8a70729634e1c3866aaf27137cbc958d1875e0ddac27d84f0cd5604634284df3021633e26f845509216336227816b075e4802c65c1631ff9603eb83980eb1930bd41e198c787365072c62c1712011630e5f1860d17d54c861ad9320878b0f149de58c18d5a180aa33c68b18f6519ac5fc2c12fa162f616098bcae730d6cb9c58bd8d2e1b02c5dc7470ab962e607591fca0e33b4c839846920e162de3a9907ab16b069413555738cfe4fec15b82152ae6241aa39c5d928e562ce3a79382b16359ac26158af829a4a5ac56c215056e6012c55c163030562a626e85d4b14f089c1d458a5988a07946c958a38d5e180a378c6490de20dcac50c6090e51627e0b5816316b56276c4e85b50b8241dac4ed0790b964482c4dc12d03960d52c4cd1e306511ca63a1872906ce1db21c8c39507220bbc1d4589787663112ab2c6fd2ac9625621787ccb12705e476e5891885e134ac47c73f0c05623602480450511622e37f87070ed96226c0d8c3eb10f112c468588583123df2c41c2c507a162063049530b0ff0f2c35f587d80a2014c303587b8cd209aa40cc1d310321fd2c3cc2c107a154ee0d1953b2e4d5fce34897f2b0ef02040f358758e8e16aca31587398020adc5cc587197b20adc61f586f82be52b2a20c3b3288161b696b84d2b0d705940c04af1b0362bc2c34c1a503cd619e34886130e6a17c2c32c2c1300d618e1e1940aab034fec9329580b0c315a43ac585f8c261cd43ab585d82be5f9ac2dc3b32e6d5f9e17a97e6b0b3184cb6a57a387865e8ac2bc3ab2a8d61561d59158ae6b089cb9a5853a3265efc35f58518d2a1afabbcc2f72ef1613e117822b00615bd626596f4a8db1ca4a36584d875a086c1bb584b8cf64bec412984704820f9c050848ab0931d3499658478cf6178a2bfc5d90d3623420aec57f02b9605610d83ad30296116a988d92b087163cc20c64b06ed60fe34a979eb07b1cdc3ab4175811e05d2c1dc1e5069960e63a681e506a122fe30d88beb06f54c4bc4915ab06b59ac1568335055d60ce08c8180b0631bbc184582f80fe01f431c48bf8cea179445f8867104e236c11f982d8c8a1afaab9c82504814c8633a81b70c3655cc2f286ef26415e7e26586bca88b237416295fa8c8f191c4744285905a232c14286bf03965112954c6910c3619bc9e2979f11ee072c46592a8aedf0bc4bb7582b8d5a1d1430258298d665fc2c13c775114a22ac47492b10c920deac12c16b2401224e1ff88932325608e3a298218b5a59a2bb7c2252edd607e32a866904dd5fc622a97f0b03b00fc01d8266b0371ad41e39158b02b058cc0a9806b033058c0b58b58b02f131422488d088c7118c360581590aa46141bb4177805205da690c6730cde3482c09c4dd302311542494177805a05dac07d51702ed60361d783b3182d602e1cb917ca60b1d2c98258099ad64722c03c3b307a1601605286810481600e03e807705b1600634088d0afff083416c57fd88d6136abfdc17f20ed0f6e1ed845eaff337041608c5eafef089c17783970725502e1cb940aafeb113c2c8527d8d2a49f2bf9c6130d7d5fc626e84c4afdf0f141168390afdb1acc92e57eb9b8236ac3068db6afd3186c6dd57e787860e54bf2c65f24b9122623c84890cd552ae1e294aaafc752bcbdb55738cde55cabf0c44d0b1d5f7eb3980b6afbb089cba85651aca2023c13755758cde186cab795750d7d5f6e07980bcafb3193c32e848cafaf45f416d57d58d124a3abe9d17d2f555baeb758392af675ecc82b57d18d2e1afabe7c73f0c0945f61e0917ca47f00a491f57cd889219aabe5c0651112134abe4c07b00fe066abd9cf8d02f63fe2bd5d7b32f562fd2be3c053081e00c2be2c20303cd5f0e07a96daaf2f478c15582b3040e5e5abe0c66f0c16569caba947eaf7f222c46b57bd85560aa435b93a6a79f197c3318669279d5eee0a78138af7318c4bdbc0f7033555560f29554af6b083c17157b3858a0adc62e549f8e9a527abd8c46916615ebe3098da6af5b02740478492af570b045c657a985564a7c15957a785f65d3c1ca57a583c20ab2bd1d1892f43197c8ac579f8e6a1a4430985f1279a1d5abcec67504815e6e24584930082115abccc69b07fe224c2fb579781da0b8abcac8c70bed24061db8900af27115434293652cd6124abc8c3b70f314f6e91684fd27b62442bc7c08f01755e3691c88cd11ad5c8e2d29722af17186c33792fb104a232cab7824108d21b12a42c61b0e3619bcab395f9056a2454a428268af13084421c8638a65b1a94370932d2609500e1129402af0f0bb40de9778af0b0794bab8355069a00b4bc1c14d02715e060f2874d2a620d3430483570ead5dfe1609566aefb1a8c15b82150c995dee30d96d4aef308ac0f081acaeef) (q (ReplayFast.packedGroup 6 0x683e3e1891711564ac4d06c3b129f1682e303860507be5d52d04c20b0385529e22694a6b40f1ff448455b38e5656caa53c5970b1a529c8ae5939a2c649bc27e99392459681611d8dcaa4271a6c9095a0389fa1cec9fc5a01889e1632cffc2c131ab6354485591f811e00c2a0ad4150b195cc61de921aae5b1bcc37686e707625cb4c8f97310f0167f6397803f007a0ca2cfdd1e30c0e66e430259f9aa5a0f42cfbcf43031e3f4a8ddc227072e46eaa8dc19d2a36537acfac049259d5df61d9977cb3e718348c959f189fa05ac2c8546f8b56606a955c8dd25564d2a9b1d36328dd67be2d6981aa6c71bcc2c851a782d6113c8d38803248646142c886f326c567b69fd92652521216e402885ab3d723fc9a5579f8d2a5e7a977c5d725dd51ae343946ab22b1dd4c8a55e18e6a5782cf4c66909194f1e9e39528b3cf42a4a648f7ab3cb54c458b57498e665d22cf1c3f30c1a23caba4d7492b7d67863498733120e241447f88cb1176458c35f8757079657e2bcfc61b2f3d677e07380e5048167762e685d121454fd693793f4a8b71ccc1d8945aa5df19ec9775459985630dca2c8c548817102c25f59db8d3e1a84605545ba8b64d2acecc68d0919675e399991129c256faceac73b1695674e90b8798b3a305c4a90822704d9673e1de8376b39b057cbfb8bf6a9f31e643cb864529f1626ec4d8540b3972454a3b59c98e761e6a41fc80f107d22464488540b38f058cba086ef27d567161d89776b38705945b759c18d261e62cdfc60b232546be1d791ae91271cf44494ba997524e8acacc60b32b160eec1b983ab37b484c6bc59bbb09a4aaca9459b98872082c31c583b8dfe1bdcc1d59b78d0a49eacdad265079d57a639a86710c2657a2cd9c67130ce575c3c359b181d60342b97d72f11c966562279994a34b0ecc8d259af85826052459c73311666442cd6c90711965b526d7c6130c1636bacd5c6b3097d66a621b8416b34f0b0493e54cfa99e2402ccfc7410ed952ce1ad8ce899d70f9c2954ce9876e4ccca524ce78dda1d5a672c0f705c531aea59907c9753489cc5e4b17b33e339458b8ce90b461ebc3db8ceb19ce0edc39995f91232217466b8ba908ee45e46354cd78d260b14abd4b17962e335acd1c3b724d52c5ecd185cb0b6a2c5c0b899a582ca402acd1cb1702e20594cd0c59920121704817599f8f721ecc3dd8ce919d6339c3998cd7282e2444921976d162d667633e859b0f09666e277848ab333165c9ed599786b61c743ab59958d3e4f6aba6c3b52e99664e3a1876cb3231ccc3c941738a0605cacc7c3b7163d4b3e0f592ceb31b0964b86598b8632662612995f2a71703b4b7b938b01ad661e24c92f2b30b10f4020804d01da4afacc1c39b32b966060a891ceb2ff02ec05e978f2fb6532c012807702565ecacbec68509de1b82cbdced102fe3e3acbcc45509be1232cbbc0bb2f1e08cc1c95975804a01dc09559738d9659cacb8c9050f0165be34a9228b2db08b48e9541f845a507a9b4c4fd26d165ae976940eb2d314ec2c886430bdd659e296850507e1659607f9646b2c7113446859618c7e1e0295ac3bd256949ee3bd927aaf4f08c4bd3577f876a5dfac7dc5a9325d633e39c98faaee31a14c6754678eee519a690c6711a410bde17b9770a8ff19eca3f5539888a54e2a2ac04928a94f2e38d93ca880b07c4202480b806e202acafc0790c7165763459160aadb19ec306947f2ada4f121fad0ad1f3a05fc76f40c58896132c34a84a1093a030c06283f4b1831d14c60595b8992124a148c291309d326e309860d1935656634886bcb15316a4c54595784360dca93ec67324f9655611182cf0559654e9768786b2a30b3cb8753058c124c12a3ed185248651f2ca7c7eb20f9653635484c2b2971a4c35e59498cfa19dc59355b18dc2123430495b08f8b1aa43e2593f8e5e14ac29783ef327d651e0b38374b28b14bc299858307e151f6a3e8590b10f19f4c435943aade56fc1f385690a5556fe38d95beb28322ec324591d8eee6472c9fc12901055d6635b9468a56b4e4c8c3975887eb0fd495a593d84461aac16782aab2774ac448c884d0f8613f490d99398c861642c9bc5610e9647dac9ad1f70a6164ce33482acb263184c8c9592f8a0664b62ba95d0b257059cbf0c5972fc164a634f921ab24f088c15658058f8e6012123c24704ae19aaa2cc5a928b1524e15c9492b24b184c4795923818e3dbac90c21505726012a30c0c728c1647eb969740b23b1adca33591b8cee4faabe3d7c70c0d64663388786b22f08348f35795808200ec24a54bba97624129f9c44b0d7a4fcc24e4891af2a2242c8ac21b320d568630d95a12add20d641a8308b003112cc0059138c2617bac88c73324fd643e472990da33a48b2c85c693245964268f18350b1471d34c51569d811e5a7245ec1b728fe0c2e45e830aaa131a7c0b183bd2c2e486a9fbc3bb0d42086ca845195877a4fdc8ca43018bca0c043ab5827817e0aca424d19f116d191e0b5877528de609c42486470b21641e351844b11994c2e9858912b20b197c13659038d42562ac80c68704d5567e8b1919f2b3d63fe34f8792b1fb1a1c13658fb8d3217da9a0c2170cfe4d029cbd3970f0563e633788d0b1ef0ee4b9f58f581d6034ac79c20105b9545617b9514b1e30ec48c158ef82c66132c76c795103d) (ReplayFast.packedGroup 6 0x3a1eacc8e47195621846788dad0e221bec1928329072e0e6408c8bf516e619ec6d68dc50e3e1c0c38786fb0f7a468c3c0876d120e242430492fb0ffa178c1f3852b0b263a1aaccce471956218467886510df60d9c9b5c7bd073256629a1c1b717e9391e723835726d61da49a1536b9b5a176c6dc82890f7a55b463d8bf4a6870bfc72396311b5a0da49a18bf5036e39243db83a8a687391c1ab8dad0e460bfc557886119e2196438786630e221bec63d8dc50cee1e04485885d07aa0f3c15a83ab07664dac1ca8c5d23bb47349ba95e32d19391e6d687230e061c3c37d8e471b8a1ef48d186770f021db448389090c124bec3fe85e307ce14ac97c8b730b260464743d86b1b31391e17f8dad0bbe31ec5fa81c7036e391c1ad87b7051121866d688610e460bfc74383710e061c3c33187110ca2176c2ef86fb268637143de91a30cee1e043b689070c12589497d947f0bc62fd41f392f9074657d413491dd2a194d0e17f83711b5a177c63d8bf5038e06dc1cf8e48a34716143de48619d0e1c0c37d8cab10c2468c9a1942f8b0a1db29a1cdad15622abc2ed8db90e1e194437d82890f7a18343c68b731d5239042e885d30a5e049c6cc923302ce165c70b97ad1a55468e2ed862f0eca176c31787b70df618246d6870f1b8a19dc38f8781120e23fc97d926f233e178c1f3852b0b26468c6cc53118c1236b438885df0df60c84d048c7b241e3712430ce871b5a176c6dc87110df60c940d79311268618244308c7b1b8a19dc38f977310ce65c29a1c7031d0e176c6dc8dad26221bec3b685d11c454c462ed942e9d0f36b42ed8db92c9a3a1cb1e8caa9d0f593498882b506ae36b49a18bf518f637145b998471d0e16646cc584785fe58c43318651308e1684b28584796e6380c0b38d98ac9b4c4415a835706e236b4b2683671956611c9a1c2e70e46085c0db936f26860c1ad21c70f0df660d621e852eac9b08346d685db1b7218bc144860d0f7a31ec17180f71c814c461b88dad0bb636e498898350c5e0a24306964cb06b4c441b88367073e0dc4c1a564d9b5a5934b188cab1ca606dcc23cbf5306b31ec1d1564d9ce2196433183670632394c3de8c7b17ea5eac11d98351ba94c466d685db1b724c44b1ec367285f0a24306862f1d1d4c466d686630ca258c4655826926222fd245ec10d2c9921863048dad0bbe2fd4d04867b28da32ac391963d05ce046445e44e58cb2198c0ee82ac880f1964330807f09ca04e420384c28beb2ddc56e82ed22fa0f041cc91ed069a2de40f2867f2a52241c97d88c716ee2db439a87190396057c56e82ed0e5e478c5b29a390652611c2f885f516b65a2c34d8537285e2182d20c3c128161cbca5682f512c625943a183672ac654cc08681e503ba690432c923323c6025419493752d1615e43b686db0c6601ec1715a41878254cca569563021a0d9ca05872f05ea572c8f183290252140c09c5a3f88866852d1ec5030aea4f0639593c0b47732bc64f860d194968e65bb8b650c1a2db2d1bcb6d16ee184c5b95a358d564dd2d19c0f72ffd51f6a3e8910b19f4a8c91b98ceb46319fca9458a7b14e0e3ab8cc64f2e3168be1d4917cb45b0adc16289b2b3f3140c92f54bba9761e1a8ccd5152331678627e9412b38719f438c86132baa4e8a316c62b0c5a020aaf4c7192bd14a4e3548053009a115494959bd88961baa96ac73525a9664634f9990b28f1ab43a2987cb11f19c438c99e12a513c1e35881e53416519a77ec2c133f262f2312c625311d3bae7758f07066a3bf2c13c0ef01d64012bcac68d251d5d4e14791fca91711442c85295877e5d4a6e0c0b7017a1a1cb394db58cd2195cbca4d9588aa12041ec84c29af308cc9174d558d161e3a676c2e7328d31660e5982697e30bd40f294ad293e4a541a68b6f829a525a3e3d6670f8e5d8a144cb6f17e237041448d952eda1f0ca454bf1851236545f892b519d92fc62d199c30512660c5f883b718b224646bc4c5990ba201c17a8289076e35e40c9819507a20f3c48a812d017e0ad415b8357118e3164c1c83c126ea36d41a5834f0d1e1adc39c81cb0e9e66f46aa548b8512245c1db8d78a8031bb42c84dc3889a50026d4c45509ba130a144cdc3291633b41e18da885070a243228282b45706f4cfd548b9b8636a41e3948b18b168a610d98ccb44f0eecd12c6a1121964ee39d993aa2e31a6410b868122e15346345839b044e53443c75a238b2a4e8a8c1c3bd02c6460ad10c7c128855dd61c0834ea9171ebc6e08d95344a522a6d4c7910e9268843e189090f5e36a46e0547da48668026bcc7990f2e494c93586a10e7636d46aa8c5924da35e21bdc4fd327651f41bd89112ee96886d118ced344205ac6ca5a21b44633b46e19a210f521ebc35a8dc118b26134d12d2b1121636a69a58da8b447370cc109a23344a057cd108c591aaa0ecc06393b31edd6896bf39a213387670c6ca5a23a8c661bcd10c5ab304235e46ca8d552feb13f4bfa5a1fa4a648dc4815a1d8dc6486ad0dc73b243568663748780a4271cf4909584187621cec27e81670b2264ecc2058f98bae63e2d0bc0ed05c15e3633a978c9153175c33b88a9269546ae0b591ab234520be4178378b42b176c31a5507876224364869a150dd2541ad0ad21b0dc62432d09c3af2e25684633887808cf319e438f85950f0d))) (q (ReplayFast.packedGroup 6 0x1964549929b8dc21c3c2ee86fb32fa13d48b0c5c70b9a4f7a549ce61041a0d5c72281b10e1e176c94d8a8f1526369c6d887190e6a458495492dd264a1e0c8b68593327e348a992c2b510854b7615a81b105a60b5c6278be927f6242c42e83b307994aa638c8a93151e0d5c2b48583257e1d6416b88f129fa2fa294dc2b506ae210c9a551dd8e3e1c0c38785db0bba1bec29785310b6a16841f884330aba47743068d271b264e7c6bb51dd9a5e36749ce8d80a2c31c3c2ee86fb252e587c0ad81530a6214bc2d083f09d471da42984e878e061c445498e71a5ba0eac736d325269539863dd81b09cab4fecba197629c8b06c46d985db1b7e18343dd8dc69a9b1c0c38885db0bbe0d3c476950c99d758b470c48e38cc6194413582cf07912276331865104d60b3c16a87be90c31a442f8c73d0be11bbe38786fb0a5616ec75545f38b3236722c0d9530bc5110e34886951aa506c62ed81b108861d9c31744438362110c1b3835710c2176c2c087690f6e17cc3058ca51b7e54dc483890510e220e4377985b18ad1bbe1b385db0c163294391866f06d60d5c38786fb0dde14bc08c830905ce5ebc58b46ef8f6e176c6df8367194a1964330870f0bba164c2e385b50b42349c37792f907ce0fc4b7a8433097e354a377c59306ae04648e694bb295a0b9c58b45f38df616043b487b70cde0d9c38785db0be632946df87232a6e33ac74789072daa4bec62b85e307ce14c48e694ad259517ce9878e53006e16043b48ea30f6e19bc1b383570cc61944348889d1c8a569c94d86bd0d7e10b415a82c9058e353438f88e30d2254dc4838905118e20e42f785f300921bba722c7b70e061c3c37d88db19d6219c90a8cb10bde1c8c39e85e31b060f9cb2b852b0b6a35beafa8560913b1a4437d87030b021da43db866f06ce1964330870f0bb60fcc44e86bf11b6219c6758cb10e46178c1f3852b0b26171c2da855d097e592a675c8d90f82236c433870f0df61c7ca0785e30b2633aa44ed30f0b021da43db83670cc6194415a82c1058a353444e88e3973e238c6034d4da61e0d9c331865117f2318c471c26911c609aa44ec7230cde1c3c37d9537120e4bec2f183e70a5616d475546ef8dde1cf418481452bed16061b383570f6e160444e85850ca21edc98783670cc60ad4160826904d6313c471c6590e1e1bec1d191dd2959227664f8db32a6e210e485885d07a9160664f8db32a6e242c42e8be9058a0f52221c1b106ae21842ed963d0f7a31ec2c08da717d21a4433a84428b03160438d88610f7a31ecb1e81b106ae196433186510bb6168c8b08843253239c416297ab17de4aa41e0839e908719442d191610e1e1bec18d852f0b76611a2c0c8610f7a31ecb1e81b106ae176c6d88dbd17ee19bc3488443858a54ba0d8ce870886176c31787512c021d940d887b70b96387c2e585c70b0238c47108e35085a07e40a388428b03172c17f96252c16388cafa91cf07465434a5684e5840a1efa0d8ce870362176c3db862e8363176c743862f0eca110c3a8860910c2177c2c09a090362176c31787650e1e1bec272852a90831a44ae244e5a8ca177cd0485db0c5e1d943a8860925a2218438186610e1e1c4432885dd0df6010421f83f10a5e18cc0f4820506a2041491988412f56139404680cf2d16124c2df96ec908339b47308e451caa051c0ce88e30ae6227440d884103a60d84c5f92272a6d238e2ed842d084639a4732883d89ba47da0d8c70f0bb61bec6d98dbf17f219bc34897c12b4e0b1446d88e31cda39847228867242a2174295814703ea06c41f383610bc620f43718813300e074c2f845818bb63a1c317876508864b4443087030e1e198c38886510bbe177437d8d6f0b02353455f82c12b32318a6a6c8611d0e110c6b785810bb63a1c317876508864b4443087030e1e198c38886510bbe177437d82c11a9a2a3c62795998a5e14ac21f863304160814272826b06a2023408280309a9b19c4304870f0df635326b7c5db0c5e1d94304870f0df6369c6df866f1a9b1c7c29583e70bc6219c482934a8b0339842ed862f0eca39b40a382370ea2182438786fb0d2216046d9866f0d7e236c2958867242a0f9c2f185e70dc61c8c0fa85f106c220fca6f45818d2239842ed862f0eca39b430486710d7e236c46c92150f82684437185ef0846051c2ed862f0eca1d4438786fb2a6e15cc44e884106c207a4b0a44438bb63a1c317860910c21964330870f0df60ad4107937b2b3201ec2218439087e111417184c318f614ac38785db0b2616d42c0964b1b4e36cc6a78d4d1ade19c4c29564bac9636fc6a9871f32dd592e33786910d7e236c46c92150f82503c6ae91931b0558f62ed97209d0f2184b1e85db1d0e592cb268e410b823aaab25c7030e22176c5f48db11b4e592c348923911b6238c90a885d30ce072c9699882b08f176cb268eaa9d0f1edc74357afa39e52b2b90d64b2c9b186c3058dbcac97176cbd78db0ac7f03c4972563d98f63a1e74387bcab3303b4170942f8e061c4414b829306994dae2ef82532623081c0e151a39c82592c70f4e878e061beca174e4786860aba430c7030ca21bec4308cf11c8e32acacc8e8723461db49b551a38ca21bec8d183992852146c3c74e879d0e56647238cab10c233c455885db0bbe682410593112fee18cc8be97212c7d) (q (ReplayFast.packedGroup 6 0x6cc0a481b10bb60b4411b85f500f6392c730c7672cfd392e32c86511c8268cc07c86e08beb08dcbff85f507520c648e48a939b96387c11d8e188beb472471142d18366198c32885df0bea2a4416896310412070c18c826c9523055cbdb42d18cc6194413582d10b823a2a2fac1b30292198c32885df1c82388c10882d1072e17d40e2826a8beb052472086db03610b460d983570292176c1d48be917de2fe41b386770e3e2fdc39a93c70ead06ce331865115262a440d98e2305a209ac1d28e211c3e0f2c2fa8e2715ba0e046fd816517bd0b4654881b31526388c7258dfb1cc20b4411b83a5295a387c15b86a702ca3112730ca931522388c72581491c8206c4381871105fe0e8ca5684e506a257d4730870f0df61eecd0a8e73887e33aa730c2ff0e061c440a48a911c822a4c7118e4b074652b427283512bea0ea40d886d90e1e177437d808100f201f473080250162023409c8e730b6a6512739c7030cb2198438785db0bba131420a85750ab9398617f87030e2213941a895f500764b4432c85db0bbe177401880d1016e04dcb508da90b6237a473c83031ca1392e01d92d10e061c442ef85dd0df639ec047832900620e8c086977485a32a440d98e230292198c3888e4b074a59ac1ca94ad171a0b4470f8dd7068609f470d4e4b952206cc6fd8a9325a206c47258a911c4639840b28b0b072e05ac58f4e618b2602845488e231b1a367c64c8b5b26960e5c4848cdf0ffa62aa725c6590cc21c4432886fb1c7237ac1948e4b1b1a367c5ad86770e3e4d2c2cd89071a324bec27795b09c9700ec7258b790b2e049cb278d309c9700ec2cc85951662049cb274deb99622c2c2cc8c9891c71cd4b7d45f5b40a38622bbc20503cd0b4638187110bb6177c1a7950d0782079c1028e40847351fc4338905231506ce0a481b11c9635345488a93029206c438187110366096444e834d04720e5c1c095f505a24cf45854407a6763782168c6db1bd508e60d881b31526238a0d9c3a51a9a2a4454992d1029206c438187110df606cc1d4832904720e041a682010f7d08e608293073006198c388839505a208e433080f32fb65b5c72042d1820a0b442d097da85a34c1c11cd37f29b6083c72041b3a95a66346a6810d02be06c4a17930905a60b445488a9325a21c0c38886fb075267f419481192d16549c29b8577083a101c98e85f5047236cc55e8ac117f2357470c8e211bae38d40d980c31b4f051cafb42398e1e369c11c8be917be19dc38f986b340e1e1a6d3c5930b361664c9f8d18847319fc2ed8e611b4e353c6c68e191b96060422782390afe1fea730c67f0e3e1e1c48487fd030117d6d2085f49c971b6c7474a91952235340a597b69c8b01ec0cd4a91952606c42ed8e45152217442e985c10b961eec10292830c6a10fc7258ea11cde3a747528e791d2e3a640a381f908ce039c9eb4e4583621eec388870306a2052c0d88a91033601ec03c9a14952705240d88a932a0a58947394a9383621c442ef86fb1c8a0c9c549820703860b5c9728e2295273914730814903623a3c1058a931c4539160a481b10bbe4dac7229a091ce72a447204e45a6d639840a481b1037e2a4c72081bf06421c3c2ed86fb342a5cf4675c4450a612a4e54897c934292a4632c86510ba61b820a4c1b10f760522307c70f0df614ca27ac5db0bba153420b41498c1219440d8865902921b8427a86090362052432886590dc21c3c2ee86fb32fa45820a4ce450c1e36c45498ceb1ce6183c5498db10bbe070ca6e83a91c8a2a4c3078db10bbe39cc0e185db1b4e185c30c8a910e322fa49fd91dd1a9a1c4437d8329264a05243a9819b1c6939ce8ee860f03622a4c6d88d4d1cee1d4c739936b11c60e5ca5d4e778362176c73b8e8506b64dac471839734752a460d887030e222a428eec60f1b62176c0d88a931a9a369c30c86171c8a1c0c388814f19d6160c9618a9185a60b5c3df92d30bb6369c627869d056a1c645488a8d17d20b6433f93fb042a036c96e890706be0d6c412882d0fa208fc9808811037533ae38c81b10e061c4416a82d104022fa4627834d075667b2307ca931c8a1c0c38885db0cee4a6c15a860f1b7a54a4485885d19d60804a7e834c99d739142ed8a932536183c6de86771a9a54a4482888f025a33ac2b485751aee364c39b928699d7176c0d88a932536183c6de8e450cee4b446a68ceb29ba54a448487fd0e06198c38885df23ba0464a97834d03ce0b3cd1c83a5072a057c6c98599030154be33b95291216217415a94fd87560f42a6ec7110bb61bec1929a3b06b639ca675c5db1b7a4f7c38885df0df654149b58207064e070c0a482d7010639cc3a985831d09183e549929b1a9a176c9ef8e450e3e19dc96881b10d721c442ef86fb0c1e54bc675950526d653741038327038604140a4823724664b640428dd11d064d2ca4d84692dc933aea978e491526391494d860d1a9a06c467594bb8bb668eca7e83a899d7353438886fb065252ec0a483e72f6e33aaa97ce4515264a6c3068d4d036206bc2f094bb035e176cd1d81b717ee53f616b95f52c52582aa5dcd4d0e22176c37d832934720524bdb8e2b0a4a17cc71c48e38e061c4416782d504b21efc471834ca5374a6c0d853df954a183455d529b8c12194432c929aa5531c3c37d85930a552a4e30486510362) (ReplayFast.packedGroup 6 0x34cc2db85bd1a6d3406c9f8d009a6f03c4b0e4d018e1e1bec1f7852f02a25a1c0954cfb9a6e34042cc8cfa9a6f165c2cd8d489a6738ac2b380f11c263a6474e8e8b2c7e37a401a817b1d4a145c2438e7f1d4202f4755814504be09647288e6f03e61aecb034cff8bb612648fb85c11d0d159e2ee843b2d51000605f8e2b0cb219842ed8cff00023914747808f2d5613148fb8e870e063a3c2a4870f0bb638ac32c8661017e023cb5584c523ee159c69b96dd18f634ccb048e9582b246da699c6590cc202fc2628d331a7a16647524e8f9c56198438786510bba1bec2e59a4307e214bc2e784929d0f3a7424d8e988b031c7c33b85809c8f052ca4b4e45800238f269bc5dd011e121ca1c969e8a93013c0868e788903177421d847d07e238e42408548800333fc715870f0df6000423e8d358b7214ba2a4c17f1b95000667f80010e1e1bec2de8548944f176c72345498b6e14ba000ccff008a38ac33086510bb617746f08e3101c2000421e85170a8a15241f891db1c5a37bc23084932f5a126c09e80ff1c4602d470f8a271106135435c91a30eca18ba513c0350bbe1fac3e6812103d207cc17f81c51c31000605f8e2b0cb219842ed8001098653942ab8def02e2388c1c0818f1c4d00067188e35085a33fc6f08145144e038471587030e1e176c8fb8e2d0936391473c810d0ac637bc29d8d351a6e39fc7208611000139fe38785dd0df610fc6e84e4599fe37846e5817f0b6a38e267fc0bf1c56010438186590cc219442ee86fb0a3e041c2928e7f1c8a38d471c8e31144e48cc73d97ad1b960fc4235843f0866388c72084c31c5a59d424d8e210eda1d4c67f4a279c6238d405f86590cc2013c0298e871bde130c5138e2c9c8b149433086510bba054472283f1236e124a722c1511c8939fe2df85d31c7938ae73f85d11c5539fe73f962e9d0f1c0c3878e83809e014c2b14e8185fe57d2276c04d09d939fe2e58e2a9cf3177c2ee803b323d1efe10082930f7d39de14b93c89ce711ac0574e7181e24722731c0eb23911dae108876b347d398607287ca907f01240f887ca86c30d8441f81b8864f1c4437d936b064e541272fc0ff2711394e12c82da9c97097cb354e47841e1b6c3194e4383de074a6edd19124a533ae32c86631c8e139251cc60d0c160a2244ec6bf1013489cd0846efb3fa2792316c07d033518ae07592e48beb37bc0c48dd689db00f42ef85dd012a041c0184483890638b223ec5dd08f9120e70d85ed1c81110633b871f2dca503a1b5cdad268632aa168c851236506ce2ef93108363198432885dd2c82124c1f8414986b65612011c0230f7206c2011c1b306ae176c2208dbf0046371c6d993c511f221740d8836b15860b440a486590ca2177424184ed2c3e2024370997d0b8e0fc437744ed80760d5c32c865106c60d9496c86e1056a0f52241c89d06d7008c16881b30bb6592410885db0c6a111403d8e492c661c3c33186510df614c429594ef063a168413480bc804706cc3b381b306ce0dac1b482d1029206c432c870f0ca21bec2418e8f10121b840118ea2890706cc1b3836b06d20b440a481b10cb21944747967910120094370848301ea5a1a241c07b09da02da220c2d1036605240d885f51c860d9c315862d088233ac4048e8e888310ec22092a91d52120c01293be8c5b0d9c1b481530362196438786510df6392c31686e100461da4295462d80760d5c15a80f31d0e4d7a315c1b30362052416885f51c860d9c1b4815300761c3c2ee86fb0c561dac725852b00460fc467580f3101218b48e2804d252628e47418e810936376a725c153277e0094b43848301e633aa721c5db1c860844b1986351c9253bc18e807b088a592438786630ca21bec134852b0b4202f2721c6590e1e194437d8e431c96083437085cd0b8e14aa721ce431c9753bc7474e438cb21774040820d32fa0fc22fac2d1036606c432c85dd0bea390c724889d1ca60fc4725820d32f9394e32c865108761b8412c83ef2fb5392e0d985f51c863924168803b06ae06c438186590e1e1c442ee86fb07e2578ccbe815b056a03cc95f8e71258539262ed821129e9390e2fa82d1036606c438785dd0df60da41b3836b004633ac404889d087e1dac6e8d5e307e133ae32c865129d920260798259331a20241d045f58bea227416881b3036233ac0798259331a5ffca5683a499d7196438786510df61b842e685308beb06cc2fa876b2bf92026a5697fe8beb06cc108880885a306cc2ed82d11c9639841b185f5063a33acb9e880899d706cc1688e4b1cc217d418c889d82923a3a404c70f0bb61bec67586348beb06cc1688e4b1cc20d8c0a485db0bea2024a778e8f0c6a68fc21f86610ca212442ed8e491ba239fc7418469178208ecb248e62901317d41688e4b1cc21c4437d931e8beb06cc1688e4b1cc20d8c38786630ca2176c37d826f063617d40d886630ca209ac16782d11c9639840d9889d046e0bfc0a48e531cbe390ca6f819d1012204c0e98e73066e0ecc74a4e738e061c441e483549cc306cc0a486630ca258c4b19931507423a3a725c2d103660d9c3288663261e4c540d9836702920e843b38e8e85a7493c4cd42d1836605240d882d1295a45f4b3a82d3239206cc0a4870f0bb61bec72082110ece17d6739863485a7176c03d82d3346a03ac7308e4085a3))))) (q (q (q (ReplayFast.packedGroup 6 0x388a0d9c04d00821c3c2ee843b08fa03bc1f881b3041258c4041815b327d06ce2ed80231c5a10942b38dcb0066177c71084f3046e06cc0e391e31c3e0bfc70d80e31c460c846f084810286048c3f4883e89e738840fe85db004638b4212804b0bba10ec1f884610ace372c056851f1bc20c9c24081431c3e02be071929c815b177421d83f108c2159c6e5847d1c721c3c37d8e350a5e13b46fd817d011202b43ec88992d5d003e28f8de10bba0fc42308dcb008213cc3f687db101e02bc05680e3001e387ca6299851c4113ce6f0804d0cc619442ed907d2e1637bc71084f5029e58448e8848315a913562b3843b0b3a07646e58e1f01c617741f884610a3e1dac6f08e210902050c05787d90fd6048c17f96252c1507662ef823734122a4a0d8c4611c62390421785db01ce136c44187eb023e41f409d81431bde020c71084f50406120c5b3408787e2198432880f927f9008e25591f6800338ac0008023010e38ac2e98cfe810f176c24c91f70e061c3c2ee8e2d093638c471e843b08fa159c1f88dcb08c200cc06e96bd0fb22264043851f1c6a108c0d88def0ac614ecb8f8141168e07a42b886190ea2685472041b1902e372c06e8033008a02fc0ec8e410b3a33ac70f8e1b04fa07b40e98611033a3884b158e18810f1c3c37d8d34804700047158023010e38b40d885dd08660fc42ed94e523ee014c05f86590cc21c3c37d84c50a8a155c6f784d52bc639ec6fa8dfa89ab118433086511b96124cb5e85250fb2653c6f041b18bba06c471640878ba6021a0d8c43b07e2176c41e4087817e38ac32c86610bb634cc05f86590cc2130c59b86610cb202fc26185dd1c56021c21f83f109aa06c42d08d00836338ac21f85db0c6624f42ee83f10c121984946886909e606c42c9888089ab02fc32c8663041e08147328e57055a09f45724087817e1964330808709863a6c2ed85bc810f196433085db1a65008e00080bf1c56196433085db07e6008c26a80870b9e130c74f85bd967216f459b45cf8e1e1bec23e85cf0fab054436ec0f90335173e2e7852e82d304f4cb2408787e610fc04380dd01be05a42b3859d1b9d05a62ee843f07e202fc32c86610986374c2438d01127a21a4107820502d239a413e8e5a810f0fcc05f86dd0faa1f8c04388ac8fc702fc1f987d50dba177421f83f108c203243f187d7015222b62e981698bba10fc1f886590cc2198c2618dd3090e24f46808ae502d221a23eac43f144d1b7621f827309ca174c72d827d144e39a22cec5db0b391846211971089ab176c2ee8e31087611f42b383f11b961184019808701ba02a43ec87d50fc2032413984d509ca386c13e8e1f0b3b1b749bd44d58fd60114720842503b238d428f8de120fa37bc26a8e21028607f43e644d58676386c14083371c4d07662128817008a1c3c37d85692de614bc710962b1c3207dcb8f8def066e0cec71381d91c35008e1f98001017e196433084c90986008c26a8e2b1c72145c1f985dd166e18442ce8609087e5904440c581167d184671a83f30e061c3c6f785630a762cca2cec5db16722cdc38186fb1c82120c3068b3d06761db226ac0230b961704752402387e610840008e2b0046167426a45f58e1e177437d983507e116762c9866107e6196405f84c9098638ac32885db0bba2cdc59c859d09260fc4590843f08d637542dec60b0c1a2cec3dd8b3c8b3b38ac2c9866107e6196405f84c909861084070804501e2167459a85f51a0224f41f7886903d2118449c85db16722cdc38786fb09a6220c3e685bd1bbe14bc0a185851c022cf4724860d1c2d16f628f85bd1c1917d659080bd0b2a31ec59f45bd88c20fbc2698869110607a43e6971f028e37b470095f50636380a2cec66107e6196405f84c3127a164c38786fb1cf615262e8852e89ab198432c80bf0992130c07080450bb617746fd859d0a9237bc59b8b39127a39ec73c8de101fa04f42de843d07e2118483e96470fda07a4308886b1c82135435c86328b7b164cb02459d81c2372c043846b30da02a20b4c2050559008e33083f30cb202fc26484c3004611ac230808b0bba0fc403f807b167e31ec05e819b1b95022e2ca8b3480470fcc210818d01c2022c269887f0fc203241398881031222b444188990fd6057c3308659017e132426186630e22008c0b483931d1637cc73e8e8507925c542d5968b1bc905a62c986610ca205a42498b2082d3164c0b480f11a02066a0b4c0bf0bea38d4b8a8de12bea5a2c18d85371c42051c2b740238b26198432885dd0a3e10f41f884930b3a05a474a85f51c4e378408f833702863882000c0bf1c56196433085db000216f46fd8d370ace38c46e48e3902f6388c6f08df5098638b424d8e3d031a058c0b285f5198635046a195f52d160e642d58023267235226fac0bf0cb219842ed91f729ca13142ab85f49b93159c71880e10bba145c29284871c6a39fc6f083f1028a390401a807b0866388c05e8e2d04be096424d903323464aba69bcdfb1b96101c0be85251c7116f600085bd1c56172c05f80411a6e01b4d21937f020a17046e48e129bd3050429d95f69b9337a40be81891b9137a60c48df49a6f194433085dd07e2174c2494d0180821c3c2ee807f00fa01a403b81591a020fc22dec0bf1c56196433085db0ace16f4699d1f729ca16a426245bd8002) (q (ReplayFast.packedGroup 6 0x3f7caa48d7109563fb4021868d04c61a1c7ed80551fe60c9c1d08a8280ab081421c85ff0c65010e022966b1e51001e0228f29000e3b140748042800f001c11b8fe5008a3ca40248fdf05463f9c1498fe104763f6caf9831907963f8a021c007046e01149648f28800f3f9414f80451e52001c76280e9011a099420280b8800f01247ef81dd03ca606c0228f2905463f9c1498fe104e65524003805500b2010c1e58fd71fc603ac0ab843d0106471421a84071fe63fb40558327059510f6024804b123e633c48e4407886a10cc7f684691fd110160248fdf03ca606c14f804b0d1a2674c67898a874317841b6cfe9054b10cc40a429f808a3ca414f80eb1fad0a7e0228f2900923f7caa48df91bee0a7c15284bb23f90c9e19386bb1fc10a9606a8029004e025c04c91e530ee105214fc0451e5201247ef95491bf237dc14f82a50536034a193c6b900923f7c0228f2905260804d0b41d9886a075e25584f883ab0edc1d78c1883671ddc3bd83a28363143c2908714824b092ca02412182421cac58e41218e4e2c6c0908b150e5e2bdc399835b0e2e5bec9a58b17120a23fc45d91630eae51ec304953115c1048658f87b3162a2c643978af706b61d4458f87170c3619bc3958b1d2a52241c48288cb11765b54c2f8ae1162e0f1cc1d40afa26e126c89940ad80020f9c30740a981da39da043c1012c8d008e21195f6801f10b426992c70add003623596bc800338ac00085cb001a1c3c37d8548801b149497285dd00f6021a000c0011c561c3c37d8dd7001e10fc0118a270152003423e84d50a5d02a63b38e48801b38ac0008dd70046378471081431c6200d42ee800f087e0fc423086090e1e176c37d8e1f01ce07e40549a150c661d943da8e351cfe14bc2168dcb03b2164c0568e192c4a0bfc0578e1b00921f2c3eb87e90156003409040af9c42387c27282a30796389a056c6630e22194437d81af06060ca41358b9d0b022e52054ce211c3e38c46f081430bba10fc1f8804d0082198432885df040a082c70d8e192c1602a471a85170926023401880fd0242598c3f740a98092387c0738de1006a15a42168e7f03b24b3a011c5dd001e10fc1f8804d0082198432885df0a3e149471a80231c62124c21680e9011a00c40828125024e37bc9469625028207a4102820f1c32386c70f8037033a039ca2a40238bba003c2928e3909da37ec28f8e35087e0fc423085db0ace1b6401191b50b3a372c3198e2d1c42387c0ec817d03d2012c2118147015d003e02681b1087603bc00780a9322e159c6e5847d1c7213b46fd817d0a3e38d42ed8023001e1efc2418e410e061bec710876d0ea62da2054c1b30362003c36f8e4108fa1c3c38886fb1bc214bc24099852c160ca4b0c400f887603bc2b3847d0366386438786fb152602a46f0852f0902003a054c5671b96387c07181b3152639042ed80230bba10ec1f8846108fa38e40778e1903ee010428f84ed015a37ec710817d0112054c05491d10fb2386c2418817033a0754139973b1c7906c672081b31c3207dc01b804d008238c421781b10a3e38d40eb8e1f234615140738327101a5c7c6f7810524660234549833b1c363a04a6f432781ce220c2928e3909b61184235968d1b95075e0d88e31009a01042ef85dd03ae03946e5808d006204146a681b1009a17742ef80411c62075c0728dcb011a00c40828def0a3e38d40d98e190f7e386c0ce80ed1c8210bc10691e7086638b429d840483af06cc70c87bf1c36067407681b10a3e38d42768e411c6210bc0fb8037009a01042ef85dd03ae372c0468031020a37bc0a0945483af386c024851f1c6a3904718842f1c3207dc01b83272516226c0eb96af1c41075e7208e191c3600dc193819d041a479c21981d71c590c9e28f8e35028e388410691e70866120c1f78dfb0bb6149471c846b02fa2ca20d8ce411c6210bc6f081b11b960394193836d0286051471099851c690db60d98e190f7e386c0ce80491c8207dc01b87cb0fd20db42708dfa86db1efc70d80ed012a5152193ce310362372c0728de11c8210bc0d98e1903ee00dc02680410e06196433186510bb6177c37d8e1f23461b84549826b17c6263c5f58a39064e22f46f7813d106609cc0b4817f1c72388c28b878d0eda0ea417f836d259e079c70d43279b96101c56b41b19bc2013402086590ca2177c2ee80e9011a00c407e8327028604f40a28e211bde38d445e843d330a37ec1f88e1f23461b8427981b0864f01342ee85df0082023401880fd01d237847188e41036638640fb870f0e221bec19380e71c3e1efc70d819d2c8a09cc14b8487117a37ec47d84f3074204743f387ed1026203caa781b91c5a08dc21984f52bc652fa1d0c2ff2c16388c10688b9029a09641b787b5074113ce0bd969f1c71121e3df87030e220d52193d68d1c8206cc70c81f7006e38c421783270f9a220c3e587e9009a17742ef8041011a00c407e8de108c2121cb0281212c1666148d184da864f1c3c2ee86fb0096011c7168def086613d46e841b39c82198432881b3064e13cc2fa84932cd6097c71145459c42390438186fb0ad21d4c3b6854489e713cc7108e4103661c0c37d851f1c6a1db43a9854526d6388a193ce4109e638840d987030df6145c71a876d0ea6151429283268a8b196432891a30dc20a22279d6310632) (ReplayFast.packedGroup 6 0x276439d937932161c843c98a2b152e5dc450d939d0be91b6616993130db108e6169931303ae4cc4a98860904721b6648887c123164d2c4ea42398db208e44ed990b13911b66540990b148517d616981d70d261a64533933114c516f616985718b4621120b4c04702d113d616981d7007a0104b2b88450b2616842d1940f14e2294c511844d27b61a4c3dd8aa8899f1a4c33895c2887b13d44c042d3887a15c42fa85bd099e2a2c0db872f046e0b4c01d803f12be18461d48ee28beb18442b8871705a610f4340878111fe458caf581d68ae3075c308873305a61b5c2b886d90e3217d42ca9a2333c2241445d86ef0eae0d5c1ad82f533fa2722377c1d70e321ccc37745f58c221b6438c843d0bea4fea377c595273a4fe4b9689ea8db31b5c26782d303ae29c452984fd0db2280cd07992b12bd1b662678a710dae0b4c226861114a613f40eb8733295a057c2c887c3122e505a2fac571087a075c3088733007a0104483890525f622ec3aa87570ad20d5c298871333fa273ca3f8a5c8ae3182436b86110ae217d452e45718c12133c30882d30db24e7c2b846d98c121844521860d2a62291a36bc03d0082140c2ba8530887b133c30882d303ae1e4421e86d7249e1ef236bc733132a1b4638c9a2311fe19e68b19416887b133c30881d712fa493c21e8a67311e29c230fca8b0c362aa2267c4cf007a01042d1852d0ad21ee430881d70c3e2974533897d33065d241d889f08c3f00f402085a30a5a15a403980750f7218e4d1e861105a6075c22686d71502290c3498678899f00f402085a30a5a15a4395853309f601cc03a87b90c7268f40eb86110e660b4c037803b046e1a0417186d1089a1b5c48d8a8114861a4cc8882c527b6245448985971196223c91c86c10a7e187c310846b099e05a475d46d783ae1ccc38d86d72a622a5c30695af25451b5eceb81d68da3075c52e99d714cd19e6ccc894a8c230b4c0eb803d008218442c985a314da2ad44ac8679149a140c2ba85310e2e688c367c8ff24de5db233cc73b09fa4fe438f8a868c232a1c05c8a4d05a6075c3088ab50f720a245368693089a4f6c2cb89588c230b4c05c8a4d0e3e4e745364327889a16549ed42d3807a00ec020832705a62882193c611064e2852308c03d00760104169871b0bae075c399860f0ad215d430888ef11fe56fc3ac8a1d06ae493c3dc896f144619ec3c3918b0b2611fc4e24611941a075c3b89163110a284427e92870f2e4a8c3e9812d0756286c172949e8c1f1c6c01e80410a5a164c2d18a111446678433b8787141a492448385031416231c29898fb0b521bdc50d99e30ab917d6306953114c5173e02393ac8b7b1cbc39589e08b3b52b417a926d03ca1d3429a457195161834a988a9e887b299c30d8a5c83af10f40eb8517944a0c9e01e803b00820b4e2d0852d0597173424541d7887a145c55d8a8f00e601d41658639155e0b4c01d803f064e15c44cd81b703ae3ba22b8c43d05962abc039851700ea15c431c8abb05a60c9ca988aa50d2216f4547871b0ce600ec01f82230d1609ac15a835b2b390c9e039851700ea0b2c31c85bd087a2aec547871b155e0b4c2ce88f1248610f453b844d064e165c4b145bd887a145c55d87352a622a922b8c43d14ee15c421e82cb155e145c55d8abf0e320b4c22685953446241447f88bb24de167437685888b3b2794397803d00821d543ab856906ae14c438986ee8ae310f4165851715762afc38c807300ea29dc2268595344623fc9378a8f0c721624a9886ed2df62a92169c07100de01cc03a861b25850b2e21e82cb0e5e1cac4f28abf05a615c4512859514ed15c62c9933e859710f41658a250acf168499f42cb887a0b2c3dc8abe864f10f42c6815f295a0c9c50342cb887a2a3c53b844d0a2e2aec38d803d0082165416982cb06ae19e49ce890511fe295c45d926f0a06162429886ed30c10b4e21e8517151e0b4ca2b890725f651fc304953127bd15262eb92da8a8b1f0c48494988a2f10f4020803d2cae295c42285930b42168c53b8a25157e19f49c787c31212513c9a244f5a49e2a02279c6770ce22a02276cf991db605e480344e582d61c6426ac67d2775121e0c48fd6887b10f4240c5b5303510f621e981a88ff00f4020872f33fa11f63898532887b00f402085bb0a59101e37b87050a6510167ff94bd1f950e867cd989320110db6346826a864f059c4b142cb93ca0bb4377429f874a01620ecc5d7119a207c9b741d7814a258a05cc03d008202ae2ba852c80b31cbc17698e280875af424d986c800f012402295491fbe3ca414f800700863b1402c80ab0d0a478c02a8fdb1fe602e47f0823b131e260c19385e11fda11fc7f440b981da63ca055d54906da02e47f680491fbe016414f80ab23c63f6c0218ec508d225c450b823b0bc23f843688ff2817301247ef8059053e02ac8f18fdb00863b14aa484350dae1b3c40a8fe11fe63fa411d85e1130502ae0228f292a9202ac7f680ef03b102ae02c80431d8a01247ef954923c601547ed8ff3064e2a0c50f85e1080e20547f4405980863b1414f80491fbe5524346868700aa3fcc02c8435080e3fb41938a1e80b30a7c343868d008a3ca4aa488151fd201647f680ef03ad0166aa480491fbe0a7c34380551fe61a340218ec5064e11a450f4043800e0a7c0228f290092))) (q (ReplayFast.packedGroup 6 0x2604c75805913a91b6624a86112efe0ed439986cf1232217412181492e72275428c988313011b3ea3d84948c23052424a8289076a67041218a8703ae01bc039814905c2125401f8915104a18444fe923d13265d8c4ef805987320162308c14905121254121891910ba24448c283b52cce277c28c9883132517d63998149092a27e42fa89da8487090c0a48aa9092a0b041da87910f7a00f402083d110a6458c90e873b2cae294a307c46b21e517d617393f68acf1ccc27ad47b1232217415b9806829312541da814909ea1ccc2b344f5892a05241da84f50acf51ec48c885d252113d627a82430ace4c6455a45678e721ed4341877709ea12541da8149042a08dc35081d7002e006c5438a9b13be19ec2ed86a500b20e644fe82352f9a542a27ac149046e075c9838495056e0ed410a86a104861dc401f98eb09ea1ce42b387770d061ed45438a9b0cf61f1c0db85db0d4a07644fe90bb217a11241bf866a8acf2ad454f8a8b26925d8c0e5881f10524c0227ac495029263ac121947b122a2094bb18a8b0f6a2a1a0a4c4f5048612542b387b9132a2ad4c0e8687056a590c02c822713c20524501456789ea090c3da8995303a1a1cb2186db0dbe159c1138a028acf1ed41219319092a086c1dd86a104860b9cb3393f710961cc439c882d265a2a7a27ac2430f72265427a87bb156913d63438495048600ec01f873309ea280c113839704d627841da947b056a0d6c96044f58e66125412183bb0436636c488918506ee058c4af449589ea12540eb8243137226bc4d9851912ce159c1cc89a1076268b4ab393131369159e02c84948a33075c0378073073a0b84c0e449583ae12544d984f58486075c3dc89b8892b075c4cf81d70d7201bc03982e103ae090c4dc89ab0ace1a4c038806f007600fc0398075092a259c345923d125209ac4d082132b5912560eb89af0e464c843db89b489231a34338803b007e0104133981f056a1254248859309925bc4c8c42cb83ae01bc01d803f00e61a3411382e104d50a7e1dd86d8848700f401d804109ea14b4165803d008213d42968569053e21141218a2133ae285227ac4f50dae0a7c12186930b4224d45088a0d0e764a0227ac29f0e4e13d42d085191442183c50a44f58e4e1c5c12180b93422090c47f91633222090c349922d14990a7e121829f09ea1c5cc8c9a230c2113d614f82430ce21a4c27a83270bea6464308c59b128517d638c876b14d913d636b8a3d0b2a1e1214fc29f09ea0a7c22686cf11fe458c48388cb048619c4349877103ae01c4037807300ea24a44a5895931f2186cafc82770d7d13d647f916303ae26acc728a6c853f23fc8b181d7007a0104b2b92f9108a13ec2c9829f135628f4232c73b28f50a7e47f926f2719090e12185f503ae090c4d986a109ea1cbc36b8a49064e299a121c29f0f7e13d40eb8243133e259c4d781b703ae259c3be803b007e184449342438f7e0a7c3e584f5048626049a588ff22c611944ba939d12f9119601e80412cae63944c94243853e00f4020824313aa462c47f916328f61ccc39d8a872cae290a121c2150d4213d43b8807100de01cc03a934b1152241c97d8243014a11948bd892a84874d2c483882509ea085435087711152113433e8243036e273a14fc7bf0fa61df414f47d385de67f41ab81d70fa626bc1db87e3b36a4d2a3e9c2ef33fa0d5c27a87d31302252c8b380a50dc655ca3e9c3b50d420bbccfe83570ef613d433e871f267239b4ba082b70e762624af389748f7f00f401f87bf0e5e1f4c1cb919a8fa71efc27a867d03ae1f4c4d089f70d420ed438f97410e664c4c4fe47d389ea19f40eb932b0db226bc493977702ce26aa3dfc4f50cfa0edc3df87cb24ea1f2c3df86a1076e13d433e87812e82242c399885d0fa61eec4fe47d38d0e00ec01f822704d60ad4c0347cb8e3e1c844ea47bf876e13d433e81d7133e1c844d7934b24aa23fc4d891630ace486c34f89a513564e74c7d89a68acf075c01e80410e661cec4da9657134d13d627a8567142a075c4d1934b11fe458ca3b46258d4a189227ac4f50beb00f402089db150219dc3df85f50e661cec144965714911efe0eb83b5136517d639081d713661a84ba044f589ea075c2fa8567134628544b783b50e3e19dc02c839724ea27a236cc21b344917d627a81d700de01cc50e898d05c200fc540871f09e6075c4d991bb269e27e227ac1d70bea1b644d98a810e3e4d044fc82ef33fa0adc1da84f48db3075c36c82ef33fa0d5c2b389a3142a0adc1da8e6c8db31b642b389e88db319fc10b9a2703ae00ec02089a326565dc4486869f134917d62fa86d90ace271236cc1d70db2159c4d146d98e42159c72a8a148beb075c4d989db042a462c15b9745150116f638c872113bd13d61ab8e6c887b4b043cc42d38d261afa11cc22d078255520ebc2d303ae00f402085bd2cae08e4529873b087a24443e084f504722a2a21ec2d303ae4a8c3c98a9f0d264cc455442398db20104169803d2cae08e421e86710bea1dae9a687848db308e41698041007a595c33b84f50beb075c48388ff1196458c95185f50db21a4cc8599c112ea0eac377c2232ebd1b6600e975705a64cc40eb8a490e761e5c1d583b10b3a27e22fac1d71312291c927990b152d08e61698041007a595c98981d7007608e436c92a3148e) (q (ReplayFast.packedGroup 6 0x1b3c170824305961f1a020d9ad2a6d00ee0eb86cf00361f2c05c8243137226cc4d289a30e421a54ae2896705960e8c248401d9ec643c414090d480371f2c0eb801b134a1b3c51682431466203405c9537120e232c3d88a2f2ef628a200dc1d70d9e02bc4d984cb0d2a090c4dc867d089601bc03a87cb08c213e440680b9003600fc039803b003a09dc483887b1196127435e83f30c120764c6081e7136217b485a401d817200f401f804121923ebc1819109003a01c403984c6803b203402080b9007e432401e8faf0606442400087790f9601c400e807300ea44e413c98c13056104c1989655239509e60eb801b003a0104039807503ce10544d890db0bda44c213bc67d2a6907660eb81d88077075c36780af1366132c34a8243137219f405c872100de01d43e5846109f200ec01f8041226e3c34866846d0f0e241c46586bd03b317844d740af84f21a0410a81d90896203405c86cf0486075c05784cb15521dbc8c58907121615fc42e8a972a8e0eac3d8828906b668b41e640af80de1b3c0eb8073015e0b7403a87cb08c213e400b80d5017200ec13b883d0476127c75842778d02085403786cf03ae01cc05782dd0d46112c03a87cb08c213e405c8243007a00fc7358fa3217e399c182916f3002236448386c10f022aa20ecc06f0d9e075c03980af05ba1a8c22580750f96118427c80b9008211bc13b849f04f2085415b8e6b21e6399cc00890703b109e605786cf0486263413c899488df203405c86cf0486132c55487211089076601f806f00ea1b3c3e5846109f242fc05c803d1f460c14735824308de11b40ec87871515127e01e803b007e3af47738ef3060609fc13e8eea84ef01bc36781d700e602bc16e86a3089601d43e5846109f2005c06a80b9048600f401d803f00823dcc7588f4f1e32127c7af84a108de08ec182887728222652057c80d01721b3c121881f15521c8413b883f0756031c05788458b5629249ce8a66815f01bc03a86cf0f96118427c880d002e075c06a803b003a0104aa38415015e11a475a483f903e1b3c13b8243155219f405c973f13f2031c00b806f03ae1f2c06a86cf00e620fc17086cf002e01bc0eb87cb01aa01c401e803b303a254c1c0819b1f9920fe01d80411ed211a475742778d9e090c40f8aa90cfa02e4390876f0d4601bc03a87cb08c213e4406801703ae035403980c71bba127c9d1890711fe621cc8a82e113f23d7c1e182771ed920f6367806f00ea1f2c23084f9002e075c06a803f1079207e03780750d9e1f2c23084f9002e075c06a803f099609e440f883d818e3d3a40fc6cf103e075c037803d00e60b841608fa2903f02e436781d700de01cc181881f05c20b04870481f903e1b3c12181d700e201bc03982e106de0b0454587670bc243f240fc6cf03ae01bc020807305c20b0487942798ce602e43b7872104f21e0224fc03b00823dcc2368eb084f3132c33986a3089601bc03a86cf0f96118427c880d002e075c06a80b9003601cc48388ff10f6232c36086bd0c1209e424f8ddd07e6641cc60827503ce3d5a13cc4cb0ce600f401f827f04f209f4c838e591d22379c7268335060639d2406c0590d9e203240ac2b92ec11f2e02c86cf0f9620365578243157e075c4df80b905826354a9b47ef87860e8a3e5c7cb0fde20343d881d7058226d2407c67131ed203605c87510fde1f2c367807100e60b041ad836f03ae01c4037807300ea066c31c9035135d1fbe3e582b501721b3c12181d715521ec414487ef345a0d6c4c6880d13f20b2c50e99b522d9203605c86cf04862aa439081d7136600ec01f973f2e6619b433e859304d636d450e47ef8d9e075c1d989b28fa7063c7e247cb8d9e090c3e58aa903ae26e4037807305c21acc05c80710076005c02080d1076616b43d897f106de2ad4511835b0ce6437c77684691df91f2e3d880b903ae1b3c35987cb051226cc1ad958513f216b492e47cb81721c840eb9537120a242c45d885d0f9626d41ad985f079a26c41d598228f9702e4a9b88ff233e599cc2d80b906b627f42dec7492bc902e636789db03ae267c160806f00e60b8402c89e5002e03443e580b9138e031c3d38f608173005c0eb806f01a201644f286b30b5a5fc44e280b91392090c4f0805913ca1ec44ef939f139d02e602c89e50d9e276c0eb899f05821a5c12189e10f6202e4c7d89df0b7a164c4ec8c9b24511f2e0eb899f0766005c03780d10d9e276c160807305c201644f28f5d018e271c2d690ee8f8f0e8cc0e46cf8d9e01643d989e48d9f01c403987bb06de1ecc36747bf89fa163a367c05915762a3c1218059157e0d6c0eb89bf0d9e4d2c4cd88ff0d0e467cb338a070f7e0ad41d98e6c8f7f00ec01f93468ed71d241e192fe8db31c741ad983c8d9f075c01f8237056e06dc98390b88c23075cd1682c112cd17d620993e68ae30bd41aa4519807a00ec99b42438ae2090a057c0af1ee912563979582848701640eb806f007a00ec03980750f5e1ee44df8a8f1576258c55782e10c720b0430d8ef91f4e168c0bf9102829319ec0ec405980b215c412140598486052424a86110e661b3c48c885d076a1b6402c85f50a324a444c640598db218440eb806f00e605241708243092a00fc91e898d31d601644ed46d98c22075c037807302920b841218495007e5dfc36c89f7247a) (ReplayFast.packedGroup 6 0x2a723fdc7fb0dce110454e80330072287c50c844d08e621bc439926f104e163cc95815f162e28a44eb8a2d8e3a28ae3db8a989453110454e803707325fdc17789870726084c8c04a1f8dc6110454e95b90b4e29f4391871b13ae2a641cc84770f6a1eac58b8987152a2a8c10b86932b591fee0198037007200d40b281850ff64bec50f4a278cee4d2c510d2ed144911065308a21007200dc2208a7c944b00dc01c8a238e3e17a2510c5991299287e2f48a7c802f005c8cc4a1d802e64fa3e2c0170f89286e00b97c6942f005ca8a4a15802e62ca284c0170a11284600b91b0941b005c96c4a0b802e5be2503c0172e05280e00b92be93fb005ca0449f9802e501a4fbc0172a0127c600b94ea93d7005c9c049e9802e4e0a1f1c01707c5279600b935e91d7005c47549e1802e4d824efc01724ad115e00b845685bf005c16f49db802e47424ecc017238900c600b80308107005c04149d58ef605c24e7c6a11325183e4e7860f21f211a487a460f88da183a4e7cef51de6119c77849c7938e166c2cb82b7188527265668ad511262b424e3c59b0b2e2f724e2d0e721ca126c7ad49bf87020e8a4dcc0170e1a0bf417d82270f8926d69d0858a93670eac8d449b1b3a668424d7c6b50d5a079a4d5c1410a76126c00749a79c8e26962819556934719f45d449a18e9a3c1a1bdc73b06f5267e1dc91a6933700dccfa49958cde5e7a4c9c73b2e5d254e35489529297199c4a544c78096131a121c4cb0485263e3bd941e931b1974d05498b8d3e5cc24c4c1eb2a35224e34d889293031c64cd9491b8e36246a08ec13d023909c6077827083b30bbc0ec409f88ba027a2cec3c10b3925f60f596b689ff13fca4549758b4a5f524b8c72f285125be397941a86571cbc19547c78a061f1a003c047000d259e397962292c71a14ad8495f877261e2326c7730c99256639793ca8c8f0ee4323480b83e6202a4a9c4553161252e32b93ce917f1c6c45f49438ee65df249ec74d2f0924ee397920e92730efcc9149358e365682494c73b2329249e38e9320923f05948d2491d8e665d9248dc7332ecd243601c93d691f719ccb7a48e18642662208ec0ff02392336397832c918b0954b8648bd8f82461417395350c7e0dca456c3c70d6a51a2454c2f50ef60d541a6853502220ccc331839482230d541a681112f0522061cc917c90fb1a248e94845a3d206c2421d91126a255ba41fc5030af20b7241ec64f0caa130a40fc49b1f9d20360c78fd08fc71bdc37e85628f9711a484747c98b364e8a3e3c053009e15e43a085628daf3fac24d8fec8d9f13749d284c110c6550a30fc4bd096a19aa308c261049a0a6a02cc01700a6104c92b80588bc30e941d4838506531cbc1944519829a597c199451790fa2382279c2ed0e9e521a263c42501a900ee01d8b751b36165c696403b8076166c2ca8b56893f00cc06e87c88923140c3a092fc88ff1dec17795e688df1cdc34a83ff0c2617bc462849c86630d2ca38834e864b1ccc39c8d90860b1d7c3b1951685bb1c9c29742cb806a00cc75b428186ce1cbc17a93af06520e5c8f1427986ce1cbc17a95632a66502cb45989884ef183434e85f084df1a54465887b09964fca121c44b0d2a127211fc675042a0ae411f41d98e5e0e5c19241d78d1a08a4058826a81ab00dca5b40b98e8653ba04fc22f019e027a057c84d25621f0c485858f0c7a1e1203ac381021a0d52039c3c10d5601c611682aa80df419479b849b20c5016620996c1082e17e4262403f869e23b41a8403d802e013c975403b965a166468a401b8c9e197c13740198b5a104a00bc03b03ae006400d82ed33fa0d5c00b87e3135d005e00b81d700320ebc4d04019807a1ecc00c403d8076006c2799313007e00f414499bb12a6059c533403d807a00fe00d9313007613cc00b89f913fa54a44fb890711965dea01ec2c1075a00ec10d801b09e600f43c287810b261ba4cab919f10a60f341ab847e807b006c47f890b233e21741b983cd05ca0d5ccfe40198076006433e805903ae26fc00b8a07075a01c4037807300ea4b0c38f89630b364e640b38a768033016428b40178076006c397805903ae01c4037803d007e01cc03a82ef233667f41cb8357002e26fc4cd89630cfe0adc53b859925861c7c4218786802f035400d806f00e21cbc01e803f2336066c05c81d7072e4c1c00c8017015d03563a483c33042005c0eb806f01a202e400d872f007a00fc8cd8397260e01c40398075125224ec1d996e88173006c397803d007e466c1cb87b303ae68b4308898c815f05bc28c403b8486016455f803b0f662aa201dc24303ae26e41608243151619bc0eb89b90d2e1ae400d872f00762ad438d861f05da67f41ab86d72b3a1cdc529403ba626006e12181d700de005c01f80730d9e02e43e580d500360b8401d89b9155228cc51180af05822a2c4ca81b7018e3d2a01dc01b03b2285400d81d90d9e287401d880d0c361ec451041d980761b3c40680af03b226344c0861b0f62264a0ecc03b03ae1b3c40681d9136626bc30d87b11369076605c81d9057208543e59537120e5d1c41694411451076605781d700de01cc36782e10172090c01f8a81345a0ea4b65403b8d9e006c05c803b03b22874057898d26362a020ecc03b003602e41218041144602bc4ca931b151502be0eb806f00e6)))) (q (q (ReplayFast.packedGroup 6 0x209a2f4c6eb0d7617a24e4c9c9159d0dee0b3837a94db04b49a94a67a0363e2c181900e94c7112c9774a6182f23e4a52ec42d0ae5296e076808294af295c75e80e31f45295e07280e71d75294e02487ce94a3444c235910e949b29347898ebf02f63b22526ca4d205e05fc7c54a4d82f205f47dd4a49809e01441a5420580a2081404141a98352071a274c38d05fa05ba271c4e909c6020a07fc04701fe4eb20b9c74102e529165d281651591290e01c803700663b9250ac143028e3ee24c2c589089a162c0b28b0c92ff0a849b8866a871f2f541c7898517cd17be33e94ce871f2f54569838f075617bc5f4897f174e290c5ca87b917c628541c0872f0b461edc5f295f91222490c0af9723176e1e3c328859711ca56cc5e54a43871e0eac2f78be90f722f8c3db8be514670d6c99995f894631cbc17783992dd5285650a8be717aa25fc5d3838f07822e1456981650f722f8c16d82c11ff228be2e09016942b2f544c2c97f174e0e3c2f78be907822e14a3b8911248628c24bfc5ef12fe2fa21c7c5ef17d20e3c5d3897fa56a2f521c7c97f130a2f9438c871d17ce2e541cc838e930b1edc4bf86e317ce2f5456985ef17d21eec5f18693250125fe4c2897f17ca2b4c2f78be9142a45f43db8be7075254cc5ea81e50b321eec5f094650efd28564bf8be5170a28543db8be6942b25fc5f28ad30bde2fa45ea8599340653345e587392b6a176c5f0497f8bde2fa44bf8a2f17cd26162f783b717d125fe2f78be9076e26145c2838f07322e541ad85ef17d21ccc17a83cf10ae214c45d91632f0225fa4c2c38f07322e541ad85ef17d21ccc1da947b123221741e682c10f722f8a1c7c5ef17d21ccc17a898522fa46241c78b8502be1a841da947b12322174519872f0e5a28545e58bd50b26643a519d179172928b62cc9a0293070bc40e1497fa4a62f822f7c7b117ca1ecc5f18a2d17c2184c39a8a450f5e2f9c4bf89831486241c48288c7119622ec3a4982117861a54c339931146617ba516c791145a2f52522cbd507862e9c0b583c3174e1ebc5f387b117ca1c643d994650f0223fc8cf984d078e2e12516cbe90e8a1ab43d78be7145a2f0c3d885ad30422f943d983ab0e325194c7d8781179623fc9cf8801176e5fc405f925d032a05ac5d34a2d97d21ebc5f387450932113c5168bcb0b561ecc5f194650f62140c2ba869517ca157438c83f30f02241c43d84a3018e2912516cbc314924da45168ad294931ec45f287190f8624243d99a1117c5291e10d83bb06ed2916c0d8b8494875194a944a338d72519438c86bf0d7a1d543ab82c903da10846d34a2f945e24449218a3294831c542958a3d87ce0002519cbd514635db45694a2fa8ee4a8c5c28a1f17c128b62cc87af17cd28ae1768367065114e639b9215117651cc2f785390ea928a6083816e944f1c6c43388bb0bca1d5c0d783572b5128967d583032189288e2308237206e532c77144638d26085c16283b10f2a21cca8588d708c5288647f8784943f1ac411683c103ca52b42ce97a9012a0aca50cc2172a0d28061058211065127d60e5890293bb1a64349945293af0c640e049b58e9e1d34a72424f81ea093cb3996b2934700cc071928a9323011c9e984232755261e07296a292db0e4caa8871105fa1f12467c5d907fe233a4b4c5af0271257e16282b7183d255e37186ed0b3226d24a6c7850f0618ec371928091eb046429748b585da56a21bac6f306e921ce10b8693058a63b4bce486f82ce16649cb484f889a688c2ca94c6907707fcc34482787a24c0c47a48238ce21e1440ec90b10ba257a3fdd4e50985179e15c97d088831dcccb1440185be0f92186c44d27b5001618685e7000a1fea0c2c67d0881001600287bb14fe254402e859932d5017601b80390cee288a002c671000a22dc47f8a251292016e2cc8784800b06143d891630d220014916805a800b001402dca27151900168b180390002494c00283b10c1627d4ada8a40800b1a444459163000a000c02e805b0e7263fc916947b120623cc200881d03a508f60198037058a08f23fdc7fb061913e621d84f88ff7289c52d47238996268a2f3c30d14d6255c2cc8a850cee2884a07430d830a179c3db8a6b0f720a243918991058a00cc01b823d1046219c1868a848e47168ccc184770f5e255c4fd89dd15720ec44278cec8bcf2acc2f387b1157a06143dd8aa70e4629442d4849107e62a24305830d116a23ca391c7b1157a06143dd8aa70d3248b448a92fb15120c36337830c8bcf06142f38a890c161eec55345e79462179c0c245e9a32648dc9bc45e78f622af41db94e907fe294453785e7256a28022f3c039000256d2239d9332e2d11060198039089a1654239430b806e00d44b4897f12da1c8c173830b0bd10c3601b80390c16179a0c2ca61030a110454e830d2b7228642cb894c861b110454e81850b260c344eb839908ee2c5c4a6898702ce1ebc3dc8aa3152a0ec4a22430d88822a745168441153a00dc01a87fb061a0d6c51547fb90764bec53e8441153a17a4337886e830b06144a645e9806e00e439185e88b1f168c23b4185806600d43fd863f0c7a209c58b8167030a1fe4937919f0b1e1bcc1bc48278ff6110454e8827130e19d4437c7b91529209e3fd863d0c76209c55193db148a110454e8039000256ca413c4413192) (q (ReplayFast.packedGroup 6 0x2acc2c1801104ca094430a80ad0ef20e8c124850d0a3a24343ce918c921b09442448de08c2b1de4c1598c11b9e4792124c0110746097c13282592fce160c20c840708fa02b42e885cd1c72023c3d4865d091a02dc06d86151a6a576c6e88da30286416435d9093213a119c48640118b061ae4124959b049202b42c38e271c6a0e5c18c80111c83143424a460f8d1a124a008c5d10b9a1cbc29985070b062b4cc6082ff0b0e34d40b8860f0272677435d8da3201a05ec008460f89165ecc307905b193a2cb271ac3a306de089c92e82091c81389e12480ad0ba2160c2c39297041a0e5c24a8a5b0a0e05c46fcc139090d21462e884868493092471387a10f4a02b42e885830b9a161c3bc8df9049a09843358e35062606fc282850d0916117c04c80fb10a137e671a8ab385da0ca2551ccff33ba2acc6fc86bb2f65092671387a5154602b42e885830b0e1de4129825b049219ac71a80ad0e5e0ca45ca82f305e211f4b428457009a121a720c64f04d5389e713850d015a125471acaa32fce0e8a713caa308fa101c3d4865f072a0e8c19481bd037e26bc1a64aa38b062a8c32782610d1a45644df8381065205dc1f8847c954702b42c186b91c4e11f42038e392a8e2a8c2228e349c731de44df87a507020ca418997072ced2a8e71384070b9a17442c185872a8e1ea432f8e392cda0b345514e39880e11f41358171072e0cb41a64e35aa8e4c34bd0826a9c4f143405687791c4e0e143a4951e9547428c76f8f9d215a05fc5514e2b82fe3b3a713c0ad092a0e8a6fccd351bf242bc710c17f1dc1387e82c83cb210d069e0d381c697ab0b145ea44438d26110a70dc9df0985386635d91229c2f0f0ca5c4e13858a0b045bd426384c65aea3b2c65530f51bae16086ea88031004018410f821e0d32222c76508893836181910c9c07050cb234e01942e1c526d7c6712baa54da6d2cdaf2fd236926fdc04b009201147aa4445888a4a226fcccff15652e160258b84859b03b452d82cd01a2035c014809917d3105ccd54aa395462fa26fbc6b90bb618bc8d14d4d852e3534b7b4df58092011c7e14cff99fe039c0718ed882d3307c6fa8aa3214a41940fe81689beb2fa47cb4df3806a00dc0198eb89bdf02542624ded9e923f640c790889ae335c40fa81fd219d11f637f847c9bd3195ccf446158d7218bc6a1861520d9379ec0d96449bcb062c7fe4da3a0ae1aec85744a9895234d25f5c0471b4512a625491eb17d605a26e9c6b3098a130422d84169b4f011c6d34a938ce2186c5f04405880a2a4c796818f1f7934d66e98f9697cf01ac50b4ba997522f9a559cab31a6937861f3800104ca0944b42866a9bbf1de43d08ae586fa1c52559cab3212a3f447cb8ae5214937763ce951e95671aec5594ba981ce2ea25d3c20f174d2ace5598421213937560fa81fd2181374e7c686bb1f3d2fae2648ab30d762faa6e8d04d0d7641b26e7c3df082537261e3834a893f127c3f0951282d312a40b48fd09b6b0a941ec91de9b4f012c0248fdc9b4701240228f229ae3430c0fb91149a8707d40fe903e9a6f011c69b4d0180a208040414be99a023e6c1658f151f023adc7c78be91f3d34060708f149547132460f8aa320fa1fb43ed8d431a0241a4768800d1e6d350e8578f49001a3b82551c4c9183e2a8c78f4d339a663e2269bc0451e3d34d67c6904120b607c45f546218fda1f6cb5146158c42187430a8da294b7013452d4d339f02062478a419d833a390a680c42f03fa05a267fcecf01ca414a675cf3501ba3b3a60fcc6b183d20364068f4098d703940708eac983f3b6406e8f4097d7414c82d8fc5085e05a2551c045006a3b047ec8fd51f8e5afc0a18aa2901b20348404be9801a10bc023813f03fa4b825f3d4f723863d7a40fc207041a0ca2362c0c926aa063c40f880c898f3c8479584c71e4d1b0e09184c70fd918ee362863b0d852276338871911392f9616282c117052f8e329866509252f869a5871f29f52f561608b8897970b045bf4bc38e0a651cd1582de976f06f416f4ba981be3d025d3c637328e020a5cec421229110ce029843301052e563bc81390f425572008cb9500223e7a5cac0e721492a7627e8a9c970b01147934b3981be038c7564011a07e3f6477081f3047600440b44ae5884a05a2569d3ed08262afe1f085329577011c6f44ab983e657da55ac145027a3f4a4c3c46b130d2ace7cf81691fb12abe342997895472a8c3ec470d8e1a1c041a74aa9829605642b04aa5954a2aa40fd81ed21ad2aa655290d103e2438a552c1ef03fa07e486a4aa383fa625254fc74b0ac52a76226982495373ce454ccffd152f06247e44a95a64e3e42549c405031a062c78f4487a016121c7a340a798d6029a547c60931812a361f680309517085c33f9a1906e52a260b5926f233e50cc8b44a878e5e176c3a687dc950b115c9104a8389fa162a540c5990b2a2c9a189c72f062529fe358946694fb1bfc389852a87af0f5cb474a77828a051c7c749a58cb61994261429b8492096c14d42af804a034204dc09501360aba436d6ff2b1d107e4d2968a8807107c1eb849b2cde100c43687de92d35574ade4075a2fa52b417a822d078e1d2435a834d06aa0aac1598075029a03b44b493a694e31cbca10494da7ea23fc4a64a6fb41e6102413c5030e5615d452046eb875a) (ReplayFast.packedGroup 6 0x2a34200431393060c8a188c38107490b3617691e084c305ec8024249808e2e12087c04b008e3f3a031c25b265d00062e280008037053c08740018ef2000435985cd0b0616ec00d85210a1e147c03197952c6a5a346e984c50bb61d148df8a0b0021018e00d850f0a421de412482610bb61d148df806300220c4445a42618492000400d85870b76143c2c185cd1ba60c4c13099ab082e00b424a812a8493161c2dd801b0a1e148400087af0b0a160c2e685d10ef2083c6e9831301961e8416682488197032c0d843138bba19845f442498d661ea4383824906361ae431795db21621aec82c420f8ef2176c3a291bf01970c54008401b800216ec00d80cb1bce60a2065c01b000216ec2c285830b9a1acc35c96352d1a374c26084c50e8a103422e80b701e6032ca9599b92cf6069416f95c90e5e6512065c01b0002173435985bb2d1a131422e80b700f2160c2c286b904be18e42dd85cd0b06374caa387450d661314b3d968508fa0cd419487af0fdd006e000801b0d1a604a00dc5bb0b0617342c380010ba2194400d82613356032c3a294e5080d032e35c85870b06161413099ab041e60840658139005a0d0cb60420f841e66e4133420f841e296a065c2613356013435987790d720a9423e83130e5e0cac0df8533270a020c0658bc28627095c1898a5b252e58da189c267065a60ac486426189660984476401b815a1ebc2dd858700020c4c09c801b0dee043a00dc6b30ef25574397801a86271d2432880ad0f5e16ec2c285830b9a000435987790d720c4c31786113356100c20695e50746563ca92847d0651184625993e686270004c108651015a1ebc3bc831331821034b3d86112bca0e8c39799450e260cd41944313800260843d785bb0b0617343bc83133356539423e87a527090c4e328804d0b76160c2e68587000217442598313059a1d92189c45d015a1ebc3bc898d07462edc189498d8b9a094cc1087af0b7616142c3839707020cb471a8aa51545194600085bb0b0a160c2e686b30d72374c26084c50e8a651caa3845d0ca2607ccdc967b034a0cd44ef82df0686385c0b896c28ca316ec2e685830002374c3d785850ca11e9639787ee8ca31acc262845d0cd2651c35c86510e5e282c8df82df17860bda328c7ef2a8d185676c817f21410986cd584c1303e081c52d424d84c209340d289f68bbf3f54842818b201100062c280008953415c7158f8c87bf02c405996ce867b0c841354249a39e629c1d14169a75e0cf4978401ba4ba0e8a000c5bb0492000400d85210ef205a4a88826707be1d2403143df8ca2198c136406382aa47d403181b08493006c0aa850f0a4209248f491be8493160c2e6801b02aa0b340b4c5d100360004b4584872e6a05c2087c77902721d24aae401b803617442c185cd0b0e02b400086b902d2043c2ef93e715a64fb420986fd005200b41ef81390c2a01e406d8b950c7209242544615ad9e02da2efc10f003617442e680010d7218bc1258445890642c2125c6b90c5e092627485de821f05a412586b90b065ca412e861500361ebc2e88587015a000483d8da5021e5444243410f81e6340415a804f1406043c8ac83ab04921c5c9339a10821f1e743d2810f027105a62e885830b9a161c00086b904ae11143a286ad27ce2b4c9f684130e5e00b401795c90272099cb9492973056080452d81688cb35ad409c44458ba2000412b84830d7218bc8584177880e1ea200dc5870002006c222966d02ee160c056898d01662e9ca95847908fa101c32c820903fe0d425d3d22102e12636000801b02ee54842c185d10b9a26325cac4951ad5263627486b900f218e483d44e9a09e1aec8394445811e197c3d284e902e105de00d85830b0e02b400087790d7203ccb95824b04ba34045d395210c2a05dcb36848908fa101c19581ad252e00fa0bbc0f32a42023c2e687790cba1e7435a96cf2422547c1f68be68037160c00086b900365cd40bb401b8002006c2e882670d72111412b890d890641ea476c655287d196699180828a1b193cc82401b8b061ae400d93e7247e104a12bced32ff63e4200dc5cd015a006c12b848b0a1a1254103974f0389095e00d820704ae02b43bc8659048e1de4b8392408cb31e940b8974f2816071200dc5830d724c343d785d10b9a161c000801b303e183cb36865911da48fc1f848ed88fa101c19587a9252e02a40b44659a0f6369483b803b0b36186c3098d1a800316ec00044838d72120a2efcd35201a05ec8574483993a586a21bc437083105de0bb85f488070934a11430f82f23b62124c14f172900460aa93b080031ebc2c385cd0ba20044290850f000209641248df70929092609591cf07460424c538df71bbd0006008850f0d7209241908001092a1944331826a8003004435c82490a42143c18a91bf0c5e17342c18419024e0c6c2e88587046e1de412d84950bbe196438187a9027223b46a680010906375c7188e2d0806372a124c50f0a4217442c3812b239e0e8c08498a7237e377cb09862f194e3aaa008c0ad00220994124898d061e0e5c05685830ef2368c6ee890c9b471cbc2e885870a6654442838df9011e59da4c6c5cd0ef20e8c6b5874924ba5f9c17a865d2a421476a8f848c84930924008825104ca02b42c187790d7214743a286ad0cd64f944c6451d8d7218ba124c01104be))) (q (ReplayFast.packedGroup 6 0x127a331ceeb0cc63bac38883949e270bd4aee4f0b85be572a783ceb707453be677b817f22013bce33284c4957f66a4a728abe9bab3a648434a4994923752778d4f10d061a2c16d4eed956a3e62701c1f901be380a775c7272b96290617a89fd07290c0e8348f9b060640ea387d96724bd1bee37d87110e1e2902774c3d92b1d3b9e7738ebd03163ca23afc75f1e6d3b9e0c68ebc9dcb195432e86e09dc706348044ee1811a59140f080309da7012c0228f769d7b3dbc81181891fcd3aee8178ff1031644b275cd12b1fde062c8154e278d0a389a75bc7430fb9081621f82049d6705040a281471f053ac613880292d593abe02480451eb13aae286970e9d53195c32f86e08ebf3fec0c6905e829b1d7c3b1814d2d293a9625e80ed0daa1772751d93911dd39e63508e789d43186c4ac440d881a421274fced302fa3ff274ed4392a413a6e0a08e9a890b0f74b1040f581ea1214b924e9b828e3f1a242d40509093a66805818b1fad3a5e27e844f2ba51be637c87010ed93a56382852a9bbb18246ee4e918dee5b7a747c7610eb61c52745c07b32bd3a1e3098b169d0b07941a54e818c1253a2212c42522811f7639787dc9cff04fc7e9443ba2fa1a9a21ad9732b9d0f9621d843507c9383633f8e0c9cfb0ef496f4e7b8e32522273cc73324b61d5a73bd58f2c421b8273ac693321a1642739cfd5213214ec8534e6f85da0d9ca368743321108ae11597a4943319c43498a189cd719fc50c4a8ba30a1f045454225844a00c2199c333332539a6393942c9ccf1c7cae14e65889e228cc944e5b8f86164272ccfad220e0c0c8634e579e8e063c7eb4e318d9238c272ac68724b13946b3580bb2e4a024c2624e4d87ea5b6c5054e499c86146c546432b81620caa722c3b5266651ea721cf9d1dbe05e48054e4189261b243354e398e660ec4173994122d5056e17a834f02b635acb0f89db0ae138d67f89885205d38c6369866a9c5b415c0718edc9c5707741a542d7889a45c216ac2d505ae020a713d5430dc1388e34298de9c430eb4cab4e17a48a491c3c14e0d8cee0e3a6fbc66f2b390a3e9bb828e95cb06cc57283a29bdf19c48d6428d851a0a64335434d8dfe0d326f3cf3f1bc33f3c0c490029bbf11549bb4ddd8c06120a6ebc10d2985375650b834e93731c444dc49b18d2626c2088c7130221010e21080429ba703947394dd1840248ea5f0c67717c1179e33a85e688c719cc2314dcf8e7a5e625f8c3c117e1125e09e84969b9716b4c144da38e92385a4ebc1f91ba921b6105886c841308244eb42858d2e0a126a6c4fd32d11a8e1de99c68c9b1a8c326404381ca010a1b0c1f506c1286e34899c28e971d2c50d47d3a0a21f4c79a41d587660752330d6730cc134d61d7998e9a370f242024d018e326842675c77b28bd329e760817f1f013276756817f1e292fa655295f31ba9188607286208cc319848d94b39967245447898469227d2f9e70f906a97875444b22968d2cd61154c8e4bb7a43a48941694b959c7a2a3471f955a970b5a34bca966a96732ce478584671e192ce6235846d226d2b4e85890590d76428a551d05901ce428a546d0ad201605f476f4a5b85820b145c0479d9f221e7483b4a0ba15a402c0bd8f9c94075c3412b47cb8f963b721d0c3a114063b1c0bf8f88940705f40bd8eb68c2b18547cb43138cde19d41c7424b84960e3a0e4c3130391263678d8eb302f23cba3fdc4552a861fec2454983874a0e8c12f8328921b42bc7108f9e915319c43398b2e90a319c4b789a108fdf2ce4675430fa00a0c3c7cb47a9854a5a1426147a5878605c23cec17b1ff9198634682510cd51946346826c8c8f3d2480681891fb118a659784cb167d184627e86468a430a5c97a426184c24282065c5210195177625a975284c309847cb453384b25f6a28ed0cb1c1a3ed2274cff91e6a06247e2447d9fa23d040c4900488bb18a40414323ae9e4c8c00dc16f13be37ba000c7af0ba20004191801b074a41e2222c5ff06a1006e00d83232fd910367ea818f1e89101e8408fd103164012191c5ad0035092e3058ad482ef115434484928037006c0bb968902ee16ecb458001003659ac42841778b76092c0bb845c8497160c00d86b90b0a0004125832329024f9c03c94d92d210c8e2dd824b0ba2000400d966b31825a440168322849705dc2e885c50b76000400d966b0d7216142e6862f0496101cae7424b8496120c4e482c520b5101e0128323af76121a107c2ef32ed05de2e280ad0f5e16ec00d85cd00021de41d283a905de083c1918311070e101c2448176880f1de4327865d0f3a1472191c7af00020e942dd97e6841f1ebc00083a50b76006cbc797e68037006c107850f0ba210347118494841f1d2400087af074a160c2dd801b0a1e1034397820f086e1ae42c285cd0ba21de4065946305b65c248d1401b8036101c35c8585081a16ecaa385c50d5a1d149f4872f15a6630430383350645101e2c285d1081a006c16686b92a72171412b85bb0889006e00d840d00021ebc1d2872f0b76101c38283c306c6497445497a7135d101e20685c5015a125200dc40d00021ebc1d2872f0b8a02b400d847d080e385a23ec40d0b8a02b4720432386464784b32847c896754c4241445daf4605c2206c5d100021ebc1d485bb20f10c4e18991e0880313a483d432b88ae) (q (ReplayFast.packedGroup 6 0xeee35083ba9dc301347704ee782be3b9a734c5051cd12fa60fc8be893731a1c4dc41118e0a04421edc09307b5050e0a381428dc7165490f927f0dc61134376944d0b111b1605f86c482d31d0c0b44d4d8e7a3532126c051049925b63bd896c932305044c848918e7a22424d5c0e113552aee2118aba97d30d5c5f44a0394061e7271ec46901ca5a6496b84da8df71bec2e88e3ca3cf119c26d4709841656a237dc7090df6172c71ed1e71c79483eb4584868413097c10451eba95a0e8a8f3c7090b6a16ec37d44738d6e11ca8f2ceed0f1d1c96070872484ab0954ad2412581e604946e051dd82e254748f951db80663b2a88ec74f0fba15448f64ea9b29a4474b508ea88e4b126c39251d38ab215444b750b783fa07bc0fa90b6a3a30b7c29751c587920d14c9351bf8d8e1b34b3951bb8a6e43d28dbc1c504cd46c67e3818b1ff546b67fd8f3703123f1a7abcf57069d259e772896704d5469e04e816ea34b0d2cae681e68663573419851a380ee525c6d14ca7993a4d640c78ca7081909fe13f8c9d993a3d126f2d06f1bca3f228cdc027003e009411487c4a3334d4c79e846708f946563658062a30f0364cba80d6a30338648534a9f953e43a27cad0991f2a05fc76b4e9ba86a10fc2964b9d885e10b45ce4e7f9d3639fc833511d9d5217f4ca650e38e9e0d4270cd00702fa3b6a056c0ad21c52a7e70c911c8823104454f517b8542187a8b8c599203d27a64f483948eb31cccac9875884f709fc13d8f32a2df16943449812a2cf0e041cf5161845a4aea8a8c227280945160f79144a293140c88295e2a28b04fc2e7514182f63cb289fc17b2005146e281851aa27b158c89cc2a50a5506ae0d598b488f317fc2bb43db88f20f6a89ad105286144ce342877b08b208cc72051318e9e4a12891c74124450cc63a78330a16707cc0fc81ed2165410e0fc9042a23f1decc695119ac4609aa88ac25104ca19aa5eacbd505111116222999293e3157c02989f0a213122cbec8b852fe1441637b86fd0ac10f7e245845707bd440e88483ce9d3f3a7c83b4f999ffe05ec7c94eed8d161a24bc74887885a10848a24623910e188a55acab51dda05047c0442b9f32440c8a7842b2269427e28196c52509423635d84daa08707b4821508ba11a427c214908aa11b10b4213908c9f3310b48824a7794ee3e62792c42d1e490a6607982992fbd31e6a428c78a21b10b43e75109a2ca486a7ccd0670287050c7cc5105884e10bc89e445d88ba5f3a881c429086244e27d8c03500723ec2792c429222d189e02380451e491176313845c9f233e440a29074a1e310b421391189ea701240228f52957310b455c4c7b98f643c287ec6130c36311a87cc503326a62ea28dd5f50a36158287ac42d2bed43ce7099872a1e3089c345850d11da19aa23dd11f0a763f92092c0f3024a11ea873c151276143960a89682a1c7122429650e1a7da14b286fc35b0e66391286dc73306b60b9c1d8959f2a79435e1cd95b8a1ab3b6c0bf8f989edf1ab43a28f6ea1a31e34817472588424b122edc95728950e0e34487250eee176c357873f30fa0e0a847d08f17bd0e0e39f91d3070627f438a4e7589fa39d2867d6d9225943367d48eff02fe444a77ccef91f49432e7ff817d1da9228e27e88a2a19302eccba80bca18b3fe482b817d1d9d42ee83490bb1ff543067fd906902f63e3a85fd97b20d142f664089271a4542ee0be8ed093b70d541a7961f13b542e64af8bbaa16b0adc5e750a5970630fc5ff8c41124e30ea84ac3a107024d62849c5a332b93946354966b26ca3942847c0a51a3100be0178416a0db1614393876ca0b7617c0e583570ed53f1617a8fc497e31d345f8505389de1a142494c5987fe21ec46384a318b2484a7b4c3ff120e3da4482504d876a4a42820c8d5296a52645de503fa96a510c64a4f0b8e4e3c2a7bacf75074140de116975ea06b1c6465787211b8d40cea70916a9fa3086c7e842b98cea0ae410a82409fd30c046084fdf842e086c5c34fddb2623f5e9e6985e9fa7563436080a10892656a1ddc21b0776542a779c6a91b825a347794da59b4a5faa7e8c2c10ce60a127e6c7190ea9253639d859909fa25327e2d15b1eb2527a7dac5c120dd3ebeb9683b1015e45dc9018f6c9f4f485ca5a4fa38e66636a7cfd9312bae68427cbc7c3121252d270bc5991c2d3e36a948cda9f0705ec7d5454992221f04abc430191761c74337861b060215227bac5c7061d3da6463888f1ed1239e38e88e69ee7169c23b4f6f84de229a7b6c37530853da6c4d92129ec713ec47ac8f5061120be3c088ff24de059c2cc858d0b16192c379882e822f049c08b42fb87760bea7afc2f5314d3d7639084d49eb71414a164f59825a53527abd7c506a93d56c7397629e9f6284c5f426f8ce609ba7a5c1672fe91c0e27e992a8df71c0c37d4f49ad1a1d9279ad34b0f0219fc1c74f2f85823cae309889c9e47132431d4a3d87ce2f8236fc0bd236603d423d84890d0a024c24646838d061ddc29980b504b2169c04986df086a28f42464f2181c25f2a6aac39b1aa93c7e1d896170f3105de2d381769e371f0c48495769e331f04abb4eeb876a273a530d98d01e656e4a904a25944a4412523cfff14c23b52388c1f725e50bc61d183a505e206f419442fbb1b6461c52341ad84620bec0d6449f808a) (ReplayFast.packedGroup 6 0x1c7c5b049a996ae1c64c8c88ff22c664423d2cb2126d22c8a375c05913521bac3de85b53036310c1d982c1302a33741e190868dd726a40b287bd0b6a1bac805817130360f0c61183b3210d1bae37d89a90f7a1bac2da877902ca1ffc56985030e8e62ec94283f3083e14c438b872f19fa0ecc80587a5210d33f6c0d8c0506b630f462a906b066e551a61ecfd71fb52b4e3a4981b186e0ecc160981519a60f0cb348d3d21011bae37d81651352164c69686731b761de42da87ff1afe1d1c942841f26ce1cbc656981b18be0ecc3758efd19e6132c1e185af1ab11ffe0b285931506424485188ab08d21ffc0c149a995a61ef42c98cfd0e326464485885d0b6a61944d4981b183926a638c991912162174c3289071196231c4d4850331760fcc7ed981b187a30ecae88995184d26a638c991912162174c3289090ffa606c61789a9135a14e461e86ad24ba05c46078163315652c480245398e32646448288bb120e232c338876f0d22184caf4898114365fccc2f85390ada07bca9d4cfd8b2655dc485885d0b6a6194c0d8c4099671a4cce9957695a7164c56985b50f7a1c64c8c88ff24de241c463816534023d4c28198bb07e63d447ed88a1208633f4adb8cb2a08716bcae883c3162d3f6e39a924e9ea71c64c8c88ff24de0594d008a831ea233e435988a124ba32d27a8c719323223fc9378165089a163278cc165150668042c6844d19f12b4e2c985b50f7a1bec3bc81651e321d1c942841f26ce1c5c3978ad302e230861d18ffc95a76464485885d30ea2b4cc328c2095a705945694f1982ca19c45698f18944322845104f1982ca343402d920315052b4e338844d15a616326ddcdc71a5a11342c687c328f2245c67992a328ee36ec50f8c5e9ac3041c086909e8a371bfc383851b26cd0c3e08394c080b30164393830f26ce35845aa8b2b16e22d249c787c3122e24043d88b729ac31c9c18793670b2635842f78d971af634a40b2873b089a0edca0a45ef9d5e344c2f78d629d5f5db46f2c7c329393586393830f26ce1ec46cc8dc51a5635f433e938f15a7480c02d430f8a261ec41878b5516562dc45b98ad3249a487c59d92a312022d9cae88b4895a751445aa49b382d663c2187c6fb136616d41874aa382c637f24d9c6fb0a261ec439385932d1616d4ae581710a7e26cc6cb8d7b14de33ba4d9c799230633623ccc1651baa255c4d9453f9b3237146958cf102ca19f422691ae80b31ec402c430da4921b8c59040598df601642da830d061f1d04187928488872de45ad8b1f254e55da187ce3f083d0c36289830d02e25a2c2da8593090e1d0c6ea83c90546627496583a3062a0d42186c6fb25590bc637d877b12de4ec214cd90b1e32244202cc72726ce164c02c87b1029a0edc0a686930f3224443e09577051f2d64597830d169905365bc8b3101ab2d3c5ad939d0e3e2d9205bd2f50df603b41474059a5f203543d885b500b234c46cf81652122428c805846911823b7a02cc6fb25f203542da87b10e161c9c9b3859300b255940a680b72e9e0f8c85890a30d76416437d817102be1c2c27d83672aee41e447f8381075249bc0888063052a162cc4b9086816f1bec85884872ab60c3c6ea86bb15a6083499b40598ce21ec497c85070a0a1c4c39393670c121d9c02c81712382025405b813924ae55dc48388cb0532287cb5084c1088641acc3f9086853352bc5f340b78ece495caee40598df61d9c3d892f90a0e1c2c393936700b2495409c829900fe01f47a3924105e2556c0ea8a4680b3182497c85070a0a1c14385872726ce2904abb890711fe232c937925502720d0ca56807f00ee390c338968d017a02dcbfb802724220164c1f84c11a964e3c69f43698d6e5a3429984c12d4e0ab206ac6fb25f21c2c39393670b261e442da80d5029a559430483690a7e05c414c923d1c8514fe28381390a7e495c300c3b7210d14fe7d8813b00ee01fc09686930a0e141438284fb0ea22904a568e4307560d0ca57968d016e1e647578aa3004e245448980591196223c69084c132960b4c69e90430e76443429f43698df64be4385872726ce0534ab286090f220da40b882991e8e556c1db8a4685334be4ab2872726ce141c09c813b00ee01f403f870b0ea20d0c1e482f1152a41ccb468299017a43c47a990751752471c8278573000a410c8fd42f18a0a1c4c178898305be027cbab863286d319c4349871313fa180492b94d7039655dc48388ff118e232c937916312065db4c858d612ebe0da2300d4ad2aee241c47f88cb24de458cbb6990b06d35b5461740d5a4b25594394836901aa05c41d18ad31bc9035637d956506d21ca42158ab50e0a1c4c385872726ce1d444fe925b2e9e470446081c507c602548518c1f216242a435d857320b2226c92b838d02220ea403182951eae180412480d5210e3f6c0c78f50a4b72b4c52052598ece1c4caee870b24aa495ea129078a4ab1bec243955b1c85493e3489912a48f11f4290840695a7121cb1d8ad286671bec19952458686649c1e442998df60a62920ca95247b5a347a3523b8e66675291bc73b186934f668784cb1a793d1e843900b031a3d1a14cd7db04ba0a62919c6fb2d2548a637d95caa44f1a4c34f8b3aa44b208c5875211984a320469580411a6138f62138e3ca11b10bc846510989ba442284fc575213d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d428186a92ba21b643758d311ffa401480084691d8e5a3477985332e3601ec03c86348dd712640b285370d72422c803900520021bac69784d1296a220c48488990ffa15bc0a2986a8dd74ffca4c468f8d1e1baa36ccd6100351a3e82088ff121249bc3fe86d902ca68043478bc722ba340a347c6d9208224243fe8e510d1d1b6682089090ffa36748478bdf0e3262acab98cdf188a61bc0c1468f893214dc0b2986b030604649b3872f075241d483990711f22039400745318e661c648ba976c86d30eac8bc433d83e63fd2150c687044e25b2092c68704460b3c19e946a80731a3c02c85b50f4a164c01c81250a260a84b468f47090e0f241a186ab32a90a863438e4305425a2c35583688a275fdc11385b50b26144cb468f47090e0bd4a5683ab2d160cdc1c9825f0a62149c4e7894126ba325a298c967206a1e0c47f926f1e324d7464c4513afee16d4721968b090e52b48c341258df61a1c0b8923f13aa5c148ea975b0d961a94ba7812511825a2404795210a6205bc03c80770dee1bfc397810d03ce0dbc1a8412582e2089cba7907904d650941c28397065a58340e2807d0a6a4f741a5403980b21a3c2da87a50e2200e4092436987923752092c6fb0d521a1c2da85931c7e0a84b468125098213147a3971b090e116c1e496a10686471a150c6fb1c866274b4583a3090e375419094f107920a8413540398df61aa424c86870d72164c3bd89b9044e4754bfb83950726116c1d580390a26390cb4685332e3618241b48527122624444e788bb248626146b38d9b0db2325a293c79728ee529491b45138df6164c29385132d161c543988798939f24443e0920b207d1e6637d83ab0f2e24443e09243122622ec343848729e25c3c3048799130a366cccb8c96930b05943ff47998f3240fa01cc967206a1e0c485885d079e422c85490912146402c1e881470072059407381f914f24bca4b3d9a51b3d1c463548171003626e428381072a06043429886f70e22548483c8d6b284a0d3a388c6fb000e2ad47d886a90d0e05c48ea822713aa5d3c24c86b920f2428c4b38253059e1b6cb7b90b10856307c388903c8d1f164c34783a531391a3e02c87a50b6a1a3c2da898513535a3405d80bd004a01dc6fc49858b6a164c72185130df662741d4896f0e622614cd28d1727b22f724c2ce432d16410447f9163130a3a643cb4985930a0594472d08f1dbd1a3e3bd89cf0b2626a40b786fb02be4c744ca868f2e0e1b54531809502be41e4a12809b11ca352449c8c4294c7057c82088ff24de458c91a947720f2509404d8c2726f230ba347c68f0d561a945478d7511ca1e4c68b8d491b162f746218a6312292a3e82088ff24de458c91a83250f25273e35489a900375d3c00d49a9aa060ea483c49958dd6261682088ff121249bc3fe8183211e2a0c5e9915d1a212516176835092830594472c7ff0f86245c45283bf139e51ec3998d7e914b57ac62f46eb8dd634c23ffc58d11ca113468747a58f760162375cd9f17f218a60b294a68be32c344118ae28a732cc4cf08b2280b31bec02c85930a720a242f88d9716e234a40b2844d0c5237143bc85b50ffe35ec3a39285083e4d9c3978ca906b6606c62d83b3079e2154921858c8c5305942c9858d0f86245caf545f18df6016429c82890b261c642f88b55165618a43bc86eb3446241c47f887b24de4e3c5a485030e8e62ec94283f3083e4d9c3978b0516be238c4508b6716325744c3a8b3b28c22bba375c5ab273e2d22314c28916e667849269413243e2d2459d84fb254616a4ae88b668be3016429c82890e3217c468986291b3216d43e4890711fe242c412919f10ba62241d998ef315a45e466c8bd930c6324a314c67d05121c642c987c911fe458c399947b187e39ec95183bd1b1e287c66c45f180b214e42f886fb0ef20a242c986290dd61d1c942841f26ce1cbc0b2871909aa31f468e88e3201641e469294252a8d1bae0b287190dd6135468546eb82ca1c649d08a828c531c642c985ad0b564e8478c45f180b21ef229cc6fb00b2164c37588a90a722d645ba8b2f0f7a1de43d285f1169a140c3a398bb250a0fcc20f93670e2e1cbc584835b187a2dacae895470c520cdc88745f1889a13f42c488a7114a21ec46388cb117617c459f8243326260fc1f98a8f16d517c646588c70d6617c45b587452a8e0eacc0d925d15e63f4458e45f18e6e1a4430985f11fb6665c91c81cb07e62c2456d976f3356540c4ef47a5965e11342d685ab167e18a45a6846f26d23dbc5b545398b261e945ab8b2513521c645ad9919120e231c46585391686140c2d598bb07e63f6c5a995d116a2265459a45398e32646448388cb1282251429c8b530d5a2614c0d925d15d2208c58949858d5a1d142d6826f16691e963de87a519f914e6c2c85388f4b1bec2c98719323223fc93789051176241c4638779115234b43d289851646140c3a398bb250a0fcc20f8fdb26ce2ca439795d115f22c9c590835b0c36339cac4498589fa2a0c8d5985d13091e962d685ab0f4934b637d85930ef216d46968747250a107c9b387193232113447f926f0b1a057c0b597e7024134b638c991911fe49bc9c7844d0b1a46ac0af97e7162133f637d87790b262cb42da8ad316961d1c942841f26ce1c5cc8c88ff121621744508b1b30ea61943534ad3a73a) (q (ReplayFast.packedGroup 6 0xda69ce939f0dd250f458d433f8f620162183c0390a46144402c814d8df6577a08dc6710cfa2caa02cc01b0072164c28880590236053419f8369060e2cbc5ac8b75163a113439983b1303250521b4c59316f22cc45ad8b77163e19f438c92a70f0d0cfe2c985a9067e1bac5ac8b75163a2cfc39986f2867f13945bc414d8236016400d8593067e11a45978b59169a2dd458e84fd07624e348ce94a48237016401c85230a22006c08d85b502e634d437d90871c7e5a4a08dc0590036164c08d814d165e2d645a684fd271a1f0c48b87bb32162dc20a6c0390036148c02c811b0a22164c2da87bb07ce053469a908707921d0c15286fb0d6e130425f80cf0cca116c700428fa56a2c3208dc5930f76110c5b940598df600e429185110036164c08d805929a60cfc1b4828f0a271a841864369867e48ec1b489110f2e0ed4186d4ad0d4d05361868b2516aa2d0c59a814d32150c36913830d0c7a19c49ed8b48861b49241868b3a82371bec0af80390a46144400d85930a66534c37d833f0a262444951918d0e9a046a289c33f24860da43ff8b5886d31f0492183690a721c649d144ed885a15cc971907c867f2d3c5bc8b3116b64e7c5bb427baa8e16bc87c401b8df600e429185110a4a006c2da827b02e212541d18a952d1a490437d87790e921c5419f848684f71bec01c85230a22577c00d414da41223ea0a1c6ab32a1006e0a185b50f7600e42928511003605c40a6827b059e1aacb8782a509da5a342438f470686649a276c27b059e088c343826b22b65cf213dc3c903aa1a3a0a6c3a5152a05343a7805f854a157200dc0390a46144429285b50286006c02f827b0df6148c28894d30f76144a13dc6fb044e1dec4dc8e550e2a116ca5686fb0d0e1aa44da93352dee39da02fc6fb29a60534721401b8072148c28885b50286164c91f84ed00361aac167958f2e1d006e37d81430b2600e42da85110a4613b4343923f00365c149d991d50d8e1b2c1528ba929a61bec343923f2e0a475435293b30ef6148c28886b91da6017c5b7969317cd017e91f8525156a42a48589059086207ec74e93b320b2089c11b826b24ae20ec8438f9d04f600d4419401b8df6089c3bd87bb0d52395400d95170d521d344da933500be5c3cb9e8f4889db1beca6987bb24ae057c300899480b31bec02c8038828700e40a1858d0f7a1bec2888171030a37f475b8c2082871bec2c680390b1216d43de85930a22148c0b881430a7e12440b984ed24660cdc77486f88a7f17bc29f4143aaee499437d875102860eac276ce3f1e0e49020a1c3cf07a2050c16482c709da1a3e7a3968d148d13b61e484ed24660d0c6f18e331c6e387401a842d14a513b6243968d054613b47ba82cb1bea44322c6c6fb007201643de45898a4a00e2299c6fb00b3148c28895ca807301643d98038830b0594c0c8cdc829b5e3c4d4411babd62da201cc03900b216d40a6818516f21bec3dd8b750e662cbc5ac844d0a06164c1db9417282a2454489891102be606446388bb24862c742c4877b02361b9c3a784f3250a2d8c58498a70a36665c1a1930516d5146e34c860d2bc106160a680590b6a1eec01c851b03090c1e2c98d35060e14cc5928b0d02d63eba299c5930cfa39ea28dc5030b260c1c1db86d8860f2cb45ab85330cfa0edcae8921f060d061602c87bb0072164c5bb8b3116b61c649d18907120a23fc45d926f030a228458f4185807201642da814d0b26046c5ad86fb0ef62cc422687bb16ee16242c686ed02be1d3c27994ad250a2c2cc53818506864c14ccb418596da231c5bb85030d4e1a743a79a392bc1053602c87bb0072164c0a68b79165e2d645a6923b051e13f422699950d421a642c48b3f15e62dac3e189170f2e0ec42ce8b1c829b01643dd80390b2611a43dd814d0d1e1c6429c93a311fe49bc8b199910a361c6433e93a31cf623fc1da91630d4e167495181848de76064a3e898a8dd714cc69a8e7b294a19f44888b25161a46143e0948c89cb2ddc5988b5b09ca2c7a36cd9491cf511a62348d350d1e39ec33e85388d1f2cb45ab8ad3169514e629c8b248a672cb45ab924d1679146e59a8b33273e2c8224fc59d0d4d11a65bb8b3116b64e7c5a74369965a2d5c9c78b4a860f494c73d8b68830b2d1c5a9938f1651046e177851a81471cd41ae86190ead00e605187a5007216d42c9811b076e06140c8942702c633743bd8ce90df60d6c2798c9683230594a1341859b3605946dd411ba116046ca5a940f2932347a08dc3b70a0623fc484890b24de458c40087fd10ba5db4cd19253079e0f4415a81f902363e8c8bc835f0e9e4a14096818502c60644ae88c270472330a0c8c6fb192225bc58b41858306127c0c8411b9a8e57446c840a38df601643d280390b6a164c281868f0146367c6ce8d19296a242448587fd10ba1d3c08d815f313e337c11382f512de0e541b48c988237367c0c181810142046483893670e5e32641d18d8d22f2238c1d98d93143e3112051c7a5007216d42c981650a66028c698900b2122428c6b0816f08d2023c76f40a382ca422c0518d031a5e3e5cd0040a382ca14dca4c8907120a23fc4848871107222ec93787fd030a5f84d00986b03061b9c37686f31ab628dc08c80a326ce1cbc6438d4f06b645ac08d8307036a57da299c6fb02ca164c02c87a50072) (ReplayFast.packedGroup 6 0xf9c4178c1311163062417c7b70d121684538882f189e31746308927180d20be4178289135352cc600482f858a1a4c1db974a860301642d083010f5e28b45c54301905e08d42d087bd2b7225d41f389a91366222c1cc9983060242924d9cc1933062e32180c88b0602660c5c049a99826660c5c343018e7613f43b9990b122a244c97d888b0732660c5bd838f06022e22445cc1110863052417c5a100b220bc11a84550f6e16143d88c171886316c4de8c371716318cb22853f0162642c1db884915c2245c2e084b702ca20146e0974f15c5016611a89a90f622b8402c8c3b189e253461840598e3e19dc9a5888b136623fc2cc926f02ca016456249b3987630fc6228c2f0e3e1a4c35149a98efa08d42d084dd08aa1ef42d68dcb335626cc51689a895e74fec1629266945b372c26e84552c8a183a4d9c5ad0b4244224d4c2db0efa1ef42d686b329ca1d14aa399fb2c8a26a492e8b7c93531df4ac39560934f166402c488b987e31745168c329093168426e84550d9e1314b8c91d70cb6197c4d397d886f70dec51c8c510c36314a351c73b2b850dee62590fd189108d62d084dd08aa12641bd8235042e1a8c4d48c4d1886316c42487b10b5a372c62f99ab2c8a0fcc24583e72ade22dc445919f1fb645a4c2b8c5493531a8c11a823706e213740bb80a10f5e0b6c1e489a9188a5eac0ea816b02e240524d4d2b510e630fa424c3711886316c631816b0d2639f49c9959532761ce4a2c46a386f61ee462187b3256a318a11ac37b06e2168422a882f2c8a1a8c6e586850d521ee49b28c4d18862e2c6318e7d02d626a411a83c91c0e1492417c4dd08aa183c8b78b8a8d4759146e586a317064ad45c646a3ac8a372c1bd83710b425e54ad183e70d46318c6228c4f18ba1edc23b8c61180e0754ab7884919d91a8e2d092b5188630ec61f83bd0f6e11dc6208bff06b6246a1bdc6a306f626cc627871f0cee20bc57a4ac5950630e2351c37b0b42137422a86b30f6216b46e584bf2c8a0fcc307848b20a60f9c3518ac5189205acc2a92aa958b085c5628c4b02d62f84955860b0756551c6294ac58e323cd448388ff25f6231c8cf956f1fb6311cc2b91688d472e1c1c78b890c3616042cc8ac486f70dec6228c3b0e3e19dc3518c3f0d5211542d090532c8a5fc42d48c2f0e760ef49f887968d471a4c3518ae886f730ec2d084dd08aa1ec46e58c412c8a122c82983e7152630fa11ac2350cd2199c32f86570b42604c2d4928f09ba591426194e50bd6014c2d683ed0932089461085072b72346c6318e7d28b2310c579837b05ce30144da87dc9a3705c468d8c4523062ba268dcd1b15ea05acce24d1b82ce45c211ac1710b5216b432b85a1302619a432f8667181e2b8460c8c0d046a3084adc8c170e3e28b211ad6450cce197c32b86f9046a5014b4d802b00ee04e468d422584520892718d89f163e059466f4e1d8b6636ea700c6a9098937e62c28dba9beb0f047894def984a32046919763178114ce34385328817277c20580309bc71e949b892bc97972f94c384099813214924afc95f179642e26e0d3b5032536ee2d1801a9b6b57ac56c4d8ba58257e26b3c35b058a10f26b0d7d71ddd081e03c820733a111ee23d911a9ab3310c1608d969a7b355c1608c2a824b0e8c09283a49a5b140cc5d4d1fa7220a9c4bf401b8b8e006a37dc6fb22f5345e37d91d29a271bec88e4d038df6466a67ec6fb237d33ae37d98b899cf1bec8ca4c7d8df6447a610c6fb22292fe637d90e497bb1bec8734ba78df644ca594c6fb1de52b9637d93b095c71bec78548458df6211236fc6fb0dbd2b4e37d8ef0952b1bec7524a8f8df63ada21ac6fb08692a1637d8e8e81eb1bec07a4a638df638c2529c6fb1ca91f7637d87dc948f1beca2e4a378df62b92146c6fb051927c637d8e4081971bec06546618df619824f4c6fb19d5273e37d969493731becbef49a98df62e9a031c6fb00c5177637d85dc934f1bec6da42638df6098a201c6fb0805004637d8010932b1bec542497f8df625fa4b4c6fb12d10a6e37d829a883f1bec20f424f8df6093a28cc6fb0a3113ce37d84f2860b1bec18244898df612224c7c6fb134d187e37d861e93171bec4c749858df666da123c6fb048d06c637d81b092df1bec6e040178df6005a4b6c6fb2b65259e37d938a92831becc0747c58df61f1247dc6fb24a122ae37d927a90471becb8347ff8df655623d2c6fb2eb51e6637d96b88e2b1becb7e47118df625ba37cc6fb2ce5129e37d84a68de71becb4146eb8df6545a36cc6fb2d910cbe37d832e8d4f1bec8f845538df6154a34ec6fb290d1a3e37d955c8cd71becaad46018df6477a2f8c6fb2a81125637d84948bdf1beca6945af8df647f22c6c6fb23e9162637d91f88a7f1bec91045398df6472a299c6fb23a9149637d866a8a471bec38a45118ce2652a272c6fb2b69006e2d0801a88d367fcabb4443a96a55dc1444369826e27c219fc72f05de27a2183cfa72bd509ee4ab91a880b305946f740398d261a646db401b8df601643bc80390a4a1444291801b0b561d1c13d96932509006e01c851100b2006c2c98307067e16d43d986fb06d22cbc5ac8b4d163a606422687bf075e22ac95893b9092a2c221b4c36916862d2c58892a729690da61b48b551626208cc0d8ae886d30da4595981b0be1))) (q (ReplayFast.packedGroup 6 0x3e72320c7330c81306e33b95289803113473a45658aa6159218bc3170f312efe37b8e948fa310b40a387d097730c54291402f887211e42ff802e976b22642b74bb382fe4114b5f4bb18d0e340a1ebc42707ad15ee09a874f0af6158236bc6d71e512e4e3c887bc97234d4c1c09076971701a4033819a97033ddc7f58189204d0956079825496ff15e4ccf481db13e337a30bc6b70d6247da2e7c16b089e4d8a00cc5ab003116ce40e9a1087ef0d7c1e742fb87621ccc4e689d117262bfc0b182fb17fe1ffc641869f31fe5424abd8915122e33a417282eb03f2231c402835706be064c0ca812d01be60e464883f7106664c42e743f787ee185ca74401b8b6e16cc00d4b7b8a0612442ba804f16f61c9c89c4b7b8b9636ea591c4fb09292b9e1d6931695bf128443d99ca86eb467c0b583af06ea2a224ecd19f22c66832475c71f3421192635881e50c0a53cc7428211087223ac0ab89d901d60aa22f4c2c505822dfc2f48bc1303619245d08075143e072c5dc9875078a2ed46e785ad1761192616285e917821de43248b9109e60b141608b7f0bd22f043248b91092a606c1e383c50222072c0f285ad17722ec46e78bb48c930ebc1628649277205ac5da4649858a17a45e092b1121654dc3d78bbe8bd30b142f48ba1256a2ed22f4c5e9078a0b141608b7f0c9268bc47cc77b09e519262f4896d078917a647c82c517420b143248bb126f2244456583b11232217448b8805230a1a4c1608b7f02c60f3cc688f1f03260d5c32582e5025a60e42f48bb891f30b141db864917624de448c885d122e201448a88c7058a0b045bf83c1295a287c17a815f1772064cc9883cf025a2ef41ab95dc8c930b145da82c515960b045bf86b7056a642c5378917174220141db8165032a02fc9ba46419c7215a4173864910721c741ad8f630c810f1647c8d11078a343c3db8d0d0e661ee46858cd7076e2eccafc891910ba2b7c8bc847718e92b7e1e285a31a1d23e61e287af1a1d0f1647c8d0d15be2c8c1e28cb515ce34441d7952911fe125427d8a891a092b7e5738d110ce22b7a47ccae711f12c8e5bd8d0b078a32d463a953711fe467cd098b2296f72b9c3d98d10878b2b9c68883c515bf1ecc68543c595ce34445bd83c518ea54dc48288bb17020d6cc2f8d09143e616c60d43c595ce34441e285bd19f10f1634a82ef0ce22e045738d113422241c48588cb10ba619460d83c5072e1ec45d98d0d058a5714bf9860915bd2e065738d110e322dee3d88d0c95cf2b9c5914aef8e321ccc4744ae99d4257e2573cd07269623fc937976d1a092b866dd85d495bf54c46844ac5876667b247cc7b11a210266a06809901b122163a087270a06148a417c82f15ce568c5709591075e22145779a1111fe2ba4452c4fd1511221644287b315e92216ad1882f15ce571c480482fab462b84574816b105e63c457a482f905e2ba4ad187790f661d1c5778671110a0b9434e482f95c2568c56f82e715d220bc57a87b315de19c4442cae12b2205aca0c482fa56a2b823c6c78d0b8a006a3acc73b245a13f4985448d8eb22d5211ac5750f5e20bc2d1823502be16145c187b90ad21234cc18a31114a2d3c5bb8b7316b62b7458582c522d60d6c47788f9110a2174943818b07992296452815f158a0a245a5990b295a2464acb885d20992b16af58913123222ec42e916b160a26ce16283b707a1229656c8ac7206636d2246c15f170615a42468759114a34d490e8913117605ac58d916b13662bda452d89f163d08d62e885bb046a05c4805475996e64ad458c448d96aa2d6c5ab8ac5162508d62b485750b0a168c3dc85cd0f5e20bc2dd858333062294344823514e212345b98289160a489c1db871d06b61d62246cb8316f612345ad4b7b8d262e043c9891311762e2c8b58b5716f62d2a5c5caff15fa2dee2278e74914b660c4528a310e5a48fcbc783f107562ce45988b2b165a5d2459348a5914a2d545ad8b5715a22bfc1db86931acd22965c18b7b16e62d2414488a516092e0e91d8b4f0e6e2dda5bdc48d0d261e4c48988bb16f6113473a8b4b22d62bf2246cb4f16ee2c2c27e848d22d623242c84b81a44e2cec59e8acd15f60edc6b34b7b95f245ac5964ac587625d245a84a2daefe2c024d9c5691462675c58a448d889211345988b650d1212341f38934914b3a8c8b5482f8ba216ec2d185870b0a15d43958777105e19ac445817114c25a2477691e50702660c7268a711ad62f9a445d20f141520be546882f02e20e6483c482f951a473c1fa42358eee15d426e81770cd616ec42440598b4201642d48575315220bc0788234905f168402c85a90aea62a418084dd30265534b8c430182a2052c89a4235ac7e066c0a5914880b308d422a80590d521ee43d98301105e305c29f8b8a905f08d44458c0f183220bc606488b8d52115429f8b83170220bc5c6430180b21ee43d982350602313461d8c4f186220be4a68ae08603168402c8aaf07ce115482980a10f6608d433d830126962f8448388ff0c1220948b18e23056a090410986450e2a1dec60c922d18190c062d080590f661eec22a90530f721aa411a84dd182e317c631871b060222dc8b188a486031dec33d82370d0a10d44b1405980b20c044178c5b186e222c3d88c630e76335a445c235182e16f43de482f860208d43db89750f5e) (q (ReplayFast.packedGroup 6 0x253c49f8955129e01b43e387bc92c30e8412b8381194d25562c98b8b05b201a40338021003e4c8c4aa895ba9a228c48d9812b074125562c993230f6e2e2c027804d080a0eac4a7892b189601b416c8a591496293c4f786930e6664448d0891112f2461423b97131395253e5c5801f004205bc026804f12561e9c202493f80da0b645258a3f14b2269c52a49379d8a062475a492b97160134027893e8f57063c7df406d971601b20d8c1b123c101b6991806c85a316d49a9406d926e1ecc3d582d9009a013c24385b526a616645328a7b0f560b64026804f05a224ac17a83950756121c2da93530b32494c48887c1269601a4033806b00da297a495c92b05a20134027837f080924ae16882f505b2019c1c991511d3e16d483c42d185a21ecc3d5877d009a013c20283c912560e92168c7b305b201a4033804d009e01ac0368487080a16d41e48e9f12560b423d5c7b905b2008400f804d009e253c5028b8b12aa05b4601840531960e9449583c9126e16ac2d687aa92ab2e2c4a78021003e0134027816d090d253e034806703364c8c026804f080a0eac3dc8051009a1eec3d98ab7158657ac48c885d22f2278cbfb8997209a4c244de49478cde65624a2cfef03123dea3d5c7ab14a91e56344879492673ccc0c48ff69257088c16786ab26e51eae3d58a34924b1cecc6e48518e320b04428484189fa14f20ddc1bb2a3225f23d5c3ff154118de57390f685b301a4033819b10821eac49983c10c6e4c8c16c46378f5624cc17a8637044e4c8c1c947ab8c6e21043d589650f4e41e23d5d2b5128d18de4208021003e46e431b89611256256c49287ab1266210402989650792456c4a787390d3256544a34925908218dc4b0839b07820b664928067009a013c035882f05b20adc274492d80a2013c3a18367128924ae027804d090e210449587a712c924ae31b896112560e6449988410756529448891852726251a495c75100d2019c026804f00d601b4495836f06b646b2420c04d009e2e2c99184048c6f21044aa863712ca0edcce089110f8246144968933291a251a496d3231082255431b8965076e670448887c12a6e24b4033806903360134027806b2fee249417182c509d121060268841009e2e2c49fd323090d21065c59323108224dc4a74841809a013c20283ab0c6e259403480530042494c48891850f82210449f87bb12b6251c2dd85b50fc650c4a469a31025624ccbfb89249807014c026804f1bcd24de02980510d4a53ca420c5370c6e259402989470b624a4c49b867d271e16543e18e7b122e256c9298625129d18de31b87b312a918de3d8895b0e32651c4a787350c2601ac35c806d0c6e1a44338806700a201340278841105e0b8416080412b3a00743d0892d06ae2512420c7b112b61c64ca3894f0c262104492869100a2013435a9927056a3caa5cdc69f1cd5017eaa2805f0a592c1e39995af2bf12b9e7b0849b21f5128606384a095bf0adc56b4a07a16a30ca439c2c1105d1bc608c883e850f0b0414346e588aa21ca143c6710eea1a5c10d83ad050e1e0437286e915ce388405f884b11962344c5e844924550a1e10d86970eea241c47f882d1196467c14398bd0de202fc264981691ab1cbc503852290e71a3429247ad85da1a7228bc6a134351286cd385170d2a112c26584a087f71a7c0638ade8487088c167946b2a224aea062c4cb329649f412181fb07f603122a2d38f0b2a15122dbc5b71c39110e64a8d1b18de1eb45cd8443160e0594651891124865db46e18cad21ae31fa221ccaf0886346c63787ad31922e6a221ccad195e346c6378c950f660a2458385990886059423488ff180649bcc3a8a8319151eb646a82891c6e23541448e070f5a31fc68d8c6f192a487c65147ad91aa0a2464a87ad195e2c1c439920b1c0f1ee465647ad9c0e235414482370f5a0ea2703c8d50512381c71bc7b3195d381eadc8c95195a2c1c6dac5991d5d23567038db51c6e1ebc65688d511fe49bc71c9269180538e668d8c6f192a61d4bf78c8b02be2a0a71bce071a3631bc8be8caf1a3631bc651891910ba61946014e07846e32541d487af195e21cc16292309b6b32541629271192a32bc91888729acf212c48a94f89a37346c65687af195e4ad464a4d1b992a4ad465787b3051219c49258a209a23113c6874873a56a328c63747958d2619d416282170f2a21cc46b8fd29a1f05ac1ba83af11fe45dcd08884d0dce396a651d4772546300c50f8ca29a1b157c8828503326e4f822a5c54b019527c622c8025044a02c44f84d0b8e9e312cd1e8777083e4a12008c41f00221582683cd9d1a8e0edccd189111232461442e83d1058a2f6c1cd847719b6684c64a4c4b8e56312cb9185bf0b4608d47ad8d07002f140c395877712da13cc00b80b1073d341e3958f5b0d12140c3bb8d069a1307e40fe86be9a0f124c22c80169a0b03840728f2d2a223b1a625c777347a107c2d1872b046a312a41accf90b461cac11a93e107ce68f408c883518ab2d5c95a8b76906b1ddc6828b5b106a3152682c8431a074ad45a840178e9e3a0c00b4c4b8e9e312a67cc7b9091920d623b8b0b05ce1c741ad8375106932d658d92b516ad324620f840498eb1be404f4c5589e60e7a629c0970c3d312e281913c988f229c48a919695a70a5c569488b972a222a618c487083e) (ReplayFast.packedGroup 6 0x245448992fb1176168c281872b32863042199d9a3181616a4199992f162d0cce6058c1303ae305c28182350d2605d43998793122a231cc9283f30e9e15720ebc1750666304c0eb988f05f7186c60841d782ea0ccc6098719183216ac281857531760fcc17d8c3d162e075cc7d8c0a83af0ccc60981750e32306428182fb0b5615d4c5d83f30ea230f458b9547075656045be840f08121ab43a392850ef21a54543813706862fec112982b13f21824b9482f71b5e1d2c26581d718110cce0ba87b30a06304460d8907120a23fc46388bb22c605d460c83333346302a199c7190b5263ec58b874f0a350bee0ba835b092a2fea0bacc150f6e1ec460c817503aa305c3dd8c0b24d624443e08c132af220ba0bac7b1183205d46068c0f00b230243db8c17243e24020bac5a90f620f240ea8e930f6230640ea87270a0615e42488173325a0fcc1998e81162d03f62818727246605ca00bc461002e209cadc858f01fa1d3cd1e811fabea4a1207ec0fd0b4a05d44458461073603f42c787b7073a2e0c69a921d023e421a0bac39b02e103f6adc839b0b1e03f40b885a50f6e11841ce8017046e05d417d89ef0e661a4c95a89c118ce270c0b2957b19d2113c16382c906be39d42e985d1205243d481542fb8eee27bc17d8c6882eb110c68383b702ca174c2e89029205610b4ce089111232461442e8ced13fe27ec66383cf07a2113c26681f906b239d4a5140fd8736163c3db8461073a03f41d599c1023f0eac4888919230a21741e7811f27262bdc1ad8b1a823f2bfc1ad8b5681fb17442e98789073616942c787b71a6a118435c82370efa1ddc894912d225603f47d68bdd0e9a18bc241912e81fb05142cf88af11621fac3ed9715023e374c81180fd02ea3c221cec01708ae435c1ce87b70b1e267c40e8cdf193227946ce481d82e2209c3db881d0d7228cc51a8ca5195e184c3179030946b209c40e83af342627944268d5b0f8620147a581931b0204b48984a33962e33d4639861306b640c4add901a933f005c1ce90d70b4a05c43bb885b904e20d65ca8a0b023230c2413cc4b0b61115e00b8457073a3dcc3db90d719ea332c6398cdf103a1c741ad844f104e088c0f2953114fe1ac430484592f520eac8bc885710aa22ec92194010ead209e60c81d5123e216cc3c4457802e209c1b8839d1ee6326441a8171075e0dd44d0915b03ca29fc429840f08b2115c2d283cf07a20d5c15a9839238e155cc7a8b94906b321c603899f1931209e00b82ff313e0dc40b885a50e9a209c11a883533f2140c6258d6e906b16c441a4827802e16943a687771342456c53f840f08b2115c413483586e20f240ea9022873b1edc5a08b772b720e741cd8b0b10922c7c38e835b106a26845a78fdd16d928b61e49490940b314cb694017802e281250ecf992109005e00b87770ffe5d3402c40178eee56e41cd858f0f6e1ffc00b884995ea2c7c5bb97391615005eadc839b0eee1ffc40e877722de19ac0b883c912ea08d41f68017109217040ea8ffe903b059440e4a17945a110a508c15723925edc0759639324d283611a93c0940b2814506858f076e1edc2218a1118ca4ad463b4a118d160e6c1138c78941b28341cd9092941b28144f78a0d0f6e32ea506d2b50f6e3452502cb310f6e34bc2c78c8121260e6c4f28cbe93fb0cd445a49f98d5a60accdc94f28abb16a42ae43e582ce0f924fbc74f0fb927c60b198d1075e57ea4f7c3b7146527ae1d986f493cb0d6c1d7953f3425278e38c8f9e93bf1f04d0849d38b82606a4e5c7210cfa5d024dec609132f54c44174995885a10c48a149818cbe195c07785ae92fb089c1cd975092f3019c29149658756631a4add3af083e558a46ad8392bfd16d62da85c78b8e172c2e2894e80d301a42f8401f803e23522dbc01f0b6d255600f89f08c93007c324494f803e2b8200dc01f00351e3600f878c844b007c112440b803e102a4a6c01f1b7524fe00f8df88543007c150433f803e0cfa496c01f1c3524ae00f91d088bb007c22e43df803e0f7a434c01f15c5204e00f8a408cc7007c331432b803e0caa16ac01f05a91f1e00f979a8f8b007c4ca44e3803e138a3c3c01f143911ce00f87c488af007c50b43e3803e284216fc01f14190b6600f886885a3007c4fe41d3803e27e20d0c01f251905b600f89f682cf007c4f54083803e0f8a036c01f13c901ae00f89de80d3007c22b4067803e0b7a018c01f0061014e00f808280a3007c4fe8710809f1c643388787120a22ec48388cb118e17643488613130257a439a97f330be013c68486bd028e1124b9388d1102609d40d081d2809f1a44309924f2bb21af2026c1670ce2166402d88ff24de467c7b640218d2e3cba00fc92b00da01a4033805300a2008400f804d009e01ac5c5894f05a214dc3e385b50b7e16ec496816d080a4d4c1e482d91a6604ac23b82e308e616c216cc2d900a6013c0bd93b6925b24ac2da87c717160b6403480670042007c991895a8f8f24ac2dd892b0b6a0b444a78b8b05b2014c02787c7158639cc2cc8a7a8f8f1f1c4a7806d0f7a0b445c582d900a6008400f804d009e1a4c39d87931222245c92187c1100a05bc20283ab125a29cc0b28dc0925b0b64bb69537125a274a3e3c2d1129e01b416c8ab1155a253453442d1971624ac026804f0f8e4c8c16847c792aa)))) (q (q (ReplayFast.packedGroup 6 0x127e1db84a5093e1824162860b0afe0f4433ac69310aa214c3e09163343a4fea305c49f0c12118c25287b7167a520c5b4457f967e520c5b544a5894a20bc259d9a323fe5252252c4a5093e1824a9882c5076e668c48889190f8221743db84b316fe1c5c9fd8b630c162daa259c35707991296252849f876e19d416282d311ae458cce04463893e12cc30d87510b6a118a259c6b90f221d443de449f8e6619d416283b7176d118e24f8b1508c61e54593449f8e6619d416282370eee127c1ab835b16020bd41cc872d059a22d41d5841f23c62edc1a8874d0905127e3998675058a1a4c24f8b010e3a63acace882f094b1824259449f8e661a4c538857f0e5a1a240af83ab164e2edc90d860909062454465927d166e520c5a28c0116a1004624f87b70f5e1ee42da801116e6129456e867516ee0d6c5858837163e22045b2882f0c36146c34d48378f5e1edc3dc85b5094a2b745bb8b7316ca085c3ba877706b62c2c2798b4f05da0d5c33a82c50bae186c45f81af065220dc598884916da1d343cc8b5b12ea2d0434a844f2f19212634897f32aea236c1f3921512ea67cc5a04837842e0b14bc5884b042e4a945ad449f8f5e1edc3dc8b730b6a129456e82c50cea0044424849f106d004639582350eee1cc45c199f90a061f74625801090931edc3d78b770e362d92252c72b16ee2dcc849858f07361a2c252449f96ee2dcc4248b650c36127cace484996ee2dcc58f8849105e1a5cace88e78c362d92424cb5b16ee270c3ab837511dd127e34a8697093e2d0241bcb7716e668dc5b686912b391296585835b0e3a08d458f88490eea0b9c4e184a516da1764c2f873511ce23c427d883711e9129658f839f046a12943a699f931f6209c08f44a5aa62456c21c86b10e9a29fc11a877713424764c4f8941094a253cc04901a93871824a989a368d0705fc83e448193862d3c24087b3169112063418a0d1696270c5888b4d0ce254a44ff8905107222ec2404a0d93861ec45a7468393861ebc5a745a78b4e1aa426f845502ee1a0c4b149ff91fe4d2c5a249fb969a2d3c680890511fe20e445d89fb162212065a7848113fe2c8c57e49ff96860ebc5444481969e1d245a6871900025ce41ad82e7105e617c18483c7168e04648ad8481304243824fdcb4d1a021f0446c890511761c64338822730c60f0c2de8afd16660d6c34a985f168e5d7c4fcd85b105d27be4e1940b075627bc48a99c093df27bc4e18b450cde0e5c177877b11960d9c3a1917d03623d3c41749ef93862d14337940b07560e5c177879116962e0c57449c396224ad45a149c18f762dcc3db8b791a22139458f499f929e58fc24548af8e320d6c9a58be1120a0f9c41c88bb0a5a665c08c9830913b140c68695f500bd17262e4894c8dc31a1c2c385830b9a0b5437048158e6e2f4a3b9d76903891a6e46d85e68a4f1ac411683c103ca5ea2228c61b11390e0e2288453002908f680d817d1dfd0526518872b0eee08f45ee870702925baa11eca0d03a6052651887b70e561a6ca5687b933060524bd590f329662f520a4c96d295a05241db87b707a2459429341eb8d265d2a0a4ca310f7225b4a56872b0d360e0c0a4998305b622bc0f585c10ee507ae11a872b0d3652b44b68a31330617043db881506260ecc34b8215300e3bf442c8825105a232cc9082b9047e08f4cef988d260252542f38def014207ac217916f2f96356c69f856d21fd22be6cc8165145d1dce3b98bde902b31143b9c165202d0526cc1814887071cac34d87b9330652b416d896d146222bc4c58149905e205456e8b0b16b62dcc5b286970ee619d410a85d7124e4c6c0a4860b12862ddc2268b6d16820e0c598481587661a844e099c1087a245441287b7133e285c40a98eb16c1270635083b316922b5c5828b5f1eaa686a4cfcac706b62b624c5d7b3218a57d4b3584e8915f52b4cc1872b0d365eac51890f329661edc5ea469b87861a6a40ec029174e0fc23e4c50705fa148a3a5caff15a263ac5ab469b902605322d2d8032f6d081e11396512ed2081c0e2457f8b6a28c22aec61b058a19bc45f81af2b520d5c1e68859119660b4bc5454988aa262a28dc39905de289a266c1651b85115e9218dc2881f2bdc3d68b1086bf51bc3d8840f06be33442a28cda881f1ec43d78cf30f5e0d7c58e87b319de103c66484cb3036274c2df8171030a4012207c7af163a16b40b88cdd030a171c1cec597205d0d7ec0d87190f661ad43cf85ad0b56103c667839d19820d7c483440f8b5a1e7c3d787b30d6a4e7c6618cd9081e0d7c48394b4881f33742cd8b12873b1f24588435f8ce6232c1378e87307d0cce34d857f0426316217dc5493215075e90b95ea82eb075c609833302ea075c60987b9182e57ac48887c102ea306c60841d785f605d40eb8c0d0e6e20bc1af8c192bd6335c4888b7d0f82163cabc8c1686bf0d7c3d78c1686bf20bc0eb8c0d02ea1c64d0888ff24de303c1acc1650b322a0a17dcbfb05f63064607835918261ebc60b817503ae303427e87730e6e54dc483890525f63fa21acc2fb06671ecc60c42fb981e0ccc60b87b905f50cce0eb8c0d02ea2fec38e8737273a302402c99db2b8619dc60842fb82ea2fec1ad871d18260bec45941d783ae305c19987af18310cce19981d70f72305a199c17518261ccc0eb8c170666) (q (ReplayFast.packedGroup 6 0x6748c380d701b21cbc18a807b005214e49e990988a7314e4b2d454b8caa193c1908403075104ce0fc813f008e1fd44d18edc800719d42ef8521218a07e471685c91c76107c7ea813f020603bc9c880d304e60a8c01490490a96429c00190991d620ac429b85eb0fee04ca001c99127a6000c40c454b8cea16e485644ad8cea172471d84af083e19543278e9f095a1dd42d485d50a9612fa256c675095a12e485644ad8cea12bc85d85c91c76107c7ea84ad2142202424c86550c9e12fc84c87070a7616ec8534707884219d42e48e3b083e3f5409f81031d3e177c0b28edd1ad228ec072914520920a8c3838c2f2e9a4aba256c675095a42b2404c6750b5a42b23bac4ab231d067613982a3033a4122257c4af0cea38ec74f85df0b92347c3ba87a18f4e17543d080ca8eeb19d45468675095e177c2e48e3b083e3a7c3ba880906a20a8c8c387dd0a0616c2404c6ff0e260c544138a368eeb1d3c2d844af8cea38ec74f85df095e1c8e25385d50f4e1bec30f837f079112be2dd86752159129e257897f1302129a18fc16502c6336205cc1530636080c05c831f15c91c1e0fa81f92076238486245df8b9218ac2e48e3b083e177a360ca471ad519d631585c88c5b058c5224621a3d220c22f3cf8502f23b0a2e4c3a10b8229322d1d02f0b820e822bcc0790c59144618d84f9b0121d0c5fc44e182965532250c145006a10b4730449d8c421382248c46110d911be4da967c887f1ae427c405f8a06017a18bc43f116a0c5c10587432d49112e7d68f8b03163e1a208c707062a2b921ddc28713410c9e3a08503107e1c44afa426f8e4e1dec3a08503110a15e441f93e10f921c4417895f5277e0fbc03e84110c66622a0ebc1d7346108fe11f956b0bcd035634a87190ce20354473826e81ab1a5433883270c12184c30d8b5d2a52241c43d80d4864f1a54142c7190ce209be40486bc81ab113cc6083f30939022e339808b064e1a541dd827501aa09bc1428b7716b61c642ca9a231436241c44e8b6c850b49345ab988f0c362d42137c6950ce62de45ba873331fe245446586bd0c2619d45b540d58b6a0a141dd827504de2de4045846101aa112c3a08b7b2509112e1f38b4f16b611c4903938e81ab16141dd827504de2de439393e101a90a161378275064e16c44e08b5a84df1614393832701160a143a085b5107e112c2df85c10d36245413785c31c66107a225c285092211842c28727054a4f82137c7410b0a1c9c22586950ce621ec465826f093a652c32d83f30c1212449118519333d0a161dd8327011611bc5a69379337a24545b588cb0e7e09bc358828488df0c9c0458743249a2d0c9269379337a24545a988cb0a22182434a844b10f612741f993ef050b669c41742758f6211bc1dd8b75050a0c9c0458275105e16ac5a585a310ee490c25045a388961a5424e83f307fe456c5b4427584ea16ac5a542758ede112c34a86730b462da446783ff093a21e443a921511ae484c13a86c08b471d14356826f114e12869c78b5688df0a141dd83270116128441785c90896168c5b5846f0b562d322d1c6b508961d1413788a70b562d645a699f10b451726045832708961a5433985ab22da241c47f887b119649bc24e86bd07e6182430998c1168e4e3c5a945a3943e0d7a250c4a1064d0a161dd832701160a142e48b750e6a168c1f983ff169a15d469645c981160c9c1dd82850b92128457845c98f221a5433986130e6a1c642d1983f07e60ffc46d88bb1f9a15a4b778d2d13f62b3a2d1c6730c26493cbdf983e850b0a14adb8b6916d61c644d087230b2a2d4a142c5a313421a541428b6910a22daa142c7450d5a551c1d582c104361dd422586950ce649f414288d9109663a22d1cb1d16360d7c38c882f0e46165458944a5893e2b621ddc72b0b461edc193808b077600443be86950ce6127c34d8ad9122a35544658b1b334e1af4304899716d21ce4aca84a487770c9c2258695011619cc2e480110d360eec48a882f11961af43048613106e163c86d9531160520de34d89151196127c33a8ad48b930c9c04580110d2a19cc24f869b122a232ccd3927d0d7a20bc15a86090c261724564823915a917266aa99e48b874f848fb92228997170c2e4446395a2127c5ad4327864e2cfc47a84cb1682118c2658327167e2d042c788f115f5132e1938b3f0f220042193c327167a132c41b8b4110921a5c4d0d81b105d21261938b3d1092022c1938b3d0ce61af446c87c122d922764658674906f2124c474327864e15f43d88b41099611844a08afb0e5e140c24885b522710c9e3d88b410d260c9c59944cb966a1b8c5a084cb0b562cca265d39d0e3e2cda045c89d0996022c5a088370f62268244ec4cb166a132c44e8b3311fe49bc9c78836913b132c0458b41106e11843a385ab0aea2cd42ca85c728de140c44e882f0e2248924d0cb3d0e32688c59a49418f2a54da045c4cb106e19cc34d89110f82022c3c2483789962cfc41b88f58f6e2cf241bc4cb167e20dc57d801111e31ccc34d89131176665c424c61b166d20de2658b3f0022132c59f858f08c7118c5664327864e2cd23cac8ff22c61a6e1db99c08ceb1af4c5e89bc8c171e4469a457f8b0a1ca2252cb570f6e2d6224fc49f0d261e441db89b310a619d48b1921b34362e0c3db8b4c893f0edc24f82c51bb5) (ReplayFast.packedGroup 6 0xfb41f3895330221aa422a8ad90e661a143bd89850a4a1be429c882f04620b4421a80790d4200c43c98e2305fa245430486350bfa4bec29193d50e5619dc56d42298d3e2b643dc8adb1c1a562a109c67b1ccd02c61098b5b01621ebc5ac40b181622d541148b5715a209bc162845116a109be0588b5504262d6c34b8695105e67bc59a42698e4e1d0419385c2845302c45aa87b108c5084e0588b55093e2b42058cad10b421a14109981101422d443d98b5b01622d5c3da8b590e3e4fecab988ff105e458c8cf8549341a2c4a058c75115a2084c2d08b510cf61a1411480b116261d2c2a4882e81632d443428229162629c4058958b16b108a638d945b07622d646b395b925f6169a109c2130f722d62109cad10cfe2cd43d98b5b0d3e1eecac58b56837f13cc03940b18ef61a4c35086990d3e2d544178b53166a1a14cb640758e5e3d6c346872f280601d41148225024e24aa03ac68d280609a413681bf016202cc033878680e7084c03987b9160a022c1378af880e701cc57b807516162c244ec88ff0bb109be03a8603161501ce039844304de1edc584426f85ea09bc5828075161601cc221877b110a2bf4c8589110f821a8a137c41b00e709bc14f882f04262bec03a8b0b0e6663fc48a8911118e1f043688b090efe2c143559a31158e0b3ccbe8609047201cc4fa8b028eff084c57d807516161ccc3688b090e3263fc3a3c9df12211b46368896d15f91b4657f807516161ccc1098afb31fe2444921829f105e113cc378aea84df01d45858aff04262bec57c808b160a493413746a391d62c0214fc21315f601d458583b5053e2c2493589110f8217669a58b00853f01d4585821315f60a7c2c9998309662b1a14fc07516160ed41098afb15fe311c935882d1222490cd00815f12fa5254563426f8f722c22109c5b500ea2c2c1098b05053e2bdc1378b09093e2b1c34582270f6e0e6c6aa8b0108861bfc4b2948484df084c582807516161a4c33886d104de1a8c57e426f95fe1b442ec859515f21df414f8af7042601d413787bc8da31c7c580460b864e05ca2ecc213160a01d4585879532310a7e57f8075256a2c2a109c60b0eee2c2410985d915f1084e557860b0eee084c14f882f059e1b4214fc60b0ef62bdc3bb8b0900ea0a7c58546d187ce137c58486a92e1e18245f08b008c17084c354807516161ee458485d915f2115447d85f115ee20bc14fc29f0cee2c022ecc41b15fe01d458587330da1084e109841b8f76110a109c7b916121c6403a8b0b158e139c3dc8b090c162c0c34c85d90cfe2bfc20d8af90b2a688c9ce877f120e2bf41d584410b5215d4109821700be253c57b99810721106e34297930836254a305c7bb0886182c48887c13461182e03a8b0b31f62bf491694a50d4220bc57f807516161eec221939f15f211544c2860a8c07127c00b8ac6829b551429682a50c0501d603a87b1088501d603a87b3160901d63d78b090b6a1d440a6874715fa01d42d68aff273e2be4428910880eb1ebc58487910ea22bec57f8d1115ee01d458047478e8e1ebc3d887b30b56047c2da8b09160a15d40a6852d10a328f4580414d8886186c5804075829a2c2c2218075120e231c428414d961620bc0a686ad10da236492182f50786497400885ab0b5a629c57e8afb15fe057cbfa486d8cde110c30d98be829b19bc221861b1616053446d98be829b2c0c38d92151176416cc3340758cde2c2c22186b522fa52b403a81e12a522c243c5878918fa020c0a6485180ea072c0f298671605212e16098e090932cbc0458b70908b50ec57548378c0e5d54302428d851a0b6a387d7c9046a1c3a418c4af19b60ebc10b980511b9206e10b89f0903320bc4398ade90131cbc19782cc8fef1b5414647f581ae1aa42d7427f897a09fc2544317862e0b323e4c68d1409149e2ce85268f43296c5034775884e479a25ed09504ad10d636a8434849f12f4127470780062632208c6ff08211bf638d92d48dbf208c63a46cf875e50aa324c74d0c910c060ac83008a631664298467581ce4232333c77b18f505560aa88448847108c4ca46618cce260232ac77b0f91177e3bb887c8af7140c2bd42f985f200ac0868f568bbb1cf47b445c78cd23aa2222c73f088916e61e08fc4815b4b34056454b808a380a2a3c6611371093e07685dc81eb093c07a4539a80a1b7a284c6fd0e161c4c382850312d20d3a1a6c6f7069912be0b29602862b1a343bc8dcb0cd616b42e39812837738ec2e08ea68007000cb46966b0d1a06ec18a825104b259144319511055612bc28485c1251e1b3c0f294e48a13000c71d866a895f000ca8885a9000619acb3588632c8a1c04b4680e91bbe1a3425785090ba238ea257c0030cd6138471d431580060c5427084ad9c4a19aa18ac1bb000659ac335964510c63894508870c8377000c18a83ab2cd608dc335964517861dec3bc8273054638c40c28e5d1d12392c1d18e4f05fe262499c81ba862b000c707866a826715d468640038b9218ac001900882170a4c97a40038b92177c33a8e9f1c76000c18d93bf004a042c0848a471ad60cbc068872b23d5000e33a90bb1c763a7c2ef85c9095e12b429090c5000642843d08133019606742a390ac833b16c454641339c7607e42908e2d083e3f5402390a70baa10b43c581330a9640ec01b87d11036))) (q (ReplayFast.packedGroup 6 0x5e5a00ec82f1032114400e474b87860bbc1ca94ab0e5e1de43a585bd28191d2e7a384050a321d7a3a3cf6503123f8a384c1650b3240221edc3db184111ee23d8818877733ec0458b3f0b2a2c82147c819138e257a08dc11b051e2de45ac92b516390a3e08d8b59165e113458e936d0ef21ecc3d88b71109200ec45485ad02e205ac147882f0d2e086cb9c807309e61204cf88e1124190a3e3d999ef1091046e1dd8595161a0a3c3d987b1023600eca94837511fd0a3e1dd8595051e2cc21ddcb25162619f41d783bb16b61c243dd803b2a5223fc8b194a48e132d6c5aa869b12221c1e3e0934b16a10eee3d98b55011616b435983ba8def10b4b8f420d841a0b822a1c54313ed1b463978bb883631d743b481b08d8f1824a9898c28d7f1f64b4b408b964a022c5aa46a38d6e1b7a333c63f144116262cc8a20869b1d143bc83c722b60794a9898371b920d34c1785892d8d18d63938a470e862a143b645fd8d8e1b3429245dd827a17f22cfc5bf0b3d138e3bd937101de22ac3fa42338ef611cc119803084230844384436386c60d9402943e38c3637da1e9c79107aa0f4c1f18357079e214c8b195f90f2233e21f1c79107aa0f8a1e9c79107aa138c399875106ae17748be882f28f6246442e83d3056e0b04c0482b50c6a20642c78b708c6b1ee456d82271ce263f22eec4e302ae1ccc3a883571c8a0f3c417885322c66024aa695f924a60e645b88b6b03ca4c22271c79106ae0f54a7f43e386ae1ccc1e794ff1c8a215c5b1882f11761c6ca71875731022daa1eac3b70c6a34d4271836716ee0eac1ab8881301652b41f18b7915ba5b8c38c93fb121621741ea82b5058a68d45b944e3875601cc69a877b05ea18d41db98090e8656ec0088a470f760f8ca9884e516f213ec5b98b4116da2d3c39085dd34210f8e0ab86b72f6e4724075921885bf0b7c27183e316e6022c5984635876620ba2fec047006a397a2fac57b01f1170e34594d10736081a14bd57127a908f628185ee81fb055c07e41038206174c2e08f0c820708f40c581030312011c2e5815f02ae05440ac807d0b823afc5268f111dfe3ad478482291dee07e40739670847b052c2e08ec484534bdca6d963b052e1a1c4b3417f98c6031c6ae40f98bea17042e585d1033603e407580db2f9215e416c80fd2f6e08f42e182291d6a05fc78e45c39f6e05fc7864229808a433477c81f9142a29341148ebf1e2200d421684f92bee509429b90cf292e063c7624229808a433477c81f9149a48fc50a803302fe11ac7dc822909323ecc8dd8412847b17d42e085d1033603e407580db2f9215e416c80fd2f6e6604afa812b0c0617f42e1823c8bfb3ad40be8f308b8700b42e18ef703f209bc2fe45c3800e00cc0be9017205607e40a3842d2bee14dc2e14603a05205f478645fd8b863b140c48ec88b87001c019817d08d640ac7df89ab028e10b42e145f58b82172c0cd80eb2f9215e416c80fd2f6e444c2fa99812bea38d22fac5c10b9644045269121284a0f2c86745e7a5420f222ecd25d135e1daa2e1d7cb2d62409a2d1c5f521d113e68908fab02fe3c121b7d74f0f8d03f62e585c101fa5f242bc82d9149a13e40d98e8c864f1c1c2d181890bcd03f62bc836f01fa066c07c97c905b25edc2e1974f247e15e4be485cb0f6e0ea40e283268b8715e41b799810ed2172c29640fd82e25edc2bc836f2f920b640cd876701f911ee9c38599179503f68be80f90b860cd419b99810f761d0cbe485d90b82172c3b48483247e2a7c07e96c108f61e842faceef02fe3e8207ec9d501f917668be80eb01f2170c19a833713aa1eec3a197c90b821da4241923f01fa5b04260847b0f42271469c45c382e257048c4823310d1169e1139751044e120cb4e975d01e2066c0ac8e712d1258a41c485a706a21bdc38295e28b4f25c419691bc8907169c2c284828b4f17642e1826709060d9c2d345d98b3e253a2e1c59f129e089c2da859f09061944476850d0ef6170cbfb8971131e0c3cbe4923f02e613141f88413167211ec1e245c384ce169e2bc87728b3f174c83c4523ad1614b20f7c1f903de434a241d735044e63f433387bc88a3120cb13828888371c9c291850f0ed90e46c5b907486d331846228c2518724e7c63143278eca183c1f842fd87fe2e0214fd0ab213a2aec7ec426f804a00ac3a783688497530404a974f020e24aa114cfb71f4a3ea475f8fb914ae10b40fc80332f9503561148add01aa1ecc56b40d584522b742d087af15b6035456687b10b5a442456c83e715260e3a06ac26f04522b7424c824b0e8a0352125c24b139103561148add04de00041c787af15b60a7c06a87b115b1035630d80b1089e08a456e85a10efa035468788af09922b24039871105a21e9c1c888c1147a122a14fc0b104522b741378001071e126435c85a10f621ebc56c8adb0c3622bc06a89c900e61324397894f1eb65f242fa426f84522b742d085030aea1ebc1c787b115b62b6430d88af092a01ca114c26f15b60e3c38f822915ae1d1c34d426f871e09bc38d87b715b109be2d080b104522b5c11a8313071e1cac3be86931242248c23087b715b26444421861b33ae22cc48a83e7028e10a446593e10d7a1afc6848acf01ce594cbe588b10b3e6652114c38f0f762b641148ac928b61ee456d42298b4208a45668aaf07de) (q (ReplayFast.packedGroup 6 0x5fe44f284f31951022e3d987af011630dccd78d7a8117004c0b881630f5e60343d985b50116026c10d9815270e356469e82c1062a2a74694409b9856310c02c839d1845022e009817102c61ecc2da87af0f62222c42385d32f9215e4bf18c5b2052405c35d8639206101460108019075e0142010c0190e92004c3d987af0f6200846798cef011605d41e3981b304216ac6648cd3030a33742278aeb114e231cc98834d162d022e00c80130f5e00843d98cef0b6a1de413983b3058201440b88185011613cc2bd83a301f23ff2045c171030a222cbf1901680a3004c3d785c10f4e05c40c28ffe8043006400985b50f62014404580010e9200840ba835f078e274cc1081710e12333465b8cc319b6278c58b893d2eae0fb453e408b8032004c3d985b502e20c7ccd08cd880a3006400987b30f5e1de42d5805109e615ec1d180f902e20c7c7fe4051802616acc0d817500321ec4010c67108d261942cc88550f823e3200cc74900261ecc3d787b10ef2006429b85ab303620bc1d98021163a2c6c58c9737081d008600c85ab303620bc1d987b30f5e1ec43bc802100a2203c0df405189e601ccb9f803d8cee2d7a010cb7516e213ccb9c80728033004c3d987af0f621204010803d00322dd45b88b593032184c4498051167d00660098021007a05c41d784810f661ebc3d8808b092a13ec04d83c7105e086c00c816b114a480447f863d269666ec5b0409b875e1d24c1081110396026c6e788a5167a2cec47f8d0081372d5c5aa89e31669022e1d78749074601cc45e88c3011620bc1e3901d02d62d5c5aa993130422cd2045c72105ce1cf43088018807b1ebc3d987b100261204010803d16e22dac5ac981909fa014459f9a29105e0d34c0d4051802605c43d985b50f5e16b4c0d902f105e046c160831524f100f61d7803d0b5a1accc0d882f04360a1c1448b5502d613f4cdd804f8c7a480201ec03d05122cec38c8b55075e229427e98cd11fe658201ec03d04ea2c84688808a807b00f438c8b3d1a222d5a01ec671075e16ccd08882f120e23fc1e388cb114a2cd40588b530d2a1bba010c01309021d243d985b50f5e1ec458e8b1b1632048438c800100422c5c356803d161e09d45868f5b2eae20dc41781cb018e0ecc160828313be20aa01ec0130f5e2c743d88b1b0e321ecc58c85ad30362c4c0ba939d05822c3418a83a524ed008600987af163a1ec458d87190ede24c43d98b19125e1a444f18613161e57142d686b31592013c18a811a80332d540108b5680271ebc2da83c300260d5c01e8da305ea1ecc3d880512a8e16ec04d98a7292e48fc03f801927cd026e3bc8da3083e16f43a4872f139e01fc124852c80a31ebc1e1801306ae00f43b58da30e921de404d87a300a201bc35a883a80a30bd4c53810d00a253048d393bd26ea018c1d4409b8f5e0f0c0098357007a1dac6d1874930365f9c028d49700fa47ba01ec76b1b461de4c3a85ab026e107cbd3954724ba5f9cbd1951d0bb220ec3278dd7040209ac2f0401d9dce3af43d58f308027007417783c300261704aa387790e9212544e997e7007a3d5c01391c0807b0bbc34e8e46803b004c2e087b30f5e1ec44e9925d2fce5e8c327857930125f8c1d485d91b461dac6eb81aa8027004c00e906a802716fc2dd803d003a0f0c2da80510b5641a479b906520be419c070818f085a3f1ca4b968b00fe04ec7c78dd7217e3b442358bb30086004c831906107b20062028c03d003a0f0c3af403d803a0f0c028809b0b5a16ac46993b30079026e04d97e680a3606ca569875003a16b48d193a6807b46c482f401d803a1ec46b582f50b7a00f406b93a7295500f600e87af05ea0f0cc53801d0f621ecc0289299078600f43d192190b5616ec2de82f50e9235acb0f8b6f0a6a276c1018153024647bc124d3ed27cd048e2da852c80a300f43d185ab0b7e16ec3d987b1003a16f417a87491ad6587c1e185b50ef2089cb9a83952cea48fc9d38b6f0a6a104c4ed8ab503960144a5788b93316018c50f8df32e0a4f0c2308123194e37746f6412384920a240918ca716cd048e0918b551676373c5a44123921a3e5464e86150c321c92028c5ab0f62587c3d985bd05ea0f0c1138395247e104c3a485351ad64e9cbd388ad27ce5f1201ec01d00a21ec41e191590cbe193caa3981b2fce0bd43a482f91ad6587c0b7974f011e3d5cc57960f0079014600e97a30f5e0ea200ec0510e96007404dd81b0b7a4eca037c2ef0135007602883190e960bbc1e187b30b6a1ebc3bc806f003a026e20f8328803b0f0caa3940b0f6616d43d8877916de0cecc0d97a30a860b6c18d894f1bae46d41fa801c80df606ca05847a80a30c643a582ef0786502c39782ff0f6616d43d787b10ef216ec2df85ad0f3e16ac3d186eb00a247cc91f816f29820214047874508f6026c159820105c601ec209840d024659d43cc848b00de0eea091c07b04e6307c2f08ab5194e287c9e186c50d8667dc78a81230fce1fb43f984c72a463cfa361cf711e9a3dac3618f168d8b307c3b28f9302461f9c3f086c48ecb063c7c08ded1f9e1b0c7e04745883e2dbc2f0447b85b6103423d87d280a31e7c02843198786502c3d987b106321ab43a299fa86330f0c35a883b06321e7c2d581110e210c6641d97e523e60c643b546b58786502c3d9822d0d6a) (ReplayFast.packedGroup 6 0x1ac48ad85050a0e10e4bab86df012106e605e858f031e2f5a0d5c0bd0b1e063c3bb86090c2654c456a84f3179a29bc5eb40bd835602f43dc94b3037d02f60d587890b6a02f41db81b8834b182430981a483731c741ad8d8b123a0b0430486130c82069205ec1b90f7202f20dcc1ab073d067e1c783130e36186c18583b72bf2559caaf97491236245448882c9058e0d6c97d9185171e25ac2f287d11022237c0dc819f06e506ae3c4818f0f7216d46aa83b703560e3c101d5f91232217448988bb122a231c97d87330e3619bc30d95672abe5d241fb99970bca0ad4164842d1016384c11c9867172d06aea598b98831f08dc39987b9031e080c0d58fdf043e08acad684f5187d08ae35089dd0d3e30a4c7d89291865087e1018567105d06ae0d582030e6613d40ba42038356063c39987b90eee080c1db822b04923314cd1891512262464463888f10ba0f3c1ab84f3199e087c58b87b923260ffc3a9884119b109260c787b9003108ae0c787b90032080c3bb84f30356063c3dc86b7076e080c3998777199e52944898911122e24644479243100a217458c83cf06ae087c18f8195017e33646e18cb912ea53946d4421f85da2a1c8ad983909f63d62101c2030356063c3dc83b7037e494c1ad9332840706ac0c787b9037e00643998b172a621824ccb867911dd06fe00c8c6c8357063c3dc85b50f6e06ac0df8881143e52cc65041bf840626a410182370e6663ac35081be84070bd411b873314e20e64396864f0cda1a241d58203294a24544ac88250c12086c6928c51315a2d9a10dc74d0c0a67ec4fe4203846e31246d0917f0e9a072ccfd86070c0a5e24ad441ab85ea063c11b87330f7216d43db85eb0d3206ac16d820314e20e64396866d0d120eac90d89130436245441285eb0c5e087c51c837b315a347210fd0ed12b20adc624421b96be114428d4203846e1a6439994b3037f43ccabd41ab8d321ccc3dc87b7110206ac64d835b076e440a0d5d4ad045a0f040d582b50bd618bc1db9a1f03960aa4bde80eb211106ae34c87332af50696cf2817482230bb4543915b03ca1594088418f8e66335a010c74f004268f20c1c7b90b6a00043db902b205a24d42df85b10c5e0f9c6f485de82ef152416d405b80b6249c66d41238ef60bd41c986570cbe19a42d784c4824300043de40c5a766000a058c59902ca4e6c54140afa7663cec1c08f3880b70ebcabf404d80e602c40b285b5000201340579983196237ac338805b11fe242493787fd150606043788c8c809b0004039816518e605c41d7804d1962005c6408597114240243fc80f9030605440a580a1064d02f605892b50d2602c4039816500020edcbc88911122e2464921880510ba5db42668193025a02f4638801718c902f62da8001015e1edcc3c83cf180a0d5c6fa40b18b6a000464c8c930d36244405e87c118d202bc3db80b1192d02f61b8807302c6000464c83b7192624544888917123221ec46591850f82201442e99cf0d9e63bc8bb83d10c7e087c17282eb17fe325c15a87b7002e110c63b83f70d161ddc64c83b713a22734685872b191203140ca8c83017e5d6435b9927238a1b7c0f0897881634d2c64740af8f7a005c2e1409b8baa14bc3f185b081271e0c3c286e70dd218fc05783788117494ccd18d8f31f6351200cc0010ea21ef43bb8019347a13cc3a780219896047a00cc0010ea21ef439585b5075e00640108b730c8201ca010c00113ca32ac95a8c92803300043a887bd0b1e16d41d782350eee0dc40b8809b02c60064adc8689004216fc2e085b1145a3ffc0bb897508aa1adc39184890a8e36a414e8e8b08dd00860b183af0ea20dc441a902b20465f242bc83c90c7240c436387532a7e237200cc0010f7a163c04d816306e205c43bb85b50032046420f8021011617042e997b9205e180c8108ec9202e0c84235900f04762eea045c00106e21ef43bb858f0032046420f8021013605c411a85b50126222c0ce85bf0115026e1b8848c81270dc41d783c905b64144bd592b51795022e093872b0d6e027c045807b01020b8c67f8093257212e41158030812712643bb841f22b6024c317844681271074040807b024e04a40d083eb00625de40d28321063a369cc6590731cfe2a94049408b813e1adc24c812702521ddc20f82ed0e56024404580cd00a60d8c0f481dd1c560d4473f8da715a61bec5df8cff0f160c5cc659073173a024e4a892f281234ae402780310e9a68acbbc408b8d6e24b441e977906421e3a027d2b9082d00860b8866b2e4a532cbed80bb017a30c420280290126024403d85b107921adcb8b85e7082d006600083af0b6a08d492f85050a5a0dc40b883f1054a1c3cb10958f00f6253c05e85b10742628c5958b7315ae2d5416b8b66802705ac45288ff2a5218fc02740018026006401080010b821e9c0b8816300a30ebc7ff400180a2006401087b30f620ebc000821b302a63bc16092b10512242c38c8c1b10de361a000c7b300320084028981b02c60ebc00981710b6a1ec43bc808b0ce20134620871913ca54a49f58bff120e242c17284f325f6217400083cf06ae026c2cd8c1d187655bc30d888b07ce24ec2e9899e8137058c817408b875e0a24c4487190b32199c4374051804200643d987af0f621de4028981b0116026c62f84f313ca301204dd8150582))))) (q (q (q (ReplayFast.packedGroup 6 0x244052995d002e013465f80230022000402c85b51c6205c466f85970179013600080230022008402c805b012202943dc89e5009902965d789e5173d024639582350046004402d805900421ee42da80010f6e1ddc2c78999175e26740b183af09e62f4c39b8313071e186c0a48bc10d1202945ef81712f560b2416388a50306024446b856d0ad62fbc4a388932f950526000858f00b6008c0088059175e058c2da8bdf02e2165c80f80bda012170486840a5875e60541e88b8d10b2024446597f317dd016e16282370046004402c80210f7200043db818f19c6186c718817100b65f242bc97b90c72406202dcff9201a3a2cbda4059804602f41cc839b00421ee4000805917ea32ac1ad8dad2ada36e450f89eb18b901660a487770f72008c0108011017a1e243c5839b073208d4052805b058a15248b780590142601c41082b882931ddc3dc80230042004405e87890f160e6c1cc8235014a000402d82c50b6a05dc0a4885b2bea459c8e7810702de18c404a87d2829366040a441778eee1ee40118021002202f43c4878b07360e6411a80a50002016c16285b50a5e68f42d881770ba60524bd691c082ef06e41fa405b8b6a00045ef816517be2e7c38e835b06260e3c02d8549178e113c0bb83e727c214b45df85b10caa2f749df906a82ef186cab78297116e1bb49378590814b008c00880bd07361ee400080a517ea34ac3148d98814b008c00880bd07320e6c01087b90b6a00043db8177058a42f4cbf80a5034a165c0d48c9f06b6067c76892991d9d06a64938c98834b3b74bdc8ef482ef008c00880bd073200041cd82350f1200843dc85b50f6e0e3c5cf861b06b6016c5ef82f5045a2e7c5e081650b2e06948bc83ab072a287c0bb862f215d069642b88551176490cccb86ed2fc102f601180110f7216d400095b9034a163c05e8bc12fa62f7c2cb917d05b6413c2e09100817b0004011802100221ee42da80bd2b7206942c7872d07560c4c10782c50352348c0528d6083530b1417787770c36157445f81af2b520d5c1e688570a361cc439b869d0789069601180110f6e56e43dc85b5004208d417a99830e565baccbb817704ae47348e7982f072241720bbd9810e1d02f63dc85b5004600440108001330656e45fa8d2b014a02f4655836b06b6288c0d495f132ee3bea05ec02300221ee400085b533062fd4adc8d2b014a083c78185971b31016e38d8bf52f562e34425869707ce0f8c9f0881480431ee43db82890002008c2da872b004235545fb82c5046a1ddc00880bd00b61e2c0d2966b32fe06dc0dc81771182459c53096db13d21f4c03b93dc82ef1cac6aa898b02ee209a0dcd66b0baa5f0c122898b051a3d1a0dbc5b50e5600846aa81a52dba05220d2c7b700021ee42da80230e5600846aa8011051202f402d878b17ee0b140d28d2f036e1704bdc80f902a23be20dbc28900022fdc16285b5036e262c254810720b216fc1b741b7888600045fb828905b636c4be08a1f1b790696144800117ee0b142da80a5033e3b742cb8d9c833f1704bdc8ef680b72fdc14482c52b7234bccbf805a817b1cac6aa8bf705120b141cc8a312b724794697805b814a457cbdc8eee8043008c3db80011b3a1edc011800119ea1ee414483af0b6a016c5fb8477009a00446768017109a34bc3e187030042360202dc7b90f6e0a24011818f0021008e1db87b90f6e008c144805b058a07aa02dc19f00b61e2c05e87b90f6e008c1448693175a2b640d28bc5036e5d345c441b78a922ef45ed9791233a13320d2c3b733465d3448a891712322e24463880510ba52b41e082f5143e0f441e7815f17da0ad41ab8195032602fc09682a9069e072c3a7921317a1067e1d887b90f6e008c1448693033e069410b950f07a1069605e80230f6e4ad45ed419fa56a02f43dc87b700460a241628bda80b71edc01187b9051202f425280bd0f721edc01182890eee016c221872f2e46067c5ed8d15058a335c41887310e760bbc34e8d6480b71ee405e87b700460a2417f95b9033e36245ed8d1500b606dcbb481c71445067e1db86932f222464c4e885d0b2e17a41e8418f858a206a05ec0010f721edc0118289002e16d423b84430d26424c1cd80bd095e063c66d82e71e3d063ebc892b51222115c65d40bda1260e6c3db8cb5004716d4011995d017a1ee42da8023031e1ccc3db838f033e2eac0d28b8728f6244ca598b9914e21cb4177864f0cda289c304821b318506968be8baa833f1ee400c80bd8b6a008ccae818f071e02f41db8203033d02f6011818f071e0c4c39982ed1d426442011c18f0b6a1e2c05e858f14e2008c5d287b90b6a1e2c05e8a71031e163c0118bab15925d340d281753222245c40289112486245446383b70f121ccc3db8777099a05940b88ba1032608d4279809117462c5c1c78d4d0305008e3dc8019017a1ee42c780230d261ccc95a8bcb2af5008e05e858f031e008c0d5d2b515a1008e0d583b12bf2246442e8911230a245446386930f7216d43c580bd0b1e1e240c787330f6e1ddc11a84f3012206e44bb8973179a3f6ca15957b0dd20b2416383f700462c1a0dcc5b50f1602f453883b12bf2245c4028911230a2454463858f031e1ccc53781b91fb60ff41fc8a6f0d260ec4316897b285655ec1bb819305d20b241638221256d02462799531150e) (q (ReplayFast.packedGroup 6 0x3a7ca888f38833f007c00a85bf0b8216ac2d480bf033e101423e849b1bc2153c54c801107921dec1be89f7036e16640bf8c052966221462f41b7988a2ffca5988851881067e008801f002a16fc2e0801b0aae067c20f877b02ea058c704849b1c15067e05f8261093644fc9ad401f802200542df85c10b5616a400d80c503763d1400f93531dc6155c20f8261033e126c84c419f8022309c6158c2d02ca09ea00fc011003617042d480c51e8a06ec00a85bf0b56057c0b8801f0aae107c6eb8d171f2a185424d8c27185630b42ed8bfc803f00440b8801b0b8216a40628196802b00442e085a900360054062801f1e89065e5c8840c81af107c0e3401f802216a400d8015018a17042d580c7003e057c0b1816526a6352c6a48cc328ee345c4889a211905007e00880c1008a16a400d8015018a16fc2e085bb0a6e140c00f84612142429c80481712e9e48fc06b8f9b05ba50c429694371d360fc401a81450e5e375c486807f010243d413f81f703fa071494b90c281af00440b880150b82006c2df90a10a065a240db87ca807f10345c88170803f004406080c7002a16fc2e085bb003614dc71d90a1214e003c0a281411f36107c7ea4015802216fc2e085bb0b52006c29b819f07560054a3b8917100a007c01f80d702be50946eb9689032a2ad406380c119f61184007907481af00442d4803f2a22006c2e085bf033e0054a3b8917100a007c48887c1075616ec29b80d7018e030467d8461032e05940b041978326401c0a0800e82c300446a4934b1a81035ea3b8917100a0eac79681971e8605840a0842d19c100fe008819f0b7e17042d585a90036083474f85c907921dec1be837f0e9e107c10c80c704364bd406b8077007d086e796817d1d5908660088cfb0f32122a106c011003616a42e085bf033e0054a3b8917100a0eac0af8171032a12f40638cfb0916140c0dbc5290bdd007e1d58e33003e0574130841f08f90576a129072803f02fca88819502fa3b6200ac5bf0b8216ac2d48015003e3d04a8880d727663b640be9826803f0044063817f0b32352a00ac011033e16ac00f85c10b5205740db8d5d002a08340088d9f1006247a106c0110b56367c2d485bb0b8205fc0b28d5d0756490c8c285cf19ee02bc8034015802216ac6cf85971b66175c2d48d5d089e059456080f3075614dc216820d21ea15bc44a889b10d6136c15e861d0cde614432688d90432087492184ff0b22140400a420d802216ac6cf81650756051c0a08193100254f20dbc5a90b82067c2d5801f02ba03cc1d585370b32166c6a58a79018e363410681b70282065caf68802841b00442cc85ab0b52352c063819f0b8216ec00d83ab079202bc7a19511230106de33b80c7085a43d42b7889b10d6136c15e861d30a2236c46c88d710ce1f0441497732a6e0a0ca49899a82bb036c06b91c281e7004453a8599157900fe008874f0ef6140c17889f70e4e0ea40958121320200ac196960d21c5007e00883ab0b8216ec2d585a900360f243bd82f5036e007c25e810702de083c4428120803f48fcba7874f1bae03cc04796892e1a059c00f856302ba00fc1068dd121c500fe3a787bb05aa4a5c204803e82bb01fca57815d082a1b6ca7341b7802216ac1e482f50b82006c0db8e9f072603cc8a841b7802216ac1e482f50e9e1dec2d492f50b7e17042dd801b0a6e06dc60f83a12302107c9238d3704360e5c1298177006e087c09d94af02a643d436d8d432359087e008812b0de61e6401680250242666c22f8ce6843700443a783c90ef61eb41d441b79ca603cc12c86cb0a71067e00885c10036067c0db821b0766287210dc0110b82006c0b8821b331a0ecc25e421b8022170400d975d140506de00885a9033e4bd42e085ab003606dc20289d502e25d3c91f81070062083c00882db024252bca0587410de5083e36586d5104506de20f877b036d067e00885c10b5616a400d820f033d085e8a08f14841f00440db877b1a2e087c20f827f1bae3d7a0dbc17103aa2874714841e833f00442df85c10b7616a400d8537042e51dc1df8911230a1f0410d819f0b32166cc77820f036e4d2c66a41b78b325e9c10f8405036e12f4aa1848b020e0fbc0b787c5103a2f2a107ca13141e083a0dbc5990a065a2416e94310e5e4d2c0db419f802216a42e08217077e16fc2dd85ab003614dc0cf821f080a0884b448f93006a34dc1074221880a12f48379675044201f41984221acea188210fc77b2a22035c9d9940d1d3e0e8403b84110729086e90287d2842f00442df85c10b7616ac29b8217157a2b0410742178b5616fc2e085bb0a6e166453c8a75041f0ecc8288fcb2102420c15d82bf028243d2101c00326a507ae17a83c1069d071e6eb8c9c837f113c0c98803100e490c48c85910dda64a20dcc1412cc106de64794b31b1106962818741034906a634f95ef2f21069655480f8833f00441e4818502e228b42e09022831f1a3cbdd4183a0563ee40bc8f1082ef3fd4765817d2075052610b92a4817b232c791984a814b46443cb40939e8614ec79f409181aa2b2a041c4a71a3d016e182816e80b3020c5148808803300645a7404d91fe024a011c011075100862968bbf17b9006624f8ace802f2cc424f8aca802300043dc802300420164008801919e10046011801100b6016401085b50002) (ReplayFast.packedGroup 6 0x16140dd89690662013c95c8a1f07e238c4c19852c866317047f8914b22a90c9e193872f0a06003c27985ef13aa38c470a4327801e17d209bc2ed0e861e64515402d805a009409b8a48863f11ac23691168633119c78043178986448c2d843158b0a230416e4313845a5032188c25300450c2e0228f20860b107c9a9401180221d12147c011051d046e008811a860700441b4417f802205fa178c01110910bae0088b92824b004409241858022061201cc01100710ba60088da485cb00444c142e380220c4216bc011314d0b2e00889be859300444e3403b802200ea163c01119f50af60088d20857300449c342b3802235d2156c01112b90486008812085530044553429d80220e9214bc01118090a360088c84850f00445ba4283802235fa13dc01116b109d60088ada849300445a6424580222c7211cc01116d508d60088b3e845f0044597422b80222dc2110c0111b35087e0088b788433004462f420d8022371a104c01118c507f60088d8283ef00446df41f3802235ea0f4c0111b5507860088d56838f004462d41bf802235720dbc0111a6106d60088dc4833f0044677415d8022367a095c0111b2d049e0088db682270044555410980220e9a082c011196103ce0088c9681d3004469440db802232f206bc01117e5034e0088b62818700441d140b9885e10c4212408dac8a0774074805303c25444431808d02723b8403583e5081502d61e486ab04460cd41564069866e5a2c166401f8f0223fc8b1990b120e232c4d8947725460eac61a90371ae5006e2da902e801f004400d85a90b8201a405c9511001e02d400f879d020a06d200fc011003e01a48f585c10b5202e4a88800f0b7e01a4089850b13ed02d600885a9017254440078025005601a42df85c10b76006c29b8f2d200a401c02280e101861e747c480b5006a0514bd990f503f207cc7fd82091fe9030e2dd85c100d2401c2df90050b5202e4a88800f004a14dc08280c31ffa00447de81411e5a038402280b5075213a412f8ff5006e2ae2061c109020a142c08b40b98022003c034801f0b7e17042dd85ab0b52006c2e48e9f2302041405c935308fa03fc06b40b9804a034c94f80db000603fc86281051d3e14dc04d80470282030c7639005006643d40fc81ed1ff602e47fb40c3820a000c04d80ff02ca05f40c58ed91daa0a8c76681ed0282011c084853721ea049c44280f3139a52cc535400f802201a42e085a90036003ca888003018603fe6fe817d1b99030e0088069003616a400795110b92107c2df80030a06170474f9679217616ec8c0801f0a6e026c023814101fe1554368812b00fe01f403b80d32cba00a411784150d6214940ae90c519fe07e4061868d08060a948458a432bed030e00880c31d3d057603186d505c503fe00885bb00d2006c2d4800f2a22172420f819e801f0044034801f0b7e17042dd85a9003603fc089800f26a63d142a885590aae107c77182610f3a287419b87dd0752097c80490990606059424d8c82801f0044089800f0aaa155c2a7847d02ba05ec69981b50da247aa0daca971e71057629b90071a0a3ef4216814102ba15bc44d8ffd00223ef4b3c86d1235a0ea41a9825f1fe905760088fbd028234dc3ce8d33006a1f74afb83a904b2097c19e84e8801f0044089853702ba3cb48019005200e341424d8cfb08c226ac0078fbd028a107c7c4415d822605740cfc5032dcd05760bd816502c6107c9ad94ad1985044e3bd92e71c6637f4089816302ca330a07fc01100d216fc2e085bb0b52006c2e4918101fe06ec9738be319f638cc089ce2f0936376207fce9f083e4d4c23e80d78436026c0c48ec708d600440a0842d0a6e140c2b7889713561f5c6f098d70aaa08dc061c6d10751026e7de817d1d8101a6008801f0b7e17042dd85a9003614dc4ea974f018603fc67d846101ae026c20f9689020e4734aa194c11cfe01a460f8113001e008c83a411382ba203204dc0110b52140c67d846102e208b42df85c10b7616ac00d8537107e14b4089810d01362ad430b80ad0c2a435400780db274e31aa089c01102e205bc0478ba7024103fe00880c313aa007c13985bf0b8216ec00d853701fe155c6eb810d083e1854853816f298231ac44380851e8a03247cd87e5028a2ed207fc011003e05c42e0801b0b5216ec2df811301fe0f0420641138022007c2dd801b01af00440b882ef0e5e2754a188127110a035c09040ff93aa14dca8893a729824ea406d81130a16041c2548ab50c2a3f5485386c1085a42fc7cd82cb03f203fa06bc17113aa05bca60820f3469030e008801b0b8216fc061801f02e248fc4ea85bb0b521d3c5f881eb09e61394911961f0829030e4ea85571bae043420f8f950c2a530424d80d6803f00442df85c10b7616ac2d48015003e06dc0cf815f13aa05c4ba793b3038e310c631850301860e2444289f718be52cc60240c38022313428189bb136e14dc1db81bf21063cec23a93550282030cafb855503d21c440e28c05036a40e20e3c5a9002a007c0db85ab0b3231140d48c3a836f004461385991855067e00f80150b8216ac0cf81c7036e07dc3bd8aa302e907de008801f0b8216a400d81f72a2217248c3831b1a2507de6488216836f00441d583c90ef60df43a781b70b32059463196e124d506de34e81b6838f00442e085a90036))) (q (ReplayFast.packedGroup 6 0x502c1e284430cfa166ca2788ff24de13346b2420b99a2082c6c085ad19a2082cc0d8d808417460c14140b9973a02e4211914e83b31d8c28c41bd890e03561c0907881430c4c9d9839480630f0441740138b6a087c009857516ca00c4039872f27c20f9c5f080d5347100c60098b65043e2ddc47180d516d9004e5ad8b4f16ee087c0ec81bd11fe467c1058b770b6a048410f871916ca175c33b801315ba087c0a48b1f143e20bcab98943014260445a04013841604845b281bd120e21ec352874d09fa2ddc10f80312a625b3441783f3076651840098b4111f62c7a105c20b120e06f2105c121118e4bec5b68b770b6a087c38c8b65347219dccf985e316820f9c55781d9a73e2cc206ac0d508fe2c7c5ad821f06ea67ac5b240d581aa2c7c1d7807305ce087c3908b651c62646a06ac1d900e6087c50f84e516ca20bc5bb83b32e6e0d6c7368b730dea0ad4352997d006203520ecc073043e076458f8a1f09ca2d944178b7726960ecc1ad99b483b301cc1d782e706e2087c598867d0e4238c49f540bd858a087c2c981bd120e232c5b2871f03b202f4322923883b32d94304861b022d06f610f934b16c9057622685951e361efa094cb65006300c40908b730ea20444020c04101bd00c63dd8b77043e1c7c30485b526962f8448283e7107222ec018857527c214b4397811900e6665c1ad983080632ddc304821f2696241445d890725f65dcc0d788c717c20f9c36d8b4f17063f34ccb856900e6540c397852b0e161414112990119fa00c4bb782f72ef2072c5b68277105d044610f871f0c121cbc35c81210ea21d9c06f84fb0e161c4c281850712762d3c5ad85150252076456e815d163e06f49a583ab075a241ca99882f0222231c0e5886116d9076610f86770e3e16d416293fb2b8a2f844838645104a232c05e82412f6218ea0dec21f163e4d2c45288fe82bb087c2da81d92fee082c0de815f05be0f7c4278b30822f2ddc06f857f0083141c2c287bb16e616d403980412aca0d5c9df852d07ce2d9410f9537120e4bec390956916da54c44fc404196e6087c38287130e161c9c3048767008220bc5b28be107ce14b4afa88d515c9037e10f8b770f762dcc2c287270b6a0b74295811907ce037c03987212a6e241441c874324522c7c173830906ae045c3b640df96ee16d42c287270a560f9c10f80df022f18245f08b6481bf15fc5bb40db800232fc06d8cb701be32ec2988b0c81bf037c3dd8cb881bf000465f80db196e269c58640a385e6045a028cb5b009f013c0ae8051129a028c00780df1a32166c85640df809e003c4a784ef1b1a3664090872727c609b2051c15d0146166c68c8d69009e01444a680df0f7639a46cc82c30b7e13c427584dd1a96104c83c8e3f106a426c0b88381070a0ffc84383b3314a2782161c94d02ba253c2d884551b1a1c7c13683e70a5a122ccec968b2d122e145ef840507562bca136c15d2696242c42e9865188a241c97d871f17c255a4304984481bf0574051859b1a32013c028894d1b3a0484277894f0b622abc3548d8d07ce4d2c5f0890b0c12183442e997d1b260ad4c0398a520fd028e6b4804f00a225340ae8a7520ee028c2df85b12142126401f968b0a5a037c3dd86a91b3a52d4482888f04da1cbc64c802301860d6c47d853320d2587cb42426d8e6e1ae48538f9b028a04b471d85190a5e41a427d835d0ea6150485792b30db6415a06fd68b0a5a0f9c71d815d02421c9c28c99930c1216046c6403f9ce63f5425c803f14d9028e0278051129a42b2001c003060a0e82028c585009e16d42e681210b7615d42c380a300a21dec06f949704da56ac28f96892816122c472426d80a21dec06f826d20f2329ccc6908722c2625a136c77b0cd60fd206fcf471baa19acb4583a080a3337c0b88e3100a1028e0279079284a222a027c5d1064e35a40278d9d0e6e057438c833d014618241368c4501be2f7cd18890511fe22ec8cf8801332e1d5c64c872f0db60d5c35582c307560ebc2848cdf295a4dd42da830f0a5d0b0e35582c3295a4dd40af92628587337c71888dc81bf09b462283271ad2013c6ce833d0146182435c873702ba1c6453a8a79046e0b0c48288ff121622ec400885d0eaa665c3ab856b0ada32641ae980b19be38c41d783d11066037c0ca42c3809e0d346ce426d864e35a40278d9d067a028c304873702ba1c645628bdf0d0e0b0c0ae8719120a23fc48588bb233e2174ccb875731de601c64c835719be0ad41cb97f7044e0b34b44826c8147057438c834d11fe242c8cf885d014631141d99807158a63bc8bc83cf056a2f7c66f8c9906ae0e5cbfb859f059a5a2475540a3869a2414a988d93014618346c6434d82ba0b0e60d8d8c814754c46c9873702ba1c6490a88bb2326028c3aa8d4b0ad615b4273814317be68c4484890b0ffa217416183d1075e337c3bd822d295a1c540af8d190b364572161cbdf1a96139c35c8a7514f20ad41618e2325e6532c8478f0e867b0484027c3272f9215e40ae85850e4e1eec6cc86710e860cf42d0834d0c120d4c4b4804f188a62fca96986486a7194c33292cd2c7e1f54249404f8b421614027915b0c650d36cc9872901f9013e3938f5b02ba013c2098649143e1ffc6c683ab19be38c49558bde867b35a40ae8d190b3652642348909188a1ff42da87430e4e) (q (ReplayFast.packedGroup 6 0x2bac13b844d01d2137403685410a7a23cc2fb812d03e210c40599025018340a425c85c108f902ce185819480db034409580cf03e6011c09392531222490c575844d01d2137422984490c96245c402827709fe245446380391326164c09184990e760aa4089810b038e03048bf879b1206035c15d82bf0c12183ccec944701660fbc80882e900da0d14836410b83e652b4085819e818307cc1fc804724a6245c40282a9038e073c0e881df256e03040ca41df808e064a0bac6af29e505ae02381f30e7622344479243122651ec90d81c70c8652b4575816b033d048e02381f30246067c0b5993b2725034606881e08247198c17540478f220ec4023410bb08208aa068c1f30d3e1cec1db921b1222490c068819f021667c4095410b889e04aa068c69f03e61cec1db921b122e2014a5681c70456247c09540cf82ca08aa046c10d022a1c341a58e912af9015e399873b0415012e0e399c903e5012617795a8808f0894016d4ad033d002e0548482801300b4003833b005a00240858007001653241a18be68017012401680090216001c005805700960a8c5f380eb2dc6052c32c80010ba6172c29b81e5295a0bcc1d79127225244b402388652249012601680090216001c05f804921fe0cec88883cb22560a8ccf34049800e002401680490096174484d40498a9a10dc1a18341127a234a023d1f703be10ca016c12309c2001a004c049001200b4066829b209500b602580490012437425d823d2026034401690d9008e0ee40b589ac808f05d41df9159141100b6068800107910026003834301a208f4003833b069259a4004968b011a2acc02381e50059011e003968b008e29e44f380cf1411011e0238049009607fc58b89ed13e61a6427e889083ff0ef48118e5902d62742067c16b14cd023606780cd03fe001c11e80d1067600240468be702965f2402940cf800e08f406880092d1600b6b22802d01d60abcade408dad1603b414982af2c8a56f4016ce430251002600383050a9a12ac25d833b069200b409a808d040264bcb3480d1060e102c067883b0aee0754004805721de441c8958f09218e44bc11d875306c2387c3158e58860f0c142559553000e15344a743058402012c89380070676442c1e590f685e701240258b17319e2822068c23d295a034214dd629000d034600380d106861384091c0492095034611e804901a2048c82540d181d635e40684123800e0cec09182f317ce1dec076829b309d0bce11e804b05e6426c075894b245d0bce11e82f50cc20e52091c23d024612ac8b9804b009243741a18006824708f483c80eb295a048a11ec23d000d093e12780b685cf0c7c18c413d827e04f47d44225836a0ed40e3418799fe5c743f7411ba3c627f2026c0f1165100fe1068b770b6a01340c38225001e16ec2df820b024236742d8811b0b321514384803f2f4e34bc0868dd70d0a1f1a112cb77044a01342da90ac85bf1ae40904187809a16d40c342a18b3201420c3cb7719ea058c11298c4809b2ddc1068225030e33d40b18051114201320c3c1210ef617042e885b516ee01440c3868505420c0427980f8854301443bd8b77044a082cbe48165224240bc1c3923f1c8e18041984187841a34bccce88ff121249bc3fe818706b2082a0c3cd2f044a0c0402f80f90232061cce6818084a7094c15042d78ef645f43ff802284df24cc7e1423d812a49820d2c33f05ad04263a783230a160434137871102b502f60d2800102122b7408483b7017a08f4048867d0b2a151473d87bb041508f605e810901221b8c2a28bce834b0424568411b8b321c24a1290768213000408d80bd021201445e984fd02ca162c3e189092aee52d45fa87bb17ed04261db948f196604243e1976d0f762f6208dc599009e02f45e4890112221f049a5838e82130c1c7578bda817b140c084872f0e9e13cc2f782c313aa02f43168e048213000408d86ff0046069408487171e6a242c42e88ff22c6383416f926b265208f216fcb9f22f22fda0d2c3ab076e0ecc0d293bd171908f6af58bc531f62fb208dc74f000215d428185b5286208f4afa8561001e046a084c4e5021106961db83af175d042608480bd001e05c431681a51ff90b0e14e871100450a0e38f88e884ef04bc0c9405d80ba252201bc03723b5080608580ed05260804c979658848b0bb4b1f82cd2c7e0b920d5c6710cde034a094c001023702f410f8245256a09ea05ec0bd03561d4408d80010252045a020c7510002010208dc277048a046c5af934b13b223fa08dc2450d36046c488403d8ce200f2088c11116c909de3dd81ab835609b4122945b1a0509b60008012835709140008c5482374ad438340bd8002091405e81ab15b902f605e82451a6a2a2c48887bb00264ad45cd890124a6120459a98fb16a502f633f8245091a28642318a21017a046a122c24504da1eec58c87b1163e2c54af7869a84db000458f8b1b0e660914a0b89110f824d2c58a4071918e232cc3397f303960ad4038424195a209d42ca8090844b17cc106420b9696082c144822500023602112c283134e3592105c7b31b02082c00f8d3b0506385c6b2420b986a1ecc6c0828328ee482c6b2401f84160f0410580011b021adc141822517a219fc00f83c50b3635946f284cc803f08b43bd82830e2a0a24349801f0e3e35b2112c28311f6) (ReplayFast.packedGroup 6 0x30e406080be825b089c046800f00020dbc3bd815903b6067c181408d80020bd411383952e9e48fc04685b703be0b7c00985bf0b761704093819f105e0ed43509477122a245c416880502ce04b42d88233025e041caa28e9b029a0be2096c82f05ea089c1ca923f2e9e057c3bd874f0b525c14191812b1eae0be4096813503321a9c0638717166a08d426a8b2082cf067c09382f5044e0e54ba791890ef608dc23081db007216c40b7874f02ce04341aa82f9101a158c09585ff06ba37b40e7821d085e6634a4d8ed483bf023416f815985ea089c1ca94c12e9e1dec09381df0c3e02da046c2f5044e0e5491f918900b209accc097c9011a4f44b71954d05ae05640459434811b09ac2bc805930120bd411383952e9e01cc0af918900021dec16f808b0026049c0cf882f011a469449c830484d7000413582df0026067c41783b5210d0c166eb816f03e60bcc59a82351eba2c82135c2f5044e0e54ba7918900b21dec33582df0116049c1a585d503be1974093837122320c9a05bc65d024e1dec3358059044e4df405b826b2c4608020efc2270ef60aec0f080a081eb5da43bd812703be089c18280f5039e588c02cc227072e0b7c02c830506ee25c4bfb8227072e47cc397877b11820cba1bbc059072e0b7c11383052d125fda02cc2df2fee1dec0b5820f0646089c1cb91f32fee1decba7805886eb2a44bdb815112e10dc62c18587055d09f67a1904704fa4152142c6910c260a12061c1710185085e10b8f448187030c1b8410f885a026c087803715765f2c2358ed686e700dc14f437186e60dc409495f5153616d42568e9e86e70dc409485b50f390dc609485c1018640842e580f9224205447c142ab829603e2128c15901f108161289645170a0814155436f801e16c21b6c49f04e90cae2c2894e8097012c195436b8ba60544b1f97b70c1e552c1b6832111d90da65058a4d0af25f2416c815704890d8e011917c86c3433c2e5908686bf07e43e6425385be0342016c25300590136026802c86bb61240164243848600b205ac0b50059083e107802c8287050c01643538d725f8a147c6b9051d0d362fe802c846708cc016434b89c600b21a4c7f500590d063fb802c867f666c01642f18d720bc219ec6b92f710cc6c80802c864f1b8401643238a6600b201cc03900590496092802c863f380401643199bc600b2185cbb100590c2667e802c860f171c0164305b1fa00b2179cba700590bae29c802c85d32a5401642e19dca00b216dce2700590b5621a802c859f4aec01642bf94c600b215dca5300590ae673b802c855f0b5401642ad9c4600b2154caaf00590a6e35c8ce485271ae4aff4289930a00b202ac6b900a909e6d1a802c84ef1ae4bd5423d92de00b211dc625005908ae99a802c844b51ac0164201b2fa00b20ffc963005907ce239802c83e364f401641e992a600b20f2d811005907863d2802c83bf5dac01641db8e2a00b20e8d71b0059073eb87802c839b1ae4a5741cb8d72123a0e3c4d7005906d635c82b883474c24016419fa57a00b20cac7bb0059064e36d802c83031b4c01641758d9a00b20b5c6cb00590526364802c82631aac016412f8d5200b2095c6a50059049e343802c82471a1401641218d720b6a08bc6b905c1044e35c863082170b3c01640e989de00b206bc4df00590346273802c819f13dc01640c58e321c8422140c18e3a1c6414b40bf8ce202c2059cfe1202e06247b040a38002045a01cc68d0071022e2e5878c80df000401f406d8ef601ba02ec05d0559012e28380a2807b0024769403980522552016c001009600f401c802d19e22dcc0368588809700f401c802d0002012c5b988ff121216640b2926f0ffa0d640c08d7d0232003c2ba808b0b6a017a045c5a10c160482036c03d005a19dc6d6403d807200b46da802d16be1c7c01e812903524ca43c08b3b16ce23fc2ce916328ee20ba025c02d269636b201cc04b00da244400080391b31012e6b1802d009623fc8b1808a8097012c016408b800224046cc406d805a1f04025d34b1b0d011e0628f7c80730edc045402d8b6a00b40908039033e08ac007860b005900e60958001256a06d2016c04b0256011c11581f300da00b40af83b70072164c2cb80e908aa02cc0e38517122a244c48889171232231c45d9243100a21740c98195017e0304357853f209a035a060c06d09ba00b43fd9689062a049c0f4802d02be07cc14482e91a9a1bf2059c3c105ae09e40904039876e00b40af81f31dd6264c0e38a1f007101b6016815f03e6078400081b51d2e04aa025c171005b00b4023c001036900b6095812301a207cc39d80cf00da00b41f9915b02ea071c0e5947b008e228a016c0cf024607cc06880b31222490c575844d008e072c0168174808f113407484490c96034435781f3008e033cc9d879101820f24025853f05710306a5681e5033e37fc0a487ff01ad02ce02394a103e500b60b581f309fa1cec29e8541025e04c409685eb008e033cc9d80d109320aa407484dd01821344441887f102e02cc0168aeb0f86245ca3d921b038e076c32294ad0346243c0cf402d8552044c3258383039a068c0e3890f005902ce216873b061602cc42288070c864e52060c0c101a101b609580cf02d607cc27e80d10932011c39d82a9024e00e492989151222245c4639243100a)))) (q (q (ReplayFast.packedGroup 6 0x13e483c82510b4e05ac056404d818e02c470b80b6805b013c1b785b522423d9c2cc817e805720bc009807300560a1c59e81a916c100aea3b89110f821a84399804d046a00acc8189cb269618fc31e802c809b1ccc94a4047889e3994575856f0a0252a201fc77b00b20bd400080150782002c11383930756013401f836f0b6a0b7c41a98092992094407c81510296293471a825f008e1664028852d0f2e0f6c488812b0f824d2c0b08d852a8a4a149f682fd1abd011e1b78047016201c40b2929514ce0a32023c36f009e05fc0b28f30807f0dbc16f81270b6a00fc41a80f90602015c037873703f900fe01f8733009e05944ab403f8e620dbc2da82df007e1ce402b8db51b22047c6a38c410256031c04c80471e6205ec78e404d905e09b4a3a89110f820134399828726962d82026c26d00e60b7c02690df050d0136a3a89110f821a8403980c52e824d2c4e5863f0c7a2d84016d4751232217448988bb22d60d6cccb83cd08622cdc0fd9475122a21ec41686a1018e0fec251828b0cea17b4311402b928208d2010c3530b4d002e16f800a803f013c2cc8597036d002e00585c1044e1dec15d845b001612c4093861f01a2076c09785b70b52126400a82f500b216ec00f8197007600841c9802b00ba1e6415c958f068a00b412c8c1f009a0ce48d6404d809a42dc70c875306e5017623e91991e7a0f14268888310be0f5c6f080931e4d00ae00f822700161dec093861f0b6e076c2dd812f057600840cb845b0a5a0bd411383930076049c00a83ab00b25a1415c961f04b246b425e804c8043005402c8381040d007e00585bb044e1dec0ed812f0b6e0164afa801f047a01ec010401f802a0cdc00585bb00b257d453b82270ef6049c30f80d10b6e0eac60f84bd003e0086113877b0576076cb42852c803f00541e0882f001609b4a3b891525f61a8402c8073044e1dec093861f057612c41a18dfb066e57d42dd845b01a2076c2db85a909320eac03f8081083a04e40158e9b05c2071402e82b5003e00ec026843c803f35c4979851c80170b7c068801f129e160c16f80d1003e253c09782270ef6076c02c80150782002c0a783470b6a0abc07a81cf284a1824856814f0b6a00ec2ba89cf0e2e20d4417826d009a39e2005c94f0b6a049c00a83c100b21dec010866b0692002c6b590ad20d600ec724804d86b601ca010c015090e0e041b880f4803f016417a801507820b7c113877b03b616d4068812f024e6024675804d0ba2130400f833103a23ba42968021177e57d44668350803f0b7c113877b05761744be4845b2f6e05442da877b03b650d2005c3810ef619ac0054015802a007c13982f5044e0e543bd808b0e9e63ec17c816f05be0c2a045c0ab002a023417a8227072a46243bd808b0b6e5d3c91f80af05be16ec093812f03b605640f98107194e14b412c82b8815f005400f8273011a0bd4113839500b21decafa810d292e375c8d394c104fe073415d408b8156005417a8227072a022cb368253129d022e0558015003e023417a8227072a462402c877b05be022c18580d1247e05bc2ea810702b61d34cd4822b0cd60ecc9ac40ab803e09cc0468059301215e407c814b015d0286000836e802b016411382f5072a007c0508001011a005413980ab301215e472380afaf4e4692055c0150d42015cabd8e45056a0d5c1b78be6802b0efc17a82730156005484340a185ea007c0468227072a46240008059014202ac13983b3015e022c0bf82a1210902ae3a7980901f204d41a740a1803e0bd411383950002016405581bf07660282055c01f011a089c17a8395000201641d980a11ab634fc643917910aa490c1ac805081430bd413980a1018e3cecc0497c91c8e17042e995cd08324d5a00fc01f00b202ac058808d003e36d40558059016f0edc62098d917fd02c614b94b3043102ae02c8a1f0162031405b80ab342223fc8b18671076e4ca4cd18aef1aa102de04680b11b6a01640628a1f064a133c17a8227072a48fcba7877b016e0234093819f046619ac08383b706c102de04680b11b6a01640628a1f064a133c0ac819e8163287c04682f5044e0e540af80010162003c159836f076e505c0528917056a201493197588163023411382f5072a01643bd80b70ffe02c41db819133025a741b040b180b201c607994b30441007e04682f5044e0e540af800100b25d3c02780b1017e007c03880b785be02ae17a8227072a5d3c3bd8127033e04c40f08823016e05ba038c001041a0164082871d06b6287c0fb82270ef61ffc35b81b700e2067c0f8810b0cd607740e2833080e3617c339807111ed007e0468001009e089c02c80c50b321e0c47f926f05ea0e540af9a01143e007c6ad8d53190e238c6a7401f811a00040278059018a16643c188ff24de0d6448288bb143e1dec0558c8d003e35dc1ad873530be1d5c18c8609028502ae35b877b0ffe089c02c80c5011a000402785990f0624243fe986b0232241c4658871143e0bd41ca810909920c640558285128e36c2055c4c91a4e11c41f384cb015502fe603820918c203042cc878311fe49bcd008359185a30e4c978c5711c6313a058c227011a003c000836f009e0bd41ca815f00b21dec09680bf143e1ffc058810503ee08340db835b0e3a617c46484cc8163031433884d501620f1205fc20918c2) (q (ReplayFast.packedGroup 6 0x454c89b84912d45006e2e58028802700a400480310cd603ac0cd81030112398c31585791fca08a487580e31f56029c11b81c92ac1003600080290ba2002401880290036003401a841f03050036018800d0b6a004c0b9841f107d004e01480310012006c7888013229a03942da915508d65a5c3ef88890fb21fac00681950ea25f2401e873f007e010c2699891084e455c89d87610bf24fb44b482a51fde5fc483e862b1f71010e1f985b509321a5420993ed07c2122c06f83c50eb22c9201fc00d0e7e00a4018800900363c4407296970fbe22242bc97c9228e108402184d31ef6126427094c91d720a8c15381cb27dd00f601480310012006c788914d01ca00cc2bc97c9007e134c24c8419007a5b44270862b1cc6532475c8fef027a4444151822903de1f3201fc421084e451c974913a8027174c014400d8052004c00685d3229900d600480310052006c7f78183031218ac7bd401380520024018800d0b6a0b7c8aa801300363c4404480e508d638f4b4b913b0fbe222426d84d100c2108424c914727da343424e841f1f71006e2bc97c905b219ac0a58944802705ec0be8fb92c7e3c42006c5d10051002601480090ba240aa004c0310052013400485d3205203840728f310cd63b22004c051007e00a401a8009001a0544b1f87d500263b24814806511120b7cbfe801a801b0144014803500123e2c00687cf0ae6225c3f480130296055c7df901b092e07e417f8a67202e0c44810401380525edc0cd901701d607e40f6901b20260cd419d801c801b014401f8029006a00042bc97c900b65edc36e819b05b2405c81480eb1e623b2400485b50b92006c00983d3001a406c1af87d880b715a4004814b02ae3efc80d87530b6a174c16f9031226a14b48148193202e07e49798abb09324fb48134051806205140a08f8b083e3efa026c029085a174c814403f805200d400487510ba2174c0ca902b205210b401f901701ce1aec81887672036051c0fc87ce806b00d40198f8b2c7e3b22004c04500123cc201fc0290ba640a42e8902b032a16d43a8833d2f6e04ec0a581511f7e3e2c27685c904b24082018ce1500621dec061870b0e0200a40b181851d1a16d41618ea706d2166c1b580da80631dec09440299c7e00c44a6894f005230c408c803f00be20fc16f80e8807f00c44a68029186204642438f47007e0b74026806903a6030a026c0291e8e121c19b8c31023200c44a69273009a0b941d08128809b00fc3938031129a00a461881192a8a3d1c24383370eda18240ca894f09920eaca56804d2fee20d4020882f3382245446582c10c75013601484870062253461881192a8a00fc39389cf00ee3d1c19b876d0c1242b40ca852d0002253c0378023087e04dc2308835035e024411f882e807f00c44a68001215a253c16f8149019e03a4068823d033a04a45c1826d295a002c41784f5048100c60148c310232121c7a38031018617142c2857500160cdcbdd83470d1e008c028879d034e28940394031829e1cbc2a18347139d00a60188575006200a420f894d129e157c2558132806300a4018803f009a016c287866b00ba147c2e685c5091642b401d883504da090459c81d7045d01763ae8710809b1614005403f8062253c758804d2ea200a420f894f129a37540418181000242b4335805d00de0674290803e80df137441a80170482118c2ca849f043d0176014841f129e25346ea8083030200c412d9059106a014e1e08872806304a4018894d106900c6014841f20f2030c6ea866b0a1e00041e48a8f05be0492014c0310052030c3978053129a50c2029c575006100a60378031099600a46ea808326e2193c02e85cd0abe12ac0c0852100a500a6018806f09964dc417a8029009a0afc30582de80534dc42ad855304e212ac0d28029012e4e4415182a705620afca24876105bd01be0188575129d016e0119078806300c402d90790186008c195800a80b700c40618eb1009a48bc02d83930106193c9b880c300460176265800b0a7e1614296848505b9016e17a80c2806319ac39785b5074204a401885d50a5e016c041881280b714bc29683dd2e01014e33583a1215a00fe82c82c5048100c62da866b074204a4177872f0062063ca56874d068e2afc01f8394806316d433583a10b0a161c2c181292fee375476f90ad048200c403c80ef01da41e41bf82df04da014c16d81db05e60cfca7a852701b1014e01d81d700b500c61d081292fee42b41208dd505de014c40f9059056e00c202dd0a308d608ba028c6ff0e5e1c9c028839280b3051424e40518016008a027cfad1f16063478e403f8cbe19a401f940c809b197c3348313045a00fe33084be80730e241c0802d0b6a002c113848311da194428682670b7e16ec01c80fb007e1cfc02686072f9e1174152876711fa148c1a8404d8b760cb41a187290b7616fc0008055062d00fe1c0803f22fa20ea01fc38907021dec026803f009e5da4b06404faaca18d201fc7430ece1d8401f404d8e861cbc3948367007f1bac14986a706a100e61c0917d012a0e04133848300161dec9d993c90b5201e403b949700b6002c04a8381145205a2016c195001500ae72b9086802b46b433590ba8017016400080150782002c01f838127660eac0af802b005a0dbc113877b1ece0b7c2da9121009a0b1c01c816f020e) (ReplayFast.packedGroup 6 0x1134117812303ca0aa406b81db2cd60b546ca8231060e1954119403591f204a200dc129002e00b200cc017025200b400d80190252010491d9417017a00d490f89110f82244c4478915007208b400b81310cfe1dec3b79a3127f6082c59686e70512076c2dc83c108922cf41998b68806b00d400c4041802e065201cc017105e065400c80bd03ae00e201fc2d503fd00e600d801924761a8405e821316c100d60eb8b56803700640948017032a002c01a801b0e661ce45b48a1f31f600e4417401b8252005c0ca800b006a0064a0b812912221f048c588f900e5006600b819504d9005e000803f0252005cbfb8035093e012200bc03f00860064094804102be013400d801728160eac024804f0e760a0a00bc03f0086005c00c404f95022d4200dc04305be161401f80190b6a0104024873b0036127c1db803500ea0ad4052404d808600fc00c80410532012616f8751007e04440514019969e27bc00c4017802e01040ae846280870b7c2728128808304a4000821f06da00fc0d582ef0ef6002c1cb81b1008220bc000821f0d3624544658f4e8083000410f803f30160db201fc0c3007e0104417804300920924026823904f6000410f990b122a231c0278235337e034a027c001043e1dec3ff822f30de3002026c0c30002010c10f804904921cec020882f04f6642c27e8913111e16e2024c0c300860104417803f00161dec2da857d00920bc413486b10be211642934049801616a43054041818600fc005974d008100fe01f804380e6250402082de807f00041b6821e807312cc11a81d7167900ce2db8033062a095a019c107032a5a24200816f0ece00cc013871302e200a401c821103860122019c9d5150a1d6c3ee8389018500a601980c3007a00041b7838907021dec01484dd007e023c0b7811508022a1416f403f818600f4000836f005213742db8389075648fcba7877b2a8612f424581070f320fbca60892d2d020b7a014c0290066030c01e85b70702413c83b917d051d00ce014803d01860e0419e80328053030c00085b707025d3c005804d0086013c01f8029003e41da027c0c30b6e0e041d591b700fa473c2e084bc808716dc021404d8186002c000836f0b6e0e2c3bd86e509ba550c021d689062900fe061800b01520ad401e800106de00fc12e866d0b6e030c1c483ab0ef617042df85bb338212f441e8915239a0a944658bbf05a6182420d403f818600f4000836f0b6e0e2c1c083ab0ef6594446285c1097a041c8e7816f0d46073201ec00106de1704061877b0716076c068803d005a5e3c09784990b6e0e041d5923f2e9e12f483981872bea473408395ab239e39fca608233125a01f4313905d032e41d40ba82a503822fa41738f2514865f2a01ec0c3070200a4016803381861decb8685b704ae00cc08381133006469c1a04029805200f406182f501864ef4a0e85a4807b0dd40b8402981ee472497282cd0b82030c014800b22fa1692014c0c30af203dc054802905360a440d185a48053030c01680f7239258a401440339406473c74f40318262042c922819e8053030c3a18f1303d60b2c010401d82e2001a00dc129093e250403983970179004e0f084b5033d00360a08fc88013139406140078052001c0a58031083e5f242bc82d9006600a4004800d0062001c20f814b2f6e5f242bc82d90026007400d8053295a20bc15b802d006b02f413a401d806a3bda00dc1290052001c018841f2f92052c2bc82d90065004e01480070062107c009801b0cd600ca00dc0130052001c018841f0012013c0bd801b031a172c896401b802600240188007083e013c0bd80290b963df2009c007001200a42da8013225a06342708f7c802700a42e98031000e107c006800900263eb489497150fda1f6c09489871e120bd407891510729004e0148001000e052cbdb8009031a0f542708f6107963d92003c00d001200c401480070026000400e866b007a00fc028801b07aa062c7f18fe103f2038c026844b020259c4021404d8c5600a200dc01300a243bc7f3800900620074335803d000e0034014862b1cc6006c22591071d761a0c0fc87e909420132028c009002600c400e866b007a003401497b702a2112c00d8ebb2e2a1fb43ed89870086062c026c5d32251010e2e98fec807f00240098031003a19ac01e802902f218ac225403d9d8a062c78440358b6a174c01e40138052004c01f85cb001a00240148e350ba6010c49b804d085a039423596970fb21f7c44487eb09b65c5416f80350ea20544bdb80b30cea01440a381410e8e1d9c7f9405188d60394b4b87d911322972026cf7903123fb2021c00d001200c401480f12c7e472475980350e8e5c543f8889f2d5e174c02181891ef23dfc52e875102520b7c00583092d35010eb8a87f1113e04047948fed085a29742a58751025202cc16f800b05a900fe0098009005216d471a817d02f624dcb1f80359e3a06247c34013805200c4335862b002600ce2e58a4c802700a4018866b001203ac0cd81030af208a4731862b001a004c00d8eb3000e174c01a803d01c607e40198fed1f0e10b4043403d9f4a440487d846b00b100ce0fc8032806b3ea48878a5100b100ce0718033006a3eec7db846b0dee1afa01ac0e3011200d411b80a6806b0a74011837d05fe0ca408e85dd0fda10c4214842d0fb6))) (q (q (ReplayFast.packedGroup 6 0xdbc1648499025e1344175888300f6004ccbb80bb21920c8418d8309002a39fc4eb87a91e7a10ac1f4401385ea1dec0ed81e905520ab40e3823108f226d41a84009800a00043bd80070b6e003cb45820300063a7c0118321063600dc04d8177002a04fc0fa8005000e16dc101821b0136062476380dd1a6e0b7c2dd85bf1c3211f41b7842d330d00164ea8171000a16d4004800d020e107c0b78095002306f4015400d801a0fd46eb80d500550036001966b07e900260b885b50ba200242708095061e398ccd8954503d5002600480032dba05c42da8005001a0e0427c400d801217442e980032dba5f240b885b5247e0bd4006838d2a9650d2006c00902e216d416f800300461cbc2e896dd2f925d3c91f892b05e650d2004c57905be5d3c0b889d5020e107c0a899812f6e09e400491a50a224772004c5d10ba6275416f8005020e54740b7809d069a660427997c9247e0c7c20980b902e200042da841f02a25edc13c80032dba0bcc0af83ab07026274163801f24d618dcb6886d700ae4a5448882c9028230749218046800b05c4000836f09325d3c2db800f0b7e0bd44ea800305be16ec2e0812f000a07940048107083e05bc8d3951d298224b4107834d183e0a94215800b070200f4839904f20f6046c26c81fb17d62efc43f888906a21f8418e8a4300ca00347a1827d2a263b6a005d18900460c6c5df91ec80135d3c001825700460b8c39780090496329a004c9d5292e004403e81c2800b04bc91f89d52cd65e3cb868dd726ea076c0f4820107160c1c0178570800700140048005000605c48be800b0026008401640138b82002e00281710b0a25343938743000a2754001975d05ea48a446091c12ed2095c04e8095083e06f401485bf28da0d9c019824700360d42002c00100065f740018005000e07541e48fb4800b001c00180050b823892002c00b0d6e000ca5680c3000a5e1c397800705be16d42e08743275e51b474f858d00d6098a005c003295a030c002800b06de001a005c779078e256c16f4005800e000c0028243078e0dba002c0050262000c112810b295a030c111800b059e649c19a82451535002e0028003044a52b40619787000e12e4025968c800b000c11294ad00160014a88400b821622b401840058446049c003800309c2389430f4003800a002c06182ed05be0074003800f0b7e16dc000800302860dbc009968b0062172450080cd170a0b941b281a080270074003800505be0004001836f0262042c2db85bb0b82049c00580c305da080c0098027016a47140128dfd1be23762013c00705461bec38080ff06a2071cb464013800a007400385c10b6e080c16f800100060dbc098810b0b7e050c00580c32eb2004c06680ff0e1a0d941024003800a0b7c00e8007000216dc2dd85c10b7e003c093800b01860f240ea8a1d06365a2c38684050cd6093c001836e803b0014004c00b02e1001600285c1000a0024003801d0702391c1cb80fd1e25001600487430b6a00040ca800505da0e5c1b3801d0b7e16ec394817106de009c01281bb01fe0b94b45956306a20a8c02a89a4804f0f240ea95632d162872012c7dd072e0bb439797870d6e00941728c210b1a01aa012c09f00cd0016061822705ea06cc0ca80010b6a1d0c00286f32bea032c03e80770276054c0f581171e260d441d58381000e080c00a85bf06de126401a8027004a1f240f3801f049a05b4393841b0d26670415e8265088a182448a9181218a33fc46581f9021e1af201ad5f50e86030c17a86f302a60d440ca88690836078c14940058186089c17a81b3032a16d40048751006a001c1ca94ad074216fc2dd825904be19ac132826117525ecc35d82170072011401f8727125614b417b81ad29ca001419a834314ee43046998de103f205ec21087cf200d00fe2da82f5040642bc1a18a85035a019a01cc5b5074219ac10b8195000e16fc13086bb00020dbc24c85bb0ea2009c01280850df205b425b8005007237ec01f833714ee42cc16080c90fca425c3e6403f8e8609bc1a881ed0ece0a7a01cc3430aee191a01ac0c305ea06cc0048743070214d401c808f012a00d201cd74f10d100d62da93592e9e0654000800907ea329c1b781d9292e043485f806b079612a40e6829500c50026004839702e2003c003401b8cb617ec20d4003893205c40618cff23020e8485d90c50006051c190968b03f2006c20284b9021d006e0b8840680331dec00b866b0c56432c10140178032005c0208286802f006400b82350002087c399801b04ea00e4c948915105a00d4a4a882e806b006413d8017046a00e406980010032087c399844f3252245448892430d3e1dc400d82750bae19ec468803f006a04a400d8362807f00641248aed008500e600c8001076e087a00bc0190002087c1db803902be001c00c827b0252000410f85a90b6e092402180490cd208b441786a108ca245406992fb002e034409781290ef6006400d82750bae19ec38d8441045e00fc0f240498032000410f87330f2e006400d827502521dec00b81db045e1a0413d803902be010c000821f122a034c2eb85130881010e00c8129003609d410a830c807300e403980190002087c094801b04ea008cc75843a8073006413d872f006a00641248017025e000410f873302521dec00d9417124a24442c9924315d6) (ReplayFast.packedGroup 4 0x95a005c005000e05c44ea8003078245f401195632a66107c1404009800a001c0b88003001200442df81950242000c00280070e8605c417a800d13aa05544a787990c6a0b44005838100650036002800702e20c544b04009800e05c44ea841f001a000c002800713aa107c0ca812102e20004007949700ee5b6c254827f14b606d417d8276800f001c2db800f000a000c0048001032a004c3bd94ad0242006420f80152f6500660018121002a13a4b3590c4802b000c0da8277134e2f92009c003053a3a7c3ce966b2d162a6a004c5c1000d001600280070b820014004801305be001c2db80030f3a0a743bd80230e5e1464a5683a100da0954bd990c1001e005409782eb00ee273c1a383cb1439005605080068027000c00280070b6e00243ce829d0ef6008c176872f05fe0e84b358217040634cc0bd8fbd05be16ec2df82d5200e0984a7b842d092e06e43f693b510d613643ba84990db23cf2004c005000e16dc00780032d16002414e8e9f2cd62a6a004c77b000a001c2db800f2d16000c004966b1d3e008c18d8015064252b4b9d800104060b7c2dd8e1906de079417484b9096a007c01d90c519fe1d4c0fc8373076e0d341bf801880130014a56800105ea1dec00385b7001e5a2c1018003080a002416f85bb0b7e0b5423e8ba909d2)) (q (ReplayFast.packedGroup 2 0x27540b880090002263ccc09563070239ba000c0070006002400287430002008c17182c306ce1422000c0072e9e16d400180092dba15e4002874302e2000417a917d275e169412880fd0556168c1a881e70016005411d400b8e4e1112004c005127e001c00287430006002c00480952cd605bc08a81070586) (ReplayFast.packedGroup 0 0x5c0018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41944 : (runProg 6 (evenMask 217) (s41944,get4 s41944 0) p41944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h16 h30 h32 h47 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41944 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z7299 u16 16),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),Z4413,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,Z5204,Z1787,Z1787⟩,⟨Z2658,Z6250,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3690,(R Z7455 u16 16),(R u68 Z173 68)⟩,⟨Z1146,(R Z4678 u114 114),Z1146,Z1146⟩,⟨Z1963,Z5362,Z1963,Z1963⟩,⟨(R u53 Z2763 53),(R Z6542 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3874,(R Z7682 u47 47),(R u1 Z392 1)⟩,⟨Z1290,(R (R Z4793 u78 78) u114 114),Z1290,Z1290⟩,⟨(R u57 Z2102 57),Z5661,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2935 121),(R Z6840 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4166 u114 114),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1476,Z5064,Z1476,Z1476⟩,⟨Z2276,Z5815,Z2276,Z2276⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7038 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3528,(R (R Z7359 u30 30) u47 47),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z4502,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),Z5255,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,(R Z6306 u16 16),Z2684,Z2684⟩⟩,⟨⟨Z228,Z3733,(R Z7475 u16 16),Z228⟩,⟨Z1169,Z4704,Z1169,Z1169⟩,⟨(R Z2001 u47 47),Z5408,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2821 53),(R Z6678 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3977 u78 78),(R (R Z7763 u30 30) u47 47),(R Z464 u42 42)⟩,⟨Z1331,(R Z4838 u78 78),Z1331,Z1331⟩,⟨(R u106 Z2178 106),(R Z5696 u114 114),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2953 57),Z6903,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4198,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1548 u96 96),Z5103,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z5853 u114 114),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u128 Z3244 128),(R Z7108 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R Z7411 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u30 30),(R Z4597 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u68 Z1862 68),(R Z5289 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R Z6342 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3784,Z7510,(R u15 Z289 15)⟩,⟨(R u32 Z1191 32),Z4731,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2025,Z5533,Z2025,Z2025⟩,⟨(R Z2883 u64 64),(R Z6749 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4017 u78 78) u109 109),Z7818,(R u4 Z555 4)⟩,⟨(R u91 Z1381 91),(R Z4858 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2215 u47 47),(R (R Z5726 u109 109) u114 114),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3028 121),(R Z6940 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z911,Z4257,Z911,Z911⟩,⟨(R u91 Z1590 91),Z5137,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z5869,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3331,(R Z7188 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3633,(R Z7436 u16 16),(R u4 Z156 4)⟩,⟨Z1120,(R Z4629 u109 109),Z1120,Z1120⟩,⟨Z1924,Z5311,Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3831,Z7637,(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),(R Z4770 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2060,(R Z5574 u114 114),Z2060,Z2060⟩,⟨Z2908,(R Z6791 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R u15 Z600 15),(R Z4044 u78 78),(R u15 Z600 15),(R u15 Z600 15)⟩,⟨(R Z1418 u27 27),(R (R Z4891 u78 78) u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2238,(R Z5791 u109 109),Z2238,Z2238⟩,⟨(R u128 Z3089 128),(R Z6979 u47 47),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u91 Z954 91),Z4306,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1700 65),(R Z5178 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z6110 u16 16),Z2576,Z2576⟩,⟨Z3382,(R Z7235 u47 47),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R Z7303 u16 16),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),Z4419,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1799,Z5223,Z1799,Z1799⟩,⟨Z2666,Z6268,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3696,(R Z7459 u16 16),(R u1 Z180 1)⟩,⟨Z1154,(R Z4685 u114 114),Z1154,Z1154⟩,⟨Z1969,(R Z5382 u109 109),Z1969,Z1969⟩,⟨(R u117 Z2787 117),(R Z6556 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,Z7706,(R u65 Z421 65)⟩,⟨(R Z1311 u30 30),(R Z4797 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 Z2123 121),Z5675,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),(R Z6853 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4170,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1485,Z5070,Z1485,Z1485⟩,⟨(R Z2316 u47 47),(R (R Z5825 u109 109) u114 114),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 Z3197 128),(R Z7053 u16 16),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R Z7385 u47 47),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R Z4530 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z5264,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,(R Z6316 u16 16),Z2701,Z2701⟩⟩,⟨⟨Z250,Z3739,(R (R Z7480 u16 16) u47 47),Z250⟩,⟨Z1176,Z4714,Z1176,Z1176⟩,⟨Z2008,Z5413,Z2008,Z2008⟩,⟨(R u117 Z2835 117),Z6694,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z3984 u78 78),(R Z7784 u47 47),(R u106 Z482 106)⟩,⟨Z1338,(R Z4844 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2182 106),Z5703,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2976 121),(R Z6914 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4221 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5110,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2432 112),(R Z5857 u114 114),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3263,(R Z7125 u47 47),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,(R Z7419 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,Z4606,Z1104,Z1104⟩,⟨Z1871,(R Z5299 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z6362 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,Z3791,Z7540,Z304⟩,⟨(R u32 Z1202 32),(R Z4754 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,Z5540,Z2030,Z2030⟩,⟨(R u128 Z2893 128),(R Z6776 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4025 u78 78) u114 114),Z7825,(R u68 Z574 68)⟩,⟨(R u91 Z1387 91),(R Z4872 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,(R Z5730 u109 109),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6944 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z916 u114 114),Z4278,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5157 u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 Z2495 112),Z5962,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3351,(R (R Z7192 u16 16) u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,(R Z7440 u16 16),(R u68 Z161 68)⟩,⟨Z1124,(R Z4636 u109 109),Z1124,Z1124⟩,⟨Z1937,(R Z5332 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R Z7648 u30 30),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R (R Z4776 u78 78) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2065 112),Z5579,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2918 57),Z6804,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4125,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u91 Z1429 91),(R Z4895 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2242,(R Z5795 u109 109),Z2242,Z2242⟩,⟨(R u128 Z3097 128),Z7001,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z970,Z4374,Z970,Z970⟩,⟨(R Z1734 u42 42),(R Z5182 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2585,(R Z6158 u47 47),Z2585,Z2585⟩,⟨Z3413,(R Z7269 u47 47),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7326,(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R Z4482 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,(R Z5229 u114 114),Z1808,Z1808⟩,⟨Z2670,(R Z6281 u47 47),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3721,(R (R Z7465 u16 16) u47 47),(R u65 Z207 65)⟩,⟨Z1160,(R Z4691 u114 114),Z1160,Z1160⟩,⟨Z1973,(R Z5392 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z6577,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R Z7724 u47 47),(R u65 Z428 65)⟩,⟨Z1317,(R Z4817 u78 78),Z1317,Z1317⟩,⟨(R u106 Z2167 106),Z5679,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2943 121),(R Z6875 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4177,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1497,Z5076,Z1497,Z1497⟩,⟨(R Z2321 u47 47),(R Z5829 u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3211,(R (R Z7072 u16 16) u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R Z7395 u47 47),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z4545,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),(R Z5279 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2714 u114 114),(R Z6326 u16 16),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z264,Z3746,(R (R Z7486 u16 16) u47 47),Z264⟩,⟨Z1180,Z4720,Z1180,Z1180⟩,⟨Z2014,Z5417,Z2014,Z2014⟩,⟨(R u117 Z2845 117),Z6725,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z506 15),(R Z3995 u78 78),Z7797,(R u15 Z506 15)⟩,⟨(R u91 Z1369 91),(R Z4848 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2186 106),Z5707,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2999,(R Z6929 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z871,Z4234,Z871,Z871⟩,⟨(R u32 Z1557 32),Z5127,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5861 u114 114),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u128 (R u112 Z3296 112) 128),(R Z7149 u47 47),(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R Z7425 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,Z4613,Z1110,Z1110⟩,⟨(R u53 Z1888 53),Z5303,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),(R Z6390 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3806,Z7567,(R Z328 u79 79)⟩,⟨Z1215,(R (R Z4760 u78 78) u109 109),Z1215,Z1215⟩,⟨(R Z2051 u48 48),Z5556,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2898,(R Z6782 u16 16),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z583 68),(R Z4033 u78 78),(R Z7837 u47 47),(R u68 Z583 68)⟩,⟨(R u91 Z1391 91),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2228,Z5744,Z2228,Z2228⟩,⟨Z3052,(R Z6956 u47 47),Z3052,Z3052⟩⟩,⟨⟨Z930,(R Z4283 u109 109),Z930,Z930⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5162,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z5990 u30 30),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3357,(R Z7196 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R (R Z7445 u16 16) u30 30),(R u68 Z165 68)⟩,⟨Z1128,(R Z4642 u109 109),Z1128,Z1128⟩,⟨Z1945,Z5338,Z1945,Z1945⟩,⟨(R u53 Z2755 53),Z6486,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3859,Z7658,(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z4781 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2071 112),Z5583,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2927 57),Z6821,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4143,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1447,(R Z4899 u78 78),Z1447,Z1447⟩,⟨(R Z2266 u42 42),Z5807,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7007,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4390 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1761 u114 114),Z5187,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2635,(R Z6176 u16 16),Z2635,Z2635⟩,⟨Z3420,(R Z7287 u47 47),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7341,(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),Z4493,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1816,Z5234,Z1816,Z1816⟩,⟨Z2675,(R Z6294 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3727,(R Z7470 u16 16),(R u65 Z214 65)⟩,⟨Z1164,Z4697,Z1164,Z1164⟩,⟨Z1977,(R Z5396 u109 109),Z1977,Z1977⟩,⟨(R u53 Z2817 53),(R Z6642 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z3886,(R Z7743 u30 30),Z440⟩,⟨Z1325,(R Z4822 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2174 106),(R Z5686 u109 109),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4185,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1533,Z5084,Z1533,Z1533⟩,⟨Z2358,(R Z5834 u109 109),Z2358,Z2358⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7077 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,(R Z7402 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z4552,Z1082,Z1082⟩,⟨(R u68 Z1854 68),Z5284,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u114 114),(R Z6334 u16 16),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z277,Z3776,Z7501,Z277⟩,⟨Z1186,Z4725,Z1186,Z1186⟩,⟨Z2021,Z5528,Z2021,Z2021⟩,⟨Z2859,Z6734,Z2859,Z2859⟩⟩,⟨⟨(R Z541 u79 79),(R Z4005 u78 78),Z7806,(R Z541 u79 79)⟩,⟨(R u91 Z1374 91),(R Z4854 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2191,Z5721,Z2191,Z2191⟩,⟨(R u57 Z3010 57),(R (R Z6936 u16 16) u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z885,Z4246,Z885,Z885⟩,⟨(R u15 Z1567 15),Z5133,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 Z2485 112),Z5865,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7164 u47 47),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3617,(R (R Z7431 u16 16) u47 47),(R u4 Z146 4)⟩,⟨Z1116,Z4620,Z1116,Z1116⟩,⟨(R u117 Z1907 117),Z5307,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6425,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3827,(R Z7602 u47 47),(R Z333 u79 79)⟩,⟨(R Z1229 u96 96),(R Z4765 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u48 48),(R Z5562 u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u128 Z2902 128),(R Z6787 u16 16),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4038 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1406 32),(R (R Z4881 u78 78) u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2234,Z5750,Z2234,Z2234⟩,⟨(R Z3075 u64 64),(R Z6968 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z942 u27 27),Z4294,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1689 65),(R Z5168 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6044 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7200 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3683,(R (R (R Z7450 u16 16) u30 30) u47 47),(R u68 Z169 68)⟩,⟨Z1132,(R Z4647 u109 109),Z1132,Z1132⟩,⟨Z1957,(R Z5357 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2759 53),(R Z6522 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3864,Z7674,(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4787 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2079,Z5654,Z2079,Z2079⟩,⟨(R u121 Z2931 121),Z6827,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z657,Z4156,Z657,Z657⟩,⟨(R Z1472 u30 30),(R Z4903 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u106 Z2271 106),Z5811,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7024 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z987 4),Z4406,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1773,Z5192,Z1773,Z1773⟩,⟨Z2645,(R Z6224 u47 47),Z2645,Z2645⟩,⟨Z3451,(R Z7295 u16 16),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R Z7300 u16 16),(R u1 Z6 1)⟩,⟨(R u68 Z1004 68),Z4414,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,Z5205,Z1788,Z1788⟩,⟨Z2660,(R Z6254 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),Z3691,(R Z7456 u16 16),(R u68 Z174 68)⟩,⟨Z1150,(R Z4679 u114 114),Z1150,Z1150⟩,⟨Z1965,(R Z5365 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2781 117),(R Z6546 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,Z7683,(R u1 Z398 1)⟩,⟨Z1302,(R Z4794 u78 78),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5662,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2936 121),(R Z6844 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4167 u114 114),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1478,(R Z5065 u109 109),Z1478,Z1478⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5816,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7042,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3530,(R Z7367 u47 47),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),Z4506,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),Z5256,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,(R (R Z6310 u16 16) u30 30),Z2689,Z2689⟩⟩,⟨⟨Z243,Z3735,(R (R Z7476 u16 16) u47 47),Z243⟩,⟨Z1172,Z4705,Z1172,Z1172⟩,⟨(R Z2003 u47 47),Z5409,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2822 53),Z6682,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z3979 u78 78),(R Z7764 u30 30),(R Z466 u42 42)⟩,⟨Z1335,(R Z4840 u78 78),Z1335,Z1335⟩,⟨(R u106 Z2179 106),(R Z5697 u114 114),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2955 57),Z6904,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4206,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5106,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z5854 u114 114),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u128 Z3245 128),Z7112,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨Z88,Z3587,(R Z7412 u16 16),Z88⟩,⟨(R Z1101 u30 30),(R Z4598 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u68 Z1863 68),(R Z5290 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6350,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3786,Z7518,(R u15 Z290 15)⟩,⟨(R u32 Z1196 32),Z4732,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2026,(R Z5534 u109 109),Z2026,Z2026⟩,⟨(R Z2884 u64 64),Z6760,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4018 u78 78) u109 109),Z7821,(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),(R (R Z4868 u78 78) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2219,(R Z5727 u109 109),Z2219,Z2219⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6941 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z913 u114 114),Z4259,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u91 Z1592 91),(R Z5142 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2491 112),Z5870,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3337,(R Z7189 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3635,(R Z7437 u16 16),(R u4 Z157 4)⟩,⟨Z1121,(R Z4630 u109 109),Z1121,Z1121⟩,⟨Z1928,Z5312,Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R Z6454 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3832,Z7641,(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R Z4772 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2061 112),(R Z5576 u114 114),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2914 57),(R Z6796 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4046 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1422 91),(R (R Z4892 u78 78) u114 114),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2239,(R Z5792 u109 109),Z2239,Z2239⟩,⟨(R u128 Z3091 128),Z6980,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u91 Z958 91),Z4308,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1703 65),(R Z5179 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,(R Z6112 u16 16),Z2581,Z2581⟩,⟨Z3384,(R Z7245 u47 47),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R (R Z7304 u16 16) u47 47),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z4470,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1802,Z5224,Z1802,Z1802⟩,⟨Z2667,Z6272,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3716,(R Z7462 u16 16),(R u1 Z186 1)⟩,⟨Z1155,(R Z4686 u114 114),Z1155,Z1155⟩,⟨Z1970,Z5387,Z1970,Z1970⟩,⟨(R u117 Z2788 117),(R (R Z6558 u30 30) u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R Z7715 u47 47),(R u65 Z422 65)⟩,⟨(R Z1313 u30 30),(R Z4798 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 Z2125 121),Z5676,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),(R Z6860 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4171,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1487,Z5071,Z1487,Z1487⟩,⟨(R Z2318 u47 47),(R (R Z5826 u109 109) u114 114),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u128 Z3199 128),(R Z7065 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R Z7389 u47 47),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z4534,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),Z5266,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2709,(R Z6318 u16 16),Z2709,Z2709⟩⟩,⟨⟨Z251,Z3741,(R Z7481 u16 16),Z251⟩,⟨Z1177,Z4715,Z1177,Z1177⟩,⟨Z2010,Z5414,Z2010,Z2010⟩,⟨(R u117 Z2836 117),(R Z6702 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3986 u78 78),(R Z7788 u47 47),(R Z487 u78 78)⟩,⟨Z1339,(R Z4845 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2183 106),Z5704,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6915,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4222 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5111,Z1553,Z1553⟩,⟨(R u112 Z2433 112),(R Z5858 u114 114),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u128 Z3291 128),(R (R Z7134 u30 30) u47 47),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R (R Z7420 u16 16) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,Z4608,Z1105,Z1105⟩,⟨(R u53 Z1874 53),(R Z5300 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z6370,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z311,Z3799,Z7553,Z311⟩,⟨Z1205,(R Z4756 u78 78),Z1205,Z1205⟩,⟨Z2033,Z5541,Z2033,Z2033⟩,⟨(R u128 Z2894 128),(R Z6779 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4026 u78 78) u114 114),(R Z7827 u47 47),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),(R Z4873 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2223,(R Z5731 u109 109),Z2223,Z2223⟩,⟨(R u121 Z3039 121),Z6947,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z917,Z4280,Z917,Z917⟩,⟨(R u32 Z1611 32),(R Z5159 u114 114),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z5970 u16 16),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3352,(R Z7193 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,(R (R Z7441 u16 16) u47 47),(R u68 Z162 68)⟩,⟨Z1125,(R Z4637 u109 109),Z1125,Z1125⟩,⟨Z1939,Z5335,Z1939,Z1939⟩,⟨(R u117 Z2752 117),Z6471,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3841,(R (R Z7649 u30 30) u47 47),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R (R Z4778 u78 78) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2067 112),Z5580,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2920 57),Z6812,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4127,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1430 91),(R Z4896 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2250,(R Z5802 u114 114),Z2250,Z2250⟩,⟨Z3098,Z7002,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z973 4),Z4386,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1740 106),Z5183,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2613,Z6162,Z2613,Z2613⟩,⟨Z3415,(R Z7275 u47 47),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R Z7329 u47 47),(R u1 Z16 1)⟩,⟨Z1023,(R Z4483 u109 109),Z1023,Z1023⟩,⟨Z1813,Z5231,Z1813,Z1813⟩,⟨Z2671,(R Z6282 u47 47),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3722,(R Z7466 u16 16),(R u65 Z208 65)⟩,⟨Z1161,(R Z4692 u114 114),Z1161,Z1161⟩,⟨Z1974,(R Z5393 u109 109),Z1974,Z1974⟩,⟨(R u53 Z2808 53),(R Z6592 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R Z7727 u47 47),(R u65 Z430 65)⟩,⟨Z1319,(R (R Z4818 u78 78) u109 109),Z1319,Z1319⟩,⟨(R u106 Z2169 106),(R Z5683 u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2944 121),(R Z6878 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),Z4178,(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,⟨Z1498,(R Z5080 u109 109),Z1498,Z1498⟩,⟨Z2348,(R Z5831 u109 109),Z2348,Z2348⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7073 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,(R Z7399 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z4546,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),Z5281,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2715 u114 114),(R Z6328 u16 16),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z270,Z3756,Z7490,Z270⟩,⟨Z1181,Z4721,Z1181,Z1181⟩,⟨Z2016,Z5521,Z2016,Z2016⟩,⟨(R u117 Z2846 117),Z6727,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z3996 u78 78),(R Z7800 u47 47),(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),(R Z4850 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2187 106),(R Z5717 u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3000 57),(R Z6933 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z877,Z4238,Z877,Z877⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5129,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2481 112),(R Z5862 u114 114),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7155 u47 47),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3614,(R Z7428 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,Z4614,Z1113,Z1113⟩,⟨(R u53 Z1891 53),Z5304,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2739 117),Z6394,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3809,(R Z7575 u47 47),(R Z329 u79 79)⟩,⟨Z1218,(R (R Z4762 u78 78) u114 114),Z1218,Z1218⟩,⟨(R Z2052 u48 48),Z5557,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u128 Z2899 128),(R (R Z6783 u16 16) u30 30),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4034 u78 78),(R Z7840 u47 47),(R u68 Z586 68)⟩,⟨(R u91 Z1392 91),(R (R Z4878 u78 78) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2230,Z5746,Z2230,Z2230⟩,⟨Z3072,(R Z6961 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R Z938 u27 27),(R Z4284 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5164,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6006,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3359,(R Z7197 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3679,(R (R Z7447 u16 16) u30 30),(R u68 Z166 68)⟩,⟨Z1129,(R Z4644 u109 109),Z1129,Z1129⟩,⟨Z1949,Z5339,Z1949,Z1949⟩,⟨(R u53 Z2756 53),(R Z6494 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3860,Z7661,(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z4782 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z5584,Z2072,Z2072⟩,⟨(R u57 Z2928 57),Z6823,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4153,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1469 u30 30),(R Z4900 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5808,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7010,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4391 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,Z5188,Z1765,Z1765⟩,⟨Z2636,(R Z6194 u30 30),Z2636,Z2636⟩,⟨Z3422,(R Z7290 u47 47),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7350 u47 47),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z4494,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1817,Z5249,Z1817,Z1817⟩,⟨Z2677,(R Z6298 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3729,(R (R Z7471 u16 16) u47 47),(R u65 Z218 65)⟩,⟨Z1165,Z4698,Z1165,Z1165⟩,⟨Z1984,(R Z5404 u114 114),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6646,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z452,(R Z3951 u114 114),(R (R Z7751 u30 30) u47 47),Z452⟩,⟨Z1326,(R Z4823 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2175 106),(R Z5693 u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2948 57),Z6897,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4186,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1535,Z5085,Z1535,Z1535⟩,⟨Z2368,(R Z5835 u109 109),Z2368,Z2368⟩,⟨(R Z3237 u47 47),(R Z7078 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,(R Z7407 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z4589 u109 109),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R (R Z5286 u109 109) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R Z6336 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3778,(R Z7502 u30 30),(R Z279 u78 78)⟩,⟨(R u32 Z1187 32),Z4726,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2022,Z5529,Z2022,Z2022⟩,⟨Z2878,Z6736,Z2878,Z2878⟩⟩,⟨⟨Z546,(R Z4006 u78 78),(R Z7809 u47 47),Z546⟩,⟨(R u91 Z1375 91),(R Z4855 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,Z5722,Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R Z6937 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z888,Z4247,Z888,Z888⟩,⟨Z1568,Z5134,Z1568,Z1568⟩,⟨(R u128 (R u112 Z2486 112) 128),Z5866,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨(R u128 (R u112 Z3307 112) 128),(R Z7167 u47 47),(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3618,(R Z7432 u16 16),(R u4 Z150 4)⟩,⟨Z1117,(R (R Z4625 u109 109) u114 114),Z1117,Z1117⟩,⟨(R u117 Z1909 117),Z5308,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6426,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z3828,Z7606,Z334⟩,⟨(R Z1230 u96 96),(R Z4766 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2056 u48 48),(R Z5563 u109 109),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u128 Z2903 128),(R Z6788 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4040 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1407 32),(R (R Z4882 u78 78) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2235,Z5751,Z2235,Z2235⟩,⟨(R u128 Z3083 128),(R Z6972 u30 30),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z943 u27 27),Z4298,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1692 65),(R Z5169 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6062 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R Z7212 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3684,(R (R Z7451 u16 16) u30 30),(R u68 Z170 68)⟩,⟨Z1134,(R Z4648 u109 109),Z1134,Z1134⟩,⟨Z1959,Z5358,Z1959,Z1959⟩,⟨(R u53 Z2760 53),Z6526,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,Z3866,(R Z7675 u47 47),Z384⟩,⟨(R u121 Z1279 121),(R Z4788 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z5655 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z6829 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z659,(R Z4157 u109 109),Z659,Z659⟩,⟨Z1473,Z5057,Z1473,Z1473⟩,⟨(R u106 Z2272 106),Z5812,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7028 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z989 4),Z4409,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1776,Z5194,Z1776,Z1776⟩,⟨Z2646,(R Z6234 u16 16),Z2646,Z2646⟩,⟨Z3455,(R Z7296 u16 16),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R Z7301 u16 16),(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),Z4416,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,Z5206,Z1790,Z1790⟩,⟨Z2661,(R Z6256 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z175,Z3692,(R Z7457 u16 16),Z175⟩,⟨Z1151,(R Z4681 u114 114),Z1151,Z1151⟩,⟨Z1966,Z5371,Z1966,Z1966⟩,⟨(R u117 Z2782 117),(R Z6550 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R (R Z7694 u30 30) u47 47),(R u65 Z415 65)⟩,⟨Z1308,(R Z4795 u78 78),Z1308,Z1308⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5672 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),(R (R Z6845 u30 30) u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4168 u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1479,(R Z5067 u114 114),Z1479,Z1479⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z5823 u109 109) u114 114),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7049,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,Z7377,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z4510,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),Z5257,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2697,(R (R Z6312 u16 16) u30 30),Z2697,Z2697⟩⟩,⟨⟨Z248,Z3737,(R Z7477 u16 16),Z248⟩,⟨Z1174,Z4706,Z1174,Z1174⟩,⟨Z2004,Z5411,Z2004,Z2004⟩,⟨(R u117 Z2833 117),(R Z6690 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z3980 u78 78),(R Z7773 u47 47),(R u106 Z470 106)⟩,⟨Z1336,(R (R Z4841 u78 78) u109 109),Z1336,Z1336⟩,⟨(R u106 Z2180 106),Z5698,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2973 121),(R Z6907 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4210,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5107 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2388 112),(R Z5855 u114 114),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u128 Z3246 128),(R Z7115 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,(R Z7414 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1102 u30 30),Z4601,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u68 Z1864 68),(R Z5291 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6354,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z296 15),Z3787,(R (R Z7528 u30 30) u47 47),(R u15 Z296 15)⟩,⟨(R u32 Z1197 32),(R Z4751 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2027,Z5538,Z2027,Z2027⟩,⟨(R Z2885 u64 64),(R Z6761 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4019 u78 78) u109 109),Z7823,(R u4 Z561 4)⟩,⟨(R u91 Z1385 91),(R (R Z4870 u78 78) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2220,(R Z5728 u109 109),Z2220,Z2220⟩,⟨(R u121 Z3036 121),(R Z6942 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z914 u114 114),Z4266,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1594,Z5145,Z1594,Z1594⟩,⟨(R u128 (R u112 Z2492 112) 128),Z5871,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3339,(R Z7190 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3637,(R Z7438 u16 16),(R u4 Z158 4)⟩,⟨Z1122,(R Z4632 u109 109),Z1122,Z1122⟩,⟨Z1931,Z5328,Z1931,Z1931⟩,⟨(R u117 Z2749 117),Z6466,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3833,(R Z7645 u30 30),(R u4 Z347 4)⟩,⟨Z1235,(R Z4773 u78 78),Z1235,Z1235⟩,⟨Z2062,Z5577,Z2062,Z2062⟩,⟨(R u57 Z2916 57),Z6798,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4048 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u91 Z1423 91),(R (R Z4893 u78 78) u114 114),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2240,(R Z5793 u109 109),Z2240,Z2240⟩,⟨(R u128 Z3095 128),(R Z6989 u47 47),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u91 Z961 91),Z4310,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1706,(R Z5180 u114 114),Z1706,Z1706⟩,⟨Z2582,(R Z6130 u30 30),Z2582,Z2582⟩,⟨Z3385,(R (R Z7254 u30 30) u47 47),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7305 u16 16),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z4478,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1803,Z5226,Z1803,Z1803⟩,⟨Z2668,Z6274,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z202 65),Z3718,(R Z7463 u16 16),(R u65 Z202 65)⟩,⟨Z1157,(R Z4689 u114 114),Z1157,Z1157⟩,⟨Z1971,Z5389,Z1971,Z1971⟩,⟨(R u117 Z2789 117),(R (R Z6560 u30 30) u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,Z7719,(R u65 Z424 65)⟩,⟨(R Z1314 u30 30),(R Z4814 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2164 106),Z5677,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),(R Z6871 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4174,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1495,Z5072,Z1495,Z1495⟩,⟨(R Z2319 u47 47),(R (R Z5827 u109 109) u114 114),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u128 Z3200 128),(R Z7070 u16 16),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,Z7390,(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z4538,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),Z5267,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2710,(R Z6322 u16 16),Z2710,Z2710⟩⟩,⟨⟨Z253,Z3743,(R (R Z7483 u16 16) u47 47),Z253⟩,⟨Z1178,Z4716,Z1178,Z1178⟩,⟨Z2012,Z5415,Z2012,Z2012⟩,⟨(R u117 Z2843 117),(R Z6716 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R Z3988 u78 78),(R Z7791 u47 47),Z493⟩,⟨Z1340,(R Z4846 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2184 106),Z5705,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2979 121),(R Z6917 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z859,(R Z4223 u109 109),Z859,Z859⟩,⟨(R u32 Z1555 32),Z5112,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2435 112),(R Z5859 u114 114),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u128 Z3292 128),(R Z7142 u47 47),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R Z7423 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,Z4610,Z1107,Z1107⟩,⟨(R u53 Z1879 53),(R Z5301 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z6377,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,Z3801,(R Z7554 u47 47),Z317⟩,⟨Z1209,(R Z4757 u78 78),Z1209,Z1209⟩,⟨Z2040,(R Z5551 u109 109),Z2040,Z2040⟩,⟨(R u128 Z2896 128),(R Z6780 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4029 u78 78),(R Z7834 u47 47),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),(R Z4874 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2224,(R Z5738 u114 114),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6950,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z918,(R Z4281 u109 109),Z918,Z918⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5160,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z5972 u16 16),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3353,(R Z7194 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7442 u16 16),(R u68 Z163 68)⟩,⟨Z1126,(R Z4638 u109 109),Z1126,Z1126⟩,⟨Z1942,Z5336,Z1942,Z1942⟩,⟨Z2753,Z6474,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R Z7650 u30 30),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4779 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2068,Z5581,Z2068,Z2068⟩,⟨(R u57 Z2921 57),Z6818,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4133,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1435,(R Z4897 u78 78),Z1435,Z1435⟩,⟨Z2252,(R Z5804 u114 114),Z2252,Z2252⟩,⟨Z3102,Z7003,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z976 4),Z4387,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1743 106),Z5184,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,Z6170,Z2623,Z2623⟩,⟨Z3417,(R Z7280 u47 47),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7334,(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z4490 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1814,Z5232,Z1814,Z1814⟩,⟨Z2673,(R Z6284 u47 47),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z212 65),Z3725,(R Z7468 u16 16),(R u65 Z212 65)⟩,⟨Z1162,Z4693,Z1162,Z1162⟩,⟨Z1975,(R Z5394 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2809 53),Z6594,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,Z7728,(R u65 Z431 65)⟩,⟨Z1320,(R (R Z4820 u78 78) u114 114),Z1320,Z1320⟩,⟨(R u106 Z2171 106),(R Z5684 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2945 121),(R Z6886 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),Z4182,(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,⟨Z1499,(R Z5082 u114 114),Z1499,Z1499⟩,⟨Z2356,(R Z5832 u109 109),Z2356,Z2356⟩,⟨(R Z3233 u64 64),(R Z7075 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3563,(R Z7400 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,Z4548,Z1070,Z1070⟩,⟨(R u68 Z1851 68),Z5282,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2716 u114 114),(R Z6330 u16 16),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3763,Z7495,(R Z275 u78 78)⟩,⟨Z1182,Z4722,Z1182,Z1182⟩,⟨Z2018,Z5523,Z2018,Z2018⟩,⟨(R u117 Z2847 117),(R Z6728 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4002 u78 78),Z7803,(R u91 Z529 91)⟩,⟨(R u91 Z1372 91),(R (R Z4851 u78 78) u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2188 106),(R Z5719 u114 114),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3001 57),(R Z6934 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z879,Z4242,Z879,Z879⟩,⟨(R u32 Z1562 32),(R Z5130 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z5863,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨(R u128 Z3301 128),Z7159,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3615,(R Z7429 u16 16),(R u4 Z144 4)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R u117 Z1900 117),Z5305,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z6402,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z3823,Z7576,Z330⟩,⟨Z1221,(R Z4763 u78 78),Z1221,Z1221⟩,⟨Z2053,(R (R Z5560 u109 109) u114 114),Z2053,Z2053⟩,⟨(R u128 Z2900 128),(R Z6784 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4036 u78 78),(R Z7843 u47 47),(R u68 Z587 68)⟩,⟨(R u91 Z1393 91),(R (R Z4879 u78 78) u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2232,Z5747,Z2232,Z2232⟩,⟨(R Z3073 u64 64),Z6964,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z940,(R Z4290 u114 114),Z940,Z940⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5166 u109 109) u114 114),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u112 Z2502 112),Z6022,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3372,(R Z7198 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3680,(R (R Z7448 u16 16) u30 30),(R u68 Z167 68)⟩,⟨Z1130,(R Z4645 u109 109),Z1130,Z1130⟩,⟨Z1951,Z5354,Z1951,Z1951⟩,⟨(R u53 Z2757 53),Z6509,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3861,Z7663,(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4783 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2073 112),Z5585,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2929 57),Z6825,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4154,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1470 u30 30),(R Z4901 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5809,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7013 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4397 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1770,Z5189,Z1770,Z1770⟩,⟨Z2637,Z6218,Z2637,Z2637⟩,⟨Z3427,(R Z7293 u16 16),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7353 u30 30),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),Z4498,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1818,(R Z5250 u109 109),Z1818,Z1818⟩,⟨Z2679,(R Z6300 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z219 65),Z3730,(R Z7472 u16 16),(R u65 Z219 65)⟩,⟨Z1166,Z4701,Z1166,Z1166⟩,⟨(R Z1998 u47 47),(R Z5405 u114 114),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),(R Z6662 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,Z3955,(R Z7755 u30 30),Z461⟩,⟨Z1328,(R Z4824 u78 78),Z1328,Z1328⟩,⟨(R u106 Z2176 106),(R Z5694 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2950 57),(R Z6898 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4187,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,Z5086,Z1544,Z1544⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z5836 u109 109),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u128 Z3242 128),(R (R Z7079 u16 16) u47 47),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,(R (R Z7408 u16 16) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1097 u30 30),(R Z4590 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u68 Z1859 68),(R Z5287 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z6338 u16 16) u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3780,Z7503,(R Z280 u78 78)⟩,⟨Z1189,Z4729,Z1189,Z1189⟩,⟨Z2023,Z5530,Z2023,Z2023⟩,⟨(R Z2880 u64 64),Z6742,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4008 u78 78),Z7810,(R u4 Z548 4)⟩,⟨(R u91 Z1377 91),(R Z4856 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2210 u47 47),Z5723,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),(R Z6938 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z895,Z4248,Z895,Z895⟩,⟨(R u15 Z1569 15),Z5135,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2487 112),Z5867,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z7173 u16 16),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3619,(R (R Z7434 u16 16) u30 30),(R u4 Z151 4)⟩,⟨Z1118,(R (R Z4626 u109 109) u114 114),Z1118,Z1118⟩,⟨(R u117 Z1913 117),Z5309,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6436,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R Z7615 u47 47),(R u4 Z335 4)⟩,⟨Z1231,(R Z4767 u78 78),Z1231,Z1231⟩,⟨(R u112 Z2058 112),(R Z5564 u109 109),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2904,(R Z6789 u16 16),Z2904,Z2904⟩⟩,⟨⟨Z595,(R Z4041 u78 78),Z595,Z595⟩,⟨(R u32 Z1412 32),(R (R Z4889 u78 78) u114 114),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2236,Z5752,Z2236,Z2236⟩,⟨(R u128 Z3084 128),Z6973,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u91 Z948 91),Z4301,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1694 65),(R Z5170 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6077,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3686,(R Z7453 u16 16),(R u68 Z171 68)⟩,⟨Z1135,(R Z4673 u114 114),Z1135,Z1135⟩,⟨Z1961,Z5359,Z1961,Z1961⟩,⟨(R u53 Z2761 53),(R Z6534 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z3868,Z7676,Z387⟩,⟨(R u121 Z1280 121),(R Z4790 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5658,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6833,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z661,(R Z4158 u109 109),Z661,Z661⟩,⟨Z1474,Z5059,Z1474,Z1474⟩,⟨(R u112 Z2274 112),Z5813,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R Z7031 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z990 4),Z4410,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1779,Z5197,Z1779,Z1779⟩,⟨Z2647,(R Z6236 u16 16),Z2647,Z2647⟩,⟨Z3456,(R (R Z7297 u16 16) u30 30),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R Z7302 u16 16),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),Z4418,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1796,Z5207,Z1796,Z1796⟩,⟨Z2665,Z6260,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z176 1),Z3694,(R (R Z7458 u16 16) u47 47),(R u1 Z176 1)⟩,⟨Z1153,(R Z4682 u114 114),Z1153,Z1153⟩,⟨Z1968,Z5372,Z1968,Z1968⟩,⟨(R u117 Z2783 117),(R Z6554 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R Z7702 u47 47),(R u65 Z418 65)⟩,⟨(R Z1310 u30 30),(R Z4796 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5674 u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2938 121),Z6850,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4169,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1481,Z5069,Z1481,Z1481⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z5824 u109 109) u114 114),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3183 u30 30),(R Z7050 u47 47),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,(R Z7380 u47 47),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z4520,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),(R Z5260 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,(R Z6314 u16 16),Z2700,Z2700⟩⟩,⟨⟨Z249,Z3738,(R Z7479 u16 16),Z249⟩,⟨Z1175,Z4713,Z1175,Z1175⟩,⟨Z2007,Z5412,Z2007,Z2007⟩,⟨(R u117 Z2834 117),(R Z6692 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z3982 u78 78),(R Z7779 u47 47),(R u106 Z476 106)⟩,⟨Z1337,(R (R Z4843 u78 78) u114 114),Z1337,Z1337⟩,⟨(R u106 Z2181 106),Z5701,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6910,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4218,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1551 u78 78),(R Z5109 u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u106 Z2391 106),(R Z5856 u114 114),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 Z3247 128),Z7116,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7418 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,Z4602,Z1103,Z1103⟩,⟨Z1865,(R Z5298 u114 114),Z1865,Z1865⟩,⟨(R u53 Z2731 53),Z6358,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3789,(R Z7536 u47 47),(R u15 Z301 15)⟩,⟨(R u32 Z1200 32),(R Z4752 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2028,Z5539,Z2028,Z2028⟩,⟨(R u128 Z2890 128),(R Z6764 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4020 u78 78) u109 109),(R Z7824 u47 47),(R u4 Z566 4)⟩,⟨(R u91 Z1386 91),(R Z4871 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2221,(R Z5729 u109 109),Z2221,Z2221⟩,⟨(R u121 Z3037 121),(R (R Z6943 u16 16) u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z915 u114 114),Z4270,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u91 Z1597 91),Z5147,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z5872,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3341,(R Z7191 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,(R Z7439 u16 16),(R u68 Z160 68)⟩,⟨Z1123,(R Z4634 u109 109),Z1123,Z1123⟩,⟨Z1935,Z5329,Z1935,Z1935⟩,⟨(R u117 Z2750 117),Z6469,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R Z7646 u30 30),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z4775 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2064 112),Z5578,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2917 57),Z6800,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,⟨(R u91 Z1424 91),(R Z4894 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2241,(R Z5794 u109 109),Z2241,Z2241⟩,⟨(R u128 Z3096 128),(R (R Z6998 u30 30) u47 47),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z966,Z4311,Z966,Z966⟩,⟨Z1712,(R Z5181 u114 114),Z1712,Z1712⟩,⟨Z2583,Z6145,Z2583,Z2583⟩,⟨Z3412,(R Z7262 u47 47),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,(R Z7317 u47 47),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z4481 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1805,(R Z5227 u109 109),Z1805,Z1805⟩,⟨Z2669,Z6280,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z206 65),Z3719,(R Z7464 u16 16),(R u65 Z206 65)⟩,⟨Z1158,(R Z4690 u114 114),Z1158,Z1158⟩,⟨Z1972,(R (R Z5391 u109 109) u114 114),Z1972,Z1972⟩,⟨Z2806,(R Z6562 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R Z7720 u47 47),(R u65 Z427 65)⟩,⟨Z1315,(R Z4815 u78 78),Z1315,Z1315⟩,⟨(R u106 Z2166 106),Z5678,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2942 121),Z6872,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4175,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1496,Z5074,Z1496,Z1496⟩,⟨Z2320,(R Z5828 u109 109),Z2320,Z2320⟩,⟨Z3209,(R Z7071 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,(R Z7392 u47 47),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z4542,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),(R Z5277 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2713 u114 114),(R Z6324 u16 16),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z254,Z3745,(R Z7484 u16 16),Z254⟩,⟨Z1179,Z4718,Z1179,Z1179⟩,⟨Z2013,Z5416,Z2013,Z2013⟩,⟨(R u117 Z2844 117),Z6722,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z3993 u78 78),(R Z7794 u47 47),(R u15 Z500 15)⟩,⟨(R u91 Z1368 91),(R Z4847 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2185 106),Z5706,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6928,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z864,(R Z4230 u114 114),Z864,Z864⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5114,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2444,(R Z5860 u114 114),Z2444,Z2444⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7146,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R (R Z7424 u16 16) u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨(R u53 Z1885 53),(R Z5302 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z6388,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,Z3803,Z7562,Z323⟩,⟨Z1212,(R Z4759 u78 78),Z1212,Z1212⟩,⟨Z2046,Z5555,Z2046,Z2046⟩,⟨Z2897,(R Z6781 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z581 68),(R Z4032 u78 78),Z7835,(R u68 Z581 68)⟩,⟨(R u91 Z1390 91),(R Z4875 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2226,(R Z5742 u114 114),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6953,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z924,(R Z4282 u109 109),Z924,Z924⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5161,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u112 Z2498 112),Z5982,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3355,(R Z7195 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R (R Z7444 u16 16) u30 30),(R u68 Z164 68)⟩,⟨Z1127,(R Z4641 u109 109),Z1127,Z1127⟩,⟨Z1943,Z5337,Z1943,Z1943⟩,⟨(R u53 Z2754 53),(R Z6482 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3858,(R Z7657 u47 47),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z4780 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2070 112),Z5582,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2922 57),(R Z6819 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4142,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1446 u96 96),(R Z4898 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5806 u114 114),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7006 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4388,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1749 106),Z5186,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2634,(R Z6174 u16 16),Z2634,Z2634⟩,⟨Z3418,(R Z7284 u47 47),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7340 u47 47),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z4491 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,Z5233,Z1815,Z1815⟩,⟨Z2674,Z6286,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),Z3726,(R Z7469 u16 16),(R u65 Z213 65)⟩,⟨Z1163,Z4694,Z1163,Z1163⟩,⟨Z1976,(R Z5395 u109 109),Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R Z6618 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,Z3885,(R Z7742 u30 30),Z436⟩,⟨Z1322,(R Z4821 u78 78),Z1322,Z1322⟩,⟨(R u106 Z2173 106),(R Z5685 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2946,Z6892,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),Z4184,(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,⟨Z1531,Z5083,Z1531,Z1531⟩,⟨Z2357,(R Z5833 u109 109),Z2357,Z2357⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7076 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3564,(R (R Z7401 u16 16) u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z4551,Z1076,Z1076⟩,⟨(R u68 Z1853 68),Z5283,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,(R Z6332 u16 16),Z2717,Z2717⟩⟩,⟨⟨(R Z276 u78 78),Z3775,Z7499,(R Z276 u78 78)⟩,⟨(R u32 Z1184 32),Z4724,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2020,(R Z5524 u109 109),Z2020,Z2020⟩,⟨(R u117 Z2848 117),(R Z6733 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4004 u78 78),(R Z7805 u47 47),(R u91 Z535 91)⟩,⟨(R u91 Z1373 91),(R (R Z4853 u78 78) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z6935 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,Z4245,Z882,Z882⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5132 u114 114),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 Z2484 112),Z5864,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R u128 (R u112 Z3302 112) 128),(R Z7160 u47 47),(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3616,(R Z7430 u16 16),(R u4 Z145 4)⟩,⟨Z1115,Z4618,Z1115,Z1115⟩,⟨(R u117 Z1903 117),Z5306,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6422,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3826,Z7586,(R Z332 u79 79)⟩,⟨Z1224,(R Z4764 u78 78),Z1224,Z1224⟩,⟨(R Z2054 u48 48),(R Z5561 u109 109),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2901,(R Z6786 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),(R Z4037 u78 78),(R Z7846 u47 47),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z4880 u78 78) u109 109),Z1394,Z1394⟩,⟨Z2233,Z5748,Z2233,Z2233⟩,⟨(R Z3074 u64 64),Z6965,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z941 u27 27),Z4293,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u1 Z1663 1),(R Z5167 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6042 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R (R Z7199 u16 16) u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3682,(R (R Z7449 u16 16) u30 30),(R u68 Z168 68)⟩,⟨Z1131,(R Z4646 u109 109),Z1131,Z1131⟩,⟨Z1954,(R Z5355 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2758 53),Z6514,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3862,(R Z7670 u47 47),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4785 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 Z2076 112),Z5586,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2930 121),(R Z6826 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4155,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1471 u30 30),(R Z4902 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2270 106),Z5810,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7019 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4398 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1771,Z5191,Z1771,Z1771⟩,⟨Z2639,(R Z6222 u47 47),Z2639,Z2639⟩,⟨Z3428,(R Z7294 u16 16),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R Z7358 u30 30),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z4499,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),Z5254,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,(R Z6302 u16 16),Z2683,Z2683⟩⟩,⟨⟨Z225,Z3732,(R Z7474 u16 16),Z225⟩,⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z2000,(R Z5407 u114 114),Z2000,Z2000⟩,⟨(R u53 Z2820 53),Z6666,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3971,(R (R Z7760 u30 30) u47 47),(R Z462 u42 42)⟩,⟨Z1330,(R Z4825 u78 78),Z1330,Z1330⟩,⟨(R u106 Z2177 106),(R Z5695 u114 114),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),(R Z6902 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4190,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5087,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z5837 u109 109),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u128 Z3243 128),(R Z7080 u16 16),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R Z7409 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4592 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u68 Z1860 68),(R Z5288 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),(R (R Z6340 u16 16) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3783,Z7506,Z281⟩,⟨(R u32 Z1190 32),Z4730,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2024,Z5531,Z2024,Z2024⟩,⟨(R Z2881 u64 64),(R Z6745 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4016 u78 78),(R Z7812 u47 47),(R u4 Z554 4)⟩,⟨(R u91 Z1379 91),(R Z4857 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2212 u47 47),Z5724,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3027 121),(R Z6939 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z901,Z4250,Z901,Z901⟩,⟨(R u15 Z1573 15),Z5136,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z5868,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3317,(R Z7185 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3620,(R Z7435 u16 16),(R u4 Z154 4)⟩,⟨Z1119,(R (R Z4628 u109 109) u114 114),Z1119,Z1119⟩,⟨(R Z1919 u109 109),Z5310,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),Z6442,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,Z7635,(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),(R Z4768 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2059,(R Z5565 u109 109),Z2059,Z2059⟩,⟨(R u128 Z2905 128),(R (R Z6790 u16 16) u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z599,(R Z4042 u78 78),Z599,Z599⟩,⟨(R u32 Z1413 32),(R (R Z4890 u78 78) u114 114),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2237,(R (R Z5790 u109 109) u114 114),Z2237,Z2237⟩,⟨(R u128 Z3085 128),Z6976,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z950,Z4302,Z950,Z950⟩,⟨(R u65 Z1698 65),(R Z5171 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6106,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,(R Z7224 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3689,(R Z7454 u16 16),(R u68 Z172 68)⟩,⟨Z1137,(R Z4677 u114 114),Z1137,Z1137⟩,⟨Z1962,Z5360,Z1962,Z1962⟩,⟨(R u53 Z2762 53),(R Z6538 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R Z7679 u47 47),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z4791 u78 78) u109 109),Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z5660,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R Z6836 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z670,(R Z4165 u114 114),Z670,Z670⟩,⟨Z1475,Z5061,Z1475,Z1475⟩,⟨(R u112 Z2275 112),Z5814,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u64 64),(R Z7034 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z999 68),Z4411,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,(R Z5200 u109 109),Z1782,Z1782⟩,⟨Z2649,Z6244,Z2649,Z2649⟩,⟨Z3458,(R Z7298 u16 16),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41944 ok41944)
