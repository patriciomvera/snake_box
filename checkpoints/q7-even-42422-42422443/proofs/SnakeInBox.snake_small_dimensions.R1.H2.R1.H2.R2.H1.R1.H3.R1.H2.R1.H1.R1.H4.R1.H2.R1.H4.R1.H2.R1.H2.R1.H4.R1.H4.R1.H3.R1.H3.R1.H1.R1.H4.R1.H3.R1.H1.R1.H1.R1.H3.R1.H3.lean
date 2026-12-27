import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s9683 : Store4 := (node (node (node (node (node (lf 1335429) (lf 8389566565) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 8926183452) (lf 15503581351) (lf 15503581351)) (node (lf 12685107381) (lf 86867458637852) (lf 12685107381) (lf 12685107381)) (node (lf 1974441) (lf 1144001175227056158) (lf 1974441) (lf 1974441))) (node (node (lf 92368641507460) (lf 1711436586065756220) (lf 92368641507460) (lf 92368641507460)) (node (lf 1062952877964951692) (lf 98964972617780) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 15369609413) (lf 1135002771930857500) (lf 15369609413) (lf 15369609413)) (node (lf 2056363) (lf 9372026940224896368670) (lf 2056363) (lf 2056363))) (node (node (lf 12147925139) (lf 3391803) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 1144016568860000314) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 5772001308) (lf 1728707) (lf 1728707)) (node (lf 2072813) (lf 9372026978707803340900) (lf 2072813) (lf 2072813))) (node (node (lf 34636831121435) (lf 3441009) (lf 34636831121435) (lf 34636831121435)) (node (lf 103366241058964) (lf 1035953267547095140) (lf 103366241058964) (lf 103366241058964)) (node (lf 827491) (lf 1144052852273938460) (lf 827491) (lf 827491)) (lf 16040911023))) (node (node (node (lf 7158066364012550996100) (lf 8523800663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450153) (lf 837765197128482862) (lf 1450153) (lf 1450153)) (node (lf 16980091061) (lf 1080950779503951900) (lf 16980091061) (lf 16980091061)) (node (lf 892971) (lf 1080950779504443422) (lf 892971) (lf 892971))) (node (node (lf 711647915559436422) (lf 1720444884832141422) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 1026919680013271092) (lf 1450033) (lf 1450033)) (node (lf 6107537483) (lf 98962086723612) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 810743596478529582) (lf 7584194661) (lf 7584194661))) (node (node (lf 1269787) (lf 3440975) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 1135019265209892940) (lf 1532083) (lf 1532083)) (node (lf 1540295949585891398) (lf 125351037157404) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8523751535) (lf 14899314700) (lf 8523751535) (lf 8523751535))) (node (node (lf 122606352326807) (lf 3375485) (lf 122606352326807) (lf 122606352326807)) (node (lf 1360022) (lf 1144039658738401380) (lf 1360022) (lf 1360022)) (node (lf 1859779) (lf 9297942726354516951070) (lf 1859779) (lf 1859779)) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 1007707) (lf 1613957) (lf 1613957)) (node (lf 1532075) (lf 95666437832750) (lf 1532075) (lf 1532075)) (node (lf 12617908384) (lf 918829986595848220) (lf 12617908384) (lf 12617908384)) (node (lf 1958125) (lf 1134993975838244894) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 14093884496544902529086) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 1144013270325116980) (lf 11879702673) (lf 11879702673)) (node (lf 8707800064226900869260) (lf 1144013269854748700) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 8855473078959908634670) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738740763) (lf 3391835) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 126452763508822) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388194831515674) (lf 139646433148956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 7449927759) (lf 14899396630) (lf 7449927759) (lf 7449927759))) (node (node (lf 999886538786652302) (lf 3506557) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178124557991190806554) (lf 1135039056419192944) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13208400242012121219142) (lf 837756397344473118) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 958547))) (node (node (node (lf 1630343) (lf 2056379) (lf 1630343) (lf 1630343)) (node (lf 1062952877965000868) (lf 1135002772535476270) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1441952) (lf 95663954444316) (lf 1441952) (lf 1441952)) (node (lf 1958115) (lf 9371972897029367824414) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 1974449) (lf 1026922978548154426) (lf 1974449) (lf 1974449)) (node (lf 62128917192783) (lf 1026922976333217820) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 8855473095452583051340) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944730714125) (lf 3424615) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366241173668) (lf 125353251864666) (lf 103366241173668) (lf 103366241173668)) (node (lf 1826974) (lf 138546787385372) (lf 1826974) (lf 1826974)) (node (lf 7449731119) (lf 1818686) (lf 7449731119) (lf 7449731119))) (node (node (lf 15369412773) (lf 3441023) (lf 15369412773) (lf 15369412773)) (node (lf 33539064504349) (lf 837756396002066460) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 9371783745845017919518) (lf 1892581) (lf 1892581)) (lf 679987)))) (node (node (node (node (lf 1597573) (lf 8389566517) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 125353251864604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548475) (lf 86867861291036) (lf 1548475) (lf 1548475)) (node (lf 131956832239784) (lf 86867861749790) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 13624270987) (lf 1711436586065690684) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 98964972683316) (lf 34637770711055) (lf 34637770711055)) (node (lf 56630687948871) (lf 1144009971319816220) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 9372080983420424912926) (lf 1663147) (lf 1663147))) (node (node (lf 98966046916740) (lf 3506491) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482931) (lf 112159112216652) (lf 1482931) (lf 1482931)) (node (lf 1728659) (lf 139646433083420) (lf 1728659) (lf 1728659)) (node (lf 1941709) (lf 9298240003512342544486) (lf 1941709) (lf 1941709))) (node (node (lf 34636831121431) (lf 3457393) (lf 34636831121431) (lf 34636831121431)) (node (lf 1458342) (lf 1080989263820882020) (lf 1458342) (lf 1458342)) (node (lf 843875) (lf 783713202352799774) (lf 843875) (lf 843875)) (lf 17114718383))) (node (node (node (lf 1155205) (lf 7986798679) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 837765197262700590) (lf 1400875) (lf 1400875)) (node (lf 2072765) (lf 1134993975837704220) (lf 2072765) (lf 2072765)) (node (lf 909387) (lf 1144001175227154462) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 14093884496544902529086) (lf 10805715087) (lf 10805715087)) (node (lf 1450159) (lf 1035926879268028468) (lf 1450159) (lf 1450159)) (node (lf 6107553867) (lf 98962489376796) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 7527109347266800336942) (lf 8389533805) (lf 8389533805))) (node (node (lf 32437673631771) (lf 3457359) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466531) (lf 1144026464464650316) (lf 1466531) (lf 1466531)) (node (lf 1558312547387064394) (lf 126450683002908) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 7584211023) (lf 90169885884436) (lf 7584211023) (lf 7584211023))) (node (node (lf 122606218076311) (lf 3391869) (lf 122606218076311) (lf 122606218076311)) (node (lf 94905178124558541550665770) (lf 1080990363332509798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859747) (lf 9371729702649489375262) (lf 1859747) (lf 1859747)) (lf 16174948529))) (node (node (node (lf 1171591) (lf 1007675) (lf 1171591) (lf 1171591)) (node (lf 1400971) (lf 95666437881902) (lf 1400971) (lf 1400971)) (node (lf 1540272) (lf 95662746484764) (lf 1540272) (lf 1540272)) (node (lf 1941731) (lf 1144001175227203614) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 17114808558) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 102263507501114) (lf 16174686383) (lf 16174686383)) (node (lf 12322920481182758551622) (lf 102259816349724) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177957) (lf 8855473082258443518004) (lf 16175177957) (lf 16175177957))) (node (node (lf 102265185853586) (lf 3473755) (lf 102265185853586) (lf 102265185853586)) (node (lf 33538661720085) (lf 138547391594582) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353229) (lf 6443188252) (lf 16980353229) (lf 16980353229)) (node (lf 7449927727) (lf 14899429402) (lf 7449927727) (lf 7449927727))) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (node (lf 1126003273486450858) (lf 1144046255673950320) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 13208400242012121219110) (lf 837756398552432670) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 958515))) (node (node (node (lf 1106053) (lf 2072701) (lf 1106053) (lf 1106053)) (node (lf 1062946280492531852) (lf 1144009971790233646) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8338874188302428700867) (lf 1026916379263352860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056431) (lf 9298194927933650157598) (lf 2056431) (lf 2056431))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 1035930177802911802) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 1080966172666970140) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 1080990361923141710) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888187405) (lf 3457383) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366241173652) (lf 139646903238746) (lf 103366241173652) (lf 103366241173652)) (node (lf 17047478430) (lf 139646433230876) (lf 17047478430) (lf 17047478430)) (node (lf 17114734831) (lf 114362497499206) (lf 17114734831) (lf 17114734831))) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (node (lf 68723570860085) (lf 918821190502694940) (lf 68723570860085) (lf 68723570860085)) (node (lf 1974503) (lf 86867459031070) (lf 1974503) (lf 1974503)) (lf 2056371)))) (node (node (node (node (lf 1204363) (lf 7852564533) (lf 1204363) (lf 1204363)) (node (lf 1384615) (lf 139646903238684) (lf 1384615) (lf 1384615)) (node (lf 16980091067) (lf 1026907583170199580) (lf 16980091067) (lf 16980091067)) (node (lf 909421) (lf 1134993975838162974) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 139105000063196) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866342) (lf 98964972716084) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 13356253318) (lf 98961281417244) (lf 13356253318) (lf 13356253318)) (node (lf 9224444023323630321834) (lf 6862999539014284247086) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10671546515) (lf 3522875) (lf 10671546515) (lf 10671546515)) (node (lf 12550840499) (lf 1026932874152804428) (lf 12550840499) (lf 12550840499)) (node (lf 1728661) (lf 6040502300) (lf 1728661) (lf 1728661)) (node (lf 1957999) (lf 9372026979807314968678) (lf 1957999) (lf 1957999))) (node (node (lf 88521357615255) (lf 3482023) (lf 88521357615255) (lf 88521357615255)) (node (lf 1458326) (lf 1135032459349426276) (lf 1458326) (lf 1458326)) (node (lf 1876195) (lf 783713203023888414) (lf 1876195) (lf 1876195)) (lf 1657386792662171728))) (node (node (node (lf 1220741) (lf 1024123) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 95666437734446) (lf 3959808043) (lf 3959808043)) (node (lf 69823216705583) (lf 1144001175226662940) (lf 69823216705583) (lf 69823216705583)) (node (lf 909355) (lf 1035914782559698974) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 1720444884832141374) (lf 14026940559) (lf 14026940559)) (node (lf 16174686383) (lf 1080962875541815348) (lf 16174686383) (lf 16174686383)) (node (lf 13758980291) (lf 1035926877187244060) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 837765194242801710) (lf 8389501029) (lf 8389501029))) (node (node (lf 50029859676187) (lf 3473751) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466515) (lf 139646903238734) (lf 1466515) (lf 1466515)) (node (lf 1558312547387064346) (lf 131948912230428) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 7584210991) (lf 9932570644) (lf 7584210991) (lf 7584210991))) (node (node (lf 720663361889681550) (lf 3416479) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94905178124558541550600218) (lf 1135033558861054054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 810734800788160542) (lf 1876069) (lf 1876069)) (lf 1085498367919390896))) (node (node (node (lf 1237127) (lf 2072827) (lf 1237127) (lf 1237127)) (node (lf 12685025421) (lf 1026916381478387758) (lf 12685025421) (lf 12685025421)) (node (lf 1540256) (lf 95663283355676) (lf 1540256) (lf 1540256)) (node (lf 2056429) (lf 8855464062964560855070) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 17114808542) (lf 10134659219) (lf 10134659219)) (node (lf 1450153) (lf 102263507566650) (lf 1450153) (lf 1450153)) (node (lf 12322920480632667160590) (lf 102260621656092) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980517101) (lf 102261024571450) (lf 16980517101) (lf 16980517101))) (node (node (lf 102265185853578) (lf 3490139) (lf 102265185853578) (lf 102265185853578)) (node (lf 103915996995733) (lf 139646903238742) (lf 103915996995733) (lf 103915996995733)) (node (lf 16913244364) (lf 138546787336220) (lf 16913244364) (lf 16913244364)) (node (lf 8523735119) (lf 14899478560) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805829777) (lf 3383707) (lf 10805829777) (lf 10805829777)) (node (lf 1126003273486385306) (lf 1144052852743716988) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 108203214782563297027211302) (lf 8855274911780210950174) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 974931))) (node (node (node (lf 1187973) (lf 1711436586065756268) (lf 1187973) (lf 1187973)) (node (lf 1062952877965000844) (lf 837768495663366196) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 13758931139) (lf 1035923578652311580) (lf 13758931139) (lf 13758931139)) (node (lf 1958059) (lf 9371981904228622581790) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 3375389) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 1080966174076698682) (lf 16174686353) (lf 16174686353)) (node (lf 16107839632) (lf 1135009369000722460) (lf 16107839632) (lf 16107839632)) (node (lf 1941733) (lf 1080990361923141722) (lf 1941733) (lf 1941733))) (node (node (lf 10478020867438799962124) (lf 3375473) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 99517749035156) (lf 138547391594592) (lf 99517749035156) (lf 99517749035156)) (node (lf 23623114832) (lf 1080990361923141660) (lf 23623114832) (lf 23623114832)) (node (lf 16175194287) (lf 1818844) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342766243) (lf 3506559) (lf 11342766243) (lf 11342766243)) (node (lf 68723570860061) (lf 86866653331484) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892521) (lf 86867861684254) (lf 1892521) (lf 1892521)) (lf 1859763)))) (node (node (node (node (lf 1335443) (lf 8523800679) (lf 1335443) (lf 1335443)) (node (lf 1384613) (lf 810743599364210734) (lf 1384613) (lf 1384613)) (node (lf 1548469) (lf 1035914782559158300) (lf 1548469) (lf 1548469)) (node (lf 893003) (lf 86867861782558) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 139105000063164) (lf 13758472331) (lf 13758472331)) (node (lf 1071953480082866318) (lf 98964972765236) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15436669062) (lf 98961818288156) (lf 15436669062) (lf 15436669062)) (node (lf 1941613) (lf 810743595673223214) (lf 1941613) (lf 1941613))) (node (node (lf 86871553228934) (lf 3547567) (lf 86871553228934) (lf 86871553228934)) (node (lf 12148170915) (lf 1080976069681348684) (lf 12148170915) (lf 12148170915)) (node (lf 1810581) (lf 6443155484) (lf 1810581) (lf 1810581)) (node (lf 7584211047) (lf 2056412) (lf 7584211047) (lf 7584211047))) (node (node (lf 88521357582479) (lf 3449251) (lf 88521357582479) (lf 88521357582479)) (node (lf 11946737814) (lf 1144039658604183652) (lf 11946737814) (lf 11946737814)) (node (lf 1892579) (lf 8855220868584682405918) (lf 1892579) (lf 1892579)) (lf 1657386792662171696))) (node (node (node (lf 1351813) (lf 1040507) (lf 1351813) (lf 1351813)) (node (lf 1433771) (lf 95666437799982) (lf 1433771) (lf 1433771)) (node (lf 69823216705567) (lf 810743593928343580) (lf 69823216705567) (lf 69823216705567)) (node (lf 614443) (lf 1080950779504492574) (lf 614443) (lf 614443))) (node (node (lf 10805715085) (lf 1720444884832075838) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 1135006071070359604) (lf 11879702697) (lf 11879702697)) (node (lf 13758980235) (lf 1080962874132037660) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8412553062806469427246) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738724379) (lf 3359067) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286629) (lf 8926265430) (lf 33538930286629) (lf 33538930286629)) (node (lf 1558312547386998810) (lf 138546787303452) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 8523735143) (lf 14899380244) (lf 8523735143) (lf 8523735143))) (node (node (lf 999887088878010510) (lf 3473789) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 94905178115550791936065562) (lf 1144040758115811430) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1062975421309026468) (lf 9297969747952281223198) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 974965))) (node (node (node (lf 1368199) (lf 2089211) (lf 1368199) (lf 1368199)) (node (lf 846773498378748044) (lf 1080959577006932014) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12617908384) (lf 95663551791132) (lf 12617908384) (lf 12617908384)) (node (lf 1941675) (lf 9298185920734395400222) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 1450129) (lf 102263507599418) (lf 1450129) (lf 1450129)) (node (lf 1712209) (lf 102261024309276) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 8855473085556978401338) (lf 1974509) (lf 1974509))) (node (node (lf 18143888236565) (lf 3408225) (lf 18143888236565) (lf 18143888236565)) (node (lf 99517816152213) (lf 8926265434) (lf 99517816152213) (lf 99517816152213)) (node (lf 2080991) (lf 131948912312348) (lf 2080991) (lf 2080991)) (node (lf 8523735087) (lf 11006312484) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805821584) (lf 3408255) (lf 10805821584) (lf 10805821584)) (node (lf 1548349) (lf 810734797835190300) (lf 1548349) (lf 1548349)) (node (lf 1071983720075411622) (lf 9297996769550045495326) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 974899))) (node (node (node (lf 1384581) (lf 14020088513050675347516) (lf 1384581) (lf 1384581)) (node (lf 1062952877562298508) (lf 918833288956182580) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15369543875) (lf 1080959575597105180) (lf 15369543875) (lf 15369543875)) (node (lf 1859755) (lf 9298239963929923944478) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 3359035) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1135009369605242938) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1144016568389681180) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 8855473108646722584676) (lf 16980484301) (lf 16980484301))) (node (node (lf 1302559) (lf 3408241) (lf 1302559) (lf 1302559)) (node (lf 846776247694688404) (lf 139646903238752) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 193520556703776) (lf 1144046255204073500) (lf 193520556703776) (lf 193520556703776)) (lf 17114718439)) (node (node (lf 11745435815) (lf 3539327) (lf 11745435815) (lf 11745435815)) (node (lf 68723570810909) (lf 86867190202396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1974501) (lf 1134993975838097438) (lf 1974501) (lf 1974501)) (lf 137454121795762)))))
set_option maxRecDepth 524288 in
private def p9683 : Prog := (q (q (ReplayFast.packedGroup 6 0x80418b8223041a0a2414583a5075e01e40de80e102be0364020811f018e002405a80930131083607b83ee8243072410680fe812302440d58121062e0eb4111c0fd02dd048604881ab0392093c0b98201040604841d5804f0621048611f822302420912111c1c3044609161d7804f063508fe1d2804f061d02460d5809102e6080c1d483b3074d08d60d581728467080c07d83c483c306ac101817281af00fc01e81fe814b0784052404381ae010a115c3df00fa08aa118c23d045b0fa407541f783ee03aa114c1d7047900ee01d804683b3063c07840db81f607aa061c0c301b5042608483e48197032c04141358256076409a42278406054a112c18f029d088e03c815e843f01e410ec1bd02bd085e06080ee820309dc11b817281e706b410081728123024408080f2842b0f840a58187031608a40b941b1825e052a058c037008502be05880af0041054e0d88172826f06fc0a98136842704fc108c1290295083e095814a816b02dc05a80208223058c08841f5841607d2106c1ab049900a60b1802883d7084c13941db836e0ba20e9c1b7078505c60b18170839f083c116419d84ca098a075c21301d503c610980f081df084c0774173841a08720b7c20d0445053e108814e829708440a5414d842205320a8c21102a105ae10b81da824b023c1df40f3843203ca041c0170105006600c8124824f00640934169842e08d20b0c2170465046e0b4811a808700340214047802a011a0afc16502dd04de10a82248047004c01140bd836e0962016c01702d500a60e78172804700b401180288037083411f400184b2037402a81eb000205fc1f381db00360a1c154829d056206b41008073811a043413a401b80aa07ac1f381db000208340bf801b052a0ae4173810d03ae05ec13982e1048a081c123827f0461006e0d68203041a002c007801b0172026c0ce811903da01cc09b8293043e057c045c25704d5006e0b081db0002006c045810d02f60bbc0e982d505b60b3409f80bc8117076c16081d702f60aec1038105056d006e0d6820303b60004005800f0036075c05c809b011600e40bd82030002089c15d43e78016003c07b82e98172028213ac1d70073083401c401b82fe09d417340018036007c00082e887c708040d683c5841a087a1e1c0b90122026a174c0c901c605ec04140c5801a003c0624221841a0882139c08d07cd00e610f803904e5092e132824a84eb06b4101820d05820a6c04680c101d608fe13a823e83d7096414c817b05da01540e9800b001e02e404d819d046607aa133c0b302310966005800f015a023c04d4249817204620f5c2f5040e07aa06ec00d001e030c06e41db83b608ca0f5c00b001e028407b8107055e026c107808b01220afc0868231018209dc12080ea82930964133824880ab0154005800f034205240f5809a8293066c05c81ec817b048c08840558302066c05e81ed00aa0084019811880ab07ec02a4111841605240888170817b07ec02a80bc81cf00c40104055802a005c073405385ce0ba4010400580aa001402940bd817a02ec01043bf815a077405341df842e077c11943bd848e091212dc26504b509ce139823f0457083c11581f701d50ee603e826884db02a4052425784da095a0bac16302e90ede10381cf01fd07d6091817082ab05540fa42518392093a082c10501fd08ee0e480fe846f08dc1354105842209cc13b823b046e09a41288105030e088a13ac23b04d2087a127c21102aa07d412780ff047607bc1db425584ea093a0fac211029e05340c581f4845f083c1174155841a09cc13b823b046e09a4128814f029a061c0f8821c828705541ee41418282050c0044227841e0874113820f040e073c115416b82ce05ac0414239847209521dbc26904390ece10783b3043a09a411d824f04e60fd21d9c12b03aa083c0f781f101fe01240a5412f84da0942096c12f025a0022024c04904a107d60fa80fe8763082407f435d8122040c1f6424d8252083c13b823704a209cc11d8269043a07c40a5423d841e08aa114c269047609cc07f4227807209ca0f1c26704b105d609181748223096c132824c820b08440a581f1044103fe107822881eb093c01cc27504d100de01c803703fd03b606180e4819b003406180cd0085037e10b81e3046501f613a823e804b00941de405d819601f40714049846e09da012c35d004a012402783b70432024408180f4804b0f141ae80ff076e009407b80fd07720f0a012c35d01be08ec11e826901da0ec410780ab011e0414012805d00e604441dd83c2822303b41d880ab041e088410183b3020e0442082c1050786088411182030402069c1d983bf00f2026a082c1c102160272076c20f021a075c046822f07d203b207fc3c501be08ec134810501fe0f0a082c0c9043204141f18226877708540e0810b044d037e139824f0775031606280de87770eec1fac20f03aa04ac11481f5029503ce06280f2877308540e0822681ff083c07f82210446080c10081a703620ecc1df83b907e701e41f8c165024205ba1f7c09107db086406480f287d7083c116822f03de061410f43e984ee0906136824087cf030407543e5842a089a1f1c19701e503fe048821901ee03cc062835d01fe0eca1f0c20f049e094411d823704d209dc10e818504510f7e13a827282ef059c0f0808102ed) (q (ReplayFast.packedGroup 6 0x8cc0c480ea80230334053400f82b2056a006c171029204ca005c0e901960392001c1c30126009c04d400181ba00040ef808f001a04da000c003001a0eec000801d05ea0bcc166820303560b7c09e813900160b2c0a981bb04dd002e1dd800105ea06ac00f829b039a002c0078011046a09bc0ce81e90152070c0394003801a0ab400082b1003a000c15382a303be04f41508019055604e409183da801b02840818001001a05ac02982e6801b05ac036800d01420004160808d01820eec00082f5035a081407b8285078a09a403e80ef009e0b6a036c001003e05ac14d400d800205ac15840018776037403682af01320034007800101760f2a000c09f000202f403682f106ba0afc0f583bd04fe057205ec06d01b502ee06880ba813301b404f80990152031204cc06d017a01b404f8099011a034a04cc06d00020bc404782e50352033c12e8098819f027c0eb806d06ba0afc086822b019e02ea06dc10d01a70d7415f40c582c6041c07b8103055e0afc059820905a502f606e82ae8177003400783d701a60f32059c0c10345000600080a18016003c0ed4001821606dc000409f80da007c1dd829880e705dc0984039821a00e2036c06d013e02ec13483df00e6069416140738142080405d826907be01b40d580b3017a0d7406282b701fa01ca062c0bb04d20f7c03681a504aa055415a40bd834a0a02059c0bb04d20f7c03680b30475028600780a1017609a412a82d9050605541ae82b88177027c03681ab001e08d4079816f040603dc05d80a105520a0c0628223057102ee00882c5043e0a7a04fc0bb00da072405e81a5003e0a3c06e82a3040608d4134807d013d02f609d81ab04f609dc0ce823703d205bc05480f702c502ee03681c9059e04a416b409f813e0d7415a406d817603741568203003e0a5c036815304d201f404f835d057902ee0db821b000102ce00f8209051d01b606e806d0166014c05d81ad01b6043407a80bc81b7007c06d40f58016003c0e940bb803e002c0078295021a03d2059c0b3030a06b405d800b003e003c0298295045e09dc120809f01eb074c15c40b381660a841d982a48167080c07a8101016503d6104820702f60b42036c0dd058e0ab400780a105c606b40364039811a00e206dc28d07660a4205ec2b307660ada05dc053055102ce00f8229047a0754146409f821a036a036c01f052e0d7415e808d021a01b204cc1c903cd023e00780110439007e00f809f01320b4c10480b304f6067407a82dd011e02f417881c90352002c00781e503ce04ec05480bb059103d604c801f00220b4c10480b304f6067412d800f05ca03d40af8179039206440cb81a705da079c08480288167007c1db80ff05da07240bd82f08133059c04c81ab028a02cc0b74167828a0f8c059c0f70165051600f826907be0edc052801f05a202f40d282ea821301ec13640f585ca05fc1784099801e004410e80f480a7003c00881b302bd007e06f82d5003a007c16d80dd056202641658213047209c40848053032a089c17a4109817a000c0b68109026f007c0c1409981be003c05082e705b604dc17a81ad01ba0ac410282d501320b3207ac0bd05c502ee0e1809a816702ac0b1409f8216023c0e0809e814f05140ff4067805e01da019c1ab035a0f02016c0f5032606640fe802d03da0464071803300ce029a036c0fb00d900b60fe80bb016600b4071406780ce01da07ac1fd02ce038a053c0850059019e0cc819f01ea019c053416782ca059c0428182831706ac1d941518302008201cc1d7007103c609f818b02a203c413b818d047901b6060820300d905d6105817481f303e402782168037006c0774039807207140f9822c83b308dc0b741c5847a07bc01c417583a205d20dfc08501d105560278154837b04341174173845e073c0c681f682bb0724117412982520582045c139035605740458172837304fc1074195837206520ddc19d036b072c09c81e482a309040978150836304e40f4415183b20542024c0490361062e1de827f048608e409f823d031605420d8c1d5047906860d080a6835f013c1c3406d803603aa009c015002601b20d2c1c90761068e08681d7011a08c20acc15902d1029604780ab01490126024820e8223077408841958022003c0af41778346026a0b1c00f0016025a052c081014901be00a801300dd05861d8813f036209da08fc1b703d900d601a80468223023c0db81a4821300640bb40c783a2031a014c207005101560ca805481c3023c05580e1013902860dd83f0812f025c0cb80a080cb019401d40d781ae011a035c06b0075027e007800b013d03d60fe80e481c306440cb80a6819303240724071802a004c03840d9841204fc10a4099827e0262063c16303e902660b980f5041d020e04180e281230c64048832303e2077c0b0831d038a0c4c18a81230221024604c81ef01220c6c063831f027608ec0e481af04f606740f240c781220c6c102830f018e0c840da80d8812302640f781f1062e084411c827d0476024206cc0c702120c82063c201063602640f783170242024204cc09904ee03641908201018d036606c830f062206fc08440d9813209dc10280c7863605e41db831c81330c4411b8099026e0c8204cc20100820c6c048c17f063d01e60e183f2808302440a981ef024206ac0b780f70406) (ReplayFast.packedGroup 5 0xd7400b4011802205ac1ad401180960154030810f00da0d1c10481cf04ee00641958107002101b61dd83588087010c009835080870eec021834d02f60d041a581d5040e03fc13b8237069e05fc079834880870eec1a7834103560ecc1a240418082069201ec3bb061601b413483df00860c341db830706ba0be403780a5007901be0eb81bc80db01b4184806f03c203cc17b8079060901be036830900860c3417d815303de0484180406d81e605fc1824043808605ac184404385fe0bf4021826103c6031c0ef830680870bf41dd830b0086012200ac0150111000600a8000803b005400e4067802a01ca010c01500410196001807680bb072c0d8404b86ba0cda024c00f0092012c1b2830307760e441ae837301fa06ac01c81690725012e02581070156045c033807700560382025c3bb07220db4101830306ba0dcc07e804903560e1c02583c504d2095403e822501f101261c7804902d60e4a024c38f02f60e3402a838707060df409f820703720124129824b04b6008c02e836480c3000c1814057818600d4076403d807a0eec190403d862e004c191809101b20c52016c06107a5008e02b803d00460492006c20b001900460168010806f00b401b4063805a035a01ec02d0221006e07e801a800f011c003803d010501760918175014604d2008c0110185013e0558118808309dc11b804080370f141348255009e053c0a6818f03f2006a006c1230019007e060801e8007004c001405783ba02b408f400382ae000a026c14707b9011602b83d28007000c022806f00d9011608c800380ea000c032804c800701d40318071003a0084043817d024e01d41dd80710042013402e80450006050a031c01302ad018603083d480130f6403183d08007000c004405b879e0f2402d83d480b30f4c1e48059079d01ae0b780930441018603083d880d306ac12840538392071c1ce4043835606d2006c1d10019004e0b4801300d6077c0df8042809b0214074404381be002a009c15900860464009806c8087010c042806901d1010e03a80b702310026029804d001100de05380d50161009e04b80270326067c04e4027806e010c0534009804e0022026c11d0011012e00b8303035e0dca00bc017066e01341da4017809601441a94015802a005c0744085802e02140104057879e015c1ea4093830e07c40a5400180ea0002046c155047209c4046401981f60062047c16503fd02360b78221030a07bc082408980ea0082013c02702350006000815080e70004057406d800202d2029c0010259009e00081408013000400440218002008200fc20901e10076000808901cd006611b82410182))) (q (q (ReplayFast.packedGroup 4 0x18c0644005800a01dc017801700b100061ae804b0026015401380f700e2082400581fb017e018c0748001034601b2000c07b00e20004011801300aa020401b802903c609e40d2400b8016019400f400b8026015401380e5008e00fc0718071041203dc00080b300da020403f8011002a023c0278067004200ac005401182da060a006c35d00260e041b8806f007a03f4046837a800f010c006801300020d7c008805100ca001c101808b06850036030800d021e000c01e400d80060184006801900ae001a006c06100ca001c001803d021e00340344057820e015a032c107004d01860308013067d0186030820900850186030833303aa03fc13b8237066a03cc0c5833902fe0cea00cc01904ee03ec0b983b907d500c6097823700d5005e0a38065005e00c41e3801680e30eec1c2406f87760dfa036c3bb06d101a61dd835480c30eec19e405587760e8a028c3bb06c1012e1dd8376806f0eec1cd402387760e7a00fc3bb06dd00561dd8396801b014400f400980120f52005c19b0341001e1948325000e0cc409581d502c20c9a003c325002205ac19783270272077c194832d02560032000c00700aa099c0008022800f05ec0c08249002a001c00540278226007408a4017806e009a008c01300da00441ab835b002e01a41a9401780c2) (ReplayFast.packedGroup 2 0x40098049015203dc08180ab02de003401c800b06cd00361ba826f033a0174006400982f200040098399006608041ae8379007a006c1c540078006001c01d8035003a00b4022803c800f013400e8009000600f400e809500b50016002835d000d0016001800f0009002e1b58363008201b2002c0050432)) (q (ReplayFast.packedGroup 1 0x4c07b80010012002c0d5800d03b2097a006c01300a600040d580a903cd002e01283a1076e09dc0188388801300040bc8009035606b41ca40098012) (ReplayFast.packedGroup 0 0x280270232000402f801302b6001a000c0b90006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9683 : (runProg 5 (evenMask 217) (s9683,get4 s9683 0) p9683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h86 h91 h95 h96 h103 h106 h109 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u68 := Z142
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2284 106) 108) 124)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s9683 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2951 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R Z4014 u78 78) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1527 96),(R (R Z4743 u78 78) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z5011 u103 103),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R (R Z3181 u46 46) u64 64),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u86 Z1128 86),(R Z4270 u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u106 Z1755 106),(R Z4782 u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2750 117),Z5053,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3591,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1242 57),Z4418,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z4850 u78 78) u103 103) u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z5859,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z708,Z3828,Z708,Z708⟩,⟨(R (R Z1340 u92 92) u122 122),Z4674,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z4903 u78 78),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z3011 57),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4198,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u96 Z1539 96),(R Z4747 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2725 53),(R Z5032 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z3232 u47 47) u64 64),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1182,Z4290,Z1182,Z1182⟩,⟨(R u53 Z1879 53),(R (R Z4791 u78 78) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),(R Z5200 u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z599,Z3683,Z599,Z599⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4506,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z4870 u78 78) u107 107),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u53 Z2808 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z738,Z3873,Z738,Z738⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z4692,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z4935,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 (R u53 Z3122 53) 57),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4222 u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z4772 u78 78),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R u117 Z2737 117),(R Z5040 u112 112),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3237 u47 47),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1216 96),Z4310,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1973,(R Z4798 u78 78),Z1973,Z1973⟩,⟨(R u53 Z2761 53),Z5303,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z615,Z3735,Z615,Z615⟩,⟨Z1300,(R Z4602 u107 107),Z1300,Z1300⟩,⟨(R Z2320 u46 46),(R (R Z4875 u78 78) u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u53 Z2818 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z757 u95 95),Z3878,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1473,Z4714,Z1473,Z1473⟩,⟨(R Z2634 u52 52),(R Z4968 u103 103),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u121 (R u117 Z3149 117) 121),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1124 86),Z4246,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R Z4777 u78 78) u112 112),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨(R u117 Z2742 117),Z5046,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3337,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4398,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2038,(R Z4820 u78 78),Z2038,Z2038⟩,⟨(R u117 Z2784 117),Z5698,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z657,Z3787,Z657,Z657⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z4626 u109 109),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R (R (R Z2449 u103 103) u107 107) u109 109) u112 112),(R (R Z4887 u78 78) u112 112),(R (R (R (R Z2449 u103 103) u107 107) u109 109) u112 112),(R (R (R (R Z2449 u103 103) u107 107) u109 109) u112 112)⟩,⟨(R u53 Z2822 53),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 Z908 86),Z3883,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1506,(R Z4737 u78 78),Z1506,Z1506⟩,⟨(R u124 (R u116 Z2694 116) 124),Z4978,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2953 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R Z4026 u78 78),Z966,Z966⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z4744 u78 78) u112 112),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u116 (R Z2715 u100 100) 116),(R (R Z5022 u107 107) u112 112),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3182 u46 46) u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R Z4278 u107 107),Z1146,Z1146⟩,⟨Z1782,(R Z4783 u78 78),Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z5056,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z3595,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4478 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z4858 u78 78) u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z5864,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z711,Z3829,Z711,Z711⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z4678,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z4928 u107 107),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 Z3013 57),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4200,Z1023,Z1023⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z4749 u78 78),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u53 Z2728 53),(R Z5035 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3233 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4294,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u53 Z1885 53),(R (R Z4792 u78 78) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),Z5223,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z602,Z3684,Z602,Z602⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4510,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z4871 u78 78) u107 107),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u53 Z2809 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z744,Z3874,Z744,Z744⟩,⟨Z1469,Z4694,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2551 117) 121),Z4936,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R u116 Z2904 116)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 (R u53 Z3123 53) 57),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4226 u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R Z4773 u78 78) u103 103),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨(R u117 Z2738 117),(R Z5041 u112 112),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z3259 u95 95) u123 123) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1217 96),(R Z4378 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z1998 u47 47),(R (R Z4815 u78 78) u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2780 117),Z5408,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z3738,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1305,(R Z4614 u107 107),Z1305,Z1305⟩,⟨(R u106 Z2391 106),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u53 Z2819 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z758,Z3880,Z758,Z758⟩,⟨(R Z1495 u95 95),Z4718,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2635 u52 52),(R Z4972 u112 112),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3158,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1125 86),Z4250,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1706,(R Z4778 u78 78),Z1706,Z1706⟩,⟨(R u117 Z2743 117),Z5049,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3341,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1226 96),Z4402,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2044,(R Z4822 u78 78),Z2044,Z2044⟩,⟨(R u117 Z2785 117),(R Z5743 u103 103),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z663,Z3789,Z663,Z663⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z4646 u109 109),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R Z4888 u78 78) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨(R u117 Z2834 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z917,Z3884,Z917,Z917⟩,⟨Z1507,(R Z4739 u78 78),Z1507,Z1507⟩,⟨(R u124 (R u116 Z2697 116) 124),(R (R Z5004 u103 103) u109 109),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 Z2955 57),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4046 u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u96 Z1530 96),(R Z4745 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u53 Z2721 53),(R Z5027 u107 107),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,(R (R Z3205 u122 122) u128 128),Z228,Z228⟩,⟨(R Z1177 u95 95),(R Z4282 u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z4788 u78 78) u103 103),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u117 Z2752 117),Z5194,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3596,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1268 121),Z4490,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z4868 u78 78) u107 107) u109 109),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2806,Z5865,Z2806,Z2806⟩⟩,⟨⟨Z732,Z3830,Z732,Z732⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z4686,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z4930 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 (R u53 Z3110 53) 57),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4210 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1568,(R Z4750 u78 78),Z1568,Z1568⟩,⟨(R u53 Z2729 53),(R Z5037 u112 112),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3234 u47 47) u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 Z1212 86),Z4298,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u117 Z1903 117),(R Z4794 u78 78),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z5227 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z603,Z3721,Z603,Z603⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4550 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z4872 u78 78) u107 107),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u53 Z2810 53),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z752 u95 95),Z3875,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1471,Z4702,Z1471,Z1471⟩,⟨Z2560,(R Z4945 u112 112),Z2560,Z2560⟩,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u121 (R u117 Z3136 117) 121),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1116 86),Z4230,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R Z4775 u78 78) u107 107),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨(R u117 Z2739 117),Z5043,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z3260 u95 95) u123 123) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4386 u107 107),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2003 u47 47),(R (R Z4818 u78 78) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2781 117),(R (R Z5559 u109 109) u112 112),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z3739,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1320,(R Z4618 u107 107),Z1320,Z1320⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z4881 u78 78) u109 109),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨(R u53 Z2820 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u96 Z792 96),Z3881,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1497 u95 95),Z4730,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2639,Z4975,Z2639,Z2639⟩,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3179 u46 46) u64 64),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1126 86),Z4258,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u106 Z1743 106),(R Z4779 u78 78),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2745 117),Z5050,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3451,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1228 96),Z4406,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),(R Z4824 u78 78),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z5828 u109 109),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z676 u46 46),Z3826,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z4666 u112 112),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z4894 u78 78),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨(R u117 Z2836 117),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 Z945 91),Z3885,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1510,(R (R Z4740 u78 78) u103 103),Z1510,Z1510⟩,⟨(R u124 (R u116 Z2701 116) 124),(R (R Z5005 u103 103) u112 112),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3010 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4190,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z4746 u78 78),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u53 Z2724 53),(R (R Z5029 u109 109) u112 112),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z3206 u122 122) u128 128),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1179 u95 95),(R Z4286 u112 112),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z4790 u78 78) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2753,(R Z5197 u103 103),Z2753,Z2753⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z3620,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1270 121),Z4498,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R (R Z4869 u78 78) u107 107) u112 112),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u53 Z2807 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z736,Z3861,Z736,Z736⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z4690,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z4933,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 (R u53 Z3116 53) 57),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4218 u107 107),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1569,(R Z4768 u78 78),Z1569,Z1569⟩,⟨(R u53 Z2735 53),(R Z5038 u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3235 u47 47) u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1213 96),Z4306,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u117 Z1907 117),(R Z4795 u78 78),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z5229,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z609,Z3733,Z609,Z609⟩,⟨Z1299,(R (R Z4594 u107 107) u112 112),Z1299,Z1299⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z4874 u78 78) u107 107),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u53 Z2817 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z756 u95 95),Z3877,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1472,Z4706,Z1472,Z1472⟩,⟨(R Z2611 u122 122),Z4950,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u121 (R u117 Z3142 117) 121),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1123 86),Z4238,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z4776 u78 78) u109 109),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u117 Z2741 117),Z5045,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3331,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4390 u109 109),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2030,(R (R Z4819 u78 78) u112 112),Z2030,Z2030⟩,⟨(R u117 (R u86 Z2783 86) 117),Z5577,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z653,Z3759,Z653,Z653⟩,⟨Z1322,(R (R Z4622 u109 109) u112 112),Z1322,Z1322⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112),(R (R Z4885 u78 78) u112 112),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112)⟩,⟨(R u53 Z2821 53),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z3882,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1500,(R Z4735 u78 78),Z1500,Z1500⟩,⟨(R Z2665 u123 123),Z4977,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3180 u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1127 86),Z4266,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u106 Z1746 106),(R Z4780 u78 78),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2748 117),Z5052,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3589,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z4414,Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z4825 u78 78),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),Z5853,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z705,Z3827,Z705,Z705⟩,⟨(R Z1339 u122 122),(R Z4670 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4900 u78 78),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u91 Z948 91),Z3886,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1519,(R (R Z4742 u78 78) u107 107),Z1519,Z1519⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z5010 u103 103),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9683 ok9683)
