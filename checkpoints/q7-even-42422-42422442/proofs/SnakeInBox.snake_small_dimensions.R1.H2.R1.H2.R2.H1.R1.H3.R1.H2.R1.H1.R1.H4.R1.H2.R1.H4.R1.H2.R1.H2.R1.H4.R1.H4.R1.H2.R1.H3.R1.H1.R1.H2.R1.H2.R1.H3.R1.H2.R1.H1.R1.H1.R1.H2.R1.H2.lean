import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s33481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 140748628918310) (lf 57349)) (node (lf 101716168335497) (lf 900799098364952592) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 1008911876090232878) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1062924286098374664) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187435657) (lf 878296495940796446) (lf 7674701315354766327856) (lf 110511187435657)) (node (lf 26941189365801) (lf 7379562404179991855128) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434513) (lf 8855446067257749012544) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363505) (lf 828759098391920660) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14027202705) (lf 878307492667850806) (lf 1071971072872398928) (lf 14027202705)) (node (lf 101717107957911) (lf 864777994974527518) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 1728572) (lf 2023647) (lf 2023647)) (node (lf 210014640652350) (lf 129754184122416) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1261716) (lf 7379382255796850196496) (lf 1261716) (lf 1261716)) (node (lf 12886466742) (lf 8855364989270316662824) (lf 12886466742) (lf 12886466742)) (node (lf 1892547) (lf 140752455237700) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 8560054952304818077732) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3441023) (lf 140749837778986) (lf 1335443)) (node (lf 8560118009301034123400) (lf 6198817661073102192664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 113257751363630) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722662989) (lf 90169483231246) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624270987) (lf 107212987891742) (lf 9003074054247129382960) (lf 13624270987)) (node (lf 35737416572945) (lf 1080947480969445400) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 1080973869785677896) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464106941382832) (lf 140749837598740) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295441557) (lf 107215269232704) (lf 1071964470836232252) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 927828392710619166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 1004400584444756004) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 15839199340) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 8855148803294062952464) (lf 352291) (lf 352291)) (node (lf 106115624272048) (lf 7084369473998944649260) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906709733) (lf 91268592222216) (lf 15906709733) (lf 15906709733)) (node (lf 3539277) (lf 1153019372147982372) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221798021) (lf 107212048007184) (lf 8560226092389193351210) (lf 13221798021)) (node (lf 33538393350181) (lf 756688305382555672) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249052440094493458500) (lf 900819989085880374) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856700463) (lf 7010501416418004992014) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 878307491996762156) (lf 1062947375842558002) (lf 43433863667727)) (node (lf 132503030800529) (lf 7822176178857304195102) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728659) (lf 1080977168320561230) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 127554355527716) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546503) (lf 1080973874818842696) (lf 8781587032269226901566) (lf 10671546503)) (node (lf 4228276267) (lf 774711502937882664) (lf 4228276267) (lf 4228276267)) (node (lf 1728667) (lf 1004399485335765034) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 17181425726) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 774698305845559312) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7600959372857044434988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 6493992579054663139336) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 8560145024297365651492) (lf 3539287) (lf 3539287)))) (node (node (node (lf 22541666230281) (lf 819744752580083736) (lf 101166881407024) (lf 22541666230281)) (node (lf 26941189349391) (lf 819738698689396760) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532717199) (lf 7822320312737077985344) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913489) (lf 12349243412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898505) (lf 107214597963822) (lf 114361557975100) (lf 44531361898505)) (node (lf 3422855189) (lf 900806791724908574) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 1004396184921784334) (lf 974937) (lf 974937)) (node (lf 1693419988130267224) (lf 97867943788586) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 828746454143238280) (lf 1008922875703066708) (lf 8781695128555888640080) (lf 828746454143238280)) (node (lf 4362592311) (lf 7822284270745919422504) (lf 4362592311) (lf 4362592311)) (node (lf 193520556769360) (lf 140752455073840) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457327) (lf 17181802604) (lf 3457327) (lf 3457327))) (node (node (lf 22542605918217) (lf 7822239221555506102288) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 954857687056285740) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 8707628889501600137224) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178857) (lf 1153055656032239652) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 6567833617236861780010) (lf 1106053)) (node (lf 97318121808009) (lf 1080943082922934288) (lf 97318121808009) (lf 97318121808009)) (node (lf 119311039013061) (lf 954873077803057198) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 8560145008904202862600) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379382255801213173892) (lf 819741998096760862) (lf 9002866888664269963312) (lf 7379382255801213173892)) (node (lf 35737416622121) (lf 8265006119719660945432) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192781) (lf 954873077803089992) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 801722101559345172) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 927848737836482614) (lf 140753059119208) (lf 10403094675)) (node (lf 135802505339063) (lf 8855301933377975222302) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023575) (lf 14161674320) (lf 2023575) (lf 2023575)) (node (lf 141303419248833) (lf 12349489202) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1288063580369010702) (lf 8264825971336519286800) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12819284126) (lf 8855446054063609479208) (lf 12819284126) (lf 12819284126)) (node (lf 1925283) (lf 1071984268823871592) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 828759099465662500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 107215269134371) (lf 1044928579018129450) (lf 4630585349)) (node (lf 94569476931722) (lf 7084261376612771282968) (lf 94569476931722) (lf 94569476931722)) (node (lf 1663051) (lf 1080987063388209198) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 97866064740366) (lf 16175177963) (lf 16175177963))) (node (node (lf 11611021451) (lf 107213658374184) (lf 855785096216035378) (lf 11611021451)) (node (lf 91880723694654925561987088) (lf 8265096191712208519192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178546321) (lf 113257751363660) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577896691) (lf 140747420958740) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1071971067906097212) (lf 1237015)) (node (lf 106115288719513) (lf 8855446048566051340318) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 1004417077119418404) (lf 15101272265) (lf 15101272265)) (node (lf 3522833) (lf 12751192124) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 6715371526736136437776) (lf 1400995) (lf 1400995)) (node (lf 140750441873584) (lf 7822239236948668891180) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443613413) (lf 12349145096) (lf 16443613413) (lf 16443613413)) (node (lf 3457359) (lf 1044936279626416164) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 1153049059365027882) (lf 9597689991)) (node (lf 11068532865974057410596) (lf 8855193843688383250456) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695823) (lf 100063611813942) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 792711603769704462) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113809185431687) (lf 107213927055404) (lf 8707718984583891894322) (lf 113809185431687)) (node (lf 1080961228892078224) (lf 774706000413687838) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762089264516544363790356) (lf 1080987063925211232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974963) (lf 17181212708) (lf 974963) (lf 974963))) (node (node (lf 13745439023113) (lf 109964249989192) (lf 9003056047545201262654) (lf 13745439023113)) (node (lf 1414164371881672730) (lf 92364077383720) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 1126021966727823514) (lf 950357389721616432) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3227941) (lf 17181474884) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 8855211853688846254096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276696404162) (lf 900814491527741484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605864921497911300) (lf 900803493190197272) (lf 1062950678941237296) (lf 79791760605864921497911300)) (node (lf 61026184060967) (lf 927825091356901400) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 927847081589702720) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 127553281785876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090457605750792) (lf 109964249595950) (lf 134152767569980) (lf 10035389090457605750792)) (node (lf 7852236837) (lf 1008893184392413214) (lf 7852236837) (lf 7852236837)) (node (lf 581655) (lf 140752454795278) (lf 581655) (lf 581655)) (node (lf 17249034477) (lf 114360618450986) (lf 17249034477) (lf 17249034477))) (node (node (lf 972878684850667656) (lf 116561319755860) (lf 9003074071839315427408) (lf 972878684850667656)) (node (lf 4228309039) (lf 900812289551695912) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 122609506648144) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359031) (lf 6494001601647080685604) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241161) (lf 7379562399781945344016) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 864791188308672558) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 7231916385199915925512) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342697) (lf 828759099599880230) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 8560081977201117233194) (lf 1597573)) (node (lf 128104447385737) (lf 8855364976076177129488) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 113254932774958) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 8707745983091911983112) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793767399556) (lf 900827138461597726) (lf 8707800048277673082928) (lf 7379454317793767399556)) (node (lf 62126769446959) (lf 7600959361861928157208) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 8265069196502723313736) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314385) (lf 1153019371074240532) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 140753864425588) (lf 1220629)) (node (lf 105015642841239) (lf 8855337962174994251806) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 15973638254) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 127555295051826) (lf 3252619) (lf 3252619))) (node (node (lf 105014031999119) (lf 6346391609265000529936) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028284) (lf 864785690750468140) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 140753462091886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408201) (lf 8560081973902582349860) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000343173) (lf 756694357259911184) (lf 140748897353770) (lf 10000343173)) (node (lf 128654337392778) (lf 7822131139562495524888) (lf 128654337392778) (lf 128654337392778)) (node (lf 7181295691) (lf 864791189114060854) (lf 7181295691) (lf 7181295691)) (node (lf 16175177901) (lf 114358739402766) (lf 16175177901) (lf 16175177901))) (node (node (lf 1417361) (lf 927848736896958504) (lf 1062950679075455026) (lf 1417361)) (node (lf 106114751766697) (lf 1008889887468552216) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080978823360086160) (lf 1080987063388209228) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007157) (lf 93469494558756) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 105561169854499) (lf 140753058463804) (lf 3691192343)) (node (lf 105565532897448) (lf 6715389554328785485864) (lf 105565532897448) (lf 105565532897448)) (node (lf 761883) (lf 140751649669156) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 15838576700) (lf 3424537) (lf 3424537))) (node (node (lf 88255274378863047984037892) (lf 7822176171160722800656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 114358336749576) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 140749837729828) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 89619862323216) (lf 1153052357899960362) (lf 10134610055)) (node (lf 11611234469) (lf 7084324427007554584600) (lf 11611234469) (lf 11611234469)) (node (lf 12322920481182758551566) (lf 8265096208204882935862) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1080995317913796814) (lf 882783596854083598) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 711647915559436422) (lf 954870334929666092) (lf 1153029268692303922) (lf 711647915559436422)) (node (lf 450611) (lf 774706002426953758) (lf 450611) (lf 450611)) (node (lf 134704738771093) (lf 950356287525617672) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 11140562982) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056275853262856) (lf 123156241842252) (lf 1153052359242137662) (lf 1261056275853262856)) (node (lf 4362575917) (lf 1080956277062221864) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1004407182319927344) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 134154378182736) (lf 3227943) (lf 3227943))) (node (node (lf 127005875298439) (lf 900799095143514128) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 1080958476085723180) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 747672308961034248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473761) (lf 8707800041680603316260) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110510650499207) (lf 1008895936929988632) (lf 882802288551755824) (lf 110510650499207)) (node (lf 61026049810471) (lf 83570937151512) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412365) (lf 105561169952832) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 6567779561946705330196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956873) (lf 116559171977262) (lf 1062953978012991550) (lf 9731956873)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 14966620196) (lf 1827033) (lf 1827033)) (node (lf 17181917428) (lf 17181261866) (lf 17181917428) (lf 17181917428))) (node (node (lf 221203) (lf 123158389522528) (lf 1153051262549065832) (lf 221203)) (node (lf 516143) (lf 8855337967672552390696) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 129756532932668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522871) (lf 1153012775078117412) (lf 3522871) (lf 3522871))) (node (node (lf 57727649128457) (lf 8265006115321614434320) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 954863182198259758) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 801715504489578504) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244397) (lf 801731997163995174) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 801734196187250730) (lf 1597575)) (node (lf 6789194545579406164104) (lf 954842293893496848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 8053686318) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 8707908112678497615880) (lf 15772246187) (lf 15772246187))) (node (node (lf 1400971) (lf 1008895937332641822) (lf 8707908134668730171440) (lf 1400971)) (node (lf 62125695672361) (lf 900803496411463704) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 8855392028460266979400) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107210014928) (lf 1044936278552674324) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268876947) (lf 900825489529700416) (lf 1098982770468175932) (lf 10268876947)) (node (lf 135802505322663) (lf 1008893184392658974) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967257) (lf 2097375) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 1507388) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552427150) (lf 7379409277394614468624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691389105) (lf 954857684640055340) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 639585917903945736) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 801730897652367396) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1351813) (lf 878301992559493136) (lf 7674728333653995716650) (lf 1351813)) (node (lf 59926672416811) (lf 6346436649659320827928) (lf 59926672416811) (lf 59926672416811)) (node (lf 1053955576127045770) (lf 864791192066850870) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 134149948997646) (lf 7584211051) (lf 7584211051))) (node (node (lf 17043571204103) (lf 107213926809644) (lf 855781789896507442) (lf 17043571204103)) (node (lf 132504104607917) (lf 6715371534432717832222) (lf 132504104607917) (lf 132504104607917)) (node (lf 696403) (lf 8855392031758801862734) (lf 696403) (lf 696403)) (node (lf 8121131109) (lf 11006345252) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893319) (lf 109964249628744) (lf 140753863868476) (lf 10268893319)) (node (lf 4228358195) (lf 7600833269868454576168) (lf 4228358195) (lf 4228358195)) (node (lf 1827019) (lf 1004399485067329574) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 114361960628286) (lf 3359007) (lf 3359007))) (node (node (lf 1026915284316102818) (lf 774698303832293392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 8265006130714777223212) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567)) (node (lf 3539285) (lf 1062939679261163556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13356032135) (lf 774708756306296856) (lf 7674647272159237783600) (lf 13356032135)) (node (lf 15906250925) (lf 7822194189957278826520) (lf 15906250925) (lf 15906250925)) (node (lf 114912858300559) (lf 1008906380142968886) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 90169885884436) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764486) (lf 1080971124496269356) (lf 1153051258925187122) (lf 927828394321764486)) (node (lf 133052920774802) (lf 8855211861385427648542) (lf 133052920774802) (lf 133052920774802)) (node (lf 1098997070630109332) (lf 1044957718224109576) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988264583272) (lf 130853024677926) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715094446217) (lf 954876383787122766) (lf 8707908145663846449220) (lf 101715094446217)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 1044957720908464176) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195179) (lf 134155988795496) (lf 3195179) (lf 3195179))) (node (node (lf 8486322021408760414342) (lf 1080943082922688528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 8855364991469339918380) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 765686707470549000) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162467) (lf 1153049058962374692) (lf 3162467) (lf 3162467)))) (node (node (node (lf 84122371432581) (lf 89620399194136) (lf 1071953475719888944) (lf 84122371432581)) (node (lf 61026049777679) (lf 7822239225953552613400) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 927847084408291392) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 8560027921910960783380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059465) (lf 131954482479150) (lf 1098986073566904388) (lf 114908697059465)) (node (lf 11437512784544503578646) (lf 8264961087021922041886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728711) (lf 14966718512) (lf 1728711) (lf 1728711)) (node (lf 25636552814) (lf 104465416306736) (lf 25636552814) (lf 25636552814))) (node (node (lf 1269899) (lf 6198790635077291409424) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1008898681950797864) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1044951124778221630) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 765702100633337892) (lf 3375425) (lf 3375425))) (node (node (lf 128104447402149) (lf 7600959357463881646096) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527523827993837576) (lf 900825483422728238) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1049465172316979368) (lf 855758700152324104) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342703) (lf 855775192826740774) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 8560145025396877279270) (lf 90117)) (node (lf 128105521160359) (lf 927820693310636048) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 1080969471201902638) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 1071931485487333384) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261177481) (lf 107212987285534) (lf 8560145030894435418160) (lf 110512261177481)) (node (lf 35737416622125) (lf 864774696439644184) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 1008911877701107776) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 792714902304587796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845489248256136) (lf 900819991971561526) (lf 140751448506448) (lf 936845489248256136)) (node (lf 135802102669491) (lf 7600923336363444011038) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826967) (lf 1826876) (lf 1826967) (lf 1826967)) (node (lf 17248952545) (lf 130853695766576) (lf 17248952545) (lf 17248952545))) (node (node (lf 1302559) (lf 684626313297985552) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 8265096200508301541416) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892515) (lf 140751650029648) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 9002776810074652622884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3473791) (lf 855777391849996330) (lf 1597587)) (node (lf 8560118009301034107016) (lf 6346391613663047041048) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 1008922871206674478) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 91268994875406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476885643) (lf 774711505823563816) (lf 1153051258790969392) (lf 11476885643)) (node (lf 62126769446953) (lf 83570937397272) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595473) (lf 954876376337989708) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818463007429755056) (lf 882786895388966932) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108257235077) (lf 927848738507571264) (lf 140750642249788) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 8265096195010743402526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 122607895871524) (lf 15101272277) (lf 15101272277)) (node (lf 3408145) (lf 15973417070) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 711647914015047696) (lf 417827) (lf 417827)) (node (lf 1153027620231119024) (lf 7379517379178834346028) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 93467615510536) (lf 16443580645) (lf 16443580645)) (node (lf 3359055) (lf 101166076100644) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 954852740864573456) (lf 8707800044979138199594) (lf 2617319431)) (node (lf 59926672416805) (lf 7600815246673852039192) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531386436) (lf 954863182198439990) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449960527) (lf 8560027918612425900046) (lf 7449960527) (lf 7449960527))) (node (node (lf 87420906365067) (lf 900814494413422636) (lf 1098976173398392882) (lf 87420906365067)) (node (lf 132504104607889) (lf 8264898036627138740254) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 129753378816036) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 109959216431139) (lf 1153035866567475262) (lf 12282224791)) (node (lf 3422904347) (lf 819747494782418984) (lf 3422904347) (lf 3422904347)) (node (lf 2056395) (lf 1004417077522071594) (lf 2056395) (lf 2056395)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 7600833256674315042832) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 7822320301741961707564) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 828752500516749320) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 8707718976887310499876) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852274697) (lf 864780748853870616) (lf 882806693846089776) (lf 40133852274697)) (node (lf 61026184060971) (lf 864774695634190360) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 8265042170506912530496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913457) (lf 9932603412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398543) (lf 105564055535662) (lf 127555697705020) (lf 44533509398543)) (node (lf 7852154917) (lf 86866519244830) (lf 7852154917) (lf 7852154917)) (node (lf 729111) (lf 1004399483456716814) (lf 729111) (lf 729111)) (node (lf 2056435) (lf 12349423658) (lf 2056435) (lf 2056435))) (node (node (lf 972861642219094152) (lf 1008922877850550356) (lf 9003056057440805912656) (lf 972861642219094152)) (node (lf 35738356146207) (lf 8265006128515753967656) (lf 35738356146207) (lf 35738356146207)) (node (lf 141302345441489) (lf 122607492366386) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178801) (lf 17181818990) (lf 3178801) (lf 3178801))) (node (node (lf 57727112241189) (lf 8264961079325340647440) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 8855446056262632734764) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 8781415865796572561416) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211625) (lf 6494019617145101828134) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 792726996932493354) (lf 1138821)) (node (lf 128104984289445) (lf 79172890886160) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 1008916274136809518) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 8707718961494147710984) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454313395251101828) (lf 878301993499017246) (lf 7674728336952530599984) (lf 7379454313395251101828)) (node (lf 26941189333009) (lf 8855301930079440338968) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395921) (lf 1008916274136842312) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347153) (lf 7010564470111323176980) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 1099008063799459948) (lf 12013707411)) (node (lf 101717107859607) (lf 864777997927317534) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002143725928598) (lf 14966980688) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303352131776) (lf 11945869362) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1288063580368977934) (lf 8855121781696298680336) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 1008898683561574440) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 140753059340392) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 792723698397610020) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 734170311808974864) (lf 1062942977796046890) (lf 4630683653)) (node (lf 128654404575394) (lf 7379409281792660979736) (lf 128654404575394) (lf 128654404575394)) (node (lf 5302231115) (lf 123153356161070) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 12349194254) (lf 15906726061) (lf 15906726061))) (node (node (lf 1417355) (lf 864783498371137576) (lf 882806693980307506) (lf 1417355)) (node (lf 91882494649641645491191848) (lf 8855392002071987912728) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132506252353681) (lf 1008922871206674508) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662515) (lf 9002866873271107174420) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 1008913531800387648) (lf 140751447654460) (lf 1677910035)) (node (lf 101717107875993) (lf 1008893186003435550) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272217) (lf 1044951123033391140) (lf 15101272217) (lf 15101272217)) (node (lf 3178773) (lf 13153894460) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 8264961094718503436332) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 9127297032) (lf 15906676933) (lf 15906676933)) (node (lf 3490127) (lf 1062950678135930916) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 1080953530431176720) (lf 8781713122063677227050) (lf 10134560903)) (node (lf 97318390292645) (lf 756688308335345688) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806735) (lf 7822347328837284118582) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 7010564466812788293646) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124972175) (lf 927836092177694764) (lf 8781505960878864318514) (lf 113810124972175)) (node (lf 1080969475564863632) (lf 6715389548831227346974) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726248130400632852) (lf 950349690455752712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 96768163708966) (lf 974951) (lf 974951))) (node (node (lf 1261021641035644936) (lf 113262784528460) (lf 1153049060707205182) (lf 1261021641035644936)) (node (lf 532541) (lf 927833887449923624) (lf 532541) (lf 532541)) (node (lf 6510321749) (lf 122607895969840) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 127557308317776) (lf 3326245) (lf 3326245))) (node (node (lf 100616656707719) (lf 774698308798349328) (lf 100616656707719) (lf 100616656707719)) (node (lf 954873085387358340) (lf 927836086473424940) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 8560172045895129923620) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605869319544422404) (lf 89620398833688) (lf 1071957878195994672) (lf 79791760605869319544422404)) (node (lf 61026184060943) (lf 954846689523777560) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092016033906830) (lf 954868679756578880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 134150351650836) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1225023082331250702) (lf 13086851118) (lf 17181376572) (lf 1225023082331250702)) (node (lf 7852236821) (lf 1080950779504082974) (lf 7852236821) (lf 7852236821)) (node (lf 974871) (lf 9932791828) (lf 974871) (lf 974871)) (node (lf 16846332141) (lf 127554758180906) (lf 16846332141) (lf 16846332141))) (node (node (lf 972878684850651272) (lf 1080987066810892384) (lf 9003083079038570184784) (lf 972878684850651272)) (node (lf 4228309023) (lf 7600959370658021179432) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668560) (lf 127558315606120) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 828753601907441700) (lf 3408183) (lf 3408183))) (node (node (lf 26940786647049) (lf 864770298393133072) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 900819985864507438) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 7674638242969750470664) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457387) (lf 792724797909237798) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 8707655929791062081578) (lf 1138823)) (node (lf 101716705222793) (lf 927820696129224720) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 116553870311470) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 8781532959386884407304) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 107212987531294) (lf 8781587024572645507120) (lf 2885804043)) (node (lf 62125695688721) (lf 7822320290746845429784) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843385361) (lf 8855365006862502707272) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419314353) (lf 101165002358804) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5704425491) (lf 1080971125167358006) (lf 1044939574134423612) (lf 5704425491)) (node (lf 135802505322675) (lf 900806794946347038) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 15973736558) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 129754318340146) (lf 3293443) (lf 3293443))) (node (node (lf 999886538786652302) (lf 711647909048991760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702576) (lf 900814488306303020) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 78074452492296) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 9002803831672416895012) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074084997) (lf 774708755769425936) (lf 8560145027595900534826) (lf 11074084997)) (node (lf 1417261) (lf 8264852997332330070040) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 7822284278442500816950) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 127552879132686) (lf 15906676909) (lf 15906676909))) (node (node (lf 1417349) (lf 1008898686447255592) (lf 1071957878330212402) (lf 1417349)) (node (lf 97318390276241) (lf 1080947481506611224) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898670224) (lf 123153356161100) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 66528306159701) (lf 96768029491236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691241495) (lf 105564055994432) (lf 1071986461069115452) (lf 3691241495)) (node (lf 105565532897432) (lf 7084324435803647606824) (lf 105565532897432) (lf 105565532897432)) (node (lf 680011) (lf 140752454975524) (lf 680011) (lf 680011)) (node (lf 3473689) (lf 15972810812) (lf 3473689) (lf 3473689))) (node (node (lf 95119098552453) (lf 8264898028930557345808) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 864785691555921964) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 127552476479496) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 855774093315112996) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 79172890812432) (lf 828760199782613040) (lf 11208351879)) (node (lf 15906218155) (lf 7379472332187444281368) (lf 15906218155) (lf 15906218155)) (node (lf 12322920481182758518798) (lf 8855392018564662329398) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 131957436268750) (lf 936826793187835918) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 7600770206283894702214) (lf 1008900885470511148) (lf 1153035865762168882) (lf 7600770206283894702214)) (node (lf 100067571941522) (lf 7600833264370896437278) (lf 100067571941522) (lf 100067571941522)) (node (lf 134704470204565) (lf 1004399483054063624) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 114360350015526) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1261056275853246472) (lf 123158389325900) (lf 1153055657777070142) (lf 1261056275853246472)) (node (lf 1564735) (lf 92367030173736) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 950367285326413872) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 17181573200) (lf 3309863) (lf 3309863))) (node (node (lf 819747502366670982) (lf 79169937850384) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 94566053675052) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 1153035864822644772) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92919001325703) (lf 1008913529116033048) (lf 936845484885508144) (lf 92919001325703)) (node (lf 34637770743823) (lf 7084369463003828371480) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 7822347334334842257472) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 828752501322055700) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456911) (lf 116561319460910) (lf 1098982775032021054) (lf 11879456911)) (node (lf 34638307680295) (lf 819741998700740638) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 14161362986) (lf 1777863) (lf 1777863)) (node (lf 17181917420) (lf 97868346441776) (lf 17181917420) (lf 17181917420))) (node (node (lf 221195) (lf 131952335061104) (lf 1153052362060709992) (lf 221195)) (node (lf 516127) (lf 900812292504485928) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 134155384815676) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 6494019616045590200356) (lf 3359035) (lf 3359035))) (node (node (lf 97318121824421) (lf 8855301925681393827856) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 1008906378532012078) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 1044936277747367944) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309933) (lf 9002812839971183280166) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 8707664936990316838954) (lf 1204363)) (node (lf 8560118009301034123428) (lf 8855446040869469945872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 954876376337989678) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 8781695088973470040072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1663115) (lf 1008913529518686238) (lf 8781695110963702595632) (lf 1663115)) (node (lf 35737416605713) (lf 927825091357147160) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178595529) (lf 954873080219074632) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014896) (lf 1062950677062189076) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108257235091) (lf 900825483422752832) (lf 140750239547452) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 1080950779504328734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 1004393987374891044) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 12752191550) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 711647911062257680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 1008900880973807660) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 8559928836122088685576) (lf 7315693605) (lf 7315693605)) (node (lf 3440973) (lf 7010564478907416199204) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1613957) (lf 864780748316999696) (lf 8560172049193664806954) (lf 1613957)) (node (lf 33538124898341) (lf 756688303369289752) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 7822320307239519846454) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 17181032462) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 25840603766799) (lf 819749701120606252) (lf 882803388063383602) (lf 25840603766799)) (node (lf 132503030833297) (lf 7084306415907579953182) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745107) (lf 954876378753957966) (lf 1745107) (lf 1745107)) (node (lf 8121131093) (lf 104464611000356) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282175639) (lf 927851487487967304) (lf 8560172060188781084734) (lf 12282175639)) (node (lf 4228358187) (lf 7822194198753371848744) (lf 4228358187) (lf 4228358187)) (node (lf 2056415) (lf 122607895887910) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 127556100358206) (lf 3408159) (lf 3408159))) (node (node (lf 8412490009117514285188) (lf 6715389541134645952528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 8855301941074556616748) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 17180983304) (lf 7047274535) (lf 7047274535)) (node (lf 3359063) (lf 1071946878650122276) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7305658333200028598407) (lf 878296495538143256) (lf 8707664940288851722288) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 8264916047727113371672) (lf 15906218149) (lf 15906218149)) (node (lf 114912858267791) (lf 1080963974181027894) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 91269397528596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394254614662) (lf 94568939716652) (lf 1153055656971763762) (lf 927828394254614662)) (node (lf 4094058533) (lf 774706005379743774) (lf 4094058533) (lf 4094058533)) (node (lf 9002984002601856041108) (lf 140751649439752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583256) (lf 134151559610406) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119307280490633) (lf 1008919579315667022) (lf 1153049061109858372) (lf 119307280490633)) (node (lf 532543) (lf 819747499211669544) (lf 532543) (lf 532543)) (node (lf 1585320401323098192) (lf 1062965522348212272) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 17181769832) (lf 3244331) (lf 3244331))) (node (node (lf 1035927981061849222) (lf 79172890640400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 927836089292013612) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 7231889363602151653384) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195235) (lf 8781713118765142343716) (lf 3195235) (lf 3195235)))) (node (node (node (lf 92918464454789) (lf 107212585238552) (lf 1098975073886765104) (lf 92918464454789)) (node (lf 91277957943850287122169870) (lf 8264961083723387158552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523123217) (lf 8265096213702441074752) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363561) (lf 9002749779680795328532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114910844559503) (lf 10939727918) (lf 140750643200068) (lf 114910844559503)) (node (lf 11437512784544503480342) (lf 8855256897381701435422) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023635) (lf 14966734898) (lf 2023635) (lf 2023635)) (node (lf 25636552766) (lf 107763951239216) (lf 25636552766) (lf 25636552766))) (node (node (lf 10671579283) (lf 6346364587667236257808) (lf 10671579283) (lf 10671579283)) (node (lf 4228243487) (lf 1080956277062467624) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1044957721847988286) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 7010528450110397169700) (lf 3440961) (lf 3440961))) (node (node (lf 101716705222823) (lf 7822320286348798918672) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527527676485877768) (lf 105558217064494) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110232232) (lf 882780298319200264) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375473) (lf 882796790993616934) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 1153035864956862502) (lf 90119)) (node (lf 128104447402121) (lf 954842291477512208) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 105561169854510) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 140746615652360) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261243017) (lf 819741997224189982) (lf 8707718983484380266544) (lf 110512261243017)) (node (lf 26941189365777) (lf 7600923333064909127704) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418185) (lf 1080969471739166784) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 7010555462912068419604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 900827140072210486) (lf 1062977067757174888) (lf 1204243)) (node (lf 105015777091751) (lf 7822284265248361283614) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 14966833214) (lf 2023623) (lf 2023623)) (node (lf 17248952513) (lf 134152230699056) (lf 17248952513) (lf 17248952513))) (node (node (lf 1288046537603203086) (lf 7600743184681767469072) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12886466718) (lf 8855392010868080934952) (lf 12886466718) (lf 12886466718)) (node (lf 1990891) (lf 140752455336016) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 1153014974101405732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 882798990016872490) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 711652307095502872) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769480) (lf 1080980466318344238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429734148749317144620) (lf 93468018163726) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 878296496611885096) (lf 1153052358302613552) (lf 13624500363)) (node (lf 62125695639569) (lf 8855364980474223640600) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353737) (lf 1008919572671742028) (lf 132506252353737) (lf 132506252353737)) (node (lf 1990771) (lf 1044916484390223892) (lf 1990771) (lf 1990771))) (node (node (lf 14295408773) (lf 954868685058244672) (lf 1044949469739221052) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 8855392005370522796062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 122606552842276) (lf 14564368585) (lf 14564368585)) (node (lf 3440913) (lf 16376070260) (lf 3440913) (lf 3440913))) (node (node (lf 1351843) (lf 6346436645261274316816) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 819749695282135084) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 96766150443016) (lf 15638241477) (lf 15638241477)) (node (lf 3408207) (lf 855785095276511268) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 954870333050617872) (lf 1153035865225297962) (lf 2617368583)) (node (lf 59927477755949) (lf 7822176175558769311768) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249124504285802504266) (lf 1008906378532192310) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449731119) (lf 747675607495917582) (lf 7449731119) (lf 7449731119))) (node (node (lf 113809185431691) (lf 900827139401121836) (lf 140749434224690) (lf 113809185431691)) (node (lf 864788446778294416) (lf 8855193846986918133790) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327135043605) (lf 1008922872817385556) (lf 64327135043605) (lf 64327135043605)) (node (lf 991351) (lf 130852890460196) (lf 991351) (lf 991351))) (node (node (lf 12282159239) (lf 109962102505544) (lf 8707908142365311565886) (lf 12282159239)) (node (lf 1414164371881738282) (lf 864783491727212584) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1663131) (lf 1071979318270083114) (lf 1663131) (lf 1663131)) (node (lf 3178789) (lf 127556503011396) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553314) (lf 7822194185559232315408) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111478853765) (lf 8265042159511796252716) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 738665109706276872) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 9002866882067200196644) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 878307490654584856) (lf 936849889374634032) (lf 40134926016521)) (node (lf 34637904994343) (lf 900803493190025240) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 8855337980866691924032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856716849) (lf 104463537258516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398537) (lf 107215269134382) (lf 129754720993340) (lf 44533509398537)) (node (lf 7852154901) (lf 927828389891784734) (lf 7852154901) (lf 7852154901)) (node (lf 679959) (lf 1004417075643023374) (lf 679959) (lf 679959)) (node (lf 2056427) (lf 11408998442) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667668) (lf 1080980469741125716) (lf 1153049061915164752) (lf 972878684850667668)) (node (lf 4362592303) (lf 8855301938875533361192) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564909264) (lf 1099000916571226162) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211569) (lf 17181868148) (lf 3211569) (lf 3211569))) (node (node (lf 26940786663433) (lf 8855256889685120040976) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1008900882584829996) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 828759097586614280) (lf 132506789404873) (lf 132506789404873)) (node (lf 3228009) (lf 6567806593440074252326) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 7010555475006696325162) (lf 1204357)) (node (lf 101716168319113) (lf 7822347307946563190800) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 1080973869248479278) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 8781505937789120135176) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793297612932) (lf 864780749256523806) (lf 8560172052492199690288) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 864774699392434200) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 1080973869248512072) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347121) (lf 7231925398996240449556) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 140753327554668) (lf 12013723795)) (node (lf 135802102669479) (lf 7822320294045380313118) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 15839420524) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 104465550524466) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850382935736334) (lf 684626316250775568) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738356260913) (lf 1080956277599633448) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 140753059438696) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 7010555471708161441828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 1071950177185005610) (lf 4630814725)) (node (lf 1053936882281627786) (lf 711652309108768792) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7181279307) (lf 131949449314350) (lf 7181279307) (lf 7181279307)) (node (lf 16175177957) (lf 9529950222) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187973) (lf 878307491728326696) (lf 936849889508851762) (lf 1187973)) (node (lf 91882494649641645491159056) (lf 954846691940007960) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670280) (lf 1080980466318344268) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577880243) (lf 1153025968144105492) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 1080969474624847936) (lf 1062977062656868412) (lf 2080579607)) (node (lf 106115288604825) (lf 1080950780041494558) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 1044957720103157796) (lf 14564270233) (lf 14564270233)) (node (lf 3375385) (lf 13959299132) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8855256905078282829868) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 104462731952136) (lf 15906676901) (lf 15906676901)) (node (lf 3539279) (lf 1071957877390688292) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 1080971122617221136) (lf 9003074050948594499626) (lf 11208302727)) (node (lf 11879686315) (lf 774702701878804504) (lf 11879686315) (lf 11879686315)) (node (lf 12322920481182758551622) (lf 8265069186607118663734) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1080995317913796814) (lf 1071957875914293262) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113810124955787) (lf 927848737165393964) (lf 9002866889763781591090) (lf 113810124955787)) (node (lf 1080969475564830864) (lf 7084324430306089467934) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 102762974708232082422267924) (lf 1004392885984198664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974903) (lf 97867675353126) (lf 974903) (lf 974903))) (node (node (lf 1261056275853262868) (lf 116559171977292) (lf 9003074061943710777406) (lf 1261056275853262868)) (node (lf 4362575917) (lf 954855485616799784) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 116010288382000) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 129756331606096) (lf 3162407) (lf 3162407))) (node (node (lf 127005875314855) (lf 819734300642885648) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 954857684640301100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 1153011673687425032) (lf 16577781927) (lf 16577781927)) (node (lf 3408225) (lf 8707745998485074772004) (lf 3408225) (lf 3408225)))) (node (node (node (lf 84122371432583) (lf 107212584878104) (lf 1098979475960266800) (lf 84122371432583)) (node (lf 34637770743847) (lf 1008889885857529880) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 1008911876090331200) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 17181081620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605750792) (lf 113260637044782) (lf 936853188446388286) (lf 10035389090457605750792)) (node (lf 7852040213) (lf 86869472034846) (lf 7852040213) (lf 7852040213)) (node (lf 12618104419557378146326) (lf 1004407180440879124) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 17248985325) (lf 129753781469226) (lf 17248985325) (lf 17248985325))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1153052360450097232) (lf 1269787)) (node (lf 516151) (lf 7822320299542938452008) (lf 516151) (lf 516151)) (node (lf 1153045214564909264) (lf 122608297689148) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424567) (lf 747687702123823140) (lf 3424567) (lf 3424567))) (node (node (lf 57727649128485) (lf 7600923328666862616592) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 100060658843694) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 8560081958509419560968) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178861) (lf 8560081975002093977638) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 9002803834970951778346) (lf 1204359)) (node (lf 128105521225897) (lf 8265096187314162008080) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107668971721) (lf 123151745384494) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 1153029265873731592) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171595) (lf 927848736225869854) (lf 9002947953457562779696) (lf 1171595)) (node (lf 35737416605737) (lf 8265042148516679974936) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192721) (lf 927851482454802504) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 882806691967041556) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704458261) (lf 107214598504502) (lf 1062953972912341052) (lf 5704458261)) (node (lf 135801968418983) (lf 927828389892030494) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 2097235) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 134152364916786) (lf 3326211) (lf 3326211))) (node (node (lf 999903581552459926) (lf 6715326490739862650896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223028272) (lf 94563100639276) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181)) (node (lf 3457353) (lf 1153018272636338212) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 107212047761424) (lf 8707718980185845383210) (lf 13221568645)) (node (lf 26941055131685) (lf 8855148807692109463576) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 8265006136212335362102) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152620) (lf 129751902421006) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 94567664795780) (lf 1008913530189774888) (lf 1098979476094484530) (lf 94567664795780)) (node (lf 132503030833321) (lf 6346436652957855711262) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906933904) (lf 131949449314380) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131123) (lf 97867541135396) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893331) (lf 105561169879104) (lf 1099008059235991612) (lf 10268893331)) (node (lf 101717040758936) (lf 7379472340983537303592) (lf 101717040758936) (lf 101717040758936)) (node (lf 614427) (lf 1004396186532397094) (lf 614427) (lf 614427)) (node (lf 3490073) (lf 16375513148) (lf 3490073) (lf 3490073))) (node (node (lf 125905692598437) (lf 8855193839290336739344) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 7600923344060025405484) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 936838887815741476) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 107212048367632) (lf 801737494722134064) (lf 13355835527)) (node (lf 11879686309) (lf 774702703892070424) (lf 11879686309) (lf 11879686309)) (node (lf 12322920480632667160590) (lf 954863184614424630) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131957436235982) (lf 1062927584633257998) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 927820697673220230) (lf 1008913530458210348) (lf 1153049059901898802) (lf 927820697673220230)) (node (lf 133053122240674) (lf 7822194193255813709854) (lf 133053122240674) (lf 133053122240674)) (node (lf 1098997070630109380) (lf 122607895642120) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440393833) (lf 127554489745446) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715094462613) (lf 131954482479180) (lf 8707800059272789360708) (lf 101715094462613)) (node (lf 4362592311) (lf 7379517376979811090472) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 1004410480854859824) (lf 1826975) (lf 1826975)) (node (lf 3326247) (lf 129757942218856) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981128999074) (lf 954842291477266448) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302181895) (lf 7822347323339725979692) (lf 5302181895) (lf 5302181895)) (node (lf 66528037642343) (lf 1153012773199069192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 8707908128071660404772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370119) (lf 1080953530968047640) (lf 1044931877553012784) (lf 110511187370119)) (node (lf 61026049810447) (lf 7379517368183718068248) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523155985) (lf 8265069192104676802624) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107241) (lf 738671706776043540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940559) (lf 123156241842222) (lf 140750240546878) (lf 14026940559)) (node (lf 11437260579116744491030) (lf 7600878300367170224158) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023641) (lf 14966669354) (lf 2023641) (lf 2023641)) (node (lf 16779215084) (lf 12349472816) (lf 16779215084) (lf 16779215084))) (node (node (lf 1302683) (lf 131954482544752) (lf 1153055660595642472) (lf 1302683)) (node (lf 34638307647519) (lf 927833887450169384) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 17181696060) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 6567806592340562624548) (lf 3391803) (lf 3391803))) (node (node (lf 101716168335525) (lf 864770301345923088) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 1080963973643681838) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461608) (lf 1098979473275912200) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342701) (lf 1044936279760633894) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 101166478753834) (lf 1335435)) (node (lf 8560081976655523119240) (lf 1008885489422041104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 1008919572671741998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 1080971123556745246) (lf 1153049059767681072) (lf 10403045515)) (node (lf 62126769446957) (lf 954846689524023320) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858284177) (lf 8855446071655795523656) (lf 114912858284177) (lf 114912858284177)) (node (lf 8892402629997261095088) (lf 1071957876316946452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408787) (lf 900827140743299136) (lf 936856480001851452) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 86869472280606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 950356289404665892) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 13960151120) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 7822131135164449013776) (lf 303139) (lf 303139)) (node (lf 141300197744817) (lf 1080958476085477420) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 666607515668217864) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 8707664933691781955620) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 878307490117713936) (lf 8707746001783609655338) (lf 11074183301)) (node (lf 59926403964965) (lf 7084306412609045069848) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 8265042165009354391606) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 6493992582353198022670) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789811215) (lf 878301994438541356) (lf 936846584397135922) (lf 43432789811215)) (node (lf 106114751733905) (lf 7379454321087469649950) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 8855446074954330406990) (lf 1728707) (lf 1728707)) (node (lf 16443662549) (lf 107763145932836) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546515) (lf 1008916278633300040) (lf 8560226103384309628990) (lf 10671546515)) (node (lf 4228358171) (lf 8264916056523206393896) (lf 4228358171) (lf 4228358171)) (node (lf 1826971) (lf 1044957720237375526) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 130854635290686) (lf 3440927) (lf 3440927))) (node (node (lf 1026913085091496068) (lf 7084324422609508073488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 46734412128261) (lf 864785694508711980) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719)) (node (lf 3424599) (lf 1098968476816998436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 89620398587928) (lf 8781451916583824146480) (lf 1122313)) (node (lf 1062946280693907620) (lf 8855211858086892765208) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967695) (lf 900825483691229248) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946257) (lf 96766955749396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 107213927415852) (lf 104465953177660) (lf 1187857)) (node (lf 4094058517) (lf 819741997224280094) (lf 4094058517) (lf 4094058517)) (node (lf 1098995421161226388) (lf 140752454746120) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164312) (lf 17181229094) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119309428007061) (lf 1080977171206242382) (lf 1153052359644790852) (lf 119309428007061)) (node (lf 35738356211759) (lf 864783492532666408) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556802136) (lf 1071979318672736304) (lf 193520556802136) (lf 193520556802136)) (node (lf 3326251) (lf 130857722298476) (lf 3326251) (lf 3326251))) (node (node (lf 1384489) (lf 7084369458605781860368) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 8265096202707324796972) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 7674611221371986198536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309923) (lf 9003074047650059616292) (lf 3309923) (lf 3309923)))) (node (node (node (lf 110511187370117) (lf 878294296917508126) (lf 140749300006960) (lf 110511187370117)) (node (lf 91277957943850287122137102) (lf 8855256894083166552088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192783) (lf 8855392024062220468288) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 1153011674492731412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456905) (lf 13087211566) (lf 1044949475108126800) (lf 11879456905)) (node (lf 105015777091763) (lf 819742001653530654) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 1728696) (lf 1728663) (lf 1728663)) (node (lf 25636487230) (lf 114361021104176) (lf 25636487230) (lf 25636487230))) (node (node (lf 10671579275) (lf 684626311284719632) (lf 10671579275) (lf 10671579275)) (node (lf 106115691372703) (lf 92367030419496) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 1062965523287736382) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 7231889378995314442276) (lf 3473729) (lf 3473729))) (node (node (lf 97318121824393) (lf 8265042144118633463824) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 927847081589604398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992018976014504) (lf 936823494652952584) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3441009) (lf 936839987327369254) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 1153049059096592422) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 1008885487811264528) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455614601) (lf 927851479636181038) (lf 114912455614601) (lf 114912455614601)) (node (lf 13355938164705535279146) (lf 7231979435594699227144) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 6198790635083801870468) (lf 819744752982736926) (lf 8781505959779352690736) (lf 6198790635083801870468)) (node (lf 62125695688749) (lf 7822284261949826400280) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388905489) (lf 927851479636213832) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856721) (lf 828760197903564820) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 107214598144054) (lf 1099005864776204392) (lf 10134659219)) (node (lf 105015777091735) (lf 8265006123018195828766) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 14161576004) (lf 1630359) (lf 1630359)) (node (lf 17248821441) (lf 17181311024) (lf 17248821441) (lf 17248821441))) (node (node (lf 1288063580369010710) (lf 7822104113566684741648) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105565935550622) (lf 954855488033030184) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925315) (lf 1062977069569114216) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 6567833613938326896676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 936842186350624810) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 6715326495137909162008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443753096) (lf 116556286296110) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 96766553096206) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1187979) (lf 92369915854888) (lf 101167015624754) (lf 1187979)) (node (lf 62126769446929) (lf 927825094175735832) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 1080977167783411788) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986913395) (lf 1098959680723976212) (lf 7986913395) (lf 7986913395))) (node (node (lf 954846693886673028) (lf 954870336271843392) (lf 1062963868517138492) (lf 954846693886673028)) (node (lf 106115288719529) (lf 954849990474891294) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368537) (lf 1004407181514620964) (lf 14564368537) (lf 14564368537)) (node (lf 3457297) (lf 2097336) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 756683905322778640) (lf 1368227) (lf 1368227)) (node (lf 140750441922736) (lf 7600878308063751618604) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241445) (lf 97865662087176) (lf 15638241445) (lf 15638241445)) (node (lf 3440975) (lf 936849888569327652) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 1008895936393117712) (lf 8707908131370195288106) (lf 4765048839)) (node (lf 59927477723173) (lf 8264898033328603856920) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802504260) (lf 1080963973643862070) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110620845065368920025317422) (lf 765690006005432334) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87420906365063) (lf 94568939356204) (lf 7231979458684443410482) (lf 87420906365063)) (node (lf 1080969475564863656) (lf 756691606870229022) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632900) (lf 1080980466855444564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 134151425392676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 109959216431171) (lf 8781695118660283990078) (lf 1253401)) (node (lf 1414164371881738266) (lf 900812289283047464) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 2056347) (lf 140752455024682) (lf 2056347) (lf 2056347)) (node (lf 3195173) (lf 130855037943876) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 8264916043329066860560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907571875973) (lf 8855337969871575646252) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 7231862342004387381256) (lf 16577847527) (lf 16577847527)) (node (lf 3490139) (lf 1153025969217847332) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926082057) (lf 900803493189935128) (lf 1044936280431722544) (lf 40134926082057)) (node (lf 26941189316623) (lf 83567984361496) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 900825486644019264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 114359142055956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851336) (lf 109962102112302) (lf 130854232637500) (lf 1225023080250851336)) (node (lf 4093943829) (lf 954849988058660894) (lf 4093943829) (lf 4093943829)) (node (lf 974919) (lf 1071979316391034894) (lf 974919) (lf 974919)) (node (lf 17249034485) (lf 104465013653546) (lf 17249034485) (lf 17249034485))) (node (node (lf 7969822186296669536392) (lf 1080980471888609364) (lf 8781713142954398154832) (lf 7969822186296669536392)) (node (lf 4362592287) (lf 864783495485456424) (lf 4362592287) (lf 4362592287)) (node (lf 123709958062288) (lf 116012436881488) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391797) (lf 6272640672762163413028) (lf 3391797) (lf 3391797))) (node (node (lf 57727649128487) (lf 819734305072136208) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 1080958476622889004) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 792708305234821128) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309929) (lf 765703200144965670) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 7231916403891613597738) (lf 1335429)) (node (lf 128105521160357) (lf 8265069165716397735952) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 109959216431150) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399558) (lf 878307491057238046) (lf 8560226095687728234544) (lf 7379454317793767399558)) (node (lf 35737416622097) (lf 900803493458673688) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192777) (lf 109959216463944) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 9002812830075578630164) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 140753461772398) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 8265042151815214858270) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 15839518828) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 114361155321906) (lf 3187075) (lf 3187075))) (node (node (lf 105014032031887) (lf 6198817656675055681552) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047702576) (lf 819749693805674540) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1597603) (lf 1071986467847127148) (lf 1597603) (lf 1597603)) (node (lf 3375433) (lf 7231916400593078714404) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122437) (lf 878288798419763216) (lf 1098971775351881770) (lf 1122437)) (node (lf 1053936882281627786) (lf 7600770210677578252312) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996939) (lf 7379562420672666271798) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823917) (lf 107761669537806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11611021445) (lf 92369916100648) (lf 1044936280565940274) (lf 11611021445)) (node (lf 91882494649641645356941328) (lf 8855446045267516456984) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1008921229322158224) (lf 116556286296140) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846315699) (lf 91270471270436) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 1080971125838446656) (lf 1071984262045827132) (lf 1677910023)) (node (lf 864792845495894168) (lf 774711497971826728) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 1099000915631702052) (lf 761931) (lf 761931)) (node (lf 3408153) (lf 15570108476) (lf 3408153) (lf 3408153))) (node (node (lf 3020234789) (lf 756683907336044560) (lf 3020234789) (lf 3020234789)) (node (lf 581699) (lf 819749698234925100) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845)) (node (lf 3244369) (lf 1098979475154960420) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 79172890550288) (lf 1153051258388316202) (lf 13355786375)) (node (lf 130304007577771) (lf 6715389545532692463640) (lf 130304007577771) (lf 130304007577771)) (node (lf 12322785372643846045710) (lf 8855364996966898057270) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 131957436268774) (lf 855761998687207438) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 113810124955783) (lf 954857689941966892) (lf 1153025970157371442) (lf 113810124955783)) (node (lf 8855301943827363070096) (lf 7379472335485979164702) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134704738771141) (lf 1004393985495842824) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 12349390886) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 116561319460940) (lf 9003083069142965534782) (lf 10330573011789929414664)) (node (lf 499757) (lf 1008898681950552104) (lf 499757) (lf 499757)) (node (lf 6241820749) (lf 950363986791481392) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 130855843250256) (lf 3211559) (lf 3211559))) (node (node (lf 127004935774343) (lf 864770297587679248) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276495052932) (lf 1008900880974053420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 6494001586253917896712) (lf 15503777959) (lf 15503777959)) (node (lf 3440993) (lf 8560226089090658467876) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92918464454791) (lf 927848735823216664) (lf 855780690384879664) (lf 92918464454791)) (node (lf 25841409253391) (lf 1080947480969199640) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 1080969471202000960) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510795824) (lf 6493992585651732906004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225023082331250696) (lf 113262784528430) (lf 1044939579503476798) (lf 1225023082331250696)) (node (lf 1387172460260261908) (lf 7084369466302363254814) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1777875) (lf 14161313828) (lf 1777875) (lf 1777875)) (node (lf 140754267570412) (lf 130853293113386) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 253979) (lf 123156242038880) (lf 8781713156148537688168) (lf 253979)) (node (lf 4228243487) (lf 8265042157312772997160) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 122609505796156) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 8560036937906308562980) (lf 3506487) (lf 3506487))) (node (node (lf 57727112224777) (lf 7822284257551779889168) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 927841584031383598) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1153018270757289992) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195245) (lf 1153018272770555942) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1153018273038991402) (lf 1335431)) (node (lf 128105521160329) (lf 8855391997673941401616) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013001) (lf 131948912148526) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846250155) (lf 8707800026287440527368) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269899) (lf 954870333990141982) (lf 1153035865627951152) (lf 1269899)) (node (lf 26941055115281) (lf 8855337958876459368472) (lf 26941055115281) (lf 26941055115281)) (node (lf 101553901283135817486237712) (lf 8265096218100487585864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419117745) (lf 936849887495585812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182981044251920580612) (lf 900825483422728227) (lf 1071961172301299772) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 954849988058906654) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 2097363) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 17181327410) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459918) (lf 7084261372214724771856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223011888) (lf 927836086473179180) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047258149) (lf 6124958618387998687240) (lf 7047258149) (lf 7047258149)) (node (lf 3375437) (lf 828760198977306660) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1220741) (lf 819744752043212816) (lf 1153025969620500522) (lf 1220741)) (node (lf 33538393350187) (lf 711652312061558808) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772246155) (lf 8855301946572114755638) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 94568939110444) (lf 140749837844530) (lf 1171471)) (node (lf 106114751766673) (lf 756691601904173086) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898621072) (lf 8265096221399022469198) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 66528306045013) (lf 12349374500) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671562903) (lf 107215269593152) (lf 140753326932028) (lf 10671562903)) (node (lf 105565532782744) (lf 774711499985092648) (lf 105565532782744) (lf 105565532782744)) (node (lf 1558296054108602394) (lf 950356289538883622) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3522841) (lf 2097212) (lf 3522841) (lf 3522841))) (node (node (lf 774711505958748292) (lf 756683910288834576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 130851011411976) (lf 7449944167) (lf 7449944167)) (node (lf 3473749) (lf 1044925280483246116) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208417415) (lf 878288798956634136) (lf 7010564485504485965872) (lf 11208417415)) (node (lf 130304007577765) (lf 7600833261072361553944) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967755) (lf 8855446061760190873654) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407344877774) (lf 140747018305550) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 927828394321764490) (lf 1080958479508570156) (lf 9003074055346641010738) (lf 927828394321764490)) (node (lf 1089971177395601554) (lf 8264916051025648255006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 1044951121154342920) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872496543863466164312) (lf 129753513033766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101715094462601) (lf 13087211596) (lf 1153035866970128452) (lf 101715094462601)) (node (lf 4362592303) (lf 7822239234749645635624) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1044951123838697520) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 130857453863016) (lf 3162411) (lf 3162411))) (node (node (lf 1035920284480454790) (lf 1008885487811018768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 8265069181109560524844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 6494019600652427411464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539297) (lf 8781695104366632828964) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110512261111943) (lf 1080971123154092056) (lf 1062946276330930224) (lf 110512261111943)) (node (lf 34637770711055) (lf 819738700165857304) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412361) (lf 8855365002464456196160) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363565) (lf 7010501419716539875348) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 97316511015049) (lf 123158389325870) (lf 1044942878038360132) (lf 97316511015049)) (node (lf 11437512784544503578662) (lf 7822239229252087496734) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777815) (lf 14161412144) (lf 1777815) (lf 1777815)) (node (lf 17181868268) (lf 11811651632) (lf 17181868268) (lf 17181868268))) (node (node (lf 1269907) (lf 5829855753602429288464) (lf 1153052362329145452) (lf 1269907)) (node (lf 4228309039) (lf 954855485617045544) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1004417078864248894) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))) (node (node (lf 92919941079177) (lf 900799095412162576) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 100063611633710) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 140749837500424) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162479) (lf 1098979475289178150) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1062950678538584106) (lf 1597579)) (node (lf 8560118005452542083208) (lf 1080943083460100112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 1080977167783411758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722712141) (lf 1153052355618258952) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476787339) (lf 89620801847326) (lf 8781713125362212110384) (lf 11476787339)) (node (lf 62125695672337) (lf 1008889885857775640) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353743) (lf 1008916275747618888) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107209818288) (lf 1098979474081218580) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268876933) (lf 105564055633984) (lf 1044942872669356092) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 8855364983772758523934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 1004399484933111844) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 15570763880) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 8264852992934283558928) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 94566053429292) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 90169080578056) (lf 6778560549) (lf 6778560549)) (node (lf 3490125) (lf 9002812838871671652388) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 900827137522073616) (lf 1153029268155433002) (lf 13221666949)) (node (lf 59927477723179) (lf 7379454317788934766616) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947140) (lf 8855337975369133785142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 738668408241160206) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863553039) (lf 864785697394393132) (lf 1044932977064640562) (lf 43433863553039)) (node (lf 132504104607913) (lf 756691603917439006) (lf 132504104607913) (lf 132504104607913)) (node (lf 1990867) (lf 1008919574282502222) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 114360215797796) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159251) (lf 1008916280780783688) (lf 8707800055974254477374) (lf 12282159251)) (node (lf 4094058539) (lf 8855211866882985787432) (lf 4094058539) (lf 4094058539)) (node (lf 2056403) (lf 140752454991910) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 134153170223166) (lf 3473695) (lf 3473695))) (node (node (lf 1026915284114751620) (lf 7379472327789397770256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 900814488574951468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 6272631650169745866760) (lf 16040927463) (lf 16040927463)) (node (lf 3490135) (lf 140748494700580) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13745036271621) (lf 107212584632344) (lf 1153019372953288752) (lf 13745036271621)) (node (lf 26941189349415) (lf 774702706844860440) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 7600959383852160712768) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946225) (lf 97866467393556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854089) (lf 100066497314862) (lf 107764488110140) (lf 26939175854089)) (node (lf 7852236851) (lf 864777994169073694) (lf 7852236851) (lf 7852236851)) (node (lf 729159) (lf 14966439950) (lf 729159) (lf 729159)) (node (lf 1693419988264484952) (lf 96768432144426) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119309428007049) (lf 113262784872526) (lf 8707908152260916215888) (lf 119309428007049)) (node (lf 35738356211743) (lf 7600923341861002149928) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556802128) (lf 1098994319367241776) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522861) (lf 134156257230956) (lf 3522861) (lf 3522861))) (node (node (lf 26940786663461) (lf 819734302119346192) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 8855392013067104190508) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820872) (lf 8560054936911655288840) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342691) (lf 1153051257985663012) (lf 3342691) (lf 3342691)))) (node (node (node (lf 92919001391241) (lf 774708756708950046) (lf 7231979457584931782704) (lf 92919001391241)) (node (lf 1450033) (lf 819738703118647320) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 954868682172563520) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363537) (lf 7231889370199221420052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940553) (lf 864791194952532022) (lf 1062963873617641552) (lf 14026940553)) (node (lf 101717107957927) (lf 7379562407478526738462) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 1827000) (lf 1827015) (lf 1827015)) (node (lf 210014640652350) (lf 127555160834096) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269909) (lf 7084234350616960499728) (lf 1269909) (lf 1269909)) (node (lf 105565935550622) (lf 8265069178910537269288) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990887) (lf 1071972722542493758) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 7674611236765148987428) (lf 3506497) (lf 3506497))) (node (node (lf 128104984289447) (lf 8855337954478412857360) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 954868679756480558) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 1044909887320457224) (lf 1925227) (lf 1925227)) (node (lf 3457393) (lf 1044926379994873894) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p33481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e48e18a39019604c459c83d309da1eec40e88070dbe175c96b52e39682147423684ab09422cfc59c8b370bae0f4c21586df100e20743d1844d0c822cba970c06302a14b7e3639192a5bb49d42ae52db895615aa96ccb410d8e1bea96bc703167d4b563838568a5a71474968c5d70dbd4b3e1bd9288a59b05d494045598a2e123c2ac529789764a5a965c0631b614b2604b8024a58f153459b52c5854e0e52961c3b91e85490e2aa837d248601240cc52438aaa0df4940924302f60092947c7790efe20743ea87390fa64a3c0c352c18fae061c3a1c7830e854afe1748fa0a57b1cf495dc2f90edb20343b652b9829a4ade3e792b5901a1cc294fd29f256705ac93552b18ef21dfc40e87d50e721f4c0c392af8a621572932c36124ca49c2922d24510354ab640e881b24e14aae396926f02994a0e0b7855b0f962074096836f25054a169428738a553146c953c16f2526061a952c45d0ca14a8e0658464a54312ec26c529f8266496294ec77f249a062294dc4bb09a94a663ea87d2a52f048426c529582160b4a949d1a502994a46096925881230f74285408f811e0024048528f89c61572946c06307ed4a2e1488394a51318fc37e528782d202540249260a50b20743e552838e72061a940c55506fa050c0ca527f8aba1f2c40e87391036493a063c141018d49f60be80c30325494628a84b924a11dc63c18770a4f7463c93cc39124ef1f4c3ea877ea4eb1f2c939c81d103549c636683610df549be0888180a4db04840c0526b8d9a0de437d52698a361572933c6fb24cb206c40e87790721498e1b490cea4c3047c08c8024a4bf15442b4525d87b21092929c5150972152c929525ba36a132a92cc35902de061a929c11524a5495e1fe87b38f661e4640c87908f6b20343da52558972143c929c4cb236a463a928c4cb029a1cbe3d988190e5d493e8d58186a49b1f543a0524b85a23c22924c7d30faa2042923c739248b20743bc51e18aa24782921c17d032906c601681b0a483149426b523f8a4205422e7c5cf0b9a142a91ec6150c9d48ee40892398faa1cd291bc5a10be948d62d185f4a467168431a422f8c1e0264129822ea40f481c3a340a381461522918c60f04551fd60d587f4a45f181413a8093044d48b62e281ff241148ae06880510a1548a6049826f044d489e04f822ca44b1d5c3a2522383561aac16b52218e9a1d1290fc3db0849487612680990451486e1cc82cca433093411752138cb6484a3ecc65b0fb1485e1ee8024a42b06ac00a82d6a427180431251c18a4a142a402c03f23811f9640287e48eb7207440347118eb61c448ee52118b0a193a386c70d000d483e30b85488ec720143f842ad8ec60ab28bec1a522f91c7638e87368fb318042db87d8837b06940de47d98c4a15c43f688150fb106f62d381bca41b16b4905c1a503790f3e1d883cea413014c0eb5207902e1d92902c5b1240706940dc51e3834a478a3fac10b23d91c5e38b87f48e9b20543a64751834a01042d981bc8e1f1d3438787ed0c491c4638887508fbf15c438b87dea403182c3068548a3ff1abc37a51fd85561d8e3a688150ec51d6640b8758a3eb07cc0d291fd037615cc2ba91f4a3fb002400581d70afa08b28fdc60f045906fe0d281bea3f30ec402085b3079947de0d285a703711d5e40a8756a3eb075c009822ca3e700541ee81270a5a10928f8c52509b147be4028788a3db1aac16c51eb840e06de0d281b6a3d3069402085b303751d263f888050e91479e30c80a5045d479630a822ca3c70b4c16a800d0aee06fa8f0c5230acd47760d0804504de071a06cc81d0e71035e06b801301b13a9635586c093f327e48ee8ea5090a11bc50849f9a3c23a944ff847313f147868f08c8d08ea324a8f0c48d0902321a8efc1ab02ee0b628eec493090e11ec6534ea59406282423c89f69cf33a9473c82eb1f6d367617482ed1b393a9617482ed1d49476e02185bb038d47665a085db1791475e11082190b4e17ca8eac6c50dbe474e1ca880b101a1dea8e6ca4d022a2e6238dd1cd157a2c4c2ec8b108e33203c40887190e361e5439a83fb09d2053a8e8c8010f29473e2a88529094e159a063c0c7238547368e68ac70bae2b128e6c5db0bba2cb22fec6910bf717f42b985faa3971a5c16651c9854e0a3c53751c78aa212ec291850aa38b079c0ef8dc8a38705d40c951a98aa646a26aac19f033a06847b34d539aaa354c285519d8c2e08b2882d19d0cda19ac882519da0ce199c8344427a33a066c0be80248843109c2798420a3830ec426985af079d46fe0d285b3037d184630986110a9146f621985490c2211aa8ddc52d02cd46e60bb8179004946de2968168a36b1f348d9c8190f6511062158440a36310d423551af8a6a13ac27491ad8df618f43d5c825089a1c6c3d551ab89d61bea8d4c3d908d1195630a82308ca719542be8652a34f05448d2c739103a1cb28d1c16f0312468637d816b8e821f54412416182d613dc0b0519f8b6e1814323519d827a05ec0cd519b8b4617ca8ccc34b0721465e0588634a32b18ac3198590a3270b4417c51918a421b6a8c7c50f0a9615728c6c1750329462e2a6855f0912122c50f51898266061a8c3c495230b146c2b051838a9a122c8c0c51b0ab1025e04b809b0a9145fe2c4857522fb00f40df517b82160b5a8bcc19d0361) (ReplayFast.packedGroup 6 0x4dee98186da8fa700bc04341b9977206e427884f70fa6294439c8bb126f62ef29bfc5fb1e3d4dee2ee851b0d8a1b7c9b58807025a2074566881b0df60d4c8c647d38a4a0fe69bd8bb6837329445dc83f90e722ef445f937b176e4aac0dc86c50a36136408887d30aba4df62a68bb28fa71f4c3e787d5101a204439886df029607bc75b537b977a1b144518bb8a58f15fc2fa52ab89761afc96344d98d8a12ec26c86b117664aac36d533b822a4cea26ac6c511450fe639c8a51177a2ee45d885dd09aa0fe45db537983024dde092811d26e913565d88bbd14a21ce426a918ea6eb029c01253738aa60f64285537185da3e8a9b6c3d3085618f41fd878f08994ce60b2816902364b6293ec55524f91e7e2a8863d176a12642b34795854a19c23c4c6270ec71d8c3c447918faa1e7a39ac3d308820fdc3c887988e671ecc1fa44d58fa61f3c3ea880d10221cc499c43f98976019c290936d09d6139c0a887330e6a20043ea879510220fe437083b70d62135299cc52100ce177499c536f895202040b1850708494db625d85210bba4dac36f84e9101e204440087d50f2a1cd41fc814b076e044426b536b8a42019c2ee936982a248ec36f5367825a061a9b2c11102954d8e9228394a6bf1b141ad935ea6c30444950535f85464c4437d535d8ef20e4a9adc6e50dc616429acc5470de91e4e4068792a6af4adc0a553558c5a4d5299cd33902a14d563148590a6a704dc0408162a6a315443818568a60b4c1436f534fa4921b7a9a6c36d0d9a1bea93fd27f2697138c2708b34a5b7154496d53498c822e429a3c51906e649fa951c55507b2127495153458d8e1b7a9a1c28b03863b2a3c7c7a30f1d132625c84c8a68315542958568a67f1bec1b88b90a67b13541e18634a6771aec928533989d61b7a99bc5d90bba2f1a99ac7a30e414cce2448bb28e27001c3e48712a3cb06a48f25331825a0532997c1df1de94bde25d92f6a65b01840a8532b82c24ca60b1813b06614c9e2838162a64b17ec7ad47298f061ca298ec739011e4c746f7472582964ad439247a3903a1e8a991c2a30542272298ec06100ca294a8fdc6c52639054e0d491fa8297054c271814a8e6f1cdc22887830f594c8638192f2a63f0ddc92c531d8c7e19c437f92730ff54c6e0a69319a56a1dea987c4e309c20bea97fc7d70f020e5a3ffc8010ffd4bb62ec86dea58f0f0c26a529d8ed21f2a947c779072949660e182fa8ec320043b04b4186b204b41c8924724b12cfe94e8392863b148418e4b33a60e1b6a55ac6b10ded28e697f86da9147146497647398e72228c9668ab51666154496a87070a5628e40968b3f06e63d0259fc73911464b3455a816f16820d4c0c387418e821b143ea88250df50c760a6923b0db50c6e18d850906392cce39c88a3259a2ad40b78b41166628e459ec12d0d8a2cee1b98b35a342061a599c73911464b3455a816f167a2d0428c832906e649fc2a58b3b165f048409d852702c926962eb86708e732cbc51c8b410a424c3c55a812d1666496439c881d0e5a053494789a50a46045459d4b2fa51e14ac4d2d28f0aa2159c2b4930f156a2ccc59a8703134a2cbc59f528f967a2d045998519261e2ad49478a39025a496439c881d0f964b1c2ae528fa61e2ad4599835902de4c642938b3b0a964a3c8cc531982de2ccc1ac8b410a3246643bd92b1251e2034275854b10162cec36d84bb02421ac426c530f9666228c2aa8143231a0d4c987881b103a4c5e3bc9198a62b1b141ad9266a627061c59cd24707292cd62a88b330ad2159c3818b3f06ce2cd2597c2cf054e269455a8b2f017618fc7138f03166f117406b4b3596821b1423691cf09422cd459b8b3907a646b621591ac8f571eac37f5311a48a0e4a987cb4106a64c3636286faa61702048db53098aa21c2496d5307a366202296cc07900da0092959c70501f30b0c1d440c38aaa05d40c980c7018603e49308162a3e312ec8f8529f85f20d1c3b5877590321dd2943c4b90772131a598c02f01691da640e8768914b05d42aa81370a5646348e1856907364a1c0c048a3a53e228c59e855125aa1c1c29583351e4d228e5a085191662228c55a8133114a060408892b31472053497d872ca56706040888b410a3249b459d925b8972152c8c786bb24b52296598837902da4acc8c448a39682146459888a3114a15540ba9307030228e401b8111026205343968731103a203440d87cf25b2463c1a98b3b231a065c08e8141012a00923adc75b0ed14c1e0ba855516822cc4363813724da463459d83530d761b6c982c6fb260749cc403530187a61eee40e87bb09d94bfe175814ca5fb49dc1ca52fb903a206c93552f98976048497bc52709b14bd635886daa557202c2a6880d25554bce2a884a50a521592955c7cf0ab94a7e9558ab516624a7c59952f185b63ada977c1110a961aec92a52d7854e3bd2955cb3325ae28e45988b410a4204c40ba86c706c24aac973c81d10361bea3c0c7830f014b5e2aa92e70a564b5c2b452eda31e1f4c3ea881125d71aec36d52e7967a155409b918d02ea2cc45a086c725ce207440d92e986a61bea973c7cb231e4b9a972c8230f5320043d452d7826e15548e192d702ea4b92973d26d16754b960c0811f25c7025405a52d78aaa2d0459886c7239e2cd428e92e323c2159c59d84f70a56)) (q (ReplayFast.packedGroup 6 0x4d4a91dc81b24764d129c1c09f23c94d8639e87a7270d4cce01780b500260222918c6b126c1118630884610871206e09881508bc30f4c22741b98bc21f043f14145903611b40dc8bb3239e15ac5d88703090a2eea09fc145027d06e640d8bb91766120c5d8846d0372020c99985f108e22ed4528851b08420edc9c18525176e2ecc2a6855d0f9a46cc91853bb81b21f2c2ae51b5a36a131a999cbb910364ccc5dd53b3899246cc3e6855ca74f0ee4264843f26931e743db52c38a964eca8d7c0a7015a4eea675c45325ca1bf25c8c4c923661f342ad47338a9e0ee439984c8903729449618b91094e2ec428f93bf176612ac5dd84a1176a4d240a6812d159a13ac2728129085633ac40d918d176e0d4c2a7933f235e14de29b8824a6930f4c215872d0f464d242264ceb9722294496193bf094e2ec45de84a1176a0f4c28f8ceb01ea4e9a675cceb029a1cb436287baa77f129c0888115176e148c26b92a10d7e02b41e64b91a58622fc4608b91159a4ef606380ad01ea029c9ddd1c3277304f401253b589ee470a9d3c129025a470c566537d89ae4a84991c5af07994c1e98384c6a5874c8c733937d23c22edc8e78bb1006e2ecc1e592c2a6474df48f09322a40f0dac59a42afa2f2481c157537d97724df49d38acd276a2edc45f88c11e3a399c0638125023a0094199814324f94e9e528851b025a4e9c0a6537d917e23040888f1d17222b340ba80c7015a029c19980250286043c17e819497232ee49be8b90a76f165c8bc4b91972229429dacbb9177a48a42a58a510a364ece2ad87cd23664ce29d8c13d021d4ebe3d983f6a757172c0ed45718e2615c29d4c5a507994d1e9d586d687fb175c1fe472b8f8e4d1c9d483b70d621372386c70d0e554e3e096938e972320545c853a794a22ef429092b5274d4eb69248560a757139c1fa53a98bae1b829d3c7cf0ac14dc606c936f8f9615829a3c7930f8e175c1fa84e70dbd4cf6215844ca6731aec2655323a4522eda98fc03f07994a0e31f83770dfd1cbe39784c8a4ab18f422652438b4a0f22918c115099148a608a8a50a4330f6420e5213806200d426b51f3809e142a26dc6b10222136a09fc13f0049476e2939338a38b12ec99e51bd8286490a38cc51f0e31468e00491f2884f1554213481d8a5a4dba40cc16f268d205e366931e902b146c941480d8a964952405c5532379200601c91be8ff30dcc8d147f785d64dc23f7c295264506c62cf81b08fd7164c90947e9835248c23eec1a924311f6e0cf92288fab07948e2478383d2476a0e3c19f038d07160cf81c4844f068411343bf875a0efa1e0c3ad0781133625c84cc899712e426544c78972131a3afc7830ebd14de3ea85368e2b1f5438a47c1902e1f023c3c8170f0d1d1e40b87468f93205c3f746079002181a3cec8010f391c9e40087268f1b20343c647c7901a202a3dec8190f791e6640c87988ecf20643b347bf903a1efa3b9c81d0ee51dde3bb87f88f8b1ddc3f4478b8eee1e2a1ebc7c907ad1c7e3e4871e8e1b205438647c3902a1fda303c7eb0c0d15c63ee85708f831f6c2b845378f8e14da3dfc7c30a6d1ef63e2853689db1f04276478d8f7a13b238ac7bf09d90f5e3c683d6800f1c5400353a58d8a4e8e0b78b3aa74316ec0e4c19f03914e7e00d82d8a73b1aac086830105ad4e660ba936d826e06529a9c6c723214c762969352a52b06ac94a52418976490296ac55125a948be0d0922ea44f06a49135209834e4822063c555018d470e2aa91c29d4b16c475251ed835647b28cec1a9233946c62a991b08cab06a432a43c987620f22087c4c1021d06ee0d281ba83b3069c0ec41db834e076a114c1a9045115ae2a8856a8acf15442b341d7834e075a0eac1a703a9074e0d381d289bb12ec26e44d78976135a26dc4bb09b510e61da843887970ec41e543cd87620f32232c55308c915b62a8856c846306a4118422b835208aa116c1a90459119e2a9846688c7154c23144698aa611a2235c55308d50b660d582d885af06ac16b42d383560b4a16ac1ab05a945ee0d5917a833315540cc41938aaa064a0cac5550329065e2aa8196845f06a4117522d834e48b28f3c1a923cd47d612591f48ffb02b40538569804a4984167c13502c506e60dc8a510e720b3c2b289bd00c24c8404787031b7515962a884ab0e0615aa167cbbd0aa2294439c8bbb0bb21ff42b489bd059e0184152931d1bde427429484190ac915a65de8739177617642a888c10ad2473c2918bb10bf62edc0338e1d17660ee49cc915a8ffb2ef439c8bbb0bb229449b689bd059e018415287fd011e17ec6f647fd8a421544294939b101620343fe856708da1e7c338539b8d8a1b7a9ccc03507954db639c91cf176217ec5de8bbb0bb24db42b18f4b090a2eca9b6c739177629442a8856708da473c2508bb317622ed428f80670bb64db29cbc035010d066e2aa819aa72b152c928518d8aaa46329c9c4e902a14e4631e86fca71f04540a6538d87b6142a9c5c3b907ed4e262aa80c7014e03c4012813d2385206e45f88c10222049408e814d025204b45668555018e206a9c3c185270b14d4227538387b212742125381802a049a8c0c51b02a24adc8c04731976e1cc452852a9825a4aa240dd27d00491cc628d918f022a1f2c3e7881d101a206c398814d09d64cfa0dcc3370371) (q (ReplayFast.packedGroup 6 0x1b02a23c54f088a4d24265543d95fa4aa453f52bf8b4650f289cc39b1e2e0e6c1a9947d28f5436e01b94469fc308ec12090169acb35947f092bf21893f8616f82e31f7d35967f090db227134966928d64a88f0cb4093801b064e0e6c1cc80150042008ca4086e30dca08c41c4948d0dd64a54a2354938d764fa2a48c4891ac5523e31880b4a88f0e6c1a9947b1e2e0b7c7b24d63a88e156a692cd2505be358aa44c5ad2911523637b86c10ae616c42d181db04ba08749c480b4a9030c9c94a9480a917153c928548984b606faa40c39b29021bcaa43c6c50db6201c93993e9269a29e29f4c54b27d152165548c51290704c496f5481845e0e6c1a9947b28ff3bc419f8f16a8fb0b6c76452b9a572460a78ac1310299359679a8d651e2951ee794839b1e6d51e628994778d7651d62a793e8a8e7144c2a786bb0d8e4fa2a38c3b9099151be158919ca8db1b6ca35d2490ab551a629087c7256a1b7c275814ca8cf1ab48bd4d738d5645ea6b2c2db1d8d358e1748eb49a4b34947854d2f893e15aa692c2e31d7134866908d731a4a0b8c6b14d219a5e35941748d209a5f0b7c16d8d2ea8cb14c459a50db85b6436aa31c195027a518601b81268ee31dc4413545f86da4b7aa2ec52924bd1cc63989352a5774d34366836d2575516e9a6836d28b304c416886cd25774aec41054578eb21d929bdc6c726f64d32a2ac3d909361092a29c4950abd5146042832b027646daa27c3c5024a4902a26c5e728971c04a24c6370d35511e97387caa50b4a14a175445a4e64c32a21c00b01114e9e28893a6a88318fc37f543f852618fc338543d8b421bdaa1dc37b149950e69eb8452a86f0dc437d543580ba0704110543385a2053417c87690e591f4e02687d287470c9c15f83a287cf0f9c36e54318fae1ca4076542786f6509aa17c54b0ab550b614980bb01d950ae1dc911ca5130dc4944542986ea509e05d818aa8470dbc0c453cd8d8a4f329f5c76d24d7208493553e782de0dcc93f4bbd807206fa5dbc6c50db52ed62ec87388bdf17a42f78590976705bc9f3478b8f161d2a45fc5ab07990fe636386dc828b051445f812107f12ec60be80cd03252b362eb851d0d8a10ac1e9863d089a2ee43d348c1816e064a1fcc14507f222fc29584d7254216bc92f84bb0aa21b9c04b803b016a473c1e648bf976e2ef436285131766153c45f811127d522fe1fc8bbd028a14ac36285130ace2ecc45f88c10d762ec456681370186508c8e14bb18a9e12e41fc816f06e61bec40f91b30f7a131c21583b9176a12645d854258266481aa11c163005e4b8aa10c0bd0bc1507e263941da692111a9f8c54f08824d24263524b90421be25dcc7c70dbd2e86366878d10410fe60a283f90a4e048495086bd17722cbc5d082d524952ee61fc81450a4e048495086b1177250745de851906564fc45d087318e62201aa0ec14507f2149c090932b2426505c1fc81450a4e04849959213117e230403a91b924d9506e4089419a5321572a0bc1210a4e4df2a0ac62d0799504e2828424a7e3051419593f10db5504609d8168a81f0ba475b540d87b2118aa05c0730272058aa04c5d90dc14d1e3e38793268d501e0408160a80b10ac3df540380760f2aa00c50902c94ffe05e8188a7fb0f4c99e4b918a96143c24183b917214fee0648024a7f346e40c053f78d761b5a9fac07f02c14fce09b927d018e49829f8c6c717414fbe2d983cea7c704dc8e153e19e963b4c0f18ebea75f14240b4533f8f521f42914c13702d12eee1b5816f23112cf697d87ca967704e42b44a5187b212ca061c137018526f62ad87378f961cc6939934c8e33182431a44d9876e1ac494d4145828a26f452887370e3213649908703177a2ec492f856b00c6148c2368bb71766153c35d93ae89b32ee40a289bd0e6213642928bb10922294403187370ac21f3c95a9365028a26f45288bb90e6213642928bb109221cdc5de80630ac21f3c95a87930f8e1b149c986da89b32ef45288bb9167613640b68175167a2b3259dc145167626f226cca51177a1cc45dc87370d8a13642b081110f961f3c93992b5029a04a40968acd25d20652398c73117712cee2458bb28f3f150c37a473794a214845de471997764cfc9148bbd0d8a294438c816d02ea2b340968b3a8e3347842918a51177a2ecc36293e1028a26f40c081110e6e2ec403187188e6f05144de8a5109321e7c5da842b0e6e2b349f7814d0e5a1e8c939845127c61bfa9f7c12909d20654226835327db1ea441186fe8e6f04b405e8737029948a69148bb6a4af0ee42a79257099148a65de86c51766153c91493eb8d764fa659984caa67f2ee45dd8bbd27c215843e592730d8a4cfa9f3c37326cd4f9601d83cca7c702dc1a98196a7874f0c41153e188da05144de849509262ee49ee8bb0a737113497286f88e33175c38c939aa6c34ad49b053df819e470a9d7c49f17662ed41dc83d3275e131a9eec5290acd4e4e28f86b109ba0edc9c983f6a7b7073436885d0a7b300d4044520782de481a9c3c0bd270d4f5e3d4873e8123014404853d58a36045496153d3a3661aec26353d1829a13ac36d53cf812e02d29e6c6bb022a0c729e5c5230ad94f262c893c78866192423153c58c02164c2f186270f931f243f153c38f5211429e0c6c50df1468605d837b2342062a9dfd26b2606) (ReplayFast.packedGroup 6 0x872a60c03d0082135aa32c1330d8e14641bc93ada8ca2cf659e855ca4631f1c95a9230a5a3146424793ad25a152fe2929454a97b14840a652318a4248c49a954bb8f8e4b4a918d231029952e68ca86f2a96f12a42f88424a96b1b6c98186f8a967141c0a08465296310d401254af8c1a10e2a56c5250849527e11686150c1e1a7aa4dc0370076135a3d5c64507a610ac3d5548da3724de2a45d18d234e05d427b8141032e135c04a803b004901ee03d806f0049522601c9488a87b025406a5439900208729e6c57705a94e260658103015a4e229dcc08302054ec63e2874aa72b17c435053759de63bdc19f8ede98ab13dc28384228d4b165c8bc9221038d02e605c8c5509aa1a9289cc2bd074d42f62c286c09d6b0d3c85e46dd810650f21f5c6c527d102e636e832707d602e272fce5f295e0b8416e8eb89cbf397c78582e71d690fae1cd818102ee4954169913881730c9c62a832d01721b741f54a79a69a1dc4a2f43eba83a0fac40380d924e64d3453c8bb315ed0fae1f386c507d61b6a92ac03929190fae0c083eb02ee0b9417582d31e1533162ae87cf0f8e4ad451c4c558dba0cb41938cc5155a3154098941d164e0b445dd836b0e7a1db492a52bb815a4dd2751c36914e1331635286dd065a0c9c6628ea2a4ab1b3417c4ea3865a0c9c53f86dd283a28dc1b582d10302151c0bb82d31cbe3c34785839b05ce0d3c3798eb504b6297a662c115198a507495d4cc583023a8c08a8e63026204549ca82df1cbd1a9605c86dd065a0c9c3528c591562331408a8515283a52b459552518f160efa903c17b27611f9e11a90548d4b02e436e832d064e1a9453d941d14ea28ca352c0b90dba0c9c3f386a5283a2c8a8d3c13d23191a96352839b234e4f321f5ce65283a0faa8d3c1290262463457c47e7865a02e41f38327030604b43f386bb022a49440a685310e5a03641f593668fcf29d462840698bc601a438f87e69d1b11742594c3b88e211462158450966718c43794a75a7d61ee2434c1412771219e242842b07a649523b7c4a10ad51c56289851d15251a9608a8e6c8b731b8c16a45718a42018c40d43f987723d2205cc327065a1b7453a8c3b1d1a0b4405c8115030205dc1698e5e8173507405c41139666131a05cc6bb0a2612e43638707234e06042b5945d02da151c23686f30de218742d486c10d4a481c515886710d22604547813306d6153c96f876b0ede1da43cc91b3249a1c544038447088a525c0c683f9077a0eec216842f022602e42dc8570a40f15ac23686bb0a2612e4363941f145a04cc1b592df0ede1da438a880707a60fe454d85d71a5e2a82746c6dd1d1a469e98487070302151c058949e9d4705dc1694e8d865a1b74a0e8e8d1462267453a8c3b0e0e5174586806302621484a2f876f2472206a746ca75026630ec3639206987730ec19686dd283a29d4593836b02de0b44556949b0d9a0be43b7924d26cd30ee19686dd14ea0c9c61d4e7fa8720632625c177030130ee38392d5030215aca2e850d0a8e05dc23686f30de20b4c30e86b118762a64a0f8aa2987704541688e5e94eb1b74196832714ea29fc62a811518760e6c0c0945d0a8e05dc62082d30de61bc42d483c918920ee47518e8d045e0cfc73f4c3b864e29d436e941d15fa0dcc1938a7518aa0cb453f81150dba399253ac707064e0cb436e941d14ea29e42908af702de15aca2e8c3b29160d4c1cc8bf1234e4c2405880f50942314c5d48c4b069e0a1c0608e48a34f29e409689e1030e018c8d3548b864e0cb453c812d074e0af436289e123422fc2a0ec175030129d635d85130dba0cb41938707030215aca2e854702ee11b437982d30c3a29d408a948b15e22bcc2a783b9283a525a53aca7514ee507e2a783b9283d522e0c085470de21bcc0bc86bb022a52cca4592db291e00e4a58548b825a522c62354b3822a16a436085850cb218d412d94b19cbe52be73182db1cb152b60b7836b252704cc9499188a06f089481b543d8be212a421043eb87d650f495d8c5887d70db41f386c507d552ae11a8243048240aa83bc23b047a41daa54c57f0d814e060049380a1b700f4404c5b1037d1b7619690db10121b7438383a705620af4a42c0372909527e37886f30b521b04a4cc5850c69524e1b6837106e62b72a43c5d723f552163dd80b4a8c750f41b88bf6a87b0ddc1b58aec901305d4a3147bb8016006c09346dd865a044419386dd10121eec95dcafd06e650f2404cc590f770b44a4d92ba8dbb0cb419386dd064e04441968519290a1eeca4385190d8a2024a4947bb8a321b1c9f487baa90b146435d86c50f76524c53c880986e64aa23ddd34d06da2084a4f876d14621ee6099945e8dbb04443dc87bb02221b14a4c86dd10421db41b686bb29091eee35d8c508f731b14a4c86db100e49cc36ec6fb269a0fae1b9949287cf1464a4c414f89720f9c3d887b923661eec38e8809029e0fac36e54a78c620972a49caf929262bdaa52c2d1069e3c2aa51c03f079d52863668a7e899b1bfc1f4d3030dbd0f9e25c84cd07d2053c396871d0f76204c1f343e987d20fc43dd88070db9527e09892df0eda20849a6549d8dfe49d42ad549b826604c451b54998a26148455454978a9e132a202c415080a142a2e1c5c30b82142aa4acaad0a363312a46d4890de61bdc37194818b62)))) (q (q (ReplayFast.packedGroup 6 0x161c2bc9196ab2b562c37855938a8e1bcaa7dc63d0c8a23e2a7aca79121d533e2a694fa9f230ec41da84bd299e4a6a7b7c28723f5374ea7a896c9b7b12a4a1547d59b7a3e443ea8f6f03d6374aac8c3b1076614b4211524f86e6493aac7c2b7075156360309180ab17151c0c05589857e0ea2a0fc487283d560e25e83b306520554369850a916b22d40088023003e006446a9573069e06bcac18f78a7ff542412e47e78fce3e624a5c37327fd24ee4a58471090624ea4a5c94b08ee24e2a71c52729c5561e1da84bd02ea1522a15c3b107660204296841e9fdb11bca154f919b7a37b47c881e11fd9561610591f6a50b522472f4187a50a061a7d6d0b31f5a0b6c8735583844a23daac0c1bf0562482aabfc28720251d6e3ad87b8aa3b23dc44d83b50766007c00c884901a202ec2358e370c82256a90cc9210772249a3eec0990fb93576062843508c9350624d921899c7338c5cb80bb1385338e0608ce299eb154c2a8855515ae2f5c0608b9a9783154c2a88cf517822f5c23d8bc4978311fc2488bc099eb154c2a889c7138611dc4df4ce3817a26e266fc5192a390aa667c8cdf19ea344c04982a884d709ac6a08d5d04ea338aabec22f2ad555ee0048013016955e601d95778b560f3aaadc9f118da35d62438c629adf34cc6ba82411ac1350e6938d6d04823542694cd291a8608ec6b74d3d8aa615442594d2d8c8a2f6a68dc64518f13366114822b001655ba667ccf91a0609046784783833e1e0a666cccd0d2634fc69981e119b933366678d1b1a5a07a46664ccf9a7a333c0f18cd89a7b07840f78d3c8fa703f43e94d1faab6347aabac395248a1bfaab9c1a9045a161c01255718a9a4f9aab7c575037555aeab58cf0aadb0264114556b99f208d467a52ffa5fe463aab4ccf11a1e090c67c55678b8a0752ab2c5c5060a0752ab0c16f26cd08161029560aac715f431a555baab633640f58d2caab707b4aad4d598b8a34ee34292369a3f347c66981ef1ab1348e6a58d3b03be348aab0c5c52abf01340ec555d8a9620629b4c12d26d1556e0f88cccaab3172c0ea555780a6074a69cd5571a72334c0f08d1eaaaf555c0ef81e51999555e66781eb1a3555565fe80bd139d554e3008626aa8f112c8cf4d6b8b8a551a66acd6b1a46352c0ee81df03d634ecaa78cd4aaa301340eb4ce7809a074a135c26b19cd553e02685c503ad5536aa6954f1a3607b469e554f83ce077c696554d9a3e35640f18d38aa9714ec5994b4b8aa618fc31e8b4a9703154c5a88645170150963669424aa93162c012554783ae00642c855458a964f9aaa1c55506e62b7aa99c0432a6555060fe804d2a7f172c0eb4d458aaa0e120e4c0430391339e6a2826119cd54de2a985552a6d54f606e80d6aa77154c3294d358cc633862db85e284d7154c2aa826304d209ac69a8ce100a6025406d5539808a09e4a99553781e2035aa9ac4711ac554ce2de81c68553181415455318cfe194a32ac09f0ca954be2af85610a5e137c227542f8a1e50baa96c1c72a57178ca94c7c50ea9515e02480d28553515c15455278cb2194aa92c5cb2411489691282269ad735ac6a581ed1a45548e295925e85ef3ebc88381ed20d90bd617b84eb05e937960f681ef1bc9548601391788e931d2431352a58c12172c33c92a4aa3f10348fc5457a8ae089a743d51f1d0e0b9c7cb551f85ba0b6c739551d817a11fc9b88188aa37191437e50ad87a611dc2274fa78a56059274bce971f4e0b848564c939926323423b8ca6aa333eac17090b0990f1224643551788e611e46454c8788fa123c6434c9388e2120c649541f8a22507a084c51708ee156a04ec109013a0092a8ac5170ac11f662c987d8a583137c27492c10ab5544e0a1837d0331113623e863d2a221be427084e70ab64cfc2265511904620943d49299089a137c2ad550f8c7a219c36693ecaa1b149c03c812302c5542e090852709ae4a842d780ad014e0f340408b3b02c5542604c8230aa0f00d42d28413079943fe87f90650cd243f2a82c5d90bae2dbaa81cf5d1e0619a47ab55018d8a52d2a7fc2b90c9d538e09084d69b9f0b0c1d34dc18b5616bc37b4dbd9b8207b40f381f11b7937066e081ef03c6373a6e0d4e31b81404680890291f6e08d483a5011a02208dc1208f80a0233e4411d9010a66f36cc76a81e11d81476639c933723b22f9aa7ec0f302021192a7dc519091251b2a7cc1e303ce3e2aa7bc675246d53d64b885d7127d53ce8068f8d047641baa78d4f129e63f0c1228fb2a9e709041219114a9e33e34842824720dd53bea7794f11282122449c54f1891e120c4aa54ef92da24fc23c895aa9db1ca43eb52858a1e4a1286cc54d21b153ae16888baa9d300e40db4fdd81720cd27c1cf831fba08e47c954e7844a3bc2a35d46b0dbd539630a822aa9c707a47b450d98a3217649a7855ca0b708240db500985a231627ced05f1f42090c86c4f759eea402482d82351f39402611c823d1f0d3dd680d900904863dd2a70c5ad22f9537e2d69202a9bb148c92f54db8b821b4aa50c6c529415366a6c848b092a2a82a6cc98b0912260aa6bc5190ab95356297855aa9a717c4a2a54d18a9a156aa67c6e70a9153362a684890ab5532e063948ca993033c0668024a98f037c71d54c5816e04a40c952b78a3612440318561256e206aa61c1a7034a) (ReplayFast.packedGroup 6 0x1b0c27584e726e64e1c63b5651998631f435d964d198632045848b3d0a3215342ae87cd0f9e1f5c8d987c70e52525c2638111076e1b642e996512ca7514499456518a5a32044f9848b14a201740428b6513e603bc1458c0294a3108c5288420ac9f4be463e4b3d986e14642a68b3ca68f149c0909417076e484c9a381670bba0cac5b2564d9986320454596230f960364584964d151558a62a684832c515936ab0836f1805592e24595a4ac9316aca51564787b23572a3bc6c70a3251dc64c56458d8e1b6a8dac483077246d42ad446788ce11ac1ec84b6ac8726d40318b70ac3f47e426e4cc39986587ab20c6c524e650dab1fc4831ac558f6040852d2b9e1ff2b1dc48b29a1480e053852d261602042838139167657c490181a7034a040410c5639942e1b14a3c5625890627fa661d62506522cbc6618b2909aa2c92661c329165e55c466196378d8a0dcc37d88210f8e5792b12d62516522bec2a685190d8e15743e787c711461b6c59286b125f158d6a3c8cc2ac4f1b1c451561fac3e2ca42a68a350a4215743e592730d8a589ab19c3dd2be158c62148464ac5f0d3cb16c225069158ae0388424a38b14948e2562987e2111ab13d43715d55896b0e942518ad588e2a69268ac3f587cb10c12d2749460624880632301587e557961d8a9a20628c0c54d23014a1e35d9286ac370484a0b9619a426058a98ac34b2629585e51f834d0566294ab0ac12d27452ee62eb8bb8a60f1aec98356138bae17644d6533bab8e13ac99d561185221b1431f83652ae9583e3208450ac1b002400580d0ac1714a424c925c967302ec1b18b39031558263f7829b0e71061621580bd030a4f5e9eb844eac0f0a8c14e873896830d2c5a04a39825a1b141b38a390c4349cc310560582de0d6498947fba5ce1feab01c2d9064928e63bc8a3907214cee2a7933aac030474092802494731484403872d147151863628367072a4b9c3bc462186ce4c3230fc6210c3e1f029b4c35b247f4d8cade51a586b204b4ab091a5247d200e29086de8f2314849b44673891a188c22386730f22200a860d4610301363e872901f067e42c26c3cd5b1b0e198c6c7502ba05640d4864833f222940ae860902b0672406a860c34106764302affc3b3097a142a337c6230cdd57f62bd85830be6530a167c52702360b3a850d2370b42558a59dc4f716753e0e7c190a1048608d482650a1a14208f480a55fb826a043aafcc4ef09fa0592a00c4f52801501e09c805aa65314b40409329280d480eac8852d010202b43fe857b0b060f3c2fa8c548ddf537c90185b10ddd57de1dc85dd22b557d63628112abe706ac0d38320ab6f04ecadb8168a64f13cc9935063a0d2418c21e9064ab6b0f7402d5591810256d4ac855f1884a107caf7c5a5079d57b629395ccabd70124017808a92c304844b0896324c157a642489c7016646e2af3d04521a60cfc89555e58a264baaaf1c48d091211cc50755e1a6a212c42b347bd8972153c3de46d98db2138437055df890a175c5c055dda4e656f2aedc6c52bb318f4aebc6ff2bab4b9422853078a9e144c2eb83b9260e1b82a86d4e3252e543499155d3827601fcae8c32b02d1573e09c807502c55736a7192970d7e4f92089c51d0a9e0ee435d8112a17b15d485e55cb869a0a741c755c98a5212642b355c78a420454a3b53b989524ee2a38c4a10ace13cc27b84650a8a064a996c54f28e105060a08107004944162ec85d7147d35ae0d38d6a999b333469c50ffa20a43fa1f5c51907d5495e290932ca477148491d4b818a22495a399c5110e652d2e5a58b80aa870dc4aa14c93990e324aa8bc47d2a2d4a0e3669282a0ef08d483b549587ce5252a14c1332851206e290934487af148440d43af875e0f5a3e9c1fd0fa553de2df94f6a0b700cc82d47158a421c520d8c09f045106760ce81b0a43b06a490e424f849e1fa2ae2c0d926cd570629184d6ab7f14ac96a52ab8a4a4aaaadec35b26193e9e194813b1f4d52c6234846707c252c28e0c4bb238111862a480a108c156a621590ac85531c1ca6e426b84d64accacb88b92b8a0aa4a77c3b1076616042bc85252b510aa6959826b2b7e02c4ae08587003e08b4acb94ef2b7909ae2bc8011016257040df8587003e08b49599597117203741da83b30b0203fc08080f507525714acf838b07620ed42c384bd076616042bc864d095a14949208423253605fc2fa86e70a920774ab4826b05515716008858b004615e409386c12b87562c37a55c18e0e15ac08083a8ab7f0ed42c383b30b025682adec5810b0e19347748f4f1e5a3d3411f95a6ab77509448748b9a5660ec4a71858b0af21b042c385791172562c8cb86f4ab73442c87282e91f5556de27a8320ab6b16042bc85f91b7a17d245cc579002222e411981bf0b16008cad9c2d91a49560e065846a9173162c01182d90022161c2c085792b6602c40df88b90e0a193c46c863f0b16160469095831f5956ce058858b00460b640088579037e3592ad8c42b089956be291929aab5b0ed42c383b30b021284ad055ab87620ecc2c085790a52129cad4c41d083e020c2fa55a7919a18f446c5161a2be423c32f9160a58714644b3895525862e44236942b1281569628c92c2ab471b146b155a18c9e118aacfc64f08d5567610481baab070574ac1559b8d8a56661b98d62ab2f)) (q (ReplayFast.packedGroup 6 0x546474d43178b72135c1e68083044608642008319062e4702443c6ed27f6221ab2ac29323f5594e2ec8b6cac9f4c0c96953a988164ea2b25c4590a9158e616d8fdeac6b183c11854c79b76531c78356298d8a04b49b55623804a086410d80770be5587e15c83a8ac3b13d427b831eab8f08c412e45b989ee13d419095f30b710c76096831cab2b012404354ef8442072c1c454cba1d20b9c7d754b385aa397aa0dc4852835527e2d7948b80760f3a188c3130622142aa2ac4f10a91506e24689fca82b47b472f53fb8b5216ac26e53d58a26147464b5387885611c432295110dfd40061ee84249b9f11c4a6847678b5a06fa140d61d05010bbe3b382ee9b3b026405a40c5818a4fea140c2811b3a0dcc986881f0eea05bc058900114b50a066e78280a63b1b8c95352df8b62482a6e7c3730222373a953c2d91ac9373e0968521254d0e8e3828dce85030a041d192df2c9a28ca96fca750745495e8f8961ea36b40c480b82411f092bde39e8ae1a56a495a443d1f1079a13721d1c2810daa221c1d18af88ddf09743729508874728cc29087050d8a571c59186ef133e0e8c1a9930d10421f1c36d86b123e22b821d1c6c50e0a148444d889907462b0c0308af7057218c437b86f30d621afc36d94b526b6203c408863723a248e434d869f24ae174c2f2846d09d20fec5874af795ae0d3c14b81af1c0a41f482d8fbe8ddf1c1405892b32b162b5c19386ef069e4e1c561488785021b54b108a7b0d8a0dcc98688210f8e221c57b8988a0030d3c1a4822514d9221e38282c301624accac58887074e296c19386b1060a0d3c36c8a470dde53e48004d9d93121b1457bc7f9017629b257ac34f1e6d26f62a983d9238116e60e5802485031b542a6851905020bc43638af52c9a26f4515848315ee156c51887cf0f8e1b6c35885b8937b14642a6941b0db6579435889bc8b7313748fc87050de216e46b24af5a8ca0a024ded1f11461222e2a6855c910f1c14aca46df87120e82140c6d515ea587414085190a9a28ac241855b0f9649cc36289bc8503587436a8af50a32153436f8887236a02c416187052566562c19386f3045e0a02443c6df016214642a68af1110e222c56584830e0a4accac5855b015a060419a86f10de61f3c8dc94150d620d3c3e3806f22461b641f88e048dbf14642a692df0906156c3e687cf0f321f1c36286db0dbe1ac438286f70c3a18c499994892c5236746e652df8a322664382848b23064f543e786c5161a1f1c36d86b115c31bdc26e862d27c90a065708acf157a08941409016a36b120c2ad87cf0f8e1c14ac58cc30de12bde28c854d2369001e217800695eb587457a8af6967b1b1428c854d12ee122ca364af78e0a153457b846d091611c44bb8a2f058602c41ec8d5d1446527ca738a2495ef1b1428c92de95eb587457a8af7263a47c257bcaf726761c1405892b315aa0c9c92a834f270e2b0257bcaf70916460c9ea87cb24e62cf257bd33b13392bd657a899505861c144ae4af58a321534245918327aa1f343e78af70f321f1c95a852523e2490435883b70db61b6427585d302a20174a2a844115e94f46a228806a70f06bc7df5377822a1aeca4b531d8d621464b1187cf0f8e2eda96fcd6306e22892961c3711ac52e461b9930c967b1b14a1b8ae6937b50dc512495d87120e9a36acb3d0daa25744968c81125e26f4088812127e631f4b2589f2937b15349cc89bd0906122c632931d13e525765c886c7283a0444090963502420444363939906a604dc8e1854d25be122c23896392586032c4ae93f2a5bf14646b152b78916358a5c8d2cd27320d4c62b89111226153428c86c51ac6120c2458c3f13ca259e9f9931c8dab2cf44b3892d190224bc54586d518ca4e1c61b92b713e6031c96f811117224ddc63e52df967a259c5458c810daa31949c38c370a321534241855b02621b1c3e58769125e24b40898c7d29160d4c96f538798ca15342418143137a463236acb3d12ce320428c854d151615743e587cf24e64f440889469270e1b54a1b8c02a8ef11c463b53d18a3215342ae933b0f9e31f43e391f119871ac45db49bd8a320d4cad14967a59a259c4de8cc327a2593443b53d199864f44b268874a7a34f44661941d29de049436385190a9a4d1c1a9964d2c7e2a5a661d41d27a24b34629812519854f4696684c3283a04445c89477187d46d635d91b492cf4b344b389bd955e593462b496792ce1ac49e8941d296614644de803729de149494d83b114f204c443a94cb131553beb268aaa937b153424589bca9674b34629944f1987047466153d18d76259a661c5190a9a4b3448889130d8a4d1c1a98d6308da122c2388cc2a68f05d4a59918c92cf14642a69347283a04449e886c70db6204494c94d108da11c4b2780c7006e029c4b394ef291a160c2c4895d0196193c8d4496792ca259c65c81412ca3032c8e1564fa9b259360988a78a967065c04a8140a7a34b3453e93878a3215743e787c7256a4f429a3d41d02220faa661d2cd1222244c4f28c4f019652cc8e14b3d99863204584964d167a4e1c9a386b12c9e330c640964d16122cf49c386bb268f14642a68c650906156c3e7813b236a31f49a394e2a70f59346618c8116122cf409d85190a9a14b4b2884bb02424a5cb2986b113e6122c2ae87cb0f9e03643d187c70db6) (q (ReplayFast.packedGroup 6 0x443c29283dd19fe0c44692510f8cb254149bf48b5916a16e40e5929b0432086c20993e4a21b19642c0864f2a394406b10887088031004ae150fb8716060c14086d90c4643ec3b38f20a1f7024435883a90716060c14088870db2188c25d8ce50dd256e2443c0b1015a09ac1d08183110e06940db81bf291a01bc2d394ee910f0e840c1888707111b7e32c86e921421b7a878ca5b1b1e2eaa74bc871121a363e0968a78910f024435883a9015a221c08e826b07420e2c0c182811d2e43c437a86e30dca0b641158d8f0c46296c39c8b9b0a421b1496783e98bb20fa2878c6590dd2428436f87391736176414690669d2f02b432c8e97250a523446986232b71221e44395c281230aa404850698bae5952831c12d23413f1e0e981d500ae173a6b4c52325424c8cae04cf5881a484c1e6431782fe1522048c317024a4efc048832706e633d46b44f3f87323d026b4cf6507363cfa67ac7f525be2ed478b947d1e6d2ed61cd8f291d760b6c7864091862e4efc09280911e4a1fd435f90fd2b022ed23fdc7fb0cdd2ed685b90eb05b63ec2048c3a91e4a0c5c1c58183050202445da8cf5024a201426887f50d7e1af43738d6925be0694055811d024a05fc7908cff0cb212ec2a48f91004a04fc0e583210da2164430884330966578c831865f220135a6055865909760974ae3817f0c3215242a984b32bc635a267ac6d90c46442c09284bb21b61b9c672c659016a36749e780950aa655ac67a84b32bc633925dacbb507513e9605282309f3b0f748e04bb58dda3c9245ac1ab05b20c3c2bf858b2c45111e3768d2485ef15dca4c4091862e049417b8091073e0e6415e82b7036e0dcc7e3911b22a61fd416d90ce81230bdc18b81250716060c1408091252a0cd422380b1116a0e6c37b90db2296188c7ce9639226d22d61b9915121b6083c8a690890cd24522223c33506e6060c0588767221e0e6c37690cd22320b6c7e2409185ee0c5c092838b03060a041938091016206dc1b994090c4653c41cd90a3226e09047ef409181620c9c092920d0cb2428422388b5012218d495586bf2a0a45d2048c3a705fa0c1c18283270cb21624304860f291a0244aa68b4b1b21111e092920d07361bb41b984468dbf04949068659097605fc117956b20221524a82860d2389111e7e29089223245241208bb485ef0c5c092838b03060a0417b9069088e0dcc94a86df057a0adc1ce81b71f4a437416d90a88dbf0c5c1c5818305020bdc83484470dbd41a637b83a9100a040488690fb087a440a223c31706e60e2c0c1828105ee049422380b120d20e748788623237d41a60db91bf0c46439483482411f5546fe52d8b9b0d8a148431f94b4888f0c5c1c5818305020bdc13582bd0162047409284470dea1b8c37282d90456029c2dc929b237e4a147c188d32919111e86d86bd250a436c09280a72c021624223528580de072c10c44478cb24a14223834f11a5111ea46806f088d4a1632c90e520c2188c33588d321c203fc22342f7823a049432c8183250a1bb417b8373071243caac7c2db1f5d0bde1b982f6a50b19641d4958f057a4284a6f824f22123ec481090eb0bb208ec39c42f78dda4a1490690e921e63ebc1ce906d048202c485082f70e714a1613582bd074202c474b51398a4a4a6a74bc0a729123a5c2dc929b0b560f3431a80830b1208640e5948c9d2f06ac187948d00de0862732c6591d2d111e11185ef2335110e221852f088d0c5e18b913906e64a141cd958b03021bd40bb91ed1e52399416e8f0ca77f0dcc362930d10421f1c3b686db0f72148453d5285ab161bca8a8c37329e2452e52d93bf175544e618b914b22713ab688d8ead05ce3f1a8a5c1810166096c2a38177110e450ea0a86f0a2730e2c0c18281209244e432c90a127f618d43068609030205e405a803b2936513c26e84f3096e541437684632bc6459289cd3fb0716060c14086590c6a161419382d5250941269fd8659030602c4056958b0302465c44386f1014e08bcacb853d02ee162430491ed004a443c8508335027e02441cc810106e6450c8a5866122a102461d38309060a0244a8290d522620cfc82440918976149403880912b69443e193838922713a5e25b85fb21fd3a0653a8a7a8db3588452d43178db206040bb854702da0c5c1c581830502100437986f523da3a0496f8e9721fb0e7487bc3731e353a5e74b8989148e3a1c15290609d2f0e841a995c49d03196401d944f096e54142fd8f2121ee10f487e4401880202cc12c910e8db306040bb838b03060a0418b96570a8e15140bc8e9705621bd48f683a106a63c8498688210f8e1b643348e8120c20b7482955c58d8a5712b2cc4f509ee0c82ae2c5210db657144034e978cb2060c05a8009007200eca4d944f09ba13cc25b91ed01a21194af18e96a337088c10c85c52335595e20082b10166443e44383a888034fec0c081790a8a196405a86350076526ca27860909ba13cc25b84630dda578c88143178716060c14080b1015a06042a38177062e443c0db840106e63c6ca8cc39d1e4d10061d083530dea47b420086232813296c39c852127a25022887c0ad0162196485093fb110e18d41d486090202443c881866122110c5e0c081770a8e14f405380ad01620af41d483a104d6221c37a86bf23da06fc18b84010c46296c3988baa8803) (ReplayFast.packedGroup 6 0x16e625b941b21d90a1e5ac81331485026e2dc809b01220e841a98887022245d41c587050daa339403a808112c202ac04c8bb51ace176478f86c5214251e41434d67970626cc5a787390d760a4c1129014976b1ac43768bb5050d2586088909512c22ed62898bb499cb024404d917507161c1436a93d52a0a4122521ca7916b116e61d091bf0e0a026c048813b236e0e2c36a950522ea4f54824430f8d8a04e4088909512c2144ca3a409b874246fc04888871cf2514408f917507161c1436a8a43061e01cc03f84b7212a02ac73286e9291202d46728095013613e423295e31acd0c3e1d094510276047c08c870502d20c3cadb85b90396399405590958d762582732c6bb050d290e04888871cf245d4a2893d507420d4c08f811902220e2c38286d51486017403f913c94870e84a28813b0e0a05a4279830f148656dc25b81cd0b721bd42a186e50c9e118caf1916b22d2197c84a45b989e213bc37494891cca025c2dc430f85b20c3c2bf91d69cf345d41d083530e0a04648f686b128a24f5408f811107161b545218e7900ba44f689e8a15192e308c2469068a27b153c26595df0f6259046054e79a8a2047c08c919b2b6e57f486d85b1039602acaa486c0948722e405385b92ba5221e048838b0e0a1b540c1958b02c20604afc802f0a7a05dc52186b10dea522444393cf04b20e848d083890276059429695050bf639e2521c091030205e40bb85450a7a058401795f92b1645d41c587050daa290c1ce80fd279e0ac412c91630dea0dccadd949f227a14b4ae78025228b15ec2c686c0a27b12dca8285fb228a44ec21e913c948702440c081770a8a562c1c587050daa46848b191c4910f05840588887148547161d091bf83060e228b1c161005e500409d81652be613cc2968a43096e54142fd95eb0116119402695e3064247b48b151a18a7a058401795f927ea021403993cf046646842bd8583034e06942f9821aa34312dc0bc8177004a57a42bc85811ba612342f98f4aa2eb538c293812124da573459783b102ca513cae78129237229e4486505b88d619fc2324673812a19ca535c2e12199290e45c80a725b11fee12a905a8ce70124068428186460c6c36782d8812302441408a432c421c1c96a85290cb245d43399105264919ce383856b08da4b5429480b9229243c41d2827f06a619cc5328a530c7e1b143fd46738bae4684535854f077219cc8fd8a4c94d747ec53551a1a3f625f28bad2d50a5214348a59153a20a41228a5c0b9057a43c28a4c0b905620ea281fc5d72091291602093ee9487290cb10903f25aa1c1c29490f722922aac54b83b922960ac452e8a6f243a29128a4c7070ad60ae434786f30a8e52140c0503f8586473c15e8aab152e29242fd870721ee57da522c225207d290eb1092d50e0e43c41d3850d0a5202e41a990f714862aac8a58a96948734bc52190fb152645245484a43948a290c8a4c4b90a9e45228a8d3d30f49452e52485fb2bed45260b7842b0a6e4c32886c0631b7544060338e1ca1fb023c6dd50fb8bba412287bcdc1079143c638383a8a1531764824c6c506e64c12554c5750afa17d2140d62101222aa41c5818305020f9c3628a6d0c7e0dec37f88210f8e4baa809c05d01d1363e20c85fa850f2f74611863f0c4608941438d8e9d2f29e46284d8fa13e53948094bb5a92e22d6a2287b08ddf0894311957e88030254068409185520242127c10b05b1024620080910d62093c37b839f21f9093e20080910d623484092811d176a093c1cf83270de2483498e424f8802096412746d98bf643ba127c40101221ac469081250db21d9c87b839d049e3ec4810823b21d51b7e85482df21b910065da86df01221ac437a86e30dee562c08e82d9024a1b94200839b116a0e2c0c182810cb20c9c74b86ef241615cc95585a706e6193c6c746ef8dde1bd274bc6d91b3a188c81546df8dbe2ed6b108e808dbf02443588d21024a1004193920d0dbe0e6c17e8d648dbf024435888b522020e2c0c182811a4204740928401064e483473286df0156580409f862b0c662ed41d34d778da21b3c8ca4bb5864e0dcc5da865909760b64181857f0bea193c6c785251f3a4dcc69e95e31aed363e32c84b72a0a44f48a3866521051b7e6908125241a047432c86d905ee1b7c9534d2189ba47c49fd93e4916b100404886b10716060c14088b506e6348437b86f507361b9405880a721e208b43119035210a08dc88a4d21880222d404886b10716060c14094891d2e02b4add948d0026412494a8d211aca1ba405890f10cb212ec114817f0a92183431a92ab0b4240442eb8a951b1e30f245ac0ad08020244358838b03060a0419388b501621bdc0db839b06e653c452d87390a420fa636283e9261922d605888b49ccb162cad948b5a092047432c82f705b20c9c056920d06e622d41cd8d64916b196485083a70dbe1ce45cd85d9051a420a443c57b0b1218d2200c88707420244358838b03060a042008125023a43ec88088b522921bd437182d91cca0e2437280ab024a4434b00813f2295399690592ab1cc9452e0da81cb26b61b441905149a91222d604886b10716060c14088870802049487d80ab116a443e37a86e52b8d22d60c183a107120244358838b03060a044438401024a43ec3158633220202ac08e83a10cb212ec8869601116a))))) (q (q (q (ReplayFast.packedGroup 6 0x109273fc36f0c8239faa1fd16b2c5550861ee80daa6270d7c0999312a83700e404c82512ade08b29fec57900494abe08894688fdf1fbcb04960713694a4e04b8438a39311bc9fe5111a39225f4148898a8c4314641b386c5025a188459ac7cb255e2cd267accf5191a17745bd4cf58bb2175c5b44887a89e221cb004a798a3251b23dccf071b7607ac76443f58bae14743e383f509ce4b4a064c3592331024604880c90f7214ac2b393152222538c09092a1076216bc67a8163025204ec0c095cd02f2513c59d8a7911fd444604893152c6e03243dc852b0ace11b49a88c7d2222129c2508c61159a31ca888d3152c6e024406487b90d8a14ac9a88c7d0ace11b44f7941b252631cc24c8c610bae4442a0dc37b17fd502616f86daa7f7538ca0b8121006a05829f7c5d72ca54dce3629372a7a70d2c1c753bf8e4e03aa9c6c51326ff1b1435d937388761b6a994c7032a454c7621591bea57b4b9c3d847b9a62a1ee294bc6d127194a1e1288d9ca4d70a3c1508b4e952708cc9e749618d8a57943e3926a8f73024406487b90a5a4a1c4b08a92a50f1ac435d929718f52a4e98688210f8e1b1436d84e327451ee60488c630a3a03244b09049261a177440f882116c646cc3b687b9186a4a1c5498c7aa50f149c09094172426059a8ddc34b05a20b54853416782760cac0b3519b82424ca28a8d4e30762542a882c3d9093a57c2840d5bd130b4914ae549818276021419591ba8877577440342b386564fd2064c09101920acc98a843a8a6f1c0c24f93ca88775884362843b150a02f423a8537150e26042a78513077245448d04537ac4210ec5428475017a1b1429b898195024c84545919b2bb114de291843b01ba0f94af0443bac4210ecae48a808877588421d8a8b0bae123436292d3101e1ffca1f8a6288774c84381849f15024f2c2438a87077243dc8ab42b38122032495e9621056610ec4c286c506ce14dc4c09321131611ccaec80c112f914de1b386c5130a14dc4c5863d27da219a29bc98508562a444c384b90a9e05bc29b4a918e06537221dd1cf2c4210ec8408a910d8a0d9c239863d0dfe208c3d4933d09d24e92840d621087641fe2eb8aa58a3a412221dc56508762a92549c54f250d10ee2b291cf152e0d9c362846f0f5629ba159d621056610ec4c5961112f91c563c0919888770accb108703093e4f2c2b6898709e612e42a786c502de1fe429b80b72c610ace1ac9621263a12848e790150e2a060c21d8a932b7a412441391050f02572c5298a65070a0acc14890809527473c80a8715207d10ee1ac816f0e2a060c2428a930972153cade90490a6e209c2ec866d08761e041c7961728060e1483f531d8aca473c54b901515560ee42a787152b7a4f4c40f52bd81220324b10897f239e15945408a8b0bae121495e8a85202a128484a8a86a57b159454591cf1502121456652a78a5212642b65293891a02f4aec528584ba18742225163a3f2458c1e65243851e48fa90bd4450ef1474e8e986daa407186421c51d788ea11028e2c28f01d542561dc9094a37f11d422751a1890e10aca10519b86f6298a8c4c5d310350c06180850aa2eb139c99e516b8766485a8b4c48701dd458e2d5825ca27b1c840765111acaa2ffa7b7c37b1edd1e462eb80630d8a1e426b4c523293635a26b3c37b139d1b869ad8d6689b3201c96943f58f8e1e4c37084d907e9440e3bd8394a16f02ac09f50959e86490c7a5501589424782756c2351f7d3a5e21587bc9d0f3a1c148829d17353a1e614828317c539e65a782830e7101be037802496730a3c59c4e65825a4a4c8c482dd2579339636385210ef21dec3b487c7256a0be49a982e5029914de29b95bc81934c54672406f827e072c03780c907c2016a672c09119c9359e37986f10d7a4652672d62115112ed635891f094871ea43db496186b20dbc600495d80724b7a443c13f1f39026e7438fa3214e0b847494091812256fc04d46d98b9e076221ac5810b161b4caff430f8af216042f942c98b020ecc2c383b52b3d026e048809b0242044416486c506e64c34410876d28f21ee4628428787120e9204dc09b012206042a386f329120a1c164818306e63ab41cc895c8593026c048838b065204ec59783a507520d4c14382c9086a1b5444386d9061e46da443d5050bf6442221ac09101360b241948287023e0ea415c81b7086916e603284870bba2e0221ad0eb1f620ba416d91110fea42da164c32907520e2c15f82bd28a21b5425b941b22050a1e1d48161030257e401780fd0a7a151c9e782590de5026e048809b06520cb41c587050daa0a1c2ec82c90242412427185131d2d0b261c587050daa024404d832d06520a1c2ec837307360e7c0c08f3b0bf614b4ae795bb050246e4059802f007242840b194f1025229e45d542818af6160c2fa409b812245d44438281086a026c1ce8705050e0dcc2dc86d905920c3e03a8960859346dc18780ab05911b6608f88b9240516e61c586d50bb21b6221ac28101360e740488887023e45d41c587050daa0ac415e83732b7616e42968085236e13f42818507061e57c400e84b3086a4f3c04a86e30dca11ac2f7864f18aa15cca5142818122221c08c809b073a04ec140870507161b545218bb5236e0134985837312c30b240558960976b17eca82837321dd290e15e945106e6) (ReplayFast.packedGroup 6 0x57aaac7d4dd0e0e563c0a2565f854e4752ac7d1e108da148c1fa88212b7943a685a958f21d15976a0e8137023e590275ac2d11d69566e6848d0b0a9156060d2959b2b01561e2aa9586acb70d3c16881af1f31595e9f9941cacab565cb29c5190ac1591e3d192732be52cbe1948b2eac8305d49718192a2eb49cc3d1864522ea1be2b1cd1e50026075ab1bc033037958c60228267038d58ae7c48fa903ce3daa0cbc175032d58a677a81ed1e3d0bee36682fa8e1b185c11541178e1a045ab11c54d0916157ab0bc54d2809583e1b29440ac130e2c037528b86ba4a2ab02d0c1024a4d1aaf9c4532aeb139c37c5471819651c29f6c329261514d63228365051e55d20c5c18b031213a427585351d3f4fb422a4e93826e0662739ce931d3e0ba473955e9abd22e725cbc521172a57cc4dc935126421c0c2918b931a5e2e641dc8b970a9e018c39a55f38aca2e7c84acb95173a473c5c984850bae42542508acd172d42565c98b9523c242545cc55eb854e57a65cb86530c7a3c0a409c8132bc34c540a2536782864632409c813171e03249668ac8902714649b3814506960d54af08a4d2bd21c5440955e9ac8a496c35892f9173157860988ce507214d9e0648ac92bc24e649b355e1abd24d9eb268a4c81930324af095ea8193051406485190aba15345ca51a586b205bc28c91a526ce4e5406c80e526dd5786af09621149957a6af48ac92bc257ae53a8b8eabd314641be8b8f269a20843e3941d0242496c5cc55e186522cbc5cc95bf2a8a2e6a9a5c16f269615829b8d3712ac13f767ee8332ab9f11ccb0753d58a324f52996c5112659550e07895eaa91b14b4ae74fa586b6550a30cc6191f49331628d8cc4829f147c0a747ab88de1eaa9f4c0ad2919441628993e88e6b11bc39a494b86e605bc05e847f12964b0488255cd8c6e1c02927c16f24e6036492755cb8c7a56eaae3c0bd01763082ae2c4912a2956ee93986fca5630d9c3bc92b124e646aaa13d27301b20dec8d59426ab6f1f2c2af559b80221642aa4c5a722f9542e86d94e10de92dce4db806316e52036358880caa0b1cb40a854d586f618fc37e882524d34a6492692690a624d9a9d6c51b025a0de436693aca9a70deca8d54c38032007c1d980d108c94e160c5818909d24e12a5bc12d0315492e28c924aa2eb11c48ba5445a4ee158259ac12d0a321b14a228b34a38b02ec8e2449d893a591aa3bc5eb28ed0ff61dc83fca50f00e494343d187a252da9ddc54d2776466aa3bc5e50b21508e1af8394a72b04b4b025339892a158297ac5c90ca144d689a902f047241ea957c5790b161b0292dc6bb2c89492e2a59338a34717c420e472b8a32175cad9848f0f9e4abc395519b82de2ee2882c73f01b21ea43e594d5089d43ee15f9394977302eca114aa58bca10824b0d33f0211036eaa4881e80df2a9498a806f01b614744b08c6d0a5615942b38c6f09421b14634863d1772492a06dc06f262a036c8e7809118b9319627e8139259125860378090851b0a348fd475b8c8a300a159c3df0a1501be98a875b00de2584618962718d501be3ad855701b62a9498a89611242247c6358c6516ba574c15984f30222047c08c95a508da11dc0378c6898cb146487d49618a3215342ab80db0906566a3adc519154a4c544b0910518621b1c3ad8c64a20b2a942ab80db0a32120c2a6855b0f9e1f1c3628c65a5ea4be24b0caa50a4e155c06d83e524b1036e98a95b7262a54148cd910501b62076618896118d5036e2a68183154a466c88280db262a1b1428c8c650912566206dc52d010212a492d93b90be2534c04a881d2346036a92dc52d06624cac0b485072be200fc20f5105a3362a9429680810a324c5409d81630222441492d8c6aa20b466c2a68aa5010214b409d81630222146498a811f220a1b14a3c8c7308e256628cdcaa5262a51dc98a95bb154a466c2a6851918ca12242ad87cf0f8e454497c88ff0d6259128cdcaa52a160204167919b0582530a8cdd19b154956ee552945123354e1e2a69386aa0b4c54a828a75185d541698a950518c24c5436295e5100e49cca1b8bf8aa0b54145525477923e4542a3ac48928ed4ebe27a93aea68b17649a25421877218fc7a35227890a18f421583d327352a9655293152c422a0c36280910a9a122428c9598954b2a9498a818328ea3194adb82c12c422a0cadd8a810dba4ee4a10949f2af22a1c05880ad0d7605141e785750b66489c7c155bb8a9a1b1428c84832b31508604180a727721494a5b94d3284151d698a9474aa931dd41a44c658daa31ba552cc65262a1964aa48557239e024462e8cf51549552619b86592a9151d62ab856528e9319698a95bb0aca473c5458b652c523192addd3152b6e5884ab88a82ab7308f477255b7812231b26aecec903be3b72037cd5d00dd56d63858f36ab67123c2b0559f8eee1d52acbd5dd0f9555fe0488b78a60b1b14982556f807a06daa61c0810be2530c2968081277252dc04a916aaa931c2c793551d82660d7c0c5550da4ee463aa85c52d2935541609d85272a192a3e0488a8ea9df17c438554e58cca3c72a5ac1e52a65528eb0091f081931f5c3c080c8a7730b049dc5499807a4b7aa42c363251551f61e9846f07ed496609d961a86eb04cc1ba92589cff11e41e980c11cfd51d60488c6ea8db18dc8e454698952)) (q (ReplayFast.packedGroup 6 0x3f22266c3650c8a1b1426655d39dbe3bdc11d8eb2a90b18fca369484a36f02148db53df82724f7a9abd3570ab9563e1b88ac88f2b17643ca5575ac222e4aa8cc017003a0352a65c4bf05b152ae44780911241524609b8192a7a7003c48c8933123e24b4a0b930712494f0e14882a713b54df61688afa935731bc58487ef8122321214cc9eb054a31ba14bc7ef028a0a5c5b2829f13550a5e14b829913e54bd607a943ca527265c04889ea8143028406a5087815a02c4ab95083a106421c32d9084a44305d4447888d2371176e2ed8a00a42f04e48f951cda5261522853c6bb10052fa656f836b17d1184630892f4a12b04ec09b837e98cb04d46324b9d8d8a57925cdc69705952e5e31f864517b12e560c7964a97272e6c21dcb9f0876429c5cb8a4c88772e548538a4d173a2e7c84a89b9091a10eca6e945d17322e4c2eb8063239a2e0221dc7070875429e5cf9217214e26e290bd3292129429e99490a7171e2e74adf814506c2485caf58b92a42f0a9cac78b990a2647562eb91d4a14f2e742958b9f25aa57a4a288b93027614ac1958165022205a402e9329173a563c5cc95df172941de29595d29f73485c1c94f9781e6064a739ce73295641dc8054e739f163ee411c8f7894330444a0e417d82fa064a50bc37d05ad28561cc95188fef39cc3fb94ca941b0ba47cb4a0585be43a24f7cfa305c6429a324c649281927860ac89e08393009c0e4922122f12786018821301ee56524eac2690c8d271632280bf27861be24cec7a324e655d499e45598d8a15624c3c037268d2116244855e90874934ab048039432200c4ce9621130e0dcc4214803908a200c96689ee908b27144f0899d108a27524f0c9c513c20dac421c84313a927164f0945b130d21169cc8353108728644e286c5100627bc09b95bf142a2114421965d283a470c50280ab270e49840678a0c938b28644ce89c5100627bc1948a7513c1271640189ef2b7e285450c8519140a15344e28705142e1b14a4849c5900627bc1d4880313de56fc50a8a050a9a26740b78a190a321b145c88d63103e12243ba8a17057258bc4e24345903e208441387750eda1e041a293d305e94666322842b2a22546a401c8030fae1e049be919890075a844018a150aba146450c56a1900628542a68a04a8331384a0c56978a3649e42ae55bb86b60e42401c803133a155c5028091143151b6add8778a7a7097c1c749fb816e576a401c80328da27ea401ca1927a6285c0ba880313c257245028a0d06c2576c05b8193027a04dc860546d9432200c4f093d3142e1b1c969880724e61b1cb4b53d394324c844fd93512582281427b8a0d08de46348e183d308560d4c05b844f13631ea4411930c900728640a1918d13aa0d4c36295bd1042208c41387c70f521e044d893d3130e200c2e9827f05220a0c50b89c5264227ec381863128da28124d8ca192b7a209c3c088210f8e1b140a1918d06a614ac9a88a17069626c2a43c291290d26c6969838f13f60a8c4d84e938a56027604e8e92ad3f01640eb546da8da1a8a04ec09d03295a762958566a5bb146496e95bca5631de495892732d37138437d569987024e62b4bd60f13a926164c2934c936351444d85695827201d48db56938d8a499a89bd1371f7e08f4818534ba6965a4692787caa88b146ca228390ad1f13ac98d546d893e1a6ca368a0cad1b0d9cadd935ca6fb0d944ea5213a4264df2b45c3712609585e23894d12c2e1f2a388c7110fb55a262e29208a1873c6473082eb1e493e7e21e83ef077d3a9e11986349d1f0bfc0ea44978cba112c24b44058d2a10142fd4e899cf63ca419c83411dc939ee19c833f1dcd35d66ba89f09ceb3bdc0ef8ed09ce339c48618e8905d20b6c7474e719ce239d47de82e51f3139d616e82eb1f3d39c67388e7505be39ea744d0c31d120b8c75350c385da0b9c17090c2ad0f1974aa94415882a17ea3aac7550eba5a160e38005044d4b8628f92e0a1fb037403190fcad071c246975681a5ca546ab3fc7cb24e64a22b3ec6cd026605bc1a782d1253d59ee024943c82f705ec0c953d789860ee4a018daea5831c0c697418981820d8c0c492c127ad59e61b39427051e4a3aaecc4732bb13aa617e82d29d2339b41708f169cfb3aa47488e7d05ba3e82748c2e705b63a42754cfbf1d520b8486256779c0a0fc4891567587b6108ab39c01f002202d2b38c01d001e02d2b37c5af27c959b6b3682a1054a300ab36c9d90546273ab35c015003603528bbc6630cd245da8d6c4732359576e23995da821b0b4c94a810d02c558a62a6946aac3306940d3832d043151ae28c946aa9db588c924d4ed01d539e6b148eb6852b39e4144829517351b5e00f801d00264fa22acc5190bae156492486d6813b05a40b28049006202729fec1a527fa482a091c52702465862b34d2e508a54b6609b927d0326040c0bd92d8ac0b4e640ba941d234e5812b33c5930b760fcc33385e2accb16543c183bf0f0e1d3ab31ceb9046a3b9204fc09f04615986024808900160352409c4e309d20fea21dc43b10262e62b03c381231910eeb3081452bd610ec5c955eb828a19648e795c92bd510ee362843b25a557a60a286590e720b1cb0385d92bd23bfcae485faacc31b144518b9a9027563c4098b9aab1f4784a6e86590e0e0514ac78b93094e1264af5c9b90596) (q (ReplayFast.packedGroup 6 0x2e4c3818565258215acb30846d1b76018cb2589c2abab5754b26c143238557562ab8b930c7e1964b2695d5028a58443ca849308f2272ca388bdaa0731b14b279038a90f0d94a43564d8aae2e4c31f86592baa051414880b72d7a0b2ca3880fb0ca63d3aaeac7070ad657ac7b144d9a5f61362abac82128231db48c9c13123254d761508396a20b1aec3639104a51b0ca4a084bc98a561c2492f4bc78e5a4b825dfc3b9251927061b092fb251d26fe927935c8e7f120439f4795937e2efcadf81452b92473c990969d2a46155c5e489c10f2a2f1c5f34795a39e1e524e0c14517a22704b6f8bca97935a742368bc917a2270439f8bca97935a74236855701222f9c2ab8bc917b61cfe1b3873ea8bf270404889ca8f2b155c0a295c9179214ac2b3846d2b9205143ca8adb17b60d6c09b863d238646b637e80b72ba91e560a2852b0ace11b4ae486c52b7a0d6c41088230f8e1db43ff957515a618f48d6879509d21ce4a28945f159555d636281372632470c05b95d9173a2f525e4c9c11396270c048835b2bb6264405b93e2978f05145df8bc726424e345ef4bc7977e26fc2ab91e1094a2f4404893192da92efe4df88c3118a2efc0618ace8e7f18f439f80bd031526feb2681452dca2f249b496e50aae55d45e3964d028a15944df828f172533961b08ce5072955d6b72964d028a155caba8bc8adbf0a9cb6f56e5adca14a4b268557239e5174ae48567028a5ba4aba8bdaadd3051423696e9054e1964b6fcb932a620b2cb6f8f02add7583c5c956e99382270c4e580910c7a26449e088230f52114405b96e7a386065c0a18380adcb593499091cf0a52159c23695c90aae2f644e4814517260b2c5cb80bf051e5af2b26d64d2dc714a496a56e18aae29540488a5eac9b294c5e48bbf159e4b34b268ba2977f155c5e48091177d5b7e2248b96adbb49cc3905361817a11ec1e9812d26c24b82b6dc9cb05262f9ab6cd4c110115b5e56c8adb0bae2b3ab6acad926422b3a978c1a7034a086a7facf0925e23c627f4cff503da3fa239ac3b90e695b4e75781ed1da95b460f58eaead9f130425d854121815b361829558ad9700c40934e6582b22014211437986f21b3409882d11cc95b26ab392bf1a721b042bf84bf0dc61aa42fc850b012e45aab63d41d07115b1636693eb82664fac17c564182ea590401b81809c1f0ee470780ff011d5b0e1dc8e0ea497045492551438302151c0bb9142a40b537c90286f6accb10ac5e74e6582de399294fcbd1093e2f2a276c3d309d93996732929eab73537405c51ebab7247ac30e96ae8b4b16949f251ebacca47ac11f823310023caab60c50b061a1b628eec5bb23b954a62db85e30fc21d341388782a3bb178ca9491dcad7f149c94d552b83d254aab5ece271e0657ac77e5665a3d608e411f95b90c3a08ccb578ef700725af40ee8209041607cc6d58f2f1da254ac1378e2d012a03cc05a552b8b760fc401485992cca1e0c311952aad7b1874adc96b92d5d5aee11981b6a3d756e41198eb11dc63b9401c824523d63b7ab5cc23329d15ade1198800ad6b00cc0db56b38096055c043552d83c616ec022952cad63040416556af9d623b0c11f8eb8ad5b15443854eed9dda56e612395b89ddb3bb411d8f30a4671a2491956a78426056419b559d80665672b51c035117d598eb5195d3ad4e574c11b9662ad5733dc11a8ceead530f9404456a7ad463b7c75896a584823b92b51d4892d435a14b508eed046e3cc2b50c24504723b92b47c6af05b15a1676f8f01047e3bda409c81325c133960988ce4ac5b031c95d55f386a64632918c13124614e161a6962ca59f505c1e5473f8e86209c39f87a9017a18f4af947a5977205ac967473b8f4a1cec9c2478b8b3e0f043c5819cac970f4c67555bb805e022262bcc5726592cce3828b32aa1b018c23d80e6a85b21a42855393a84e1c84a16445387a611ec2294ceb8c8a33aa856c47f13890e4e1478392936311dc9b289b121594d9628c86c50a5e358a74fc64507a610ac74f530f8eda4c3a96ec54b25b94c660ba926ca37f470c00c801f01a9290e2158a4281875a7429580c326a204dc8e184b1235f4f7c06692612839290e52191be9b13197c3348d88a2071b14b074c5b80e24aea084c1090c8a1f2c93986f898af1ec43d191c882974c640a54c4f8e0e15aa623d365272530fe1f283b9090e500c7a14c37a492157a5fac365270d2beea86834b2b7529f6933968f0721244e62d8913262a30da309c6130871279695a910292272444b508afa9223279448889132c092796b258a7d187e315c28d8353188e15345fa89e50916358c275941d18ae311c4f2851b02224ae25fac911018e244c61f8c57188e2fd41a99199189e032c8d751998a9a11c48cc4c3f988e316c3628bf5187e473cae489e5189e314e2158475138930fea0e8c3f18a613dc96a4c538222316c36289111226470c8c6835317ea1eac62780cd019e580462988b5916a4cb2b25c9111226311cb428c572c96229457d56858aae5a1462356a1988e592c2ab968587161b5462d564b8122316ab17c3710c8a1c02af5c45d0ca53a4e09b8e928fb716f430282712d0915be3a6875723ba15bc3ed515da2ba12142378c1ea2bb30342398c069c3f387c8b983f122b940e636286fe9bbb40e41f88ddcabd31b14a354fc987e2) (ReplayFast.packedGroup 6 0x133226fc6cd07ae470cb2880b709be051c44588b72bb22324b2b48b791a6231c9c388b689bf0f5c26684df2bb22f5a419c3d7175622ec45e965710d25944266481786a60db48c688bb117a05021e8c35b052a0f4440b44cd89be153426695b114ad1336244851b28b653445d387cb087718f44ce43d1887613341c58381032e02dc06583d109bf295438e8ba4899b050c8e19651016e0f445e58a55069611f4a2243d189120f4426f8a5688770e2c09b91c32732594405b838105e2133421d8bd2902f0f5c1a5865917263a1c98892888f2b146c53e414da356053222ac377270d0a5614a84550f2a0f5c366836d269a20843b6883311a62354b2b88169067516c4458833118e2324b2b8a549117232c466965714ad20ce2a6934d104a4a64238855e8f2b1154065819706a61e5240bd19314b51e56b28813d026e031c38e885b10b24aea38ed459269911561eb8455175622f445d8913174a595c527851b11161f2c38e8ba70946032c9c4819705860e0238ed175171d137e1a5944488ab0f5c5f28bd3028646341a991c3016e594421dcbdb07a311c41e887a30f521f2c411969b29a10f4621584710a9a113c26f84e71ac50a5621d829506a60dc48c68143171d0a5636283d7261a208441188270f8e1ea43c084cd17c62f3c5d58143259a2e4c8e19651028a0d2c05b8bd7071e2e74b3287ab0c8a0a545ee8455178a020c29283d0899b4c3441292990a32222c5d292cd028a0d2cb49443b8d8e0f5c266871d08760ed446a88c511924a8c28c836d0a9a54d4466471d8d8e234c46b88c3118e14649a6836d0a9a20846b1876d08e2232cb2880cb02524ee445b88170e7110ee17896570875133628e86c707ae1e5438e965707ae1b1c28e871d0f2a133238ec8d50e3a23223cac8d3118e1c761b6854d2c7d1336178843b818e05d41eb818127d200dc9a38fdd07020e2c95986d517a10f5e1eb871d099a15943ca86cd08762f9c46b88d9018e2f4408993e917bd10ee366879528e215942ab843b0e0e05144e4836110652726969880724e65baa21dc79528e2159492f84f70a1a27244dc843a939357cc41949b98bae5a2a46dc8230f524722419cbe717b6543c5e9472d8bae4c12266c4cd07ae1c744f285510f2a1cb42958137086a20cc3ca83e51372236c06149b98e0e05143ca83e50e0626e446b80c2937326e43ca483387ca20cc061472d8e0e05143ca87030e5a25ec52f8a5d137334b421d472d828a1cb44e589c906c240e431f89b893cb13341eb89e5028a4b5427b964093cb0e2c92f84f72c0d270e09887908e5b270c09892e12bba1cb24e1ca5f17ce04c415383610f211c761eb84cd138605145d787950e3a26ec2b29471175a2e9c23c9487171d1c765d787950e3a1c0c5d68d2d171d1c76a91871c9387133438395bf0e391e46031851f13ca0542276c2a706c21366ae5928e87af13343ca83d70aca13b456d8acb15b21b1c56884d90f2a15ac250922715a5136638384d9028913b6276879507ca2f4c3c881450e0e53745f083b928063d223c8cbaf0aca2f9c1af948508751c76a6e8a5289db15943ca855700de1c1cadf876f29ba1c7409986c709da297452b922714a913b6363936b1e4e02e439c44d98d8e4b4c40392732c1e2b221ebc4cd07ae14ac9a8879509da272c4c889bb0d8a13644e444ed8aae13b45658baf0e3b02445d244ed8a564d44adf81450f2a0f94a128adb15b25b5c28e83612cbd0f5e26689c316721e541f2851f00c61e4456d8acb02620f5c91d86c70e3a5b5c38192c11a2a13b4569479196722e5c3c892c101ae338c71d479196721e443ca4b978f2a1c0c3c84b398aae517c4c847919672244c3c88bae967304b497d8bc694a73f7479348dd825a2ce2409c63d2781203e03185d709264b4c407881123a248e440948438b0e1934ad38fac899b210c2ab8b93099a23742b291cf14be2f9cadf90772a465a7431f8145058e17f48ec84a10522194c84d48dd899a2374381952314bd237626685571726297cadf969d059611b43ca88dd11b6272c5f396db07ca18fc52980c315b5294e05d96bc899b13340a295bf259a270eb708a22899b155c5c989c30e06294c266961114b913361c582cb0d8a155c5c9852b02765a742368795290e0f9428e89c9051e1334224929f2c36044c5ef44cd972e194c5ec906b099a0cac8ec4a5386ca0e2c8e7879500de147452990772d3a1ce48ec846d09420a342668bd894a72974511948728e211e452b49c38aae2e4ca9189c30aca1e542b58a5d08da521a4e1d5230aae2e4c1b2838b12f60a3c4e18a5d059618fc85286531a5a4a9c5294d2d8926521a4e1d5230d8a4c8452992c114ae295405f8e9e9087210c4e1855717261e5489e95d513960a3c696846d092615ac3818be6abab270c89e8adb0aae2e4c1b28565290a2f9a89ec7950aae2e4c1b2838b138644f4037856515b218fc81c513d9386155c5c99611227a575451c8990abab59e41478ad90e063c1a89ec6c50716155c5c9827f0596518496089910a6a2b4a421c9c30aae210c5c94d2d95b6272c05d942700c644f2421c1450e0e0dc4aea8adb10864a2437e8be72d0634b2421c84310495756a6e96210d8a2b545ce9303286d270e4e192cd0289270eaea81432386155c5c9836513864c545f349c3816e1e541f281470aae)))) (q (q (ReplayFast.packedGroup 6 0x19443208f56921305bc73f4907926e14840c6883d123a20a630386592b5624ac23e89370c7a4f04412929929a224821d5c659031a20f449b860707620ecc2e985d7123a56ac041892b0846149449389210a9656c20c6c907008f181c4978481126e18f49e088252532011cb29892a808f24bc30389370c7a4f0441187a9104a493424083ab09d2011c0b78373017a0632023c607126e03740088019111e4884ac3878d1202011c49043aba67a2482023c36d0d8a120441483b1075610ac56695db138a247405b945d03261b9c09b95af10ca011c4934907926e181c48388ef123a147423d89090c624d4438189210dee148c358892724324fc2484c0dd2ce5241e49b86c5125611fc490842b138a2392084c10911c923c66b1837111c923be1d883b30a5212948d1418582de04b40c248eda59a2442473cf291cf63c3246fc0dd0c0e161c00f85810032050405f86450cae035472648d9a59a516c48741db8b0200640ed48d781aa065a41cc839259a20ba46ac471119715346b148b1a0f20cfc82e489586e21b34aba962e90df51fc79b481b826e46fa40bd0e9141a27ba38ec71d120d1f061ad93908f1b050c8df471d82622e849a646b7a84a242c8c7890e8d67018c3c746078c0e248c98a895e8c3f4bd48e146078d66256430f89090762181c4af86c5259a585444a46b38046162c16c895f0b02006426186bb255e1acc48482d1216a02e445881d91fe6070c47746b38046162c16c84c3255e004401185790d6602e4194920b024e39c2359c4c3255e257c35d92cd0d6e225438386b28d6f004437b90e90ece452490646b3aa8a256a108c2112c6d18ee77696ae8c3f0ec41b6871d0c0f538c437457188da50ac49d44678a7e14ec28544298eee1d721fec20d25bd0ebe214863708cd050640b837d06a60ff40a08571122505061fe83af0c0e05041be83532632187c5f9871d14d9187e30f89cd0862298230fc519261a209494c94cd0e3a299a303c3fd0c0e0ebc0a0837d1856276c5fb934d104a4a648c388ca8c0f205c61643fd875e205c1be83fd1852244c612962718590ff61fe86070282276c1be861f0f9649cc9a68bf68c3f1254a178c268c0f0ff41d78c2a88634c3493a918687fb0ebc1fe85190a26308a1fec353261a209494c83af02820ff4611933910050ff61a9930d10421f1c0a0837d07fa496c4e643fd86a64c34412929910421f1c1d7837d086250bc1fe4431892a0ff692d8bf2875f5b8c1fe43438a26496a023d30d10421f1c289934509721db4411881f02624d4c40d82fb05f21e3435b86b30baa011c0e3874f0ea61f0430f83af086218ec30383430f7915c698c871d14dd0ff61a983fd06fa2facadf871d14c90ff646a881702820df41a985711226273424985112b7e2fdc530930d00c620843c983fd17d915c640b8141269a208495a88d713b256fc2b88c2c91af0d4c38e934d10421f1c36692d32b7e29c246ac2a9102e0df46128bf10d9a4d3441087c725a6309a2b8c57114dd232e98c8a70902f205cb418175102e1c244658193119b13dc92f48cb828259ac40b870917925374860478f87a60ee4215947d0f1e113a464c8c91476018c5a348c980c201945324817902e232c09b91c3016e4c640a0837d06a61554382941d02224a5401b8119012a4954a4786f70de64abc29f86e50dc61b042b9857b0b461b4c012804900a60154067850b0cae14b40ae86990d36087c23682b911922fdc5a9965b173d2326ad288c913623022465c817026e470c98c814106fa23d450a8705283a0ea40ae803702320cb40ac809524aa2d3caab948f0faa5b2437b4833a61a49d4a6b481786fa0d4ca0e881717e629b40988c2b0a421b340889432902f5074088870506fa0d4c94a8833119629c428c930d05a2208486287c7069e591440b8a4c919704c428d86cd286520ce5308bf70a361b1479b93d128123c5a40bc631156905064658141102e29b4a388a6925aa15943838a710a5229bc2b58a6514ce11b45664141902e232c42e885f10660df40a080b1283a0a5494a93bd14ce3ad49c4847114d1232e41983530e39050615e82b7028120ce1be883317ed22de16a8d6490670df41a986c5261a20843e380c711c2237caf293e917e1205e465813706fa0d4c40b8bf711c2470cb288967114a02dc5f78beb13622fca40bc8cb116e0d4c46686cd11aa152c2878833102e358a419c32d1065235647e88a51855233646288b6919722dc1be88df11f62316289934d2606496a45bd31911e623c4b2b48338162050240bc137261622dcadf8817181630742378c14902f22dc09b930b102e0b0c4198c0708fa3032419c48f08ee307a40bc13724fa4c2c45b8833118a11b41be92d9261620cc46291db01e205840888817119211dc5f59105181123265f7910518352316473847711d922de09b965091174f34905483391d211dc4774817981e11dc61044df9b8a07947b64141852a137c0a081ab034a596c45344df852a15e400888a90376008c2c58a172cb50506b2b80ad283a05d40639379036e0bc414a87bb252a0504114834f05a23e6480c82351f2e4152266c50f1ac50f4605b91c2852b0a541e8814507ae4b34a0e80ad014e205c41986cd09be141c09b84cd0282234c46388590a9a122428d8d62899b19641eb85810b0e0ed446a864f2b06) (ReplayFast.packedGroup 6 0x5884439430f88fa5a44b2942bfac4221da0c8c0470e0e023406986070b0e16043268f630d8a18f4b0a887681a7011cadf804701a622e41d894e3065202345c8882525321ada069c2bf0762538c0468183008e181c2c3801f0b020064069864d2b7e064405e94fb1c6d0afe0238bc90762538c046816f0c0e0dcc15f819119be0dcc5e483b129c605bc4b18953017a10ac23a87bd0e750afe0238bc90762538c0468dbd11724f5419482bf14ea243a15fc571172249d426c419190920426aae8802811b011c303808d032204245e4889b057e11c444942bf8762538c44b8bc91136152c28986c51ac60dc444141098322215c290808d008e181c36282bf021215941d1889311360d4c46a410990ae14844178109113611fc2b087cb24e619044414109905e1c1442b83b10b0215e408482a921e215ac4488897112656e4031887d0bf2177470742bf90ae011c30380110b0e007c2c0801905860ae415f882f010e08b4440887d1106195c03082250c8a378a0c8c08d008e1c1400f92cd0b0e08c4011858b05ae21ba0c4c04700321c240c8408d808e00640c4808d0e0e064696a856b09ee187a046c89d008e062415486070022007c00c95bf0e0e215ca2e8891061e175c046914b105e034c04480631b3602fc441408d8e0e517444885d72b7e215c008801910fa023488041898c0e062444d889d0a3218f49e088252532373c44941898cde011c9668829066a011c96685550e3a10d41d8958703120ea41d086e703224a6c3d54189808e09ac00c801f01aa011c2c387dd04d60ec496685550e3a10d42bc8581105217d400c8011010e315425a80230b160b5c30381970f2a0e740c495e69053011c966871d0b0e160432680230b160b5c30383b1003e15e438a929b2b0e1b9c41483a9074a51bc15895810282210c112864520a120a602387150e3a561c1d8929b0dd620a437386b1259a155421a81290c0e53d428c882d074e05043229500905b007c00c839911ad20a60088023003e15e400c82bd0162421c0df881b852a1f061a78e728f5709ac1f38607032e0d4c0a0879503121e323cac8df10911e363628d6326ca152c85688028e3b011c00f801909ee470c06a871d0f1a02e4135478d857a161c00f82310046162c96682d7002215e4ac3958b0162134414a8635037e3dd47c182df1ce51c76966833504d51c560118011024e5072337c0230b16011c96682d70aaa0ec4008857929c604dc40d88b9086a02e40ae920b0ca31b0473844d9a9a250bc4a7418988fe11f44264047808e4c540c4418da39e04261d880110766006429488ef094a04220c4c04709b225c43038189031a25a48c787cb24e60d6ca8d88fc89b3011c0c493212b5621543038975054e0d6c26c418d831a25c41d895af0a4a4c84ad5897510aa0d2c153853311420d640b780bd167d14ce92f86e72b0d06361d894e310f60634088834b08f30d6c3ca418d876249020c4c0470c0e06240c686510a6625c44a4851708f256ca299c0470312063433785328d67226c04889528cdf181c328851908fa565c2b04651928225d44b684772ca914ce0c68189061e374c2c3858112da181c326870b0c7a45ca23cc7cb24e61f020c6c189008e063432884790a66181a23cc6510c0e11e43c6835b0c7a40e448284ed107d11e605883d7053a56f431e88230ffe11e449c84730cdd11e623c89a48ca3181c4a0897506b61b144aa87ab11f106362ab8189031a22744ba809112a906360238607031a14ce4a487c110461ea44338956831b181c0c6889108f22b34449418d8b0e06242c0864d061e063430385d70c7a3d5a0c6c557012224e20c4c047031206342b287030c0e14cca9183d30aae20b4436887b08f610acade80911046215c3d4925f089e13dc1e845338c0e14cc98a818587a6255c42a88a108de0612299c51f0c0e1e3492f856b29ba13dc23691c3016e14cc4ab88550d6625a2299c51f07a61944227853308561c72328c7a9104656f20c6c047262a25220c4c0470c0e06244a4893f0a3256f441292991b9e24e20c4c18d0ca2181c28b8dcf0f961e8cad480b724e615342158477008e1c540c4934d122906260c4964d114106260b7818911f91c5628b95971b9d1946303818d08ee011cb2a8956831b06344a943ab86ae4e120c6c607008e11bc215897107a6024444d818d2386463405b8353089e1c543d6418d92e204a40a194f48213021c20f4047831a24dc3038047125620f423f89072ca5011e0c6883d021222b449b83b10b0215e4023932126a224742fc87030a46177490c915a831b181c49b86c502120634ac8891d12420f4c237842b27361914472418d8c0e24dc0c6892b021222b400885870b0215e400c88650aca24bcad585f50c9a176431e891d011a019c70d418d8c0e19441d5818c8ca311c449043ab8a9a24820c6c9370d8a14644784109926e181c0c6883d021221941d5892b0ca20ec436e891d08ee20a4483c7cb24e619044724829876250bca7189268ca3181c0c6883d0212219432883ab0b0e24dc497892b0a3201fc1d885810c9a20a431e830f1c3e2472328c70b075724dc2a8852b20ee01bc4478137086904260c6883d0c0e0eac49781090aca24aa084c92f124215341d886dd123a24dc36281088c831b14b1743ab8756196430385870b02241c1f2830f11ca)) (q (ReplayFast.packedGroup 6 0xac44e4836d259a2d0a4e4c37112d926c616d8f16934b590c524499d8d9a504439e496d873e3cfa4b1d06703d63ea24afc0bf19d5256e28c950092b311b4b2949538f96588a4a5c65d0cca3c02437d0e320ce0e34877436f86b621bc1b4836f15dd24fe23d8b7e9277196caa949398cb64f12491c92301c603946c949239b4a0384713491188ba12c2485c59703de45e2484c5732ac5241e079943c860f0c1c28545f78b4e082c2fb43e7a92a0f9c2878515156124162dd871091fb1fdc127853691f33a2478548f7a23623dc86242af805a0aba47bc341206123ce168926291e304ec9f648ef8982532a475c35b0722499ca0c877e91d315f490445fd9b12361a20cc4190bf919be33781ed03d6335a337cccb03e234aa10dc21b0cde1ce2472c45d2a61238610781bc91bf16ecb1848d7806a55da46ac59703c616ec2f148bf87ca023a45cc269296922b60ac96ca91530c14673489d8d1612da441c4ef28a90626070843d0311217e2de9539106b567c3234817a9324a6a3f5c5730aea193a3d7c491092a32323b7c4bb0a9117ce183830908cd175e2eb848d091227f22ebc9f7092a322a22fc55309f2117c2a445a3a8da0e5229bc53713de43a22adc0150036034229bca05102d125e2d186c0831319cc1f791ef0f5e125a076c3672909022607688f70312022447288fd08da5952044c5370112011c0c484a3106a126c47480190e0a05049cc95bb1b76018c42f453791fa03b447b88eb0a9a2064441418991fa156c29b88e501120ed402383b308ca03b447b865911d6122c24188350312032c31088828ab703b447b853711ca23ac2a688fd0a32565c2ad453781121c147a98047076a0ecc23285370196220c04480ed11ee19644758483031204b49d288fc8a6f03b447b88350a6e122c475453781121c147a940ed808e022424f83b10a6e1c0c99088eb11e623a41dc9157090e1dbc41a4089808e03b41d983b50b0e16043278463093223a442188350fd6217c03180190022022447c857911fa17cc2eb8db28fd703b43f595bf11c91fae02380ed07660ed42c385810c9e118c24c88e911d6210c41a8019003e0b2406883b100221fac42f808900c6561c6d78dbb077223cc37395ae8fd71fac390927301da210c00c801f059203440238553026e14acaff86c325d24e623f5c0ed108623e43f5804707660ed42c385810c9e118c2368835059202dc075489387e2385a076c0ed110623dcab888ea81db03b402380cb059103b602383b50b0e0ecc2c080ed096e56820dcc01f003206e2076c01f003203b40dcc0d1059103b641a88f701da588c47540ed91fa1f348d988f701da14b4292885f249623ca076c8f70a321f3c95a87c71126050447c883501da0a94454827f07624b349cc88e10742217c0dc80b881db03b447e489582824e62076c89311ee23e441a84952ca61f3c3eb87c70e520b2441a83b1003e006405b80d101da0504966817500ba4e640ca88e118aa462442f489391fa23e447b8835092a5954472484d909a24bc4728293107921363f588f9051e21323f5c291054e20d21e0c3f107811f262c985b70fd61f242f148918d063a3243ec367256121be1ad8be886d70dacb3e40c981922e4a436c3592695219e28c93048b3f00b42cf48578a423c523c5c02d0f1519ce2cc8f9e8c9303c4339443388661922101c2032ac9204e1da881285930b240234843ab5a011a1fec03307f9210612a9584907f096ca6f40a5814a480a417c28f050a0512416c51b257120a62a793a69027530c02347bda5ca114a3d5c48b29d91e561539313072a14c43bf929928a5167e2cf925103391d9624384930c4d1cee1c0814107111c7601d9579295a22fa35bc59b22f119be35b866f2c551ade7f48f6a8cdf077c0f190668c9b11c45084641a9b22624557848d153d187e2cd95208c0f540c303865f0cc63d52303cf010cb63bfa03ec52d00fa058a155c765055515c60ba803d034a469c2aa819526da13dc0938f91268d136e7688ef704d23cca26ccf631ea619747b044778aee4b1a187c82110250afe32283650dfd06e69a984db1e29062642f88f91b7a23a20c3d6472b6d0616238854d09c2139c2ad933f267904ce2a6842b2a22267437c87cb09c2156a046c5950371011e303808d026625d40c3897108fa011c0c288a10c7a062443d851b0ac21f2c9399647269a02dca898914831302340c2866f1141061e303808d026625d4023863d0b0e1604326870725aa14a44a494dd12d20ec47a383b912ad0616046813312ea011c303818512e256fc383945d10f62524096890911f90616046816f06e649fc2a68956826702343038047031204cc43d818512e2146c5d980d90f96373c4ab4133876256fc4b882bf0266245419494e3117225a442a854b0a1e252a099d5bf12e205bc1d8836b0266061ca71896883130234450866f011a011c303887b259a245444a88fc830b011c04686070e12062496d92f3030a252215fc47f08ee21546de8948831b1b140c6419186da358a0c6c5192585034e7118e2504e238da046c2bf0322034c04680470e0a02440c6830f10e506360088019031a4b6c044893910da4434420430f811a0afc30386c517661d0c413962f11ed0afe0c880d3011a011c303851902de58843828d152c2e21b20c8c19101a6023430382bf061e) (q (ReplayFast.packedGroup 6 0x168e3168b1706b6499462180b102862f34b288c130506328c32285a28d4318fc148968c8c5b0d9c29ad24f262d0b0e1618a9d195e14d44018565195a14848e78c13137232222fcc28f182514d66578535195a584460945358d8a304c960853519450b0e1c585f9162e14ac9a88567195a32bc23682c310061cfc65195c91912521c60945f9929e25342fc8c6b069618b41958caf16ee14ac9a8935f195918b64a6894f0bf231ac295813b1d260d4c60993510ace32b4657846d290e0a448fd8c890bb246dc5bb45f98a564a348de80311f4d0b0e0378cae855f4d8c93842ad86e64e42050c05509f2152422f80a0837b00e40de410d834a06ac73840f98a364d5a034c2c30e0a01a415780f925660cb4086862d0bf218c4a6f82ad1ac90b0e03482af01f24acc196810d0c5a17e42bf832905a90ab631682ac81f30abc318806925660cb4161870529be0ca411780f88ceb08d481746579cde0bac7c944abaafa1ce2222c52702b2484a07cc3a301f10bee35486d2855f0b0c0348705074e4acc19482af0d46128c02382fb0d361bcc372865685f71c1437b85730afe160c36085270de60e2409b88c2855f1c1437b806925660cb408692bf0bf20ab6af694a884cf0db456e4205865a4fd2086c069010212a429688f11b7a1c1405880ad021a01ec0ed857b0b1a081499381210d823592102c0690e0a23c405884a9015a01ec2968081021a57c40908e7c83b702b4040852d0ffa4544b19406981621c1403481cf807201ee3b388090ded01a603d806905863aca057c267039d01ee03d8bad00d23ac203dc705040a02bc03d80f900d208dc75c41cf855a237a034c205175a1c14057807b01f201a411a96a480d308141618bad0e0a02bc03d80f92022165c3e0862d0c3a196406e81db055e073c013867508da12ac25484a327ca0e9c1a9844507e201a417d4445a0e208ec80742fb96de2dac51f8b6916aa10ac2a68131088a1e5c3b482fa8ceb0b0c5d68705015e081403d80f9055e073c013901103b6165c3e0862d0cb20374350867500d255645a1467587ca0fcc1f893e5211501a602185bb00d10abe38280af175a0b0c80881db0f8218b432c80ff01e20ea41d386a12d9a2d0c76f85970476392433a91dd07ca0fb49f2907083b70b0c0f181ef1686339c0e7cde70476375a07cc2c30e72073c0ed909d03c607bc7f780f91bdd076e16181ed03d6077c70e80f9200d073e1618fd91f2a07c40f38dcd1ee203e607f804d27561a8203dc2c30e0a08145d680af0716196406e81dd01f202e45cf82d5172e047403d8d65100a073c7c28fbf067e3e820e7c1db05b641f489881cf2245076e82f90d521a2073e2cb82ae80f702bc38280f901722e7c16a86d705862eb432c87c1202218b40e7821d118e03fc04180f127ca119403d834f0b2e19d45a981db046a08948388e4907da54b20edd019204a0b441f68902839f069c0ed9355039e4fa2463c2c3202207741c5865901ba08745c980f1069e3e2c71f88df055a38fc7c582611ef1230e375935b0d3617242e3846690372f3c0488be488cb0ed423242058e0a0b0c1028bc70751081610292b28ceb409c11a9072840b0b0c5d68705040a0e8e8da83a31d5a41f21d1cfe1046e3e52102c81b074619d43148705015e0b0c4618739167e08143dc48c387ae118c38292bf017243ec2f38b9f0b2206ac461446387660ed42318046918753ac46188d3118e120c86943a3975a02bc16187c107460a541c4481b85861c141d48bc7074e1a1c5d680af10360e225e3c20f23ed2f16117919d0de52eb605887050fd12e864198a7a8fd31fa438686f2973f1b8c35e86f097273d9c7b482371ed92d0e5a18b539fce08d47f54b43848208ec7f1446587661194023437d86e60dc457440af86fa0b0c38283a9064e2e4c31880af0ded0df65a182c30e0a0ea419383a3060a0df41a9823317260b0c119956d0e0a159459f94e7169e2d4c51d8b35156d2e5e3829142815f02bc96f4b93864e48125a1c3a305861c145c992b3060a0c9c5a14b9385861c14318954b2b261bdc12e93ff217a1864372876e972315fc368960296871ce47838edd167e079c8fb8f5a967f357478344658946119259cc52715992bbe24283b90885036e112837101b650da566c8012db24a6a55ad39f045929f616890ce8b6316c45de4829885620a2534c2b7074129967678f1f03c63ada530c0631579294e24a9431230d292624a9249230d285e36a8b7a856f0adc15888f8942b5374a918126941b05bc3d248f9941a23e44e487f513c923e647c8a0d9e323c247fa82dd05be3984a4c8f24940b03348d849ef8afe48424f2cf191d6e0b9c73049c99e32503c792496d92da26d424489ae92db12542458b7a91f323e486191ed001a4b7a47cc03d049e15dc90548e791ce3a2447c833b1dc1156e3a188272505150e296969524c2059215bc543073e0e644b682b105720adca9194dd1fba4b5427984f509ee14a42b586f10de618ac31984b10d8215fc35594ff064a48240eb846b002a15148604543873e0e644b682b105720adca9194dd1fba150c2a3945d24be15ac94084f309ea13dc8608181002a042c2ad84b1064a54fc235496d92da0ac44e4832906e20db45a149c992da0dc44e4839f056228ec55b8b4f025a2d4c79b86c5198a15345a449c992da) (ReplayFast.packedGroup 6 0x449a7b4d0231f6608f488a4f679f6e08f48144b65a04e08f47da4b518be60e0a4dac1e11bcd03860708e488b7f16fc91e428b936a30ecb36828b13e526d64da8b5116c93d1e2aa942c9e7f21a48e1419b90d2066a729ce531bfa038c6cc4eed9dda38b2794c7c304e2191a28ac5150a9e018c39a4f15aa4651740474f0d8c02217a785c0e51e591f6e3ab87da917322e413491fc9ddb037c6d54407809a00bc07f84069dc33b846e281f11f6d3b860f681eb1bfd137e26f81eb03be374275ac4491d5b0f9425845bd8b6e16f47ff47498b361d2430f43cd87ca0f32729c0e501be394a74fc0dd01a120d62de88352a653a5e01780fd2d651e1e30a87dc8ec705649fc43bf87e630220e3d687005a1d8c1df40018fc21f8c3a68787038e00041df4e93881647e2057c66d015d23560f6825f0b2e16ec46a87e10fc61d343a381c7000245e2186c30d0a15101eb59808b080e105cb604e7f9cfe1ebe24587ae8c9b19345044e8d84be16ec2f187c50ea93a2645c959f13a9338632d8ce09d0f08243a842578b5a095cace456f8ade1d140ce476784661d9a73fce7f0912589273fca09091e27da73dc5ab27c939ce0ee968898770e2c61d4a8f951e28aa732c3e5095d398628a938e9c9b020c36e85f12871387e60a80911855386e11980b49c2f00bcaca4c91acee44c230bc617013d1216a8b8c91090a3292707c485140d378e36a8cc8951f2a3c54c4a6194c228ac0328a209baf28b42438a2a93a3274403389a694c301845304dd39ba6555405d80c113d9374e4cb8b03017e2b7a6e7d57f171536f6622809118b136261dc8ae69b0f02445034b17963a2c5c59347ef8fde31ba6aeca8301222a32696c98d0122260a695d425122528c65168a31077228aa14cc29916b934561b9835b161133ae30c920e99c72a7c51980911561337e82690d70682453266bd1eb20550ab674b881f0559335611986f5233a1f02665d1eb1e610b2e11982ca807b5ad40db803d02c1331666a8b528ee351ec78c43758d9a4a0c3b88374918f18f4463475b8eb62ff631f863d17f91d6e3ad8c76995f0e7c79b4cad86e22f2a5f5c49b17d626f2655c64508ea02fcaeb4ca3817e1782646c39b073a4182644d6812b9d31ae09f89bc98cb072c10e4c558d8a5104981934498870204a344465808e032c23282c887eb124c1fa45178c7a145a2f7c62b232a17bcb3a4c3f963e0afc5754b51851e2d4261dc2892cd930a65789077157904ce23881328f93196c3e449d58b7a27520e4c1e10391309e23194b09277171c17d46d78e0a1b5a448c593127506260148188878316541e040fb81f622425f8c66117e130860f49666983f0aa48a5490b804e242a339c0290ce5307601d93a88867126c2194b3781f62cda1b4c4c3187d0d161b4834498370f949eb4c1387ca43f2604c1e92a51301e0ae8e6497eb0d9492145038a0631925cac55317292fc613a9546927316dc49c4bef8da22faa5f6d16b08492fae28286cf2791217e225827910bd2fa657180bf1629236eae38aed017e2c8215fc64511b60afa5f3c5e1266a5432350c9db0d42268a229c64508a50ace2a986d105652f8e22d850a978f19145e3496192c2178621585e097c30a9c4df4bdf80c236a23cac35f0f29128e02384a308c5178623785e097b70a9c1478c24855f0d841574bd98f464c725ebd2792c452f1e2388bc718752f46941924525152f36933839109d6138498d4bcb8c8a236ca8d41858c8a06145fa4bc7a67e157a3c7c51108de1e3a5d6c36513b52e5e1b0836715f926fe1b389be96ef0a0cb424b6b84fe51225aacb53064105a609c806d02d12d4e28585cf2d3d1cde39b918e962f0ee4589473387a611bc399494d856a253254ec5ab084128fe1ab835517ed13167318f2b098a3cd24e1cecb1dfe07a46d249b9837a09724aec95d04b92036088880c929f2ec40678024929b18bc2f686a291bf11ec63947258e4a039a229c0bf08a5234e3a68782918f11cc228428d8bb20a32461c2591ec1203e09c8168901319a47a544558d9a11523ded62f0c8a02fc3de47fd892641a22d1c5190b45138e92787cb2672138c27093a28f1b0d5c1c9476986e220ca36bc2b9074d18b611783a28bf3023c6fb451788fa591a187d67f230d054628d9271055e04c44108825256a4a640a880e50ac10b0e161830f18d50b0e28b8b170bf22a749cc835327c6225409b82c31956253c4a6941d2cae200cb2080ab24c2033c651847f195e14643c645f98a2e2c5c9668c43283a0444098836d0d9a0b0c655851b2865145e28b8803195e1b143fc80bb1825145e2fc942518860b0c655806911e232b46448517207e32ba2fcc2c319560dcc54e8b35195d168e99c84eda4ee4b12187c34b0b450b0e65782c3162e13b4b108a9c858732bc2768a9d061e32b42b29321100632243168c6b0586310c1b085f9138518b61878cad264232242b288030d8a313cb41846d19460f4c609962f0c8a02fcb34430f8d8a18b418788028c5b1b142768a9d101e322429492d518d60b0c1538ce5188513b6adf8c6b0c5a0b0c58b8c4326820d843818caf195a1b5c40182a709da5724644851d23a913b6656880309da328a36bd5bf18d60b0c621862d162e4d046578703195a1b34187d471239e328c64494bb061d168e2d1880306b6304c1478fb9195d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c2868529082a3c5424b89a513522dcc52549a5970a26945bd49a9ac42454a24bd0f7234642a424b85dd95422aac54b80650bba5b0a270c97904ce26a46e7826712f226a456e84e115612b761338979239226a61c589a915ba138c5c64add871626a42718a16935326a42718ab322f232d24d4c4e32c42456a4bcc2671352155c15492d5189e1c1c2868529082a3c5487b897915ba2dc40488a0896e325e42ed904892f325e4b1089b695bb287c6438b709353099c1c588f314fa13344d4962112f129f6ab88a0a9353146485448f39b0e2872266c6d51411099e19491bb0652312cadf832d099a0e641cf82b704ce36f41be8a7c84cf099ca318f4084cf1464133891313521764271968b15b9099e1688a7511e6099c86744cd81660cb419495bf189613346de82d123aa044409091d9199228745c582a51de547666de86c514ea2c64a3c8b229b7b36f457c4d879b0e267a266c32d065247640888121099a244c8ed851913521254ad28b5715ef1b1457b49a9932a42a44d444cda3d6509458e8b2d164e1b341b684890a9a13328f5d1dd0d8e441453a8b2515820b0c24a85d92c5147768828802a3b72bf427189e6a3b3312c8eac18123aa4b7c72f51d5a6b248347385119a1723ecc1719118a3274a748c951d18e1256e27f0c575036a3f82513c70929b9064628c8a2d144e1b142458190a393125c6714fad8242513c7d64ea39562190475194a11ac546fe2a6818c95c3461c57b87cf09d62b825b9cb731b752dc64018a0b1402176cb6149a5934a306c5b84fada91a46e2625d29518960b4a5ddcf2d0cda3cba445cfad111526764ce8bbaa37b54244ae51278bce464c34d876d224d46ee1c486d696b70ca45ad50878d9a0b449f54af78a3217649a79338892f2ecc0968af688ef11dc24b4d6ba10e35ac6cf81f11d812af62ac8abca3232ca45749191165546d65948af90eea2ba28d5ce5b03ce39a28d1cc871b75464631f90c4a31307540e9857f2429373e6e78ac2a2f304b48bac54d22e9254ea138952a2eb122cac65169939a0dec4ca515b8daa2a828a1c1e71b4135ae84381ed03d636ca4d8cf3722863b248bd89b08b4f169c6b54f9d80ae3e728a6c2d70a6d206640c8a5e991b32348755131854a44c28a5c5810b0e193c231513d8c7e52720c3c0bf030d44c61498b44a1271c14b0f45dbac26176a1f4c9cd07d2276a30cc65b2125185e30b8619013e1dbc85e512d8fd20e8a529c061054a294a0c3c47f0c8a061a893c8212b993f8631793fe9d473a8c53f4e97995e3bda726d34d13cd10ee239843a877f19841df48b983ca22e2203c201080d324e1608e4c91ab08d446a415186c20542242c4851925391606e8e449c2f13047f04ce18b263382621c52d188531560788e169827084c74b4571873615c25e3c2f123752e4e2a68bc683b750ac0ed4b43828e304a050c4ff014123065a18b928eeb0ddc62a43ab890627a20b6c22506ae0a0c31f9289103e208c3ba8761075609ec0b688c0857f1b1415f42f9a56a1db417c82e52979447e1b6837315f1027609b809ca20311fc634503986b640e206dc6c506e2036c298883280fb04dc903807d129d43f6248848b18b943ee8f58f60a1df024455350e98ae652a239ac5110e691cbe28f872e9bab078c6ea472f8a9e04541dc872f271d0ab663882ad18fd43960319168a1af147c031848727151ef636287bca1ab2bfc9838b04a1a704ec1958164a1a3434400c95baa1a356ec7dc8009002e012479f50c58a421aeca8042ad82de0ab285ac091058542b6488860689c304b4b0a8061249e1384a8250a78fd6181a843cda51dfe07bc7595081a52627d283cd0a713e940e61b99038a0d3359c4cb4c6b86e628da1f4c36d07d11cb628e872c893b1274635505da0ba2aca833ca051e8d0c1e1848306a0bf14849bb505d946a024455050518a9e475a81fc35b21012fae1e18bea8e6b153c39a503986e22b7a816cda51df60fc477f500f8a5e27127fad5bd260646427f9c13b2ba135766ae8a289b37508c923951c9b2f4ed42b34d95a84e1de43c64d2d9b36365c0f18d949a37346c6024c87990e01840328a98990f2804033898c935b34b44bb4401891626b2186c401190d0c2e185830c8783193450d402980520f027f4c475091631d27f3c0f12cf53f8e1298b309927324c64e8cb108de32f27f0c1770a91321e8928dfd07e24472242cc87090905ee09e817a9fbb05d41c14fb98026510a7d6c00d05a52cc604c8b309f53097c3c14fa7801e00840934e75a4c24fe24dace751d71137e4da84df1fd53b862458b5c9ca73b847c58de703de41d2070ce5301c2379a7d0c5c50be92fc62e59638885310a45f849d993b219145084f9f846608b27c9c1411325395672a82391c8d038607090729ddb3bb477b4c218c3e4ec46104f9187ca12da7c1c74d2741012e02591f2936b137c4da8f8a9eeb4074872823d1f453d9e7fe902704e244a2727cf472455391624985d6858f0b1c05882cc9c0316cc020920b056a06fa4e8cfbb047a40b2464c8c913a225f26fdc053120d1006700911f07e637ea136c26d080138061f683ef1bfd09de243848b16dd09ce7b3912c84db09cc722826d1c8d09ce13b82731fcd37166e28e01047a3762200ce4f1ff209bc81140b5aaf6025420080b51ed700dca0e4b6596ca) (ReplayFast.packedGroup 6 0xdec1ba961519c5150e048800721260e2cadf813b06e6172460a95bf012202ac00387fd191625442a145d78ab60244003909313a628240c1855b06f60dd4479455b850e001c84985d70c72138c2ad86338d8a18ca31cc6c5000e424c59784e30c665514612463381761fe22ebc00721261b142eb96150aae0cd44be45d78aae0a1c0039093030606e41c580b3165e200c266854b0d8a14642eb95990912274a2ebc54b0d8a14642ab80ab06f618fca20949d1042123c3e386330bae5144b4a88311ce918ce28c85d927ed15c661595bf0e0e0aa4a2e8a7122922d0c607455bac4229ba21dc007084f424c38382a928ba10ec8a4857086eb313c383846d051a10ea143c183000e0dd4383828686eb0dd42ad942518b10dd62ad8375284a109a2adc0072126156c2ab90f10e0e517404882b10bf633d4884455b8306156c6de80072126156c48984e306e9156e00390930716156ca3285c88ab70dd4a3280910ab630521bac183000e424c1ba85572b7e1c1c154945d0c650dd600390930716133431c89e70306276c1c4837489c3282c27088028c73060c6c3818328ca1b144f189cd0a3218fc8b486ff104a4a64a6689de8ab7156ca14463380ce26b2266c4cd143d17e63d785f88c2f14ac03992608bf3391464e84871961175605990b68b931b5465845718bb24c92272c14111f6261a1fbc3771955019e8a485fb000e019c8848a012c2627fa046c3fb011a0fda270c489285d0dd61ba843e892f49b47d693fa88d7125489e44479f5a49b221fc00714d1019e003843b2292019c2fc443b800e0adc1d44133941604cc5094435988a0d0c16144279892254c5fb43af99d608c21bcc66720e90cf603b900080e701cc40742ef85de141c1f0842685df46c4235854503350ae65368aaf032229ea133cd511a9e2d4a0c8c1c325060ddc3ba930f10410286b4a8b0e800f02c4003941d022202cc05592cd0aaa028415c87050c622ccc36b86f70dca1b8c1a986b1100a08c49ff895d035a0694107820d036a520419691d10d36134431b893b03220ecc21a84230252099c439890f12e2520c16882ef0ed5099e133895b10f6255c8c0894884cf256c42a41918a7e4d6c2e48f468143001ca0e80b3015605d49668555014202e419682b1055204746258191074e0d4c0a08267067a0ebc315825b06f210ec2908d250d621bacac3876f087210fca648f3e887f4dec486443b999232cc804897112de0a4c24688691e7e253c259905886f321c41bc43af823a02cc05586f70de6201426886e527fe0694107820d14a212dc8a588691e7e253c4fc8db1075e018ca2d8c3c875f2abc55887fd15290cf600392cd014202e40c88b9f067a096c4d8433d800e507405080b905620aa40c883a7028202ac19e4267823a02ac13383790dee0cf43588a1d13121cc44f14379816602ac0ba85550c56096c6b286eb2b0e1dbc4348f3f129e10e219ec6f70de6201426886e504624ffc10781f5041a294473f84b7208a425c12f9004866b19044c191bf1319064600392cd189650742b884470321099e415945b106d0646a0e839b0ae20ac412e81a92c0a161c9ff40a1800e4b3419a80a1000e05d4a0e92cd0aaa4e6498c95bf27c605740ac8c4b07360e6492a95571aca201423b861714a21f5425b8b6f171226cc24995e68143001c96683350aae001c0ba941d259a15549cc931927c604dc0ae815918960e6c1cc92551aca42f4402847727fe294431986eb1cfe12dc36080a11b0604be354850a800f001c59987050c621bdc15c8267067a02e419391d10d7e0de40978b2b1466226444d8af90d8a447c893935a825f1ac4097819113462c7457e91830d9a0db48c941918a361ac40c84379800e0cf48e8832704ce0de41b983af0876267462c443b84ce001c382863116661bdc19e832723a202e435f8379075e0dcc15c86c514ea2ecc486890f0e864d6c413944c875f3a045584379867a0c9c1d7851b087610fc5d9837901b231243e59182887f146c1bc89e68877001c36b835316690ebe19e832704ce0ebc53f8c6b210d0ebe003833d23a20c9c13386d706a629d45d0854d14ed0cf60038b330e0a18c437b86e5057246f20c8c6c50db6540440886372532256434f412f946e2cf4516412b8d8a122c2a68a7880bf15342a582c2800f099c19e80b9064e0aa41d78007146e516c57e40078876001c519945b1b79001e28c86c50322516c489888915e6221424a933925a2533c2a687cb0f9a1f3c57886b10d6a1ae4a3592730f324ad48f891390baa1be408883b70c72196ca5e80f9087e1f7c097812b00be001a0c8ca2d0a9a064221dc97728b626521d7c3af0876125c6de837320125b1224bc4e315664eb4489443ba84a279a1d7c3af087629d46de443b89c6519448943af91e60dcc3628519166a19044658982867b099c24b833d05524b5462787070a52105478a90f70e360ebc5308e1c875f263c4d1899b100657dc4cc433d892e099c19e8b2b165228cc56185d90a425a2c574433d892e1384133833d158a28841878ab6867b0e2c4bc8b1d165a28dc8c584890a9a45d4152851b14a61f2c27284eb1d2e02dc939843b1ac60cf437c8b21075e1efa4bcc979134b1b5458d4979892a17645708a2d0a9a57a2270c99f131e268c4d0899b0d8a436224bc26712f2138415492d5189e)) (q (ReplayFast.packedGroup 6 0x333c39c400580062ce4368813b0a4e12ec194832b000a173c2e283051f4a349c1338d431af607b439c400586560ca40018b390a4e00141bb828706fa34e4aa681590826135a1bec00316720ca4195800509560dda143cb3906fa1ce46b78e7b050d0df62228d3886ef14f429d85512ad21bcc39c870b199a0c8e0ac8180800715cc09d85270976000c19192f72d7e1bd429d9297263d0c8e0018323065615f48de4323800615f419181cd23790c8e368813b064600140038d44800b048c25d852702760012113c227211e426432e909a844f089c3338661213d089e30c9090838b4584332866b22dd01ae331866d22cd000e12d8631000e048c09d85270976094c00196bf06ee458a001c631024604ec293814709761bb40018005a52e505a001c253046616d41788d331ac2351ca9d8d9104c618141be85c51a7e077c0e287110e9e1d4c67487470eb21c7ca9b819d044e33746c08003000a458c1f2806a86fb364427f93db1b1a07b45a54377a52e14ecb5686f0824704ec09143759032288a19ac3350482091c78043359d660914761431193ca20344e442b9a0f63ef4ab68674856f3bd40f88da8856355b43e0428d9fee41b40ef81e503ce3ebc6fa8211220d0a1e37696be84fb456c55940078162001a13dd2bd2659065e2fc8e7f13fa383c50d41918a7e14ec2e1935a81434d6ca5c409d8a9a32d2033c5270ea2530496f96be800f0a1c0038067032e0274050819121e21c1ca2e82b1056e023c6438df6832302845958ab1259a516c62c40a1815656fc0598971165625bc79f92cd283a4e6444a8c59196604641a986cd1956532465f409d832e019c0039093013a02842a890f125aa313cadf87070552517415882b709de13d427b8405011e500c5ef85dc81430e2c2e4409d800e109c1438067032e0274055800721260284966941d01661b140c8829304f610fc15b83530c7e510441088230f8e1c9c3b0827d0a42001c646906b176e27bc8bd813284fb18fc149887310e219045238f3f23f602dc2e980e9286a09f213dc2b90a4213820c8c8f501120fa2050c09d000e424c51980a115d20df436282930c7e1ff4a208b0f10421f1c0c8843f056e28cc29091912d9e2c8c8359501191a352c292865305be0f6418890528323148497640a1813a28cc1d28521000e424c8da409d800e424cadf80a1259a50749cc889527c64c6494a86c506a60a4c05b809d056e18fca20882110461f1c3b0843504f6123445895eb20c90286adf80a115d20df43fe8b19161e1234a28828d158502860558007032210fcadf83531132226c57496c70ffa02849304191ab7e2be40c88ae8813b176419a88f501121cec5f9809d06da1434982433583220dc4146848d1889065e0558067000e424c1ba941d0166065c21d833511da25cc4ba8cb50d9a0ddc79f854d091611546b18cc10a1e532408e8cc6866b0dd4a0e80072126019c0cb843b01664b340558335086110ee04484e488630c3c43d855710f22a8c53f8f3f0a9a11547518aa707ce0474a64433580ce12541ba889527c64c6414980b700be30da0cbc1110aae0e2c362819711da1b5460b943710424ad419a885722b50cd62ab838b0daa23b40889319220a0b0a0cbd2cd066a022444a873b032e10fc4c380b714a6217219ac6c50a324b340038293086210ec21f82b706a611aca20854d104220943e392991896461c19a8a76887712541b8828c88631b1428c939926320d4c02f846a87d31cec4c3437580ce0a1c003909303720dd45768b2d2cfe125444f9187285e28dc24b8b2686eb155c003909307160dd44d2843b15ee10fc1a983e9086228921f4c6c52882209494c918707d110ee24a86c50a322cbc02f843b087e0d4c6b1443b892a1b142ec946a86eb155c003909307160dd44d243e98d8a14645128a2d0a9a11aa1bac375074b0e2421f43758a321764a499304866b5914646813385be414a033c133050e001c8498375074a0cd450d95bf0e0e0aa4a2e806713150e9609980072126214442a8a1d114a1c1c154945d00ce263219ac28702660dd4059941d259a02ac003833521e24b5415b850d09c20fa219ac6c51092211c4eb89e3140e3cfc1bb9283016e2084aec876d141e033c9309483131104ce2ab80ab000e424c1c583a5259a507426680b3066a214442a89db1c9a282c79f863f104a122494c8133285e033cb008802866b0e941c580072126155c26692cd050e146419a8f9307d210fa19ac6c50a320e941c580072126155c266941d259a18fc21d833509c210fc1a99441104a4a64a66945b13bd13862ec968a88771b1428c81110716155c2668175259a4db498c835300be52748ee848913bd0e9614380072126268c4d089930a324a244129299299a266a1bac0072126268c4cf89a113261c1c1ba835307490a1e003909308760a1c27085710a86332487895bf0e0e51741588ab3168632822a1ca0d050d13862718c2d12a632d2143c43b050e001c84989db143e18fc9448823104a1ffc94c84e1143a43c4627870728ba09fc15882b708da176c33844e1800e424c50f89db29aa263459784e088770a1c0039093030606e42ad85d70d8a150c21d86332c2a29ba319c6330bad10ee14380072126060c0dc855b0bae150c3628639087658545364639850e001c84981830372156c2eb85430d8a) (q (ReplayFast.packedGroup 6 0x11c960884d1e0e0dd402392c12ce6452c23682c9016e001c42695870aa600442c384bd00460ecc00f80190ac61ba49ff8715273204dc9fe83530702142c19586c3275e03248094375ace6161c00f808904620dd4003842708250dd6b398007080a0dd43854427851e4dd42c5802305b1104e49b892b12421b141b8851900be4ada202d67304b24abc37b43e9926e24ac02f876886eb1a5c34084628237495408d431d808e4c8424c914a852b1acc4b8428787da3822133cebb04763b9a0e1cf09029b3c6416f8f24828b017c2af40c9a5ce1c8203ec35505a20e443bc877f0ee64a640e1855c80f70a54143807d06ea048403d8a5f025a05344e5811104ce20b45e9407b850e01f41ba8121052a0534133807b028a18844bd9679019101ee1f48375050e01f40928121052a0c741749621080a1c1403d8ec8880b099c14a814d12f6138c52e431d8d8a099c28c828700fa04840888295063a2edc21393d087d30a543b8837b01910dd6143807d06ea397c1d2c8010b6213721bac28700fa06040bb91ed1a424d6214ac295050e01f41ba8a2325f2048459c8adb0d7a4c540a28b2f29650dd614a814d13220a1c03e826706ea2b3c1308ada86eb0a5456d828700fa149456682670a360a540a6899106ea594c3e687cf0f321f1c95a9231176e2b2c35891f12272044456883b7297a04a41d28ad3137a1b3c1278d24874b15348eb4375852a05344c8826709162b42130c51b00c61244ae287cf0f8e1e4c95a8c47176d05360a6814504c20a5498a8ada829b0a54130887f050e01f40a691511445053614a826115b6099c14a8261029a0a1c03e86c500d22b643958ad1159e2ed4a67426184ce0984ab88bd284c3588414a826704c20dd42a68a5484c305340c0828700fa4be40a68177167250520a6c14d080a0a1c03e812104ce104c13083a50862293a1d2ca5f04ce01bc43383270e7201a42ec8a5c84c30a1c03e83a50242104c42d93e90026053420283e91e4e38ac78d8a5f00de0e7452682291dea09847714431a8ca297a209c14d080a104a0a6c405050e01f4090829504ce288c28d84310aba1f2c3e79273256a099c14a828700fa0484511851b02220532218c29504ce15345684405852a0dccac743a5852a21fc1b983a487d30a5420283e906e621fa1f4c0b7050e01f408e8125052a099c1b983e8884f0a54a1d8a22880b02dc143807d023a04940908267074a101442d8a4d018a295c5c98a54880b1014209c1112552099a202c28700fa049408e80b7052a099c1f4c881159203145698b9315a10e96143807d0242044414a826710b24aa443f4295852a10140a283e9074a4c5452f440587d20a1c03e826726324b344bd8a4f0d9a2934a1b88252532588c52a43e9880a4b3420983e904ce146ca2d89bb171e0dc42138ba32b8a1f2c939930d175d109e143807d09761494a2784270f9649cca8d86fb0dfa2e9c361863707b2419a213c2672c762e92209d45b11791016af0814506b6099c4e5834b17ae2f4a1f4d45b11750f5e28c95a2874b0a1c98c807c8727042c692437d86961e32143c267050e2bec0a243778d8a4baa18fc50f0a9613b42ae42f5a56a3982143c2f5063e4b341438ada863f0c7c39b8266863f099c8c787cb24e62e3ca1b86c5175d0bd6aa28266850f1b14451826787ae2f941438267052a271a133c26705ea296c18f92cd15ae58543628be4863f2eac17a945b14b50bd606e881b2cba2b5a143cad701222f3a133c145262a2f920e1c531068d062ea69816b82d6062a0c3c47f0a36591c9b740cb88fe0d940c3852f12be139c4e240c7a89e45ac8e04085818e4fa203ec07d07ae2f7203ec21b15aa01f414a880280fb01f452c821b15aa02140a292cd28b62ea2042c08506ae2e62042c07d14b202143bf929923060b0a042c34b07262e6203ec21b15aa4f8c9cc80b706a6070c0a280cb1006099c5e1807d17aa11fc042839103860d2c0a240858ef21dfc3d192992a5d01f629680cb1006086c56a813727324f8c46888cf27be03345cc926102ca058c03e808505fa1ce4162955726862ea2133c1c3028a032c401821b15aa4e641a995c50fae1e045cc882f0729032e10d8ad527c602dc46888cf12ce032c5e182c300be25845ea41c384362b549cc8353026e4b3444a8ba9269a0b4441088230eda1ea41338bc3050e1ce40e182f4850f02e48db4267919e234410d8ad5052a200c44a93e308a646bc5ea421b80be4f9a035c27f00d6071208dd13702363f7c11f8f84823708ec123904e80b301641854003965e046c1ed84bb0a4e04ec94b86d10b0616042bf857d04ce51dc97c8003049e301c6a2831e80070a1c133811b07b615fc2c0857d0b0651dc62184bb0a4e04ec94b80031302086c31882c4850f15fc001811b0976149c09d929707b6099c2c0857d0b0651dc97c85550d2e107470084d3070a3e946b68d2705ce33b2133c2670006096448442678976149c09d811b252e5ab410dc53b0de5048e70e81e1200d046e2939258800b34cc6c681ef19b9000e368857f0afa048c09d85270976000c59c800504ce0c8414392970b86142c10d83e3156a160c2c0852709761f0473d96bf09ae1bac08d92c8850f04ec25d852704ce0acc2a88d23199e1ce410d82190bce17a403f8bc1096a3614597870a84cf1b442e781cd198a) (ReplayFast.packedGroup 6 0x1b4007915100d200ac8e788a518522b045629307157d01b6adf801100f200ac007806d2cae2b0a03cc02b00da56fcabf406d8d8e228c008802b000e01ec00791512cae0dac560403d807a3f5411d9046807b091c11f8f80805700ac0368caf00da0774003807b007a06bc7d1406d800e0d3c03d4045a2123ec40f78df68057001c01581dd008a02640348aa90459011601581dd000e336400882b1001e35ac03680790ec500ae158832900d2077400394e9037200ac48481d48057001c03d81dd29d201a40dc90a1202223040f381dd0562001ca74807b118235540dc8329028e40443ea81e329f202040ac95431ee639ec73782e11c7a3e3c16e802b0b52011404983ad1f0e488c35581050d82130c08b42b183ba001c01e82b100d20ea437680070a6e1fdc17b824e85c3195c7c542b1800e0ac403d42c9800e18ec03d42959e820d0478b426d802221a48c64261800e01ec12ecf371d9208ec77842359d3642c4172910a825307fc7d0410d934a2cb200fc10d003e04a423a847f196104a61e0810dabc6043423e8481140d0436af18a0301a31254652401f997a19342458ca6803b18c403d400f803a007c49982350d62007c00e800f0a321b145db880724e650dc471401d801e00741a581a5034e4c541ad88eb179a0e4429887790ee649cc1a483470dfa23ec17082711ed9007600e858d034a15ec0d59315113e21e498c86c11a4900761ac800f003a21f40d481a507220e541a6827f0043529c03d401d801e007c2ab834b2b69005e0a18324801f007c094810d04ba0984007888d070a005c0378932802f238c44681a9034a00740d381ab002e20ec06880bb04da390416d8e4a801f0084a0e800f142a09ac00f8703126624b49868821052a4f8c9e995c92a310a56a0e801f04d620ec00b88631f4e516c29183f511fe24640a195c9120e470a094c10d04ba0984094827f052a48fc44f4295821a09fc9ca829510f2024443542958b1a06942bd81ab1a4a397c09086c082530694010800f035650740ba826b142a04a48a290c1052a14dcb4e939906561a5c90d412984d60b2413f91e12632148c010800f283a28540ba8551003e06942bd81ab02521dbc373853725360ccc9b385f307fe4c7a094d1e12632162400e8439093211648e18129028620dc430879112050b2600f858d05e20a5498c8333178d0a560108175003e5a64860426b81e604046cb4261803e0d6c1b888e284bb007c494825d06ca23d212ec01f1252043413f834b071e1de4939930d12dd043608681a9034a06e400f8929069609ac376825d04c201ec14188f484c306a40d2826084d706a40d283a320fa01ec130d4a7016225ac15388468377220c2b3410d834a06a40dc810d02fe06ec11a425d834a06ac82a8f8b05c641ea11ac1a50356349210cc5890af6465a086c1a5035206e410c86ed021908660d281ab1cf906ee010800f03021bb450a41b984ba1f0403d401f837206a40d281bb04fe0e741cc801e8377001c03d81a9034a1f041d181a503560e6c11841b9800e01ec0d481a503560d3c0dc81bb04323e6411e902b11ee0e7c118c6ed0a6d08660dd800700f60d3c1a090dd073e446a0ddc00700f60d3c0d481ab203a0e7c47b41b9800e01ec1a781a9034a06ac3e081b920323de4171902f0dda0e9a0dcc1a9034a06e41a094f3046a3eca0dcc1a503561f9a055c0ab00f504de00892d509ee313c00393bd2c81032636683f681131dec95a877924e65a6c998407d8fea47fc12740478022473c29585670aca56fcac580ad01fe040499581632bfa140a011c2212a92086200fc00700f63ec4646823b2041006638295888023011c0088069037500462bc8011008e001c0df80190046007cab9807b0b0e18d431d4047808e06e406483b129c601f44329621111d011e03e81370a3206e406483b129c6011c118886528b624040a19651107a0984044891d2d160c3c29285d31a8224ba118c00708ca59ca09bc1b901920ec4a718137046221cc46c892a826f03241d894e300fa04dc4399621113504de0dc807d026e52aa118c0c90762148c29995ae83734c5403ec0c9076201f44b885232b5e04dc49b94e30a6621ec5a088a080fb032402385530762008c2c7801f29c621ec28d81b9126e0d2c5a0807d114224540a1965106b6499c42a94450d8612440638948837303241d894e310f6146c1188915259a22841b9924f24d21f2c412856103721bf2118c0c90762538ca2d887a837311b431b8462826f0aa4064c0c9008e04dc11881b9093e204a0dcc137019206e2118c231019209ac450888f112e4b7444d426b8192086c14a4231826e06ee0039672826f011c00883b50b0e008c1d9801f0af2006409b800700f601a413595730c6a02e40dd94fd0f8104de0238587003e04dc25192c1011208c41f482c90cee1a045bb831d816201ea164c0b11de2089403d41378b0e15e4421870b232e0044011801f003202c403d957321f503262328183019221544018513026e4c3441087c706ed04de1ad836d107220f2064d673000e011c2c3858106ea0c74960813704fe095416484050112193c209897510ee25544a083570d8a03248724413876258444b4895728422522202c0070b165a742959523273214cc8e58381065623f2164c937124e24844979307123904deb39800706ea)))) (q (q (ReplayFast.packedGroup 6 0x1ea003c00700f515c611992e28ad308cc896456184662fc22afc233166115761198c9287230e4403d455b918601ea2acc9b900f5150e4ae807a8a67253403d452f84661fa2281c233121113be11985b089db08ccab6429784660a5a0a9c23302a513a6119956e89cb08cc90244e1846648ca266c2330e31130e1199640897b4a1403d44b584665612255c2331779128e1198b9a893b08cc3864497a21e01ea247c23323cd11be119967088d708cca8544658466538217bc23305ed118e1198d9c86230c4403d4453846647da223c2332705111611991e4836308cc0d844418466436a21fc23326650f46119917c86eb08cc8f443678466478a162c233233901fe03f807a857f18ac03d42bb846645fa12dc25b00f506ce0d9807a837f08cc0df425184a201ea12ac25500f5096612c807a84a7094c03d40b3816601ea125c24b00f50936126807a857308cc16242b5857601ea154c2b500f506d60da807a845318bc03d4113846608a2054c0a900f504363a08bb8808f011c58440a1814201ea062c6c5029102c60628c26805701b41fa802b13e6212c50f95bd10421f1c058828b173a200a058c9f32b7a209492688230f5220843b687c706b6212c4c5852125222684a0e82e1006e520c1bb89131006050c8f0811d238611b41ba8a0914220e044ec814307a21142023c0b5268100ae1fa806d00563214058807b02262cb41b38cb5239e32844b98351008e331c1458d69021a2aca023c54f07721cbc559969d008e11b4250811119824cb49a48440822732d48e78ca112e602c4a38808500f607546608cc728060d447f6402b80de00ac05a8113016251c4135807b057202141548c7d0eb6431454542b9834a06a410c87c0855302c403d826b283a51c405391cf001e02141a8822905521aec15f82b9291244d215fd0db064d0aa664c82c3184a0afc65c411380de473c5888b0916361b140898b25202a30fa089c6c51636473c0898b10829311bc1dc854f09721cd422087970f364c043da8149265900ae03791cf29ba00ac154940316220fe458d402ba4be15ac27b802a85535374592896503aa15aa09bc34702c901b61fa806d000e01ecadf870728ba04dc50f8ab31942018c5a18dbb2b723ee48788bc50412097209bc3f500da4b5427b814f2b7e04dc82e414f800e590209bc3f50d8a5854627846d25aa1434383945d055256fc036800f026e268451a8b2d164a2c4436286bb022a053c2748b1b20be1ecc5df43f599620fd41c58de28877001c57a807a87eb320498a8cc8875308ccab6900a821b04445e640b5821a4e641a993e3051202d4642892d263231f428986bb18061c2c049941d2d3a1b1498689f30222047c08c846d103e0ed48d98c77201e132a05ad3e3000e008c05a410d85122c24086870716510436144855702190d16007810485174be4a7183f52cdd0a261a2828b165a2bac1b2838b070a0d2c91f90dd05120cac562434585162bac48986cd26fa50dc1a5834485170e2c9cc83810716024c9f193990aaa003c385941d0a56047c08c8095076a00947f3805524520cac18482cd05160ea41a58d4c8127003c049443988ea32ac273895e82fb05f40124435869a26fa1d2d6ab19e50e6e66a809903710c9e376832685e701ec295855103025074ac5854105e604ec0b18047005e4f3a193c1b9217a08aa179c383086a02e6a0e836e8053081c107820d03ea077405c8327074a08cc40091e30986073c1cd84391e5e1dc42618dab087641c47f5802900860bcc7c187848877130c79580290f0a1d3476882650f0510e682a90b9217637c47f890bf005209944698784874b081c05c83270466478c11983a5087208dc12290db29c245fc115901b05be413221cc233087253848bf822b2d0910e611983a4839f08cc0e74435a9e208bca794431847e4032213c00729d1104e27985070a0a2d52202c74d0fb50cd619a8f311d72090c77b40118022185a1fbc0112c590216008808487eb004422343e9802217520c8c01103210f0600886e08143004405042ef80220bba1dac01129910ece008849c876300445f543a98022393a1d3c0111e8d0e860088f3e833700440cd4391802217ba1c4c01117dd0dd6008894e818b004406243598022316a1abc01110d10d2600894a28187004406143478022140a1a0c0112c090cb60089476864b00444434311802235da170c011130d0ac60088b3a845b0044b00413f802204fa102c01127d1075600893bc836f00449fc41af802215a208bc01126b50416008926081eb00448dc407f8022465203cc0110b210096008802480db001c3838c1f189e01ec0568101036e44b2015c0f52385008e011801100560cb415e83a100fe586410293f30711008e015832d057a01fc1028007004658640e580698022029c930402b800e02b40db95bf001e4544034802b170e2e2c18880690056001c03d832916b6312ca524069802201b40079151005656fc03488f12c7a2d5c9778b5880d356fc03c800f22a201a4015800700f604145c28b8316da4fbc5a6848f1edd0416adf802b00d20e2c50b95bf0056003c8a893d500f204145b78b470a9618fc1bd86c5293a12245b44105ab7e00ac03c81831b9e1aec2a5855880f301b4007915100d200ac03c809315822b145618ab90a961aec4788abc81270044b2b40798022) (ReplayFast.packedGroup 6 0xaf615e80390ece001a15ec5d9073a001c15e836719ad0af621382bd000e176c00d800d1c35176e003842703e60e7c1ce831b05b215dc25545d9800e1f742ba84aa8bab25b41fa8b79091a26ca2dccee91e5a08ec75f45a79f9e091c8af45879d7e3d341238f2c8a2b14547b4457996ca15e411f82471efd15e6821823b1fa114d66df823f1b9512e600f959a84e7412c899823b1fb500f601e8272893b26bc048898e891f289c384800726122f242b5848f093a1a3cb31449dab2612e40c0448f8e1214bc00340a3891e127405181128a63183c1fc45158a2a08fc11d8fc28a2b3dec12390348a1b00bc01b81608987127437944b9806e1eec70d41878c8a061a086c37b0219125e0f78d30821b509c3e594d70a620432219cf371ec2091c76440a5814a52bc0dc43a985060d3411283a8846f0e94a4482368763060401b8462865b10cc25d8525137a0acc36783b1065a3502228c54d1089052e0a583948383070429a441389fe104a227c2a90af102be0f380ae887f54240dc40298052001a0fcc1f90b4d0fee0d3858687f33e7c00343df8606519a0d5c1ab0d5601e21eac1e71d190eee66a849683171edc3ce83b920a103060608645031505ae32583de81d305ac38192f32a464b6c07483bb14562a44586811586b604541a58bcc87771c0ca6e816b0e06548c1dd92db01d24bcc1ea8dd7145a43dc5189157093e28bc6568a2487ab1c0c97983bb00c653740b592db01d2548c1ea801d07f20d3470243f9887e00721ead0f70dee1ac47a48b170d8a3fd21dec1170de505ae5a0870325e64b6c0749523077a34bc0b543bd8aae2a3a0b5c70329ba1c0c97995230aae43dc0b590b5155905ae381952307760fe45518a9b0d8a02f40b58a6687771c0c97992db01d2155c1dd899913ee024450043bb8e064b6c1dd94dd10050eee38192db07760ef451c872f14150ef638183bb25b603a44cd933b13450eee96d80e92a46155c4d641958a823f7409d90d302c60594017808b0612485a0b9c00f02ea52443dd83a082e31c0c074414980c61c92074c149283a00dc92f84f7238615c4286817301d2007437b86b126e50526a0e803724be13dc8e18571016e4c84a9190d10ad611b42868d2f29ba04440ca81710776282c4c68a13109e214c1dc81490e6620a462b93f10d4e1f620b8d3211a5e5374a91925f09ee470c05b81950972507401b85710ad611b428681110cb2323c5008943128e32542a7842b02e10eee1dd910d15450eee99687b10f4617845538063183506564018aad19360b0c5f38cba82e7001c38488cd098503a699080c501d2319c638870326824b04a6e8a8d18f2145463f40e982e61b14062941d006e4c840ba870326a24d0496094dd09ee14342ea8a87058631cc63091c3032a018c1e9842b016e15c41a9844f003a1e9c3d687a90f261ca441183fb01d21c042e98b6a82e7144c25c80c5283a00dc08893210cb216e462e891b122e153c3819351258215ac27b8c5f08da470c21580b70ae205c600e86f70d62525c9f894470f620ef41dd87a3280a4c74228817102e60f5432187130fe618922dcc7032a461b14062941d006e0444990817524be15ac69784f708da470c0ca857106a6176463485d7265a16e45c0801d0f622d7c2e992730552512a2ecc17524be13dc0ca8353283a044445a87bd17f5031699089eb13ea27a428e870326824b04a6e897f13da031440145d798be018c542423799e6175c11b823f1ab5175e6a682391ae105ae1bd864502d61bfa2eac8df18c117261b7809c8b630fb41f98ddb0476371a2c8cf750b223ddc123901e8b2308ec11f8faa8b1f248c77e8e3101be36c21efc3df0b1b179c9ed458b9b4236940ef8d9e8b0f025402980248b03334c668854888af115c309453581a609bc13c8eee896f3e9468243ab86e2273a171c3ab05c510ee17f9188852b0a54778438b92c60e2c0f78f88886310143a243ab87563f141728f9a87570bb453542e39d1639dc1718eaa871707c44b143299aea122c1d54289851227c424683f48513122c24489f284fb0fd4a3a8c6e844f37ec10f41c58a364dc2087c10f004905a609284bb045a0e8402a83a6816b0c744d3409d813a02d48428237206902d61228430813b4454811823920dd01be1ab819280d7089c0358669038901b60378aa100da28d4ab883f480df155c82e806d80da21d4a0e82e1013a0e02036c00700da244c1b6834f0ee101b69668a3500de2a2c036855704f901be559838b016a01bc4c540b5830602d482e412da83a050c8e1811d024a02548e38055004902760b48023025a027451a4169804601b40158a8b01ba2acc0b4936722220d4c91f416980da008c545802b146a59e4537412d80464b345459315156502d653789531541027604e80b516820a2205ac02327ce1534550409d8716008c2ab827d025a4f9c9d2809c808f42f47cf402382d202d46958047065256fc011806d11f2514425b8e7f1e390bde03e82f7049d05a621d8047808e0fd40b48289161205d49b6931906a631f4642854b10650a269f3854d18dd011e0b485570fde011a0b4c5810512060c68a853480d305a40344581aa4656d41a5832798de1b54642423384660c9a179c23305e515fe1198bc4845708cc11543e984665ac203dc3e900f515f68de807a87830f0403d45799fc2)) (q (ReplayFast.packedGroup 6 0x5a742a88131034a00e4145807302aa041405c8109052204bea4081a3025d0a460d28011051604449cc80690a564d44011855705320cac94a829105450a6601c939900d214ac9a880230aae483414c807d054741bc82b82df211102e609881a5015601a40088073020a046414588ad007223849cc852b26a2008cb4e8551001a52245228109084612c405c833125be1bd429f8059280e244489890828173004419580b880e70694295818129124a1c039854326b10a66151836a826302ac008852b26a25a7400780b305320cc40398181020a0424008818102aa0444007828b273201a42959351004615442ab81310522353c8378f8d0a160b6c1ef905685230a9c1488803055a4f0c04889d2855b266c4ca9473134504c60c0811100220cc4007828b273214ac9a880230aae02e41568b0b02622c02156c32d055a31e2196c09110390a66007939900d2004429593510046155c195832d05460dac5b3829901222aea1b5c2a7093a26da196c13b2d3a14ac2a88d4f20de3e3417382db1d0a415c08283030212142a039c0b302fe502c07a406980e601a412c4329a2320ca47e282df1f350ca617482db219901cea91969d00e6472a02dc00f023e046445681050212016a17cce0d0f92382a039c0110a564d441958213001e01ccb4c82cb2c1a0be4055940b035d0be6b4e807300220cac1099699166e085410381fb03ba14ac9a880232a46035c1c382cb08b202e41ad82f900fa15440bf824d0a921b9c1948cdf21920b7c88a4329865238248a390031f8240cc218861e8653196c88b914f05be432a17ccd791afe196c6be4161ad3a015422d943c80e70044007820704260cac29593512d3a01cc993811f02c202ac084810482c34c9c27c93e3023e548c2a884a30dce2a4a039c011001e07ec109852b280e01a405580b3035d01a6295935105950046007807302c2046408f8025002214ac9a88069059602aa039c52b001e00440b080692a465a7403991ca85a3118c11b8a9285470a8c152800c826704cc830401182c223e400880ab0132598a0b0c52b0aa20604afc940102c214342fc4289834a06a40dc42498a5615440ac802f0c0a0602084c01507c245ac25840c5870e0fa42e440b9ad3a1284006852b2b9257b4a01849f0aae008c08480b901890426a05838706de044494a81090262319c63f8c3907720b4486341318d8a0244a3c8b048213317463887fd17f50316b4e849f0046155c0c08119023e1284006800f2b9257b401280ab053e0314580836b186102e6295800f2b9257b4a91817f1896502c07a8039016639c485e86ed045602e2062c0c501224352062c62318ce31fca0f83b90a222bbc2a7879b0f421ed43af84c905da0bac12440b9870602e428a400d801a200c41d828b021100361f58557018a0032060c37b0181042600680190212516c4ee40c5818a27c2006c83b02620034312828b100504c64f589f313ea20ec09885570aa24204a0e8341006e0d4c14489e92b9251744f682f92bb6189405b8803074212ec95580ab012e02641e8859084f709ec4014289907627d4098855721020d041a9872d13e5003641d89eb001a155c17c969d210227b424c80c2801b27d436289f1051200342a6851906d904264f5862b265200344f8810913da11c41d5410993ea18ac99489f10a3227ac2a6800d132e04ec362883b2b320ca419681088c5727d4315861500190eae4fa85190d8a15341b6d599132d0be62ab82f913e60316062908085f3155c4f590810286470c1d589fb13e904c64f88019026200344cb9069166904c636289dd02624d341b6873105f22082315c019132e18544f88d67166918964fa88c513b90fae4f8854b13e220ec9f3899706820e04006c00d02ea27c441d81430756273c0c98f6b076a27b48cc89ea801b006c8d38353001a05d44f8818113d620ec1d08111139e46644f683b5023a200c4fa907907d5164619986e90b21120e0c0949b01e909de13b8401090626ca310c7030ded186601c857088032dbc2008b688c2b05c42ab86148a6b371429a82470476378230ac0e9210117be2f7914c89471bd41b783830dca08ac28a444183d23aba213cfb50d2e3efa139c9d104e50e6687e955a86e73f647b881e91b99053e7708b62828308c425140db81b6353205acc3b05220a9c05a40db9a920b6c68e4029887e185430481b88033036c4bf814112ee18840a7870506e600640148569073225f4297903680331c1400c8427059314bc130414f80da053c0a08977131a14641b9930d104a4a64a668982829f05044d640db828225dc31080db131203a4036829d086905060a089890c3225fc96a84f7029d050606d897f073e188406d897f10560d042768141283a0b2401484270882006437b806d04621bbc4c140db931a18841a680db12f918864c68007262a25fa30cc98901d244449b4898c8c2f012401246058a8217e602580f4834712fc25d9480834302ac012419f833e06840d18fe48bdf1fdc0858536805300a421345e1884255e438e83dd040917766e4823b1bbd176e17f955e8bb35224ae9439f845e0bdc117948904c10e761fd822085ef08c4b318006857b007c2dc423184620e7c1ce8007057a05fc31d86ed0fed08c61cf839d000e1c1415e82f7046218ea17bc2f703010e76276800686cf38646ff823f1bbd) (q (ReplayFast.packedGroup 6 0xabe0498379010a03a46504183810a060c1539315069626fc1578b128307021498a8a0081970d2c7964093810a4c54049838316260d2c50c84788127021498a8a99010a4c5404989452a8a0a2c64d40938126021498a8b128127021498a8183283a4f8c007803702320ed41b680930196303a1c0c00707010e1e1478c0c857f001c07482be87072d0404242af810a05d415382af1882050c0c98c0f016e4a244118727191e12340754085800e02141bc8c6718ba15343b48bf8810b001c0428aff00222a04b108c66810b001c0088a8118ce02140b8891906820d4ca0e930d28b6208461787c702862e748e18c61012a08b48f080cf096102160038011150224640428c6718c24cec62e40939626024c500437f801e0dee9f193df283a03340824379800e318c49e837913fa0dec5878175063a029c05683571f2e0ea4605437b800e0de44fe8c632c12327a1bccc9f000e0de463195bd104a49341bd8b0f2336302a1bdc00718c64c6464b93d526fd0de60038c63152a0d6c1bc8b0f02ea0d2c9378bcc86f3001c5a08c6286e302cc0d0436f8ef24b12165c00705950db60038c95262a317a1b5c4f908250d66342868706b1076617f921503b10d668918e0507de44aa0cdc1750335043e07a810e818b001c062848b22010cbe003832e840b1494102425d8d1a0972196c34b21b909860ba818108c200dc1d041cf800e0dfa0aac83f2d41001e00381550a5e0554130800702aa073a17bd125208208ec7e742f385e640f411d8fcc85e7091c11f8f7c80af0f8c28580570ba102be07180ae85cb123c30a42e39f7644a48978c211c050b4608295fa859331a44f58b0118ba4d8454142bf802201b2000c59500010af62298250843347e452282192381076e007807883770afc0cb839f0c520b2c3079663057d065e30782bf016204042ec40b18c1a182c05881bb2912065a0ddc17f0375065e0cb80b10b0a15d48f08650832f182c30680b10b0a477c0dd40b18c1a0afc304860f0c5215d4058940d09560af415f85750956183cae982bf016215d42558589032e05dc0bf83590bc216148ef81db042a026a0edc629073e0b1a0cbc629057e18340588575095616240ed96cf015a182c05382c9073e183c4418181240255ac07e85e1083e201437894ef058d02c6a4485890c521824305860d0aea0afc30782d11c2e16e405880ad032d02c624280b1032d0b462a88553095a12142558d28859313fc70b916a85773f4c895823b208909de13b8401135e12445bc42ad9caa3922000c5bb0002178a0dfc039037e15d41159662840b081408e8013287d0a8e276863a85335a3c73842918a82028a137c52729360d1a0f4c1e903c634b41378dbe825f389c0978e2481730e2c05c4287891a122c1fa425f805e025430b424981fa0ae211bc429245d08ce119917322e2197c84e4233a2ee428c32d8669214908c69df8822843313d4a09411b823600420e8c0ab045a120a08dc007023612ac0aa82c882370e7c2ba800702aa5374115811a83473f246d84195832a381c1f9913a832b0fbc14341878d7a1afc03c416182c219ac1bc4161a24a19a4839415585ee026411880070a620cd401c83f90aea06fa098c55317c504be12f8e228213078c48240db8c060f52062cfe918d902fe05f8186818738cc71b865b1c6902e66f98de51b8502d61ad83711801027600a943d02f501fe10982b880e70ed41d04069a1f23a5417290aa80b70dc4602404782f210dc3b7401180220c742958011239e57b405393512a46024cb4e84a10aa203fc056810100b60ac40b1817f00d2011c37382c5073613a483b80c4808f11ac37a8047037101a637494af0a9208bc11b405b84320a22008c05b08de016c03495230aa201cc0c0811f002201fc1d881b880ff1ba41684011802201cc0c08155023e016c034852b05761194274846b037e08ac19586e30ae61b4c233816127c60dbc1c1809c80e705fc0ba807306de3f740bb81790516016c03480110a56548c1988c4b2816009401c823305c501ce02d8069002214ac9a8832b052e5ae40bf82f280b7003c05c805b01860e1202dc07302fe016c12d969d0a564d44007811f00d202ac08c80250212548c37692f92c9200440aa88ad0dd2008c2a895c9084652bc2a484bf00fe0e442da85c506620bc406d80b52262003206dc4fb0b02354c68e8d5f1a6e16740e44073817202ac2958551030206540598177291a003c012405b817201a42958551051202cc02d8181032a523407a405b80e6004403480b3017202ac295935100460eec02d96990705016eb4e8289020a042408c8ea902aa0a2c295855106560c2418284770a16016caf585fd01b501ce008806901660a2414580b9015614ac9a8969d11c201cc5228119115a05540828109025e108c37a80c316a102e6008939901720dbc195813b001e02ac29593512d3a1544098831104924cac08f8119020a042428584bf00fe07445c84131a73202e41b78131034606040bb941526b1068e008832b001e0a2c098806900fa349485e857c826302e40079399015601a429593512d3a00e40398105021204c401c8011241a0cac1b74131ad3a14ac9a880110232003c14588ad00722384522842302aa4e6403480230aa204bc37a836f0a7e01648569406825f154409740b9815601a4008852b26a2) (ReplayFast.packedGroup 6 0x115c96782b90d0209348f082771bfa3d9c46444df807605f2262c2772255115e0be822b055110d66e88dff1c0633843f08405049a37621dfc59304aa093417183bf1ef10fde16080ac871f37447018dfd1e1a366214bc6931e6d0a066d58da705be36e2131c4410c8a12c2021c0430b76078c352408f815a0fdc41f800d1dee3ae40478eed09be36ac78580270d160a5c1298ee505023cbc2cb93b70e8a1d2c3a687c30f8a3ea476892a51e66198c1318d351d6a467a140c0ad07ee3bdc006808f1b563c2c345829704a63b9405984df107e3ae49d48f2b033a1d14a7b8d591e661014768408f815a0fdc77b8d01001a023c34282811c5a038c6c78f2c85031a1401782812b29023e1c780ad086a00440478359023622721c7c0ad086a3cac41f8eb91e5e165c1fb8ef7071e0f942a480ab0f1606743a587c51a6a3ccc22b86ed0989115e33b8d031a0202b42ea84570dd20c5a2eacf2d27ba17522a4c3f70abe055221acf2f005e20fc75c83f71dee003473d88d71fc60f942068ee51e5a2eec46a80e31da238b40d3828b2b2902b621a831d02aa02b41178334815b0c7405696ba82ab0554ae945298b3210f43c486728a1b40940c48e4689bf20fc26f8d591ca510d6053831d058e1a340898cca82f7004c04a817a868f0c740cb8ea68503550c2969537005e34ec14086e9068e170a1fbc2b904b102c62d5831d01623a9a1c7ceb903da3cba1accf2d1e560fb4797419b86b2066a186ce0322420fc489742f99ba23fec1f88ffe82fb108418680108147029c056831d0aaa05f41d083f701e61304051966282fb06a40d2831d2ba603cc307417b82f605f217ad1e114890b9612a82b906ea040407e842100220b9417a83ef1e890bd612a82b902023d2a172c255057203f46d9428385f23822052c1b9014a0a0a14ec11b001e0ccc14e82e4826704cc83640198dce0062172c1cf29263c6a14ec38106810a0e374854884f70fc40084019a17a4732006c019262a0032112d5c90021061603b801081db0f6400840898242149ca058482805714a40084019830a0b94015850d01da0a0c00c898513cd0066076818505ca143400c964d059606c411289da80330a0c00c8a130c52268a00cc27b2c9a14340c282e5005603b414e82f506a2046c00c838f022202244d1427b81da0614172802b10a2143413d82f5023a04941da83510d410bd60c282e500561434076829d283a10d44d1427b816e061408d8019100609eca0e82f484f700dc13d42f5934652dc17a873c84f715c4076c18505ca00ac42880ed13460d04a0e8353015602cc08883a1141602dc13d86c30d9a279c09689db10064a24644881f14260db68d995c906d909ee07689a3030a02cc42880ab074202dc505941d02220d041a982e50056576450983b52b92047413d80108c5303044ed40ed830a1434172802b01da276a0c2ca1d030a29f44d141858a1a0d2c50e88510a1a18a400c837b1426282c0c289da8c53287428689db06ca5a5c2a68a0a869b0e049cc4283975a1432112c34d044a0a0c8054625996a121c23a80112b923302015c5570055188e07e81b880ff4c840084007800e01fa124c00704910e6600383988593001c16440b5800e02d230bc0072261053e003814e801b001c0064615800e26aa2ebc0070bad09f6003827c864f001c1934297800e0a5a1f4c00707d1183e00396e68c1b001c5fe460b800e346a304c007207118160038d5c858f001c16345fd800e34522fcc0071ba5178e00396ac8bc3001cb5345d9800e4252198c00706611746003892c8b93001c5b145b5800e24d22cec0071261165600388e28b23001c4554589800e24ca2c2c00712510ae600382b8859b001c1664581800e218a2b2c00716b9150e0038c688a83001c5804531800e31c2295c00718dd14560038c6c8a23001c48f450d800e27d2274c00718f113260038c72897f001c63b44b7800e2a12258c00716bd12b60038b028957001c63a44a3800e2a1a250c0071865127e0038c7a893b001c63f448f800e2492242c007157511e60038b6088ef001c5b34471800e2a0a235c0071519119e0038a8888cb001c5394463800e28f219bc007066d1186003870a870b001c1c2445b800e2fea220c007168910de0038bfe8853001c6004413800e300a200c00714c50fe60038b0a87d7001c58343e3800e2c221e8c00716090ece0038ade8757001c51443a9800e30e21cfc00719090e6e0038c828723001c63e438b800e30d2199c00706650b4e99b81ef0881016e0038a3f00b50a8e25d8a4484570e2cb5b8d2513920e0c151817f000e00fc1ef810b2d6e003c12782d31d5223bc2c286af045618ecabc84b715260ecc8e642a3ad6e39ec151438bad6e20141c3c1811cbe05dc8f6438387063cd475c82ed1cc50e0e1c18ec705d639621c1c2e905ce39aa1bcc1bf06690206040801086db4cb4008424b800e0ae412542af88420042135cf5b1ea60fb47a441d5a81a00420cdcc910d160c320c1c007180905b62b28170812702ac0598a49016e066a042d2fd2309004604983790306021406e85650056004481f831c8023024c1bc818301ba15940158085128a323c0088b1307ee0c74a0e81d528e209ac083829d06a205b48ae90728023001c049837900220e0c54c418383060214157809306f203a4015838726d1))))) (q (q (q (ReplayFast.packedGroup 6 0x35c080803d01320b1405886f509de001c2c340d7807a0264058857f01ae002c0038e1b250e00ec07e82470d260b2a07ec1410079035e07e855e816300f404c8152807b001c0898195015a03f401e81bb09c20d1c05885ad032d00f60ca80fd0226001c2bc803d02f6035a0cbc00b05ee10840088ddd0476068a0cac2b90226001c0ca8579007a035c104817b84ba00448fc817a832b0ae40898007032a0aec34682ca832b06ec2708007041209742d68db1002247e4121868d22ca0fc48ab417b84d2002a089c1130d1e0fa2089c3e90d2e0a5c37b40d7a082457c11f9124807b21042bc4007800e004401e800d090e124406b8399182a044c6ca817b1631044e01e800d000e0a1406bc007002200f40068487092609fc06b852b26d232d201ec03d0472044c01e8007002206542d085ab01fa002c0cb81f307de3f2c11d903a83e7177400541978b62002a0cac0ad068e00f2089c03d015a140c00385f704ae47e400880a30c120e140ca403d800e0044079803d23f212d407e8112807b0044311800b0a6a0fbc1f9803d0b4a0bca089c00b047a0d9c13383ef047e40ea079c0a70225001e2368007001a02b407e80f3032e082a079c46d000e003407e825d001603cc05391cf015a07cc8d484450c75097642096b70841082e75384e1153907ce0f9835104fa11f4239851483e70d4413e8543091212aa0bdc175030211bc01b82e11c3607cc0bd400781ba0b2c23680070aa6082c148825d0c75001e06e82b9059617c4990846d018a08ac1a88421000e3c62148c29107610b261a8800a803f037400f855705921854171847528c22c6a171cca701222c7a164c48d090232a458a94610a85082e1ec855305720b24104820b043213dc92e42c985720824105842084f7108413d41718932004206bc0e905924c849a885230e0643dc0088171001a046c96082e301ae175c26483b918363ee4a2b85f91c5d035e006936101ae128a171c011001a0eac1e884ad00c617e43c742c9a64205c408d92c101d20b2206bc00d017a0ee406b8e2e85832de49968b82856b0b0c24f84a10992115421b42ad88ce516c1c5429f9d66367c06f8e20852f13bc219428586a20e6213bc22f02a909ce296801084e30fe440a846a8493080445441ff9e0e3d4c3368f5a83133d347a7865f1df902b690e81ff0d1a0ad416086810d261a5c07980ad03120dd431d41898492108400882710312506c11e82e484e309242108011048e506c17282699bba08fc1344247884200442d38269048e068a134c89322a906260c483f307da371c1238e108313099c1238fcb1fae37240c48e4284cf38641f79158847b0fcc1f68e11047e376a11cc0a702a507fe0518609056a14bc0ff83850582139413341ff81fa002a0f9c143070106fe2a593b28363439c74e82dd2165066e36f90f281b7422c1f8908e811f3bdc6d581f11e5d002e115800b01b621040be81010596002c06d822b108205f4080808f0571036e00580db0f0e066c33e8ccb0b4213320cdc00b01b608ac0be81010d060b2a06dc00b0456066c0be810101b6050611781410985066e005819b052e0b2a0cdc00b01e6040406d81b103ba07fc1178f3103360e3c701865d1bf9066e06d800b020206c43ee85ff045e3cc40ff81dd01e608ac799819b223a39447fd865d10bd06c60568f3683373cc407981011e5a062471640db8336036c00581b1059608ac0be85a101b60d1a0d8c19b01b60fa4005419b9d72002c7988273047a40c40cd81010281066e798823d001608ac29a903102fa409c349850d01e60b2a06dc22b00161a3c344817c811f07740f982070416009c875400b86f2002c2d582431cf655e429284bb001e52243168685011e1a2c37486ed0e3a0cf427f809706910256211801080170de40058095068e16b411795d2812b002c1bc819b002212a455282390dba05f469d85688017002c0068dab1e163bda005c00d06f206fc13481b101b60de47c581bb1d4e16a483d800b1c3600dc1768e8280170de46a6800b012a41f2134c5a10d0e090e0dd8ea681b71a2c06d423982fa1b7422941b1853e0a1414d841302fa06c4702868b1e6208e42768dd8836303740be80df1e6e1a2c798824304d218640d881b884d30ab49438e3e8497046c03640db801a41f4702856901be186472b40959a7a1ba45494043854e185a013c095004e1a5c25480ad04960872013c0950d1619fc34b80db066a3ae47688dab09b63cbc013804281b7025406d84a5049700448fc8dab1e5e0fc479540db812a1a5c0068eed00721a2c798867f0cb24a1c2b8826907ca036c76884db1e5e092c79940e18472038206dcde71ba237fc6ec85930472036a134c01123f212bc17c830d089218042de82711bce376413489d50eee08e43aa4271906a3a24138900a849718042c9870f0f050256125809502fa02b410e91f90aba0c72070c59307a90256125817d001a038401d809504ee06948fc8a45297e1494b358bec84ef092c10e808f0d3a0874006808f03721954070424b8d021a341fb845705723cc413b83e5086a115c15c8f3104963b441df825505c50efe1df82e51f6e009c35b824d0e8a101481443bf98420efa125c2b90cb23ff489491250b26338460487e3204e1d1c125861f084d09de26f845702fa0f2c13b93cb098909de0be84df0796) (ReplayFast.packedGroup 6 0x95a0f6ce291de6369c06f941b045e0cd412b41c39e763aec0f68ef882e7340c19c8cfa8293052429b4169897604040dd80ed0a16052c0a083888297081401a801082931d4440b84d680db00ac036413d80c605c2081c119020a0dc404c81032cc504de34b825c8113003c0908527011249b4a4d83310a8e04da04bc1bb01da0812049c2a900150216003825680db011c2b34023800e024a005c13d012e002c1fa802300da0a541489369196a0a1c042413d86b60a5204bc291052a0a3c00583f5182e30b41439654806f4f7c1a24019802257bc0f9400b84960a4404b800b02ea507492f856b022213dc015846d032602dc0a4400b8032025ca0e811102ea05a414a8291028e430406d810b06a63494005825500ee0a4414a828f17b64e3461640198386025ca0e8037022205d40b482950522051c2aa96cf21824e040b980db027a0d4c40280190dce1bb422f8b950a1600ac03180dd029636d46d78db1051e10f460b41c3812e50740b484f50a12159c8c6809702ea14240c981472182042c14b81c306120cca14bc4fb0aaa00643738b9482d30a5414880970a46003c1a0941d06a6526c8f08111023a002c0558169074214141da825f050a0a5c14c86bd100a0254a6d8309053b0d2c78c4299a536007c692429786261ab416b400b85360d44005805d02950a56193852b012e17441a0835308260a54a0e8037000e02ac1d08111179612fc1da811d07224cb495e86c5073d0a56148802b0ace05c421c84be8523028c04b40dd81ba5aa2045c0dd01150a1606e8eac85070374732427d81ba3e42043c0dd010d09be06e8e1a84d3037425940d581ba0352133c0dd117d097606e82cc8207037415c400d82060032038c07100190206040800c84af0c7400640ff81fe0032078c0f1001902a6054800c814f029c00640f781ee0032051c0a3001902b6056800c816302c479640e18cd20382123c05d05a5090e0bb82d0848307bc610409d814602720dfc50f037d08fe00383c0847b07d421d4021800e008211dc01d0c4108e600380aa803b001c00e408b87ca022a110c3e50791082e1f283ca84130f942fd4011884a0042102c41d002107ce20f801083970f1400841bb893600420dbc40b0021068e20680108343103c008419787fe00420cac5f1002105ee2f2801082c30f0c0084153878e00420a0c5eb0021048e20d8010822710240084107882e0042038c071002101d603a80108203149400840fd87ba0042079c3db0021036e00782e0818f085c6c740a1800e028204dd1510019025e011809700da17f404d95610e86209c986839e8137008c0368b41012f0f8c98a8b2c804f077479b8f19041a07d4107802681070dcc09181ef1ba9019e3dc86911ad5011e00884a7001901062528010803f001c12d8047000e019c1998a4500821d4447091f90a4a06940418097003e0cf40e84097948a47e429285b30546069400383c100f64a5a00fc01f08c247e41ff8047000e019c1998a450b661d440d2867f0b1a045c37a8805030e094430d85450301020e29d853d0dea20140c0405782c23cc200fc035148a47e40208067008e23843a881dd040e015c003825b2c164c842a883330a4a0f9415181a500f60c7405580c7025a142c006817707fe184403583850c12025c141862501ca007a02bc00704a20ccc181830911cd011e0238e930b6647e452281a5000e1d442f885e907820bd42304047a3f216cc52281a5000e011c1e083db0082149404182a3006a1d4411081cd0b9a0694003838101560e9ca4990f4808f00d404180570ea208845228805034a01048fc8047034a14942418cff1f39011e11085cd030e140428486e7008e0bec0e58315021d015e0d285b30082020c01a805729121bd408b85cd0442482a02bc035148a47e42d982a32912495c0d28525000e1bd429d811707b6487c8e081070136118433f805706e1026e92b81a5000e02ac192829c8107001c12a4067806a29148fc80830a4a019c0b39257034a001c16781632446094413786e70bb20a52041c121148901de7798ef7007b0b7c7824035807a00d400392cf00ea01dc08c800f034101de01e8035259e01d400781b6807b020c01a8077079e16bc01e809b00fa349204dc083006a01dc1e785af0796100c208803d0dea14ec29f85771ce20b5406d88fc80ef00f401a80fd01e6201499184cf00ee4e5c19b801523da026a03bc007001e01dc0e840f381fa020c01e86f5020247c407993d88203020c03e803d1a4903f6003831c81e7005414c40db86060c0204bc007227e3cec3e4914081075a8c201840d006a235c01e950701b61bb4402808321d63ec41738ea081071bb4003800f003a0cdc19980830622025c8e08ec9273a3a4206dc9c901b61494950800f0409036e007800706660c4400e8097238202ac09f403d800e096c01e40978aa214e429d853d0aa612e201ed1f9007a1d4403b8805148a14940d28482807b3a1c8fc85b32a3e291415181a52a0e001c37b86f50a76045c17a803d0b8e1a74230403d8a4a069402581d0800f001c1bc822f007a036c0178e1b000e522404b40db869e002a06bc4210022035c07980db1bd503ce1f683f31bd1035e2108011211e37b41f7908c807b001c01e80f32d41025eab583a5012e1ba41d140b19d7e090477e403da912001c11c95d2800f)) (q (ReplayFast.packedGroup 6 0x27e0128ee91dfa00e400381b5036602a46d8825b1e9a180c78e88e103ea3d2c04f8ed30b260f541f883cd1e8502a677e8039041a3c7204cc2e90dda3d42038c2e91ea1009600380b3243a3bf400382531e9a094475f859b0012009404c81a91e5a01c40578f39071a02a2057c00704a23afc79682e905b60b9c7a88f0f1cce3c7417e8d728153095c1a9826d0c923a7c6d880532a423b4c3a38265055501c690e8efd000e094c7a6865900e216fc04f40a788b60a4c12b40259c62009405380a8804b02640d48d091e5a342c0068007005e094475f82e905b60b9c7a88f0f1cce3c7408583df004a22b4268804a8153093405491f5045e161a054c24d1da608bc7a6858710821fec7a58db12a5608ac7a140a7845e09343c385871e9e47d413c8ed2813f19ac404408f800e094c014c02900d502060ff86a3001500e600380390012095c0478491013e0a3c2c88080813f2d244538369169a0a2c13392cb1475023e047828f24d62d248f083691699023e2e4856523c20da423c40398012015c0428039051e032c03bcb4909162d3a01cc00900ae1724000808500721594b1187d70e521f2c06c814f011e01dc0dc8289016602ac04f8e3101ce19540358f4f2d1222e4769409f816e0e84242919b0881023e021808480ef002401c8001010a015c30e825300ee002c15382930b9215940a784510a9a3afc77487cd0f3212f4221842d085e48940ce40778072094c000802080730004042800900ae02c414d814e800320fc0008f210002002401c807704ae114c1ba824506b101de03b8f1c810315941b484790516118c13392ca80ef19ac243849108f6002c5bc92c116e900e60008039037a3c7a02bc02b0acd00e641f85d300d600e402b8257014e11140aa4057907e174c035800100ae05542b08245088e0a6c7968ed1015e38b202bc2511dc500e641f85d300d600040408ecf2a4a172c03b400180720004905857700ad020630180e080af477c01ec24f0301000601c92df107e00047988f5f05be3c4a000c03925be000401e8f5105be3c3a01ec2450156095c0d280e501c60a0401e8e2905be38e2000c1bd001220fc01c81a51a06340479780571e5a1d44b5d835902fa3cac12b80ab04a2079c21e80e3007a388c0978000807b097c62a8049048500ce774833f1e1d002600481dd007a05542ac8033011e077441f40718312252c781866b1eb900ce004803d006606e4108809e806700cc00481dd041200cc038809f0012002c152808101fe0774a7b8337015101c60ee809f005e00242d08033007a055467c8cf71dea031c77e80f1024617d42e085c300e2012c0ab808680e3020403881230b06170c02c832e81e300cc00581dd007a0554249825681535394791409f9b4a00cc00582a501e100ce0ee8033001202a40de809e8153077401e8155001202a4342855881e300f40ee815504ad02a60198b3f0422002201ec0330012077401e82bd013f162c047c08f03c20794759408f80665b44765403d806600240ee8007011e048c01e809f1d9d00f6004808f024600f400381dd0152027e0af826704ad023e01e8033136a077404780a9013e3acc173833702b2397204fc1dd0012027c01e808f0832001c0ef8ebf0276002c342867b1d863b1430085672a0e3af42cc843d2d0e1fb43e189d50892112c71080f10542031209dc6650cd63b14a7b8ec281534cbc75b409f807a00cc59f408f807a00cc7678eaf136a077419b815905ce396a033c13502c900f600481dd057900ce0ee8009037a00cc01e8ef480b300bc09d813f010e02a201ec03319ee33e400485c503ba5a24ab3955103ae003402c8067082900ce00485c503ba00cc01e8077aaa2003201ece73001100ce0048033037207742e28687246d00362c7800c806707740198277066900ce01981dd00125a242e282572aa20a7c0f58da88067077400485c51d1e00cc004820303ba5a24117833504ae0a7c77681eb011e36b2019c1dd2a9e00260ee8033001201dc6b5809f2da6076412481c303da00bc02681a70372026401284c102e654fc01e41d9845e07620f3c02f009a069c12b837101ea021c0ac95fb02be055c17f86d883b301dc6b58009013e5b4c019824900ee002404f96d303da239a04fc1e703be3b02047c339013d01de0f981d900ee00cc04782510492239a047c0770012023c0ee803925be0a040f882911eb107ce0ee96b883b300cc0048077047a0ff40ec81f304960a4616f8f108497079c16f8ecc80ef002401981dd087608f41fe807703b33b6c0f38f5880ef077401980090072482c2b9807703b208f611e81f1228507662bb857303b108f676a81e51b6501de004803303ba01dc2ed91ab05d607ce76881e71e5d01de0ac8336801300cc77f800913863b2c0f18eb307fa01dc0ee941b1dbe3bdc445833b05fa3be2004ccf719f200cc0ee81ed00120c14473941b1ad60134a9f822f007b101c035400983da3bcc77b81dd19ce074c6b5800925be00f20f6c03303ba0bfc11e8ce71ad500ce77a8e7903ba20fc0ee8f1f03ce0adc767804d006654fc07f806a806739e40ee8f1f056e00cc0f38ecf009a33f467f8087011609cc0f681dd1e3e079c7679551056d07b62e7813b19cd01ae035869d0015027e0f688e9013d07b60d381ed009a00bca0d822f0132009419a8243010e) (q (ReplayFast.packedGroup 6 0x4e409a8370804308cc34d800a8033002c1348ca509020092008c25505520084349868100222de400c8d131d8a3d5c68881e303de3c8c76c81e71b6d00460108697004a1a0434982a904aa093412c80ab04ae11fc0088035005a22bc5ba846918aa0dec324402d84ae02ac12c824d04aa0aa401086970d261a04008802d0066344c7628f571a22079c0f18ed8806b095c0558259049a095415480210d2e1a4c3408011004a11fc27985070a0a13e427f80ed16a630445ba8fe7005a070476c4011804a11fc15780350022141c28284f909fe03f40768b5318222dd406a8247266e07a46d04035876e0404161949f037e0444ae1401980421a4c34b82a9016602ac12b895116f2006401a8061153e09cc05881ae80330aa45bc895100421a5c01286810d26095412680b30156095c019803900a603b400c804908d1014e60a8ca51fce112c06940399826013467387d305fe041408740358d2e009434982a904aa093412b8da31b66367c11b81e31b2636a46d081a700a600646fd402d80421a5c012825708fe1a4c154865904aa093412c8033005a33c46778ec31d623b040f386010b6e22447578f290fd900b612a82a900421a4c0198259005a343c7aa8d0d03c6079c76b403384ae29940268058805b19642cd86010c4e1fc43f287ed0f861d5c0108697004a1a4c154824d04ae304c0168eeb1e5e48bc1738e3313c239a2016c47f0b6e177c323810d17ea03142a0851123860dec62a4021855209540168d171a32156c76486830d2a3d8c7ad893903c607bc7938edd03ce36ea006c4912a2a00943eb827d0e5203bc0758065001a093434b868305523bc47b182751691003602e86591e0e1a2c348867f1e0240b478183cd0c0216cc3a48eb2801300940048487092200dc60a828f1dea009400480370922121c0598c15051e003475981b5041e08341e6902c801b009400480370922121c249800b015606b400e8cb30a3a1b141dd8c150d620a3c1b291d28013008401c803300ae0024012800b050e12544a88515001a0a9c1068eb30b3e00d477d4021801e00e40ca8033001a0834010405189ee141c102402987260e0a006c0b300ae00cc01c8067015600340358195005203b406a4029855e014438e81f5005101ae0598057006600e403380ab004a002c14384950902145465282a701da01ac1578eff0e3a199c780406b81ea00241078eb30b3e060477d822d2bdd019e0168025002a03f40c2800d00a601440ca820f0bc6002c24a8481050e02dc0048515194a0a9c1da8cf71d662c6460a859f06c6366c77d8ef9188a0684183405180220abc10e8101148900e60198057016602ac004802500d600e45bc847f16ea006400a8051001a0ed455f8077021a2df2028c05700d6053c0248075074229040388abe803303b4059801880730094004805700d600cc059848b08ea2dfc0768039003303d402881d100320c8c043405184e60cda01cc05700120094245847516fe0a1c035814f007202cc055802d00ce014402480750742291c561807191ba01da033c0150cf6373c0678c26806700cc02b802500ce06540058287092a4b5c28a406b9166122c45740338066019e01c8ef480b302cc043800f020609cc033837080a303f400a8eff19f2009400682af1b4a0fec028871d1d96086478082411d6500ce0598033002a06141ce800c806701649788033148a04040e8403380b2096c01990ff001500ce02c82af03ee4bc41b884c10166096c0358251036a02ac0168071012e08140e886130a0e13fc0798033217a06ac08786e7062d01c626084f109ea13dc08080710067430c0a6803280e33a94874832111ce045c13081ce80b3009402c8ec11d6619b40058021811e008202cc0b325e2088c0c280f506e23c640c082db0067042c784402d804a00cc7838007007202140728dbb005e01647ad81ff0102002c129825b0a663bc4764802d11aa3b741008f2680b33c1c0728dbb042e3c9a01bc48709221452019c071006602b4005805904ad00ce00382591ec2001c03e8f37004a09541268ec91de2180c0198dbb0a520ba47a48f65100a022a019c00704aa3b24055807d00160aa479b80331c76192462a8fe7006e022e1738e6c80673d84003824d1de2180c12a8ec90b3601f4005802501163d8c34c922f2a0e1d747a487170eca00ca045c67d2a823d6c0848edc80fb009432c80711ec2199c7ad82c7042a3c9a038c00704b1016626c878721f500ce2cd843d038d00b61e6826a804b3d4c01680250012027c75f8f2d05ce399c2f08f1c805b00940ee802d013e3afc0638f2d1b6202a40f08ed30b8a48d40384025804a3ba4796833b00b23bf401680c71e86009404f85b91d7e3ba47968f3901163d3c3f580991da615bc7188385031e00cc12c807d0301026601680c72a8204a4054408b813e3afc0638f43004a16e40ce87450eae00b47748405245e3b4c718922d015207f412e80f680b3027c012827f03723afc04c8f2c805b027c0128021015e3d4c06380a9004a027c2dc82a9015a34246858681005e3d3c01681a7009a1f4c0e981d7011609cc02c85ce805b3d2c04f8ebf018e3d0c01680250b723ba476993e1080a1d149db40c7813e3afc79682e905ce3d444028e66816303f4008409f800e027a057c6931ea5027e12a809e81533d2c6d8827b1e85) (ReplayFast.packedGroup 6 0x2960388039010a49ac9b4407f801e046412f93e280e300e41cd941d263200e424f85130a2a153c2c293e3016e0214088811f02320ed435d94790956132c2738a42800b01c4052807f069602ec03f80c10132021406196230fae1e0405e848b003a3cc4003803921d62f5c870839706a601f40258075000a0a3c43790e721be36243e440c3963a135416140c1801e0a2c05d808500fe03045938bf515cd030605d808500fe143c8c7927b25fe1f3c15087c706ee2b1c1958b968177003c145821a814b01c403f8039014a2cac0428bf515d1029605296790109029601c8e1e8133003c145407f807202e404c81830132021403f89530a610286086845a813301fc10d8519010a0a2c2ca93bb0a2101fe042854107661534245818d07f101c601c808500e2119c1d5847112a61002038c03919c6021403f848b00e101fe042886d144a2fd451b4071945a299c0868aa28073046c04c855700720afc302403980720214038936100fd02460608182810700bc026407180e2026405083f90a420244041856c812300e404c802b0a46029201cc0990072024405084ac812300e404880a109d1024606180390aae021404880bb0a85030e08d80990072155c51790ef153501c6050807081772374608407180e2046c04c8039010a02ec2a0854326c211c205dc0390186155c04c80ba818701c404c80850186468465183b281871e9c3c987c700e20f4c08d8099010a030c1d5851f00c6435ca3e83d1076e148c94d86b1018f2edc1fc40c38f5a1ea4411811b29a610043a18bb2810302040a540bda6ba0212052c541010a0f442a783b90316131c35880a4817302e41f540bb895a024427440b98a2a02441cd40b1892224fa04ac0fd0129002e0b4800a815f196413e40ad8cb209a2008c0110015006632c801880d7196403540678cb2019a02ec65900b902a60a0800a804f009c005407f80fe002a052c23b00150286074800a813f05ac005409982da002a00ec01d0015025e227800a81174f1c0054089a0b6002a041c70300150206349800a80fb1a44005407b8d02002a025c67f0015011e325800a808b179c00540438bda002a020c65908c100b602580dc805305ec0054021800a00840408041001605c401680430ca61834b678029008e5074022404781b601163048f3c8053001404081710aa206dc0cb81a30226007c022804700520e12023c223060e0e02022c081000a01040b886530016011c0db825d0c0d010e0408113000a497c05581710aa2007c021402d8102044c002925f015605c42a8801f005a010e12c963500fa12ec052817f0dda4a82016c081000a01040058171036e00b43298606805b02040028041008e0974089800b02e206dc0cb81a3003e00a40168653008618242ab804500f60244ae3407b95ca572c1b74045ac22236a021d53d018500b6a9e800b005a194c061402d97d202ec05e8c108053507406d88050dea0e042f982272c99008608d8005800a003c1458021066e007c4e48005003e134c1c34021800a02040b084bb04ae06dc0cb81a30226007c0108029001e0ccc03d802d055231940e8402d801e09a42a982b30a16118436780a0805302040d1801f036e088c1548098804304840b38088800b00a4021948b0af600a40168021000a095c04081a3022611b41db8dcf028a1f5c3948163022206fc23c8ac1238a2d32014c01f293e00ec1c18029024d010ea45857b0aee02ac01d949f0102068c08982b102c63fcc8bd8021003e022a010c01f0086522c2ba843f0102095c00280212916054c02281bb016e11b41db827f055203ac39187270f321f440a28b7f16f241445c140458af605d4055806e8043095c134948b02ea02042bd8153004213f426083b5032500863f5801f0102044c0d18197036e095c02184610b5e054c010857b02ea281403740218af615dc22e83b5019a00841d3825d116e020c10f8319062a0112041c3030612011606d92068087010c040808303761182021d57904b202040e580830376002c2a9800504ae06dc0d18113003e094ca638459008a010c1fd8177023a1dbc37592a0808708740219017213a37bc7ca8fef214a10c4485408384ae0074134407daaf206e2022c07d01f619e40dc400584ae02040db81a3003e07740418257010206dc0cb81a30226007c022801f0102044c0d18197036e001400f8081034606dc68f80b903ba095c0cb811300160a9404f8096800b077400286970172347c04b866f013f355c68e81ef19a100160ee800481071f5409b8082808b077412e8697000b011400280971b16125c66d409988c23c9a04bc30b1f8d020612b80990102007c04b8575045210fa04cc0810d2e370404b408184fa02042d583cd0442148ca4d408184ae02042d7809780760f32040c081011f00ec105408b8c120e1419440818a464a8401f83cd0aee02040458285023a003c25d801f01560dc403983e10236154416c88fd06660c1c304832881171a5ca6e40818076082ca6e870300760f3460e90a7001501f622e826880ef06ec00540758d2e002a038c041001500063a8800101ad0136026808680d7002c143849506961452033c00b050e12544a8405d80160a1c24080d080b33a6485782dd21c5014e1979493039e43b201cd2c1001500c601880dc806b196412e40338ace0094249802a805b)))) (q (q (ReplayFast.packedGroup 6 0x28b46728b1c8013046ca0e81111832215c53340058006007c4e04003800a000c02d801f001200640218a2d2c9a004c05b8a6704620132021c16f0086299a00cc11b001e006458c96791829006608d837b0031016e622811b14ed000e002800314ee0024436834d15e5000e00280030012595455140038aae000c161835b00b5000e00792f900061afc005823e800302bc0004065815a0002030c0a7000100ce0198000803300640004035806a000202fcbd1000101762d1800080b70c7c0004059a0fe000202ad4d50001014e28b800080a3231c000404f8c1a0002026d1030001012e3fe800080930c3c000404789c60002022c7950001010e3d280008083583c000403dabb2000201cd5df000100de226800080534a240004027a3f60002012d5270001008e8c38000803f0a9c000401d8c7e000200dc63d0001005e2448000802b1234000400d892a0002005c04100010016000800b054e0024002800d1892004c58e8c190e7e4e4c09e8ca880270004004964d016e306407596dd2511003600082a700120034a0e81750222036c1a992c50ef61df495a8727297a5314075400d80020a9ca308015000100160008013001a00148d28015ac222b8a006c001001a584460a400d80020a9c2d18353001e0032009c00119660c3c60c400d80460002005c0250013001c000848d092a124c23680570a2a003c00482c300d6002c08a8a9e8017000424684950a2a01741bd8be116310026000846d092a124c24691e1020201740338515293607441458013002a2a7c03980059632237460a4001800a0214005800d002e588c3e787c70a3600043588009018e0034ab880178016021400680090a820284298400b801a001400086b124a600040048039010a003c00b800b08da00dc062810101da022c35e80290295002e002800d0a3600043588009230a1f3c3e3800b176e14c2005c00d0a9a006c0058005001a46143e59273001250dc0c1400b801216d42ce8001002e0214002800d230a1f3c3c9800f0aaa146c27584e70d9a1b24365958d075211dc0a180270016027c03181870bfe023200dc00d000a46143e787c70a36330c0004017801a00043588009010a0b0c095849c80230474039400d801200e4002839b0a4200043588bb7100e49cc05a930c80030014042801d0dea1bdc3cf8011002e0114023800100f6007c01e835300920754021800d00c2006a024c045002e0044002814702020cdc0a4400d80920444006403d800a051c19b803c8093007437a86f70f3e004400b8045008e000400382551ce1006e0048039003500f61b5961d0101007e00e86f50dee1e7c0088017008a011c00086e3000e00140a3832f04aa17ba000c6e50dc600740028147010a0a2421f801f007a0004025838100520abc024802f009e021a014c0a9005201e2024c009000a051c01c808500a20abc0178087009202240cc80c500a5012e1b5804a800300140a3808503f2020c000404b863659641c28205028602a40c84043801200e40218084808f005c0028147066e011403b801d0dee012c03e8075000e008400b80110dea14ec29f9359001200140a380850266011c6d48107005e021c0268013075e067c02a929b2701015602c823500d206c41d682630c161f6435a828c808f00240028039010a018406f85c90aca12c45c98440808b005c0028147010a018c1338da9007b00140a38336802f00740038093051202cc00886f50dca1b8c01c8009000a051c04b843f03b6007c00b838106660ab40cd860900b6036c26a84dd240e0ad41da804705dd005e00e80070dea1b94371809703b600440048039010a1b440e6809f002e00f4021c4290a2a10e4255403d810a00140048039018a46143e59273261a009a00bc353002e1822013c009000a02140c180bf09d1006e23b85c900be1da42204011803a4d6437a86e300790026002814700120ccc14e4009803a0d2c00481770982006c0028007028e3c6468183370022024c1d781b8801300140a38009066e23e2004c00900230d2c0134009800e003c0498371007202140088c65030a00241418007001e024c1b8801d01560eec0088c65009e01240028147013e0e1cb67938102fe202c0c34009800e024c042803900110046003800f012600740428039008601141de807d00110036002805f01f100160328085001a00441398491000a00e4012837f050500360078005003a00449f19399283a08e408c810504be0154914800d0dea17cc1a6400d800a00441a680050022507498c90bd27c6003c08c825f2452047c05b801d000e0194195800d0af90046032801108e215342358085091606342004011a62a02140328aa32c461f5c3c08a7106fa0212006c039010a09fc3d5800d0021019601c8065156200e4032931508cd01960028039010a4f8c98c807100fe09cca0e8111023e04640ae815b001e0ed41648da900ca02940498b8316f22dfc0c582c0814b02146d4806500720a0c0048039010a0a0c93580b120c901fe002941d017601fc05240bba7c6047c0078119076a4e641a98039010a32cc65f8439185502969f1811f001e04641da8071263200e404280a51fe602ec1618cb71846032462840bba7c6047c0078119076a044405b8039017631141a192ad100d02ee35d851300720214a3c949709ce1b1c3d88bd91899) (ReplayFast.packedGroup 5 0x50c5d88072800b00040068465002600140074013801a0004a1283aa801f00340428001030205e40ba83ab008e119c8f080132b81003604c8003010a005400c801b285e1f2c9398029008e046c00583b3010a003c08d800c8037021408d8585001602e4006c37b0019006608d849f091e011c00b83d106f6132200bc0030a9a10ac01b40118aae1812006c003002a0194027802522d900060018011001a000400b8019044a4cec1fc809109d100660018001001a004400b800704ae02cc2a8814700c6082c1dc801b07f200cc7a48c1b1a0e158c00c86c32c29006eafa8002802f1274b1083d08023000c0038257001a00040a3941d0222036c1a98011044a018c00b804b007210da00bc003283a08940168175000e095c00a80b30472162424e806f019e060c00e83b9006236c470a88e51c250046001941d01b60d4c0ba800704ae0054059823900221624274806f003646b2008c003283a036c1a98175000e02cc00082390d8a004424784c900de02dc01e4011a676000a006c003000200341cd933b093d0036001814700020f9c2a6801729a21f2c9398029001a05d40c080db06a60f5c0c1400d8006005c0064001800602140078239000e02cc0008175068201bc0c08353016e004402786fd1042208c41287c70f524a64028802309d212ac2908bb723c21ac401740018006021400a8027000e478401095c1010a00043fa817f0aa212ec11c8385075e239a013c0b9001b000c30481470a9a07141eb82710765000e001800d014615040138515005600ec238402b8006009c28a800d01461504288809b058655742984027800600340368531014601642a0400d8006001c288803f02ea00341a08239016614c41a9806f08b60184025802b00ae11b40108171004e03547f385d3012900360018515001a11c4024845a807f000c298800d08e21504362906308b500360018511001a0a2c161400d8006046c28a800d285e1f2c06c803f08b6000c8cd8540807f000c08d85150a220dec9f18543016e014a001c003010900ee02a845a805f0084000402d807e082a00cc02f0059000694d95af00020402009c021007609ba004c11b069600241c28609065a084c103821503f637e47d991131ff2165c2dd81c905e20cca004c34b001e0d041c0829d0166003c055835702ea01bc08d96cf0682084c10a8309025a430404e8009011e05f4648856302610026015817101da052a002c38101b5000e00180050012006402e801280330d7c1ae8ae28027011458e400985e20d540a8805d069a2a8a002c0050006017c60a4005800a000c00f83610d9a046c1ca87790ef649cc95a80410012)) (q (ReplayFast.packedGroup 2 0x49cc0148400801f003400084010006003ca0e80db06a604440068001000a128c04280290872207c1b684b6801f00340008010800b0004006801308ce00440018001001a004c2338005001e04740928581010a04b4b2684010d860ed462984b680270014007811d024a00040068581010a011c00b83ab096e) (q (ReplayFast.packedGroup 1 0x95c002800100063bda000c0010016000c79b4001800e00d40048000800b007c0004003869600060018001010a005400680050946003c233942f0f96) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33481 : (runProg 6 (evenMask 217) (s33481,get4 s33481 0) p33481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h63 h64 h70 h78 h80 h87 h90 h93 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R (R Z7538 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z1023,(R Z4873 u124 124),Z1023,Z1023⟩,⟨Z1866,(R Z5546 u87 87),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z6852 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z185,Z4196,Z7661,Z185⟩,⟨Z1202,Z5012,Z1202,Z1202⟩,⟨Z2059,Z5779,Z2059,Z2059⟩,⟨Z2875,(R Z7228 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u70 Z395 70),Z4476,(R Z7756 u28 28),(R u70 Z395 70)⟩,⟨Z1389,(R Z5269 u102 102),Z1389,Z1389⟩,⟨(R u107 Z2236 107),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7339 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4742,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),Z5399,(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2513 113),(R Z6652 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,Z7418,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7596 u28 28) u64 64),(R u65 Z31 65)⟩,⟨Z1040,Z4921,Z1040,Z1040⟩,⟨Z1886,(R (R Z5569 u87 87) u124 124),Z1886,Z1886⟩,⟨Z2746,(R (R Z7053 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z233 65),(R Z4244 u124 124),Z7683,(R u65 Z233 65)⟩,⟨Z1218,(R Z5032 u102 102),Z1218,Z1218⟩,⟨Z2084,(R Z5811 u124 124),Z2084,Z2084⟩,⟨Z2891,(R (R Z7256 u28 28) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z498 78),(R Z4560 u102 102),(R Z7779 u94 94),(R u78 Z498 78)⟩,⟨Z1410,(R Z5295 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2252 43),Z6308,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3392,(R (R (R Z7358 u16 16) u28 28) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4780,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5444,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2549 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3679,(R Z7443 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4020 u102 102),Z7618,(R u65 Z71 65)⟩,⟨Z1106,(R Z4944 u102 102),Z1106,Z1106⟩,⟨(R Z1965 u6 6),(R Z5677 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2797,Z7074,Z2797,Z2797⟩⟩,⟨⟨Z320,Z4332,(R Z7701 u94 94),Z320⟩,⟨Z1246,Z5202,Z1246,Z1246⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5847 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7302 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4608,Z7805,(R u107 Z556 107)⟩,⟨(R u29 Z1477 29),(R Z5324 u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6404,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z936,(R Z4805 u102 102),Z936,Z936⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6781,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,Z7463,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z158,Z4074,(R (R Z7643 u28 28) u94 94),Z158⟩,⟨Z1151,(R Z4967 u87 87),Z1151,Z1151⟩,⟨Z2038,Z5755,Z2038,Z2038⟩,⟨Z2846,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z360,(R Z4376 u87 87),(R (R Z7735 u28 28) u94 94),Z360⟩,⟨(R u26 Z1315 26),(R Z5226 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),Z6120,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7321 u16 16) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4674,Z7834,(R Z612 u80 80)⟩,⟨(R u63 Z1579 63),Z5376,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6492 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3540,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z992,Z4843,Z992,Z992⟩,⟨(R u107 Z1828 107),(R Z5496 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,Z6814,Z2650,Z2650⟩,⟨Z3793,(R Z7488 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7567,(R u65 Z19 65)⟩,⟨Z1027,(R Z4879 u102 102),Z1027,Z1027⟩,⟨Z1874,(R Z5553 u87 87),Z1874,Z1874⟩,⟨(R u113 Z2708 113),Z6858,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z189,Z4207,Z7665,Z189⟩,⟨Z1206,Z5016,Z1206,Z1206⟩,⟨Z2063,(R Z5790 u102 102),Z2063,Z2063⟩,⟨Z2879,(R Z7239 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z437 65),Z4488,(R (R Z7762 u28 28) u64 64),(R u65 Z437 65)⟩,⟨Z1393,Z5273,Z1393,Z1393⟩,⟨(R u107 Z2240 107),(R (R Z6270 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3310,(R (R (R Z7343 u16 16) u28 28) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4746,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),Z5408,(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2517 113),Z6678,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3635,(R Z7424 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3934,(R Z7600 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4927,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1890,(R Z5577 u87 87),Z1890,Z1890⟩,⟨(R u126 Z2762 126),(R (R Z7057 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u70 Z276 70),(R Z4260 u87 87),(R Z7689 u28 28),(R u70 Z276 70)⟩,⟨Z1222,Z5042,Z1222,Z1222⟩,⟨Z2094,(R (R Z5820 u102 102) u124 124),Z2094,Z2094⟩,⟨(R u113 Z2921 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4570,(R Z7784 u94 94),Z512⟩,⟨Z1445,Z5303,Z1445,Z1445⟩,⟨(R u107 Z2273 107),Z6328,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3399,(R (R (R Z7362 u16 16) u80 80) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4787,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5448,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2553 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3684,(R Z7448 u28 28),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R Z7626 u64 64),(R u65 Z115 65)⟩,⟨(R Z1121 u6 6),Z4948,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1996,(R (R Z5684 u102 102) u124 124),Z1996,Z1996⟩,⟨Z2816,(R Z7109 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z333,(R Z4340 u102 102),Z7708,Z333⟩,⟨(R Z1250 u87 87),(R Z5208 u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2177,(R Z5863 u124 124),Z2177,Z2177⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z567,(R Z4612 u124 124),Z7810,Z567⟩,⟨(R (R u29 Z1490 29) u61 61),(R (R Z5332 u87 87) u102 102),(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6450,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3491,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z960,Z4809,Z960,Z960⟩,⟨(R Z1778 u102 102),(R Z5478 u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2613 113),Z6788,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,Z7468,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z164,Z4087,(R Z7648 u28 28),Z164⟩,⟨Z1155,(R Z4972 u87 87),Z1155,Z1155⟩,⟨Z2047,(R Z5761 u102 102),Z2047,Z2047⟩,⟨Z2853,(R (R Z7183 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z376 u6 6),(R Z4388 u87 87),(R (R Z7739 u28 28) u94 94),(R Z376 u6 6)⟩,⟨(R u26 Z1325 26),(R Z5230 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2223 43),(R Z6168 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3186 126),(R (R Z7326 u16 16) u80 80),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4684 u124 124),Z7838,(R Z616 u80 80)⟩,⟨(R u29 Z1583 29),(R Z5382 u102 102),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6548 u28 28),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3572,Z7399,Z3572,Z3572⟩⟩,⟨⟨Z999,Z4859,Z999,Z999⟩,⟨Z1841,(R Z5522 u87 87),Z1841,Z1841⟩,⟨Z2664,Z6822,Z2664,Z2664⟩,⟨Z3800,(R Z7502 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7573,(R u65 Z23 65)⟩,⟨Z1031,Z4885,Z1031,Z1031⟩,⟨Z1878,(R (R Z5559 u87 87) u102 102),Z1878,Z1878⟩,⟨(R u113 Z2718 113),Z6865,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z193,Z4220,Z7674,Z193⟩,⟨Z1210,Z5022,Z1210,Z1210⟩,⟨Z2067,Z5797,Z2067,Z2067⟩,⟨Z2883,(R Z7247 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z459,Z4498,(R (R Z7768 u28 28) u64 64),Z459⟩,⟨Z1398,Z5281,Z1398,Z1398⟩,⟨(R u43 Z2244 43),(R (R Z6282 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,(R (R Z7348 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z767,Z4769,Z767,Z767⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5421 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6708 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3653,Z7429,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R (R Z7604 u64 64) u94 94),(R u65 Z63 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4931,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z1904 45),(R Z5664 u102 102),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u126 Z2775 126),(R (R Z7062 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4288,(R Z7693 u28 28),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1238,(R Z5048 u124 124),Z1238,Z1238⟩,⟨(R Z2098 u102 102),(R Z5828 u102 102),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2946,(R (R Z7294 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R Z4577 u124 124),(R (R Z7790 u64 64) u94 94),(R u43 Z522 43)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5315,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6346 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,(R (R (R Z7366 u16 16) u80 80) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z906,Z4793,Z906,Z906⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5464,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,(R (R Z7452 u28 28) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4038 u124 124),(R Z7631 u64 64),(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),Z4956,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2020 u47 47),Z5693,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2836 u87 87),(R Z7138 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),Z4348,(R Z7717 u64 64),(R Z347 u87 87)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5214 u102 102),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2197,Z5982,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4630 u102 102),(R Z7816 u64 64),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1530 26),(R Z5336 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6464,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3501,(R (R Z7386 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z982,(R Z4817 u87 87),Z982,Z982⟩,⟨Z1784,(R Z5484 u102 102),Z1784,Z1784⟩,⟨Z2626,(R Z6797 u94 94),Z2626,Z2626⟩,⟨Z3761,Z7475,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z174,Z4102,(R Z7653 u94 94),Z174⟩,⟨Z1161,(R (R Z4976 u87 87) u124 124),Z1161,Z1161⟩,⟨Z2051,(R (R Z5765 u102 102) u124 124),Z2051,Z2051⟩,⟨(R Z2865 u64 64),Z7191,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4398 u87 87),(R Z7744 u28 28),(R u70 Z380 70)⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨(R u107 Z2227 107),(R (R Z6236 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4700 u124 124),(R Z7845 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1587 29) 63),Z5386,(R u63 (R u29 Z1587 29) 63),(R u63 (R u29 Z1587 29) 63)⟩,⟨(R u49 Z2505 49),(R Z6586 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3579,(R Z7410 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z1008,Z4863,Z1008,Z1008⟩,⟨Z1853,(R Z5526 u87 87),Z1853,Z1853⟩,⟨Z2673,(R Z6830 u94 94),Z2673,Z2673⟩,⟨Z3813,(R Z7513 u94 94),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7579 u94 94),(R u65 Z27 65)⟩,⟨Z1036,(R Z4891 u124 124),Z1036,Z1036⟩,⟨Z1882,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1882,Z1882⟩,⟨(R u113 Z2726 113),Z6874,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4234,Z7678,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1214,(R Z5026 u124 124),Z1214,Z1214⟩,⟨Z2080,Z5803,Z2080,Z2080⟩,⟨Z2887,(R Z7252 u28 28),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z486 78),Z4554,(R Z7774 u94 94),(R u78 Z486 78)⟩,⟨Z1404,(R Z5287 u102 102),Z1404,Z1404⟩,⟨(R u43 Z2248 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3335,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R Z775 u80 80),Z4775,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1656,(R Z5425 u87 87),Z1656,Z1656⟩,⟨(R u49 Z2528 49),(R Z6739 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,(R Z7435 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4004,Z7612,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1099,Z4937,Z1099,Z1099⟩,⟨(R Z1939 u102 102),(R Z5669 u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u63 Z2789 63),(R (R Z7066 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z305,(R Z4316 u87 87),(R Z7697 u94 94),Z305⟩,⟨Z1242,Z5196,Z1242,Z1242⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5839,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2961 26),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4592 u102 102),(R (R Z7796 u64 64) u94 94),(R u107 Z547 107)⟩,⟨(R u29 Z1467 29),Z5320,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2319 109),Z6356,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R (R Z7371 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z931 u90 90),(R Z4799 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,Z5468,Z1742,Z1742⟩,⟨(R u49 Z2578 49),(R (R Z6777 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3715,(R Z7457 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,Z7637,(R u65 Z130 65)⟩,⟨(R u70 Z1137 70),Z4960,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2026,(R Z5699 u124 124),Z2026,Z2026⟩,⟨Z2840,(R (R Z7173 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z351 u87 87),Z4356,(R Z7729 u64 64),(R Z351 u87 87)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5218,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2204 u110 110),Z6012,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7317 u16 16) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z605,Z4652,Z7823,Z605⟩,⟨(R u29 Z1575 29),Z5358,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6476,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3519,(R (R Z7390 u16 16) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z986,(R Z4822 u87 87),Z986,Z986⟩,⟨(R u107 Z1815 107),Z5490,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,(R Z6809 u94 94),Z2646,Z2646⟩,⟨Z3765,(R Z7482 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z178,(R Z4110 u124 124),(R Z7657 u94 94),Z178⟩,⟨Z1167,Z4996,Z1167,Z1167⟩,⟨Z2055,(R Z5771 u124 124),Z2055,Z2055⟩,⟨Z2869,Z7197,Z2869,Z2869⟩⟩,⟨⟨Z386,(R Z4408 u87 87),(R Z7752 u28 28),Z386⟩,⟨(R Z1383 u28 28),Z5253,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2232 107),(R (R Z6248 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7335 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4735,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 Z1591 63),(R Z5392 u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2509 113),Z6610,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R Z7414 u94 94),Z3614,Z3614⟩⟩,⟨⟨Z1019,Z4869,Z1019,Z1019⟩,⟨Z1861,(R Z5542 u87 87),Z1861,Z1861⟩,⟨(R Z2678 u124 124),(R Z6848 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3825,(R Z7531 u94 94),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,Z7541,(R u1 Z4 1)⟩,⟨Z1024,(R Z4876 u102 102),Z1024,Z1024⟩,⟨Z1867,(R Z5547 u87 87),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R Z6853 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z186,(R Z4200 u87 87),Z7662,Z186⟩,⟨Z1203,(R Z5013 u102 102),Z1203,Z1203⟩,⟨Z2060,(R Z5780 u124 124),Z2060,Z2060⟩,⟨Z2876,(R Z7229 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R Z404 u80 80),Z4478,(R (R Z7758 u28 28) u64 64),(R Z404 u80 80)⟩,⟨Z1390,Z5270,Z1390,Z1390⟩,⟨(R u107 Z2237 107),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3304 126),(R (R Z7340 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z724,(R Z4743 u102 102),Z724,Z724⟩,⟨(R (R Z1621 u93 93) u127 127),Z5403,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2514 113),(R Z6670 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,Z7421,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7597 u94 94),(R u65 Z32 65)⟩,⟨Z1041,Z4922,Z1041,Z1041⟩,⟨Z1887,(R Z5572 u87 87),Z1887,Z1887⟩,⟨Z2750,(R (R Z7054 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z4254,(R Z7684 u64 64),(R u65 Z237 65)⟩,⟨Z1219,(R (R Z5033 u102 102) u124 124),Z1219,Z1219⟩,⟨Z2085,(R Z5817 u102 102),Z2085,Z2085⟩,⟨Z2892,(R Z7258 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z500,Z4564,(R (R Z7781 u64 64) u94 94),Z500⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨(R u107 Z2269 107),(R Z6312 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3393,(R (R (R Z7359 u16 16) u28 28) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4781 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1673 u94 94),Z5445,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2550 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3680,(R (R Z7444 u28 28) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4026,Z7619,(R u1 Z91 1)⟩,⟨Z1108,Z4945,Z1108,Z1108⟩,⟨(R Z1966 u6 6),(R Z5681 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u63 Z2801 63),Z7077,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z328,Z4334,(R Z7703 u94 94),Z328⟩,⟨Z1247,Z5203,Z1247,Z1247⟩,⟨Z2155,Z5853,Z2155,Z2155⟩,⟨Z2999,(R (R Z7303 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z557 107),(R Z4609 u124 124),(R Z7807 u64 64),(R u107 Z557 107)⟩,⟨(R u29 Z1483 29),(R Z5328 u87 87),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3467,(R (R Z7377 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z941,Z4806,Z941,Z941⟩,⟨Z1771,Z5475,Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z6783 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,Z7464,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,Z4082,(R Z7645 u28 28),Z159⟩,⟨Z1152,(R Z4969 u87 87),Z1152,Z1152⟩,⟨Z2043,Z5756,Z2043,Z2043⟩,⟨Z2847,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z363,(R Z4382 u87 87),(R (R Z7736 u28 28) u94 94),Z363⟩,⟨(R u26 Z1316 26),(R (R Z5227 u87 87) u102 102),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2214 43),Z6124,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4676,Z7835,(R Z613 u80 80)⟩,⟨Z1580,Z5377,Z1580,Z1580⟩,⟨Z2478,(R Z6500 u94 94),Z2478,Z2478⟩,⟨Z3545,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z993,Z4844,Z993,Z993⟩,⟨(R u107 Z1830 107),Z5499,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,Z6815,Z2651,Z2651⟩,⟨Z3794,Z7489,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z7569 u94 94),(R u65 Z20 65)⟩,⟨Z1028,(R (R Z4880 u102 102) u124 124),Z1028,Z1028⟩,⟨Z1875,(R Z5554 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z6859,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z190,Z4208,Z7667,Z190⟩,⟨Z1207,Z5017,Z1207,Z1207⟩,⟨Z2064,(R Z5791 u102 102),Z2064,Z2064⟩,⟨Z2880,Z7240,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R Z7764 u28 28),(R u65 Z440 65)⟩,⟨Z1394,(R Z5274 u124 124),Z1394,Z1394⟩,⟨(R u107 Z2241 107),(R (R Z6272 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7344 u16 16) u80 80) u94 94),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4747,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1625,(R Z5409 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z6686 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,(R Z7425 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R Z7601 u94 94),(R u1 Z44 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4928,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),(R (R Z5578 u87 87) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2769 126),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4274,(R Z7690 u28 28),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1223,Z5043,Z1223,Z1223⟩,⟨Z2095,(R Z5823 u102 102),Z2095,Z2095⟩,⟨(R u113 Z2928 113),Z7270,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4572,(R (R Z7786 u64 64) u94 94),(R u43 Z516 43)⟩,⟨Z1447,(R Z5304 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2275 107),Z6330,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3412,(R (R (R Z7363 u16 16) u80 80) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4789,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1678,Z5449,Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3686,(R Z7449 u28 28),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,Z7627,(R u65 Z116 65)⟩,⟨Z1122,(R Z4949 u124 124),Z1122,Z1122⟩,⟨Z2006,Z5687,Z2006,Z2006⟩,⟨Z2819,Z7120,Z2819,Z2819⟩⟩,⟨⟨Z335,Z4342,Z7709,Z335⟩,⟨(R Z1251 u87 87),Z5210,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2178,Z5970,Z2178,Z2178⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7308 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4624 u102 102),(R Z7811 u64 64),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 (R u26 Z1520 26) 29),(R Z5333 u87 87),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u45 Z2330 45),(R Z6456 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,(R (R Z7383 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z970,(R Z4810 u124 124),Z970,Z970⟩,⟨(R Z1779 u102 102),(R Z5481 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2614 113),Z6789,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,Z7469,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z165,(R Z4090 u102 102),(R Z7649 u28 28),Z165⟩,⟨Z1158,(R Z4973 u87 87),Z1158,Z1158⟩,⟨Z2048,(R Z5762 u102 102),Z2048,Z2048⟩,⟨Z2856,(R (R Z7186 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4392 u87 87) u102 102),(R (R (R Z7740 u28 28) u64 64) u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R u26 Z1326 26),(R Z5231 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2224 43),(R (R Z6169 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3189 126),(R (R Z7327 u16 16) u80 80),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4694,Z7840,(R Z617 u80 80)⟩,⟨(R u29 Z1584 29),Z5383,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6552 u28 28),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3574,(R Z7401 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z1001,(R Z4860 u102 102),Z1001,Z1001⟩,⟨Z1847,(R Z5523 u87 87),Z1847,Z1847⟩,⟨Z2666,Z6823,Z2666,Z2666⟩,⟨Z3806,(R Z7503 u94 94),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,Z7574,(R u65 Z24 65)⟩,⟨Z1032,(R Z4886 u124 124),Z1032,Z1032⟩,⟨Z1879,(R (R Z5560 u87 87) u102 102),Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z6866,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4224 u102 102),Z7675,(R u1 Z206 1)⟩,⟨Z1211,Z5023,Z1211,Z1211⟩,⟨Z2068,Z5798,Z2068,Z2068⟩,⟨Z2884,(R (R Z7248 u28 28) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u26 Z469 26),Z4500,(R Z7771 u94 94),(R u26 Z469 26)⟩,⟨Z1399,(R Z5282 u124 124),Z1399,Z1399⟩,⟨(R u43 Z2245 43),(R (R Z6284 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3325,(R (R Z7349 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z772 u80 80),(R Z4770 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5422 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6732 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3654,Z7432,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,Z7607,(R u65 Z64 65)⟩,⟨Z1095,Z4932,Z1095,Z1095⟩,⟨(R u109 Z1930 109),Z5666,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2778 126),(R (R Z7063 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4294,(R Z7694 u28 28),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1239,(R Z5051 u124 124),Z1239,Z1239⟩,⟨(R Z2099 u102 102),(R (R Z5829 u102 102) u124 124),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2949,(R (R Z7295 u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R u43 Z531 43),(R Z4578 u124 124),(R Z7791 u94 94),(R u43 Z531 43)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5317,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6348 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3436,(R (R (R Z7367 u16 16) u80 80) u94 94),Z3436,Z3436⟩⟩,⟨⟨Z921,Z4794,Z921,Z921⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5465 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3708,(R Z7453 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4039 u124 124),(R Z7633 u28 28),(R u65 Z126 65)⟩,⟨(R u70 Z1131 70),Z4957,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2021 u47 47),Z5694,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7139 u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z348,Z4350,(R Z7722 u64 64),Z348⟩,⟨(R (R Z1301 u90 90) u93 93),Z5215,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2201,Z5984,Z2201,Z2201⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7314 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4632 u102 102),(R Z7817 u64 64),(R (R Z591 u16 16) u28 28)⟩,⟨Z1572,(R (R Z5337 u87 87) u124 124),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6466,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3505,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4818 u87 87) u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R (R Z5485 u102 102) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z6801,Z2628,Z2628⟩,⟨Z3762,(R Z7478 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z175,Z4104,(R Z7654 u94 94),Z175⟩,⟨Z1162,Z4992,Z1162,Z1162⟩,⟨Z2052,Z5768,Z2052,Z2052⟩,⟨(R Z2866 u64 64),(R Z7192 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u70 Z382 70),(R Z4400 u87 87),(R Z7746 u28 28),(R u70 Z382 70)⟩,⟨Z1371,(R Z5250 u102 102),Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z7332 u16 16) u80 80),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4710 u124 124),(R Z7847 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u63 (R u29 Z1588 29) 63),(R Z5387 u124 124),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R u113 Z2506 113),(R Z6596 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,Z7411,Z3589,Z3589⟩⟩,⟨⟨Z1016,Z4864,Z1016,Z1016⟩,⟨Z1856,(R Z5527 u87 87),Z1856,Z1856⟩,⟨(R Z2675 u124 124),(R Z6843 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3816,Z7520,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,Z7584,(R u65 Z28 65)⟩,⟨Z1037,Z4894,Z1037,Z1037⟩,⟨Z1883,(R Z5566 u87 87),Z1883,Z1883⟩,⟨Z2731,Z6875,Z2731,Z2731⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4236,Z7679,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1215,(R Z5029 u102 102),Z1215,Z1215⟩,⟨Z2081,(R Z5804 u124 124),Z2081,Z2081⟩,⟨Z2888,(R Z7253 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z489,Z4555,(R (R Z7775 u64 64) u94 94),Z489⟩,⟨Z1407,(R Z5288 u102 102),Z1407,Z1407⟩,⟨(R u43 Z2249 43),Z6296,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3337,(R (R (R Z7354 u16 16) u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z776,(R Z4776 u102 102),Z776,Z776⟩,⟨Z1658,(R Z5426 u87 87),Z1658,Z1658⟩,⟨(R u49 Z2529 49),Z6743,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3674,Z7436,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4010,Z7613,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1100,(R Z4938 u87 87),Z1100,Z1100⟩,⟨Z1944,Z5674,Z1944,Z1944⟩,⟨Z2790,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z308,Z4322,(R Z7698 u94 94),Z308⟩,⟨Z1243,Z5198,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5840 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2962 26),(R (R Z7299 u16 16) u80 80),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z548 107),Z4596,Z7798,(R u107 Z548 107)⟩,⟨(R u29 Z1468 29),Z5321,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6364 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,(R (R Z7372 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z932,Z4801,Z932,Z932⟩,⟨Z1748,Z5469,Z1748,Z1748⟩,⟨(R u49 Z2579 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3716,(R Z7458 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z139,Z4064,Z7639,Z139⟩,⟨(R u70 Z1140 70),Z4961,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2029,(R Z5702 u124 124),Z2029,Z2029⟩,⟨Z2841,(R (R Z7174 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z352 u87 87),(R Z4358 u124 124),(R Z7732 u64 64),(R Z352 u87 87)⟩,⟨(R u26 Z1312 26),(R Z5219 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2205,(R Z6026 u64 64),Z2205,Z2205⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7318 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z606,Z4656,(R Z7826 u64 64),Z606⟩,⟨(R u63 (R u29 Z1576 29) 63),(R Z5360 u124 124),(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6478,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3521,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4823 u87 87) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5491 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,Z6811,Z2647,Z2647⟩,⟨Z3767,Z7483,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z179,(R Z4112 u124 124),(R Z7658 u94 94),Z179⟩,⟨Z1172,Z4997,Z1172,Z1172⟩,⟨Z2056,Z5774,Z2056,Z2056⟩,⟨Z2871,Z7200,Z2871,Z2871⟩⟩,⟨⟨Z389,(R (R Z4410 u87 87) u124 124),(R (R Z7753 u28 28) u64 64),Z389⟩,⟨(R Z1385 u28 28),Z5254,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z6252 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7336 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4736,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1592 63),(R Z5393 u102 102),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2510 113),Z6612,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3616,Z7415,Z3616,Z3616⟩⟩,⟨⟨Z1020,Z4870,Z1020,Z1020⟩,⟨Z1862,(R (R Z5543 u87 87) u102 102),Z1862,Z1862⟩,⟨(R Z2679 u124 124),(R Z6849 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3826,(R Z7532 u94 94),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R Z7556 u64 64),(R u1 Z8 1)⟩,⟨Z1025,(R Z4877 u102 102),Z1025,Z1025⟩,⟨Z1869,(R (R Z5548 u87 87) u124 124),Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z187,Z4205,Z7663,Z187⟩,⟨Z1204,Z5014,Z1204,Z1204⟩,⟨Z2061,(R Z5783 u124 124),Z2061,Z2061⟩,⟨Z2877,Z7230,Z2877,Z2877⟩⟩,⟨⟨Z406,Z4480,(R Z7759 u28 28),Z406⟩,⟨Z1391,Z5271,Z1391,Z1391⟩,⟨(R u107 Z2238 107),(R (R Z6264 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3305 126),(R (R Z7341 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4744,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),Z5404,(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2515 113),(R Z6672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3632,(R Z7422 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7598 u94 94),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R Z4923 u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1888,(R Z5573 u87 87),Z1888,Z1888⟩,⟨(R Z2756 u62 62),(R (R Z7055 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4256,(R Z7686 u64 64),(R u65 Z239 65)⟩,⟨Z1220,Z5038,Z1220,Z1220⟩,⟨Z2092,(R Z5818 u102 102),Z2092,Z2092⟩,⟨Z2893,(R Z7260 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z503 78),Z4566,(R Z7782 u94 94),(R u78 Z503 78)⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z6316 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3394,(R (R (R Z7360 u16 16) u28 28) u80 80),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4784,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5446 u102 102),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3682,(R Z7445 u28 28),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4028,(R Z7622 u64 64),(R u1 Z100 1)⟩,⟨Z1110,Z4946,Z1110,Z1110⟩,⟨(R Z1967 u6 6),(R Z5682 u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u63 Z2807 63),(R Z7086 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z330,Z4336,(R (R Z7704 u64 64) u94 94),Z330⟩,⟨(R Z1248 u87 87),Z5204,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2175,(R Z5854 u124 124),Z2175,Z2175⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7304 u16 16) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4610 u124 124),Z7808,(R u107 Z558 107)⟩,⟨(R (R u29 Z1488 29) u61 61),(R Z5330 u87 87),(R (R u29 Z1488 29) u61 61),(R (R u29 Z1488 29) u61 61)⟩,⟨(R u109 Z2326 109),Z6440,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3488,(R (R Z7378 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z958,Z4807,Z958,Z958⟩,⟨Z1772,Z5476,Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z6784 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,Z7466,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,Z4084,(R Z7646 u28 28),Z160⟩,⟨Z1153,(R Z4970 u87 87),Z1153,Z1153⟩,⟨Z2044,Z5757,Z2044,Z2044⟩,⟨Z2850,(R (R Z7180 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z372,(R Z4384 u87 87),(R (R Z7737 u28 28) u94 94),Z372⟩,⟨(R u26 Z1317 26),(R Z5228 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2218 43),Z6148,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4678,(R Z7836 u64 64),(R Z614 u80 80)⟩,⟨(R u63 Z1581 63),Z5378,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R Z2482 u110 110),Z6528,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3546,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z995,Z4845,Z995,Z995⟩,⟨Z1837,(R Z5500 u124 124),Z1837,Z1837⟩,⟨Z2660,(R Z6819 u28 28),Z2660,Z2660⟩,⟨Z3795,Z7490,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7570,(R u65 Z21 65)⟩,⟨Z1029,Z4883,Z1029,Z1029⟩,⟨Z1876,(R Z5555 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z6860,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z191,Z4214,Z7668,Z191⟩,⟨Z1208,(R Z5018 u124 124),Z1208,Z1208⟩,⟨Z2065,(R Z5792 u102 102),Z2065,Z2065⟩,⟨Z2881,Z7241,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z446 65),Z4494,(R (R Z7765 u28 28) u64 64),(R u65 Z446 65)⟩,⟨Z1395,Z5279,Z1395,Z1395⟩,⟨Z2242,(R (R Z6278 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3317,(R (R Z7345 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z750 u47 47),(R Z4748 u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1627,(R Z5412 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2519 113),(R Z6688 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,Z7426,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R Z7602 u94 94),(R u1 Z45 1)⟩,⟨(R Z1091 u87 87),(R Z4929 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1898 45),(R (R Z5581 u87 87) u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 Z2771 126),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4276,(R Z7691 u28 28),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1226,(R Z5044 u124 124),Z1226,Z1226⟩,⟨(R Z2096 u102 102),(R Z5824 u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u113 Z2934 113),(R Z7271 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4574,(R Z7787 u94 94),(R u43 Z519 43)⟩,⟨Z1456,(R Z5307 u124 124),Z1456,Z1456⟩,⟨(R u107 Z2277 107),Z6332,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3432,(R (R (R Z7364 u16 16) u80 80) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z883,Z4790,Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5450,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3688,(R Z7450 u28 28),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,Z7628,(R u65 Z117 65)⟩,⟨(R u70 Z1124 70),(R Z4952 u87 87),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2017 u47 47),Z5688,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2834 u127 127),(R Z7134 u28 28),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z341,Z4344,Z7710,Z341⟩,⟨(R Z1252 u87 87),Z5212,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2179,Z5972,Z2179,Z2179⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7309 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4626 u102 102),Z7813,(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1521 29),(R Z5334 u87 87),(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u45 Z2331 45),(R Z6458 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R (R Z7384 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z971,(R Z4814 u87 87),Z971,Z971⟩,⟨(R Z1780 u102 102),(R Z5482 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2616 113),(R Z6792 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3759,Z7470,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z172,(R Z4092 u102 102),(R Z7650 u28 28),Z172⟩,⟨Z1159,(R Z4974 u87 87),Z1159,Z1159⟩,⟨Z2049,(R Z5763 u102 102),Z2049,Z2049⟩,⟨Z2859,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z378 u16 16),(R Z4394 u87 87),(R Z7742 u28 28),(R Z378 u16 16)⟩,⟨(R u26 Z1327 26),(R (R Z5232 u87 87) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6204,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u126 Z3195 126),(R (R Z7328 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,Z4696,(R Z7841 u64 64),Z618⟩,⟨(R u63 (R u29 Z1585 29) 63),Z5384,(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R Z2486 u80 80),(R Z6572 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3575,(R Z7402 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z1002,Z4861,Z1002,Z1002⟩,⟨Z1849,(R (R Z5524 u87 87) u102 102),Z1849,Z1849⟩,⟨Z2667,Z6824,Z2667,Z2667⟩,⟨Z3810,Z7507,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,Z7576,(R u65 Z25 65)⟩,⟨Z1033,Z4889,Z1033,Z1033⟩,⟨Z1880,(R (R Z5561 u87 87) u102 102),Z1880,Z1880⟩,⟨(R u113 Z2720 113),(R Z6868 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4228,Z7676,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1212,Z5024,Z1212,Z1212⟩,⟨Z2069,(R Z5799 u124 124),Z2069,Z2069⟩,⟨Z2885,(R Z7250 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z475 26),(R Z4504 u124 124),(R Z7772 u94 94),(R u26 Z475 26)⟩,⟨Z1401,(R Z5285 u102 102),Z1401,Z1401⟩,⟨(R u43 Z2246 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3327,(R (R Z7351 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z773 u80 80),Z4772,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5423 u87 87) u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z6733,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3656,(R Z7433 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3996 u87 87),Z7608,(R u65 Z65 65)⟩,⟨Z1096,Z4933,Z1096,Z1096⟩,⟨(R u109 Z1931 109),Z5667,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2783 u102 102),(R (R Z7064 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4296,(R Z7695 u28 28),(R (R u70 Z296 70) u102 102)⟩,⟨Z1240,Z5193,Z1240,Z1240⟩,⟨Z2100,(R (R Z5832 u102 102) u124 124),Z2100,Z2100⟩,⟨(R u26 Z2950 26),(R (R Z7296 u16 16) u80 80),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4579 u124 124),(R Z7792 u94 94),(R u107 Z542 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5318,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2310 45),Z6352,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3437,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z922,Z4795,Z922,Z922⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5466,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R (R Z6775 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3710,(R Z7455 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u124 124),(R Z7634 u94 94),(R u65 Z127 65)⟩,⟨(R u70 Z1133 70),(R Z4958 u102 102),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2022 u47 47),(R Z5695 u124 124),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7141 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z349 u87 87),Z4352,(R Z7726 u64 64),(R Z349 u87 87)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5216,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R Z2202 u110 110),(R Z5992 u28 28),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3054,(R (R Z7315 u16 16) u80 80),Z3054,Z3054⟩⟩,⟨⟨Z594,(R Z4636 u102 102),Z7819,Z594⟩,⟨(R u29 Z1573 29),Z5354,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6468,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3506,(R (R Z7388 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z984 u87 87),(R Z4820 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1802 43),Z5488,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2633,(R Z6805 u64 64),Z2633,Z2633⟩,⟨Z3763,Z7479,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z176,Z4106,(R Z7655 u94 94),Z176⟩,⟨Z1164,Z4993,Z1164,Z1164⟩,⟨Z2053,Z5769,Z2053,Z2053⟩,⟨Z2867,(R Z7193 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z383 70),(R Z4402 u87 87),(R (R Z7747 u28 28) u64 64),(R u70 Z383 70)⟩,⟨(R Z1381 u28 28),Z5251,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2229 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4712 u124 124),(R Z7848 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1589,(R Z5390 u102 102),Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,Z7412,Z3591,Z3591⟩⟩,⟨⟨Z1017,(R Z4865 u124 124),Z1017,Z1017⟩,⟨Z1858,(R Z5528 u87 87),Z1858,Z1858⟩,⟨(R Z2676 u124 124),(R Z6846 u28 28),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3817,(R Z7526 u28 28),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7588 u28 28) u94 94),(R u65 Z29 65)⟩,⟨Z1038,(R Z4895 u124 124),Z1038,Z1038⟩,⟨Z1884,(R Z5567 u87 87),Z1884,Z1884⟩,⟨Z2734,(R Z6877 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z231 65),Z4240,(R Z7681 u64 64),(R u65 Z231 65)⟩,⟨Z1216,(R Z5030 u102 102),Z1216,Z1216⟩,⟨Z2082,Z5807,Z2082,Z2082⟩,⟨Z2889,(R Z7254 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z492 78),Z4556,(R Z7776 u94 94),(R u78 Z492 78)⟩,⟨Z1408,(R (R Z5289 u102 102) u124 124),Z1408,Z1408⟩,⟨(R u43 Z2250 43),Z6302,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3339,(R (R (R Z7356 u16 16) u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4778,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1660,(R Z5427 u87 87),Z1660,Z1660⟩,⟨(R u49 Z2530 49),(R Z6755 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3675,Z7440,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,Z7614,(R u65 Z69 65)⟩,⟨Z1102,Z4942,Z1102,Z1102⟩,⟨Z1955,Z5675,Z1955,Z1955⟩,⟨(R u63 Z2795 63),Z7070,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z309,Z4324,(R Z7699 u94 94),Z309⟩,⟨Z1244,Z5199,Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5843,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2978 126),(R (R Z7300 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4602,Z7803,(R u107 Z551 107)⟩,⟨(R u29 Z1469 29),Z5322,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R (R Z7374 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z933 u90 90),Z4803,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1749,(R Z5470 u124 124),Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z6779,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3719,(R Z7459 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4066 u87 87),Z7640,Z141⟩,⟨(R Z1143 u94 94),Z4962,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2032,(R Z5753 u102 102),Z2032,Z2032⟩,⟨Z2843,(R (R Z7176 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z353,(R Z4360 u124 124),(R (R Z7733 u28 28) u94 94),Z353⟩,⟨(R u26 Z1313 26),(R Z5223 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2206 u110 110),(R Z6028 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3076 u28 28),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z607,Z4658,(R Z7831 u64 64),Z607⟩,⟨Z1577,(R Z5374 u102 102),Z1577,Z1577⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6484,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3525,(R (R Z7392 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z989,Z4839,Z989,Z989⟩,⟨(R u107 Z1819 107),Z5494,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z6812,Z2648,Z2648⟩,⟨Z3773,Z7484,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z182,Z4192,(R (R Z7659 u64 64) u94 94),Z182⟩,⟨Z1173,Z4998,Z1173,Z1173⟩,⟨Z2057,Z5775,Z2057,Z2057⟩,⟨Z2873,(R Z7201 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z4412 u87 87) u124 124),(R Z7754 u28 28),(R u70 Z391 70)⟩,⟨Z1387,(R Z5255 u124 124),Z1387,Z1387⟩,⟨(R u107 Z2234 107),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7337 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4737 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1604,(R (R Z5394 u102 102) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z6614,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,Z7416,Z3617,Z3617⟩⟩,⟨⟨Z1021,Z4871,Z1021,Z1021⟩,⟨Z1863,(R Z5544 u87 87),Z1863,Z1863⟩,⟨(R Z2680 u124 124),(R Z6850 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3828,(R Z7533 u94 94),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R Z7560 u64 64),(R u1 Z18 1)⟩,⟨Z1026,(R Z4878 u102 102),Z1026,Z1026⟩,⟨Z1870,(R Z5552 u87 87),Z1870,Z1870⟩,⟨(R Z2705 u61 61),Z6856,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z188,Z4206,Z7664,Z188⟩,⟨Z1205,Z5015,Z1205,Z1205⟩,⟨Z2062,(R Z5789 u102 102),Z2062,Z2062⟩,⟨Z2878,(R Z7238 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),(R Z4484 u102 102),(R Z7761 u28 28),(R u65 Z434 65)⟩,⟨Z1392,Z5272,Z1392,Z1392⟩,⟨(R u107 Z2239 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3306 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4745,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5405 u124 124),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),Z6674,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,Z7423,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7599 u94 94),(R u1 Z38 1)⟩,⟨Z1065,Z4925,Z1065,Z1065⟩,⟨Z1889,(R (R Z5574 u87 87) u124 124),Z1889,Z1889⟩,⟨Z2757,(R (R Z7056 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4258 u87 87),(R (R Z7688 u28 28) u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1221,(R Z5039 u124 124),Z1221,Z1221⟩,⟨Z2093,(R Z5819 u102 102),Z2093,Z2093⟩,⟨(R u49 Z2895 49),(R Z7263 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z509 u90 90),Z4568,(R Z7783 u94 94),(R Z509 u90 90)⟩,⟨Z1444,(R Z5300 u124 124),Z1444,Z1444⟩,⟨(R u107 Z2272 107),Z6320,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3395,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4785 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5447,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3683,(R Z7447 u28 28),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,Z7623,(R u1 Z104 1)⟩,⟨Z1113,Z4947,Z1113,Z1113⟩,⟨(R Z1969 u6 6),(R Z5683 u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2810,(R Z7098 u94 94),Z2810,Z2810⟩⟩,⟨⟨Z331,(R Z4338 u102 102),Z7705,Z331⟩,⟨(R Z1249 u87 87),(R Z5205 u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2176,(R Z5857 u124 124),Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R (R Z7305 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z565,(R Z4611 u124 124),Z7809,Z565⟩,⟨(R (R u29 Z1489 29) u61 61),(R Z5331 u87 87),(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u109 Z2327 109),(R Z6448 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3489,(R (R Z7380 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z959,Z4808,Z959,Z959⟩,⟨Z1773,Z5477,Z1773,Z1773⟩,⟨(R u113 Z2612 113),Z6786,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3739,(R Z7467 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z161,Z4085,(R Z7647 u28 28),Z161⟩,⟨Z1154,(R (R Z4971 u87 87) u102 102),Z1154,Z1154⟩,⟨Z2046,(R Z5758 u124 124),Z2046,Z2046⟩,⟨Z2852,(R (R Z7182 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z4386 u87 87),(R (R Z7738 u28 28) u94 94),(R (R Z375 u6 6) u16 16)⟩,⟨(R u26 Z1324 26),(R Z5229 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2222 43),Z6160,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z3185 126),(R (R Z7324 u16 16) u80 80),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z615,Z4680,Z7837,Z615⟩,⟨(R u63 Z1582 63),(R Z5379 u124 124),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6546 u28 28),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3564,Z7398,Z3564,Z3564⟩⟩,⟨⟨Z996,(R Z4846 u124 124),Z996,Z996⟩,⟨Z1840,(R Z5503 u124 124),Z1840,Z1840⟩,⟨Z2661,(R Z6820 u94 94),Z2661,Z2661⟩,⟨Z3799,(R Z7492 u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z7571,(R u65 Z22 65)⟩,⟨Z1030,Z4884,Z1030,Z1030⟩,⟨Z1877,(R (R Z5556 u87 87) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z6864,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z192,Z4216,Z7673,Z192⟩,⟨Z1209,(R Z5021 u102 102),Z1209,Z1209⟩,⟨Z2066,(R (R Z5793 u102 102) u124 124),Z2066,Z2066⟩,⟨Z2882,Z7246,Z2882,Z2882⟩⟩,⟨⟨Z455,Z4496,(R (R Z7767 u28 28) u64 64),Z455⟩,⟨Z1397,Z5280,Z1397,Z1397⟩,⟨(R u43 Z2243 43),(R (R Z6280 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,(R (R Z7347 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z764,Z4768,Z764,Z764⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5419 u87 87),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2520 113),Z6690,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3652,Z7427,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3984,(R Z7603 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1093 u93 93),Z4930,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1899 45),Z5663,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2773,(R (R Z7061 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u70 Z285 70),(R Z4282 u102 102),(R Z7692 u28 28),(R u70 Z285 70)⟩,⟨Z1227,Z5047,Z1227,Z1227⟩,⟨(R Z2097 u102 102),(R (R Z5825 u102 102) u124 124),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2937 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4576,(R Z7788 u94 94),(R u43 Z521 43)⟩,⟨(R Z1460 u90 90),(R Z5313 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2299 45),Z6344,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3433,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u26 Z894 26),(R Z4791 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5451 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3691,(R Z7451 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4037 u124 124),(R Z7629 u64 64),(R u65 Z118 65)⟩,⟨Z1125,Z4954,Z1125,Z1125⟩,⟨(R Z2018 u47 47),Z5689,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7137 u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z344,Z4346,(R Z7711 u64 64),Z344⟩,⟨Z1253,Z5213,Z1253,Z1253⟩,⟨Z2195,Z5976,Z2195,Z2195⟩,⟨(R u107 Z3041 107),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4628 u102 102),Z7815,(R Z589 u28 28)⟩,⟨(R u29 (R u26 Z1524 26) 29),(R Z5335 u87 87),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u45 Z2334 45),Z6462,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,(R (R Z7385 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z972,(R Z4816 u87 87),Z972,Z972⟩,⟨(R Z1782 u102 102),(R Z5483 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),Z6794,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3760,Z7474,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z173,Z4096,(R Z7652 u94 94),Z173⟩,⟨Z1160,(R Z4975 u87 87),Z1160,Z1160⟩,⟨Z2050,(R Z5764 u102 102),Z2050,Z2050⟩,⟨(R Z2864 u64 64),Z7190,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4396 u87 87),(R Z7743 u28 28),(R (R Z379 u6 6) u16 16)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5248,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u107 Z2226 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7329 u16 16) u80 80),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4698 u124 124),Z7843,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1586 29),Z5385,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u49 Z2495 49),(R Z6580 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,Z7406,Z3578,Z3578⟩⟩,⟨⟨Z1005,Z4862,Z1005,Z1005⟩,⟨Z1850,(R Z5525 u87 87),Z1850,Z1850⟩,⟨Z2670,(R Z6828 u64 64),Z2670,Z2670⟩,⟨Z3811,(R Z7511 u64 64),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7577 u64 64),(R u65 Z26 65)⟩,⟨Z1035,Z4890,Z1035,Z1035⟩,⟨Z1881,(R (R Z5562 u87 87) u102 102),Z1881,Z1881⟩,⟨(R u113 Z2725 113),Z6870,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4232,(R Z7677 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1213,Z5025,Z1213,Z1213⟩,⟨Z2072,Z5802,Z2072,Z2072⟩,⟨Z2886,(R Z7251 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R Z481 u14 14),Z4553,(R Z7773 u94 94),(R Z481 u14 14)⟩,⟨Z1403,(R Z5286 u102 102),Z1403,Z1403⟩,⟨(R u43 Z2247 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3328,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z774 u80 80),Z4774,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5424 u87 87),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z6734,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3671,(R Z7434 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4002,(R Z7611 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1097,(R Z4934 u124 124),Z1097,Z1097⟩,⟨(R u109 Z1936 109),Z5668,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2787,(R (R Z7065 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4314 u87 87),(R (R Z7696 u28 28) u64 64),Z300⟩,⟨Z1241,(R Z5194 u87 87),Z1241,Z1241⟩,⟨(R Z2101 u102 102),Z5838,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2960,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z545 107),(R Z4580 u124 124),(R (R Z7793 u64 64) u94 94),(R u107 Z545 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5319 u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6354,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3439,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z930 u90 90),(R Z4796 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,Z5467,Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R Z6776 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3712,(R Z7456 u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,Z7635,(R u65 Z128 65)⟩,⟨Z1134,Z4959,Z1134,Z1134⟩,⟨Z2025,Z5698,Z2025,Z2025⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7144 u64 64) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z350 u87 87),Z4354,Z7728,(R Z350 u87 87)⟩,⟨(R Z1304 u90 90),Z5217,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2203 u110 110),Z6010,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3073 u64 64),(R (R Z7316 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4640 u102 102) u124 124),(R Z7822 u64 64),Z599⟩,⟨(R u29 Z1574 29),Z5357,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨Z2435,Z6474,Z2435,Z2435⟩,⟨Z3517,(R (R Z7389 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z985 u87 87),(R Z4821 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1807,Z5489,Z1807,Z1807⟩,⟨Z2645,Z6806,Z2645,Z2645⟩,⟨Z3764,Z7480,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z177,Z4108,(R Z7656 u94 94),Z177⟩,⟨Z1165,(R Z4994 u102 102),Z1165,Z1165⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨Z2868,Z7194,Z2868,Z2868⟩⟩,⟨⟨Z385,(R Z4404 u87 87),(R Z7749 u28 28),Z385⟩,⟨(R Z1382 u28 28),Z5252,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2230 107),(R (R Z6246 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4734,(R Z7850 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 Z1590 63),(R Z5391 u102 102),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R Z7413 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z1018,(R Z4868 u102 102),Z1018,Z1018⟩,⟨Z1859,(R (R Z5529 u87 87) u124 124),Z1859,Z1859⟩,⟨Z2677,(R (R Z6847 u28 28) u64 64),Z2677,Z2677⟩,⟨Z3818,(R Z7529 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7593 u28 28),(R u65 Z30 65)⟩,⟨Z1039,(R Z4898 u124 124),Z1039,Z1039⟩,⟨Z1885,(R Z5568 u87 87),Z1885,Z1885⟩,⟨Z2737,(R Z6882 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z232 65),(R Z4242 u124 124),Z7682,(R u65 Z232 65)⟩,⟨Z1217,(R Z5031 u102 102),Z1217,Z1217⟩,⟨Z2083,(R Z5808 u124 124),Z2083,Z2083⟩,⟨Z2890,(R Z7255 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z496 78),(R Z4558 u102 102),(R Z7777 u94 94),(R u78 Z496 78)⟩,⟨Z1409,Z5294,Z1409,Z1409⟩,⟨(R u43 Z2251 43),Z6304,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3357,(R (R (R Z7357 u16 16) u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1669,(R (R Z5428 u87 87) u124 124),Z1669,Z1669⟩,⟨(R u49 Z2532 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3677,Z7442,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R Z7617 u64 64),(R u65 Z70 65)⟩,⟨Z1104,Z4943,Z1104,Z1104⟩,⟨Z1964,Z5676,Z1964,Z1964⟩,⟨(R u63 Z2796 63),(R Z7073 u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z310,Z4330,(R Z7700 u94 94),Z310⟩,⟨Z1245,(R Z5200 u102 102),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5844 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2989 126),(R (R Z7301 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4604,Z7804,(R u107 Z554 107)⟩,⟨(R u29 Z1471 29),Z5323,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),(R Z6400 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,(R (R Z7375 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z934 u90 90),Z4804,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,(R Z5473 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z6780,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3722,(R (R Z7460 u64 64) u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z152,(R Z4068 u87 87),(R Z7642 u64 64),Z152⟩,⟨Z1149,(R Z4963 u124 124),Z1149,Z1149⟩,⟨Z2035,Z5754,Z2035,Z2035⟩,⟨Z2844,(R (R Z7177 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z359,(R Z4374 u87 87),(R (R Z7734 u28 28) u94 94),Z359⟩,⟨(R u26 Z1314 26),(R Z5225 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2212 43),(R (R Z6108 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7320 u16 16) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z611,(R Z4664 u124 124),Z7833,Z611⟩,⟨Z1578,Z5375,Z1578,Z1578⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6486,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3534,(R (R Z7393 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z990,(R Z4841 u102 102),Z990,Z990⟩,⟨(R u107 Z1827 107),Z5495,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2649,Z6813,Z2649,Z2649⟩,⟨Z3774,(R Z7485 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z184,Z4194,Z7660,Z184⟩,⟨Z1201,(R Z4999 u124 124),Z1201,Z1201⟩,⟨Z2058,(R Z5776 u124 124),Z2058,Z2058⟩,⟨Z2874,Z7220,Z2874,Z2874⟩⟩,⟨⟨(R u70 Z392 70),Z4474,(R Z7755 u28 28),(R u70 Z392 70)⟩,⟨Z1388,Z5268,Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7338 u16 16) u80 80),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4741,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5398,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),Z6618,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,Z7417,Z3618,Z3618⟩⟩,⟨⟨Z1022,Z4872,Z1022,Z1022⟩,⟨Z1864,(R Z5545 u87 87),Z1864,Z1864⟩,⟨Z2681,(R Z6851 u94 94),Z2681,Z2681⟩,⟨Z3829,(R Z7534 u94 94),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33481 ok33481)
