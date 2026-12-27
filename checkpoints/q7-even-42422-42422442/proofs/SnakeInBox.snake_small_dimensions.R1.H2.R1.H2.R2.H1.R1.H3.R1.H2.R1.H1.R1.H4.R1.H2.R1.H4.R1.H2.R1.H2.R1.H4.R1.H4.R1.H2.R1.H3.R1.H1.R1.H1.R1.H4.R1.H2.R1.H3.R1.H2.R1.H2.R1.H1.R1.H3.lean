import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s44168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 129754318340146) (lf 57349)) (node (lf 12953329823) (lf 1008913531397734458) (lf 12953329823) (lf 12953329823)) (node (lf 105565935583390) (lf 8265060173910305767468) (lf 105565935583390) (lf 105565935583390)) (node (lf 1024093) (lf 90169080578056) (lf 1024093) (lf 1024093))) (node (node (lf 92918464454791) (lf 3473751) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 9297870661063897497616) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035269) (lf 9298113876334496874550) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 107761535320076) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955787) (lf 878307490117713936) (lf 113810124955787) (lf 113810124955787)) (node (lf 1360147563826954254) (lf 9297915704756752678942) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 113813078204559) (lf 950337596096102412) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 91270202916902) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080563207) (lf 1134999473396146216) (lf 2080563207) (lf 2080563207)) (node (lf 101717107957927) (lf 7822230227550390878248) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540279456575832086) (lf 1004396186532397094) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 1007675) (lf 127554355527716) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3162419) (lf 15839248492) (lf 1597587)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 7084387492795500675124) (lf 1614019) (lf 1614019)) (node (lf 15101304993) (lf 12751798280) (lf 15101304993) (lf 15101304993))) (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 7600833256674315042832) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772262603) (lf 8265096210403906191418) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 738668407435853838) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 878294296917508126) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319406406267060242) (lf 8264952079822667284510) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535388905489) (lf 950349690858405902) (lf 44535388905489) (lf 44535388905489)) (node (lf 8255332403) (lf 127554087092272) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805747849) (lf 1008913530458210348) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 8264979106917989695528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 14161526832) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 12752044070) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 1135017070347386952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 7600977391653600460852) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 9002677717688710758412) (lf 1925283) (lf 1925283))) (node (node (lf 3020038157) (lf 3449251) (lf 3020038157) (lf 3020038157)) (node (lf 26941055131685) (lf 8264961079325340647440) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 9298113881832055013440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817677) (lf 954870333990141982) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579221) (lf 7379562407478526738462) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 14161182740) (lf 114912724066449) (lf 114912724066449)) (node (lf 64328208916533) (lf 15839002732) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 253979) (lf 1008905283517022260) (lf 253979) (lf 253979)) (node (lf 12953526455) (lf 9298077839840896450600) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 14161674320) (lf 680011) (lf 680011)) (node (lf 3227907) (lf 107763548586026) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 1008922877850550356) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 7379562420672666271798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 8560036924712169029644) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129753983303844) (lf 8265060158517142978576) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306960629901) (lf 9298167936022699835476) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 101165002326036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704425491) (lf 864783491727163427) (lf 5704425491) (lf 5704425491)) (node (lf 101716973625493) (lf 9298167906335885885470) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 122608701145156) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259766) (lf 765702099828031524) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1288046537603203086) (lf 1008906378532118582) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 105015911211163) (lf 8264961094718503436332) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 5239505895649074839560) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 13153894448) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 114361557975096) (lf 1138821)) (node (lf 123708011454623) (lf 900825489529700416) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926222979120) (lf 9298086849239174463532) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 91268592222216) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111943) (lf 3490139) (lf 110512261111943) (lf 110512261111943)) (node (lf 89464347790445215167578120) (lf 6862945479326081286160) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128106595131529) (lf 7600923351756606799930) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 130851279847436) (lf 16577847527) (lf 16577847527))) (node (node (lf 927820697673220230) (lf 927848735286345744) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477609) (lf 7084324430306089467934) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 950350790235832332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958125) (lf 104464746020902) (lf 1958125) (lf 1958125))) (node (node (lf 1237127) (lf 864785690750451747) (lf 1237127) (lf 1237127)) (node (lf 135802505339063) (lf 7084369471799921393704) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 14966636582) (lf 2023641) (lf 2023641)) (node (lf 16980598971) (lf 765703199339659302) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 127556503011396) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 8264979113515059462196) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962452104) (lf 6715425569931664982032) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8634004080183119200394) (lf 7600959383852160712768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 855777397218557966) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389073414974177288) (lf 878296495940796446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816485367955) (lf 7527091324072197799966) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858317001) (lf 1004396184921784334) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 828760198708920370) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563844233) (lf 1135014320024813612) (lf 14563844233) (lf 14563844233)) (node (lf 3825655861) (lf 7600923341861002149928) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1071972721737187378) (lf 6510288969) (lf 6510288969)) (node (lf 1139548161054703836) (lf 129753513033766) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 3691323431) (lf 1008918479804039244) (lf 3691323431) (lf 3691323431)) (node (lf 8412670170696942895236) (lf 7822347327737772490804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 828750301762093068) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 7822257235954015617040) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 8265096218100487585864) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 90169885884436) (lf 16846250155) (lf 16846250155))) (node (node (lf 936828446616682632) (lf 1008913529518686238) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 8265006123018195828766) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206729) (lf 1062965520469164052) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461525) (lf 127556100817000) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671579275) (lf 1135006073083625524) (lf 10671579275) (lf 10671579275)) (node (lf 12416622761) (lf 9298113868637915480104) (lf 12416622761) (lf 12416622761)) (node (lf 614427) (lf 15839420524) (lf 614427) (lf 614427)) (node (lf 3293443) (lf 130853293113386) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 1135030259721961507) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874309) (lf 8265006136212335362102) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 104463000272908) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080514063) (lf 711647910458277904) (lf 2080514063) (lf 2080514063)) (node (lf 129753983254668) (lf 8265096187314162008080) (lf 129753983254668) (lf 129753983254668)) (node (lf 8707854109071898132620) (lf 122606285029384) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 129752305074196) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645083369476) (lf 918826688060915747) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 828761849185206420) (lf 7084324435803647606824) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134705007206549) (lf 1004393987374891044) (lf 134705007206549) (lf 134705007206549)) (node (lf 206715971502136) (lf 104464610885668) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1288046537603203086) (lf 864793387331960867) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 855786745484361882) (lf 8264979109117012951084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 8559919828922833928200) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 15972810800) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 882809992917844024) (lf 1138823)) (node (lf 1008911880453079184) (lf 918839888039215168) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926222979120) (lf 6863008549512073887796) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843423) (lf 93467615510536) (lf 1843423) (lf 1843423))) (node (node (lf 11342520453) (lf 3440993) (lf 11342520453) (lf 11342520453)) (node (lf 128104447402149) (lf 8264898028930557345808) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 8265042167208377647162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 9002947933666353479692) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 9297933719155262193694) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 14161117196) (lf 1712209) (lf 1712209)) (node (lf 1958097) (lf 93469226172458) (lf 1958097) (lf 1958097))) (node (node (lf 10671546503) (lf 900827139401121836) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841239) (lf 7822239234749645635624) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 14161362986) (lf 1728663) (lf 1728663)) (node (lf 2072701) (lf 104464745103398) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 129756331606096) (lf 4630618117)) (node (lf 95119098552453) (lf 927851487487967304) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 7600923348458071916596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 639588116121894924) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 7527082309176361648144) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710733) (lf 7600977398250670227520) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 936826793187737614) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 864777994168983582) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213631667) (lf 9297978755151535980574) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 1004410478573158414) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679253) (lf 104465953980472) (lf 7852679253) (lf 7852679253))) (node (node (lf 14564139145) (lf 864790095440904244) (lf 14564139145) (lf 14564139145)) (node (lf 35737953542185) (lf 7527172394363048755240) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 116011228921912) (lf 14564368585) (lf 14564368585)) (node (lf 3129454) (lf 9002947947960004640806) (lf 3129454) (lf 3129454)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 1008919577168183374) (lf 127004935774343) (lf 127004935774343)) (node (lf 6912811079) (lf 9298113875234985246772) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 936836692819181580) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 7527136352371890192400) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 8265069198701746569292) (lf 121510062301381) (lf 121510062301381)) (node (lf 59930162339885) (lf 93468420816916) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1543675923) (lf 1135014319085289502) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 9298059819944828796958) (lf 64324987297813) (lf 64324987297813)) (node (lf 8265082710607389065360) (lf 122606956314666) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1135041812513980628) (lf 1044949473497514064) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 837756402512576650) (lf 864791188510081078) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414162721943142426) (lf 7822230229749414133804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810643) (lf 16376291444) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1098976173398310960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 6198817656675055681552) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 9298059833138968330294) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 97865930522636) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 878296495001272336) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288653839) (lf 6641584558137745408030) (lf 3288653839) (lf 3288653839)) (node (lf 61028331806735) (lf 122604673695752) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 765702107344224292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925125) (lf 954855485616750627) (lf 12147925125) (lf 12147925125)) (node (lf 1098977826827436180) (lf 7822194198753371848744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 14161313828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693417238545760312) (lf 97867541135396) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 105014032031887) (lf 918836589504331834) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126002723126591642) (lf 7600923344060025405484) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 738678308946083848) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 127556100358192) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 8781532985775163473976) (lf 1204363)) (node (lf 1351843) (lf 927847087293972544) (lf 1351843) (lf 1351843)) (node (lf 12953526433) (lf 7600878312461798129716) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401323098192) (lf 1044909887320358920) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 6862963493724590800912) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 9298077849736501100602) (lf 5302231115) (lf 5302231115)) (node (lf 7047274537) (lf 10738581518) (lf 7047274537) (lf 7047274537))) (node (node (lf 26939175854089) (lf 1134996725959720976) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 7379508364282998194206) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412361) (lf 1044957718492545036) (lf 53331750412361) (lf 53331750412361)) (node (lf 1908945) (lf 1310768) (lf 1908945) (lf 1908945))) (node (node (lf 10134659209) (lf 927848737165393964) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 7379535391378320605224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 116010825220144) (lf 2023623) (lf 2023623)) (node (lf 1711436586065690716) (lf 855785095410679846) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 130857453863016) (lf 9463472261)) (node (lf 99517413499013) (lf 1008916280780783688) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 7600959377255090946100) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 7674485122781442850828) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 9297969740255699828752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 7822347334334842257472) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 12751847438) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059465) (lf 900827138461597726) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 7600896314765679738910) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573265) (lf 1071979316391034894) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564565) (lf 1556640) (lf 7852564565) (lf 7852564565))) (node (node (lf 972878684649324680) (lf 927840490224205876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115288719541) (lf 9298059825442386935848) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777865) (lf 1728702) (lf 1777865) (lf 1777865)) (node (lf 16980385985) (lf 9002812842170206535722) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 1035920284480454790) (lf 1135020368882270286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512007) (lf 7600896327959819272246) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 90169349013516) (lf 7852564549) (lf 7852564549))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125925) (lf 9298023783451228373008) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 9298167931624653324364) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 9932505108) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 810740295393411107) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 8265069173412979130398) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990867) (lf 1728672) (lf 1990867) (lf 1990867)) (node (lf 9298262528114529304756) (lf 91270471270436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 156136825372684) (lf 954863182198259747) (lf 156136825372684) (lf 156136825372684)) (node (lf 11585104749883086422042) (lf 7084369473998944649260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827019) (lf 129757338910828) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 1044936275599491120) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3539285) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727649128485) (lf 6862900443329807499280) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 7822347328837284118582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 7674674273965792755724) (lf 7047274567) (lf 7047274567))) (node (node (lf 113809185431691) (lf 819734301515366416) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436199) (lf 7527028273677414498334) (lf 7449436199) (lf 7449436199)) (node (lf 12322920481182758518798) (lf 116011228528648) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 909419) (lf 104464611803172) (lf 909419) (lf 909419))) (node (node (lf 954862087049461892) (lf 1008898686447255592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1396146674501828646) (lf 6862999535715749363752) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 729111) (lf 1044957720103157796) (lf 729111) (lf 729111)) (node (lf 8389615723) (lf 8560118002699601379364) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627843104910) (lf 954870335869190202) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691372703) (lf 7527172396562072010796) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 104464343171080) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 101167015591986) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 134152364916786) (lf 90119)) (node (lf 15100813471) (lf 1135009371618508858) (lf 15100813471) (lf 15100813471)) (node (lf 105565935550622) (lf 9298077842039919706156) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499207) (lf 3490135) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728186064937) (lf 6346436645261274316816) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 9298167919530025418806) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 114358605185036) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955783) (lf 900827137522073616) (lf 113810124955783) (lf 113810124955783)) (node (lf 1360147563424301070) (lf 6641602572536254922782) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 131405532717199) (lf 1004380791624548364) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 801732003874881574) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691241495) (lf 1135014319756378152) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 8264952085320225423400) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 122606686961702) (lf 1777875) (lf 1777875)) (node (lf 8255332411) (lf 129753378816036) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 15973466222) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1008911876090232867) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 7379535397975390371892) (lf 1630403) (lf 1630403)) (node (lf 15101272225) (lf 107761266884616) (lf 15101272225) (lf 15101272225))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 1044928033423917192) (lf 7822194185559232315408) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 9298113878533520130106) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 90169483231246) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398541) (lf 774706000279396382) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619602099) (lf 9297969747952281223198) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395921) (lf 1004392886386851854) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 129753110380592) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416458901) (lf 1135001672419213347) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 9297996775047603634216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 14966833200) (lf 6510288981) (lf 6510288981)) (node (lf 16980549869) (lf 107763280150566) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 927853686511222860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 7822338320538517733428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 738678309214519308) (lf 1990851) (lf 1990851))) (node (node (lf 5167521805) (lf 3473785) (lf 5167521805) (lf 5167521805)) (node (lf 26941055131661) (lf 9297978747454954586128) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 9298167925027583557696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 936853185627815950) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817673) (lf 1008893184392323102) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 7527136360068471586846) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206733) (lf 14966489108) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 15973220462) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 483355) (lf 1008905279020490804) (lf 483355) (lf 483355)) (node (lf 12416639145) (lf 8265069178910537269288) (lf 12416639145) (lf 12416639145)) (node (lf 1007699) (lf 14966980688) (lf 1007699) (lf 1007699)) (node (lf 3252619) (lf 114360618450986) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 1135023662652096547) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 93467883945996) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 9298077826646756917264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 122605076635662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 7674674278363839266836) (lf 16980484325) (lf 16980484325))) (node (node (lf 3556941829) (lf 864783498371137576) (lf 3556941829) (lf 3556941829)) (node (lf 134702591025317) (lf 6641602578033813061672) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 114359947386960) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852597305) (lf 93469494558756) (lf 7852597305) (lf 7852597305))) (node (node (lf 157232243359766) (lf 1008913531129298998) (lf 157232243359766) (lf 157232243359766)) (node (lf 138001528610987) (lf 9297978762848117375020) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 6124949611188743929864) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 13959299120) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 127555697705016) (lf 1204357)) (node (lf 12953329809) (lf 900825483422752832) (lf 12953329809) (lf 12953329809)) (node (lf 175926222979120) (lf 8265096202707324796972) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353237) (lf 7674593206973476683784) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 89464347826477860678582280) (lf 7084306408210998558736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 7822284280641524072506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 134149814779916) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764490) (lf 954842291477176336) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288670225) (lf 7600833264370896437278) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 1004393985764278284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960209) (lf 936839992696242214) (lf 16040960209) (lf 16040960209))) (node (node (lf 1499287) (lf 864785697394393132) (lf 1499287) (lf 1499287)) (node (lf 101717107859607) (lf 7379517376979811090472) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 122608298541094) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 93469628776486) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 129755526299716) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 9297996781644673400884) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 6862999522521609830416) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 828740400520232974) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605750796) (lf 810737553727979550) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213615283) (lf 7600878300367170224158) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573325) (lf 950360685974847502) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315699) (lf 11946688562) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416458889) (lf 819754091852234787) (lf 12416458889) (lf 12416458889)) (node (lf 35737953558569) (lf 7822284270745919422504) (lf 35737953558569) (lf 35737953558569)) (node (lf 794713) (lf 12348710968) (lf 794713) (lf 794713)) (node (lf 25636585582) (lf 130853024677926) (lf 25636585582) (lf 25636585582)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1135019267223158860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 8265069185507607035956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 10738565132) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964941) (lf 8264979093723850162192) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 9298113886230101524552) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 7674584206371291693076) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155233932) (lf 1134993975837745182) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638464533) (lf 9298023791147809767454) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 1071972719723921428) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461493) (lf 129755124072556) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550660251) (lf 1135006070465912884) (lf 12550660251) (lf 12550660251)) (node (lf 12953526441) (lf 9298167911833444024360) (lf 12953526441) (lf 12953526441)) (node (lf 1007643) (lf 15839518828) (lf 1007643) (lf 1007643)) (node (lf 3318163) (lf 134151828045866) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1135030262339436640) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 9298023804341949300790) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 936825693676109836) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 756694357259911184) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288686631) (lf 9298113855443775946768) (lf 3288686631) (lf 3288686631)) (node (lf 8707854107422429315212) (lf 1004392885984198664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 134150351650836) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 918826688061136936) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319140) (lf 7379472340983537303592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134704470204565) (lf 1004396186398179364) (lf 134704470204565) (lf 134704470204565)) (node (lf 206715971371064) (lf 1044925280483147812) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 88521357615247) (lf 864793393975787578) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078634) (lf 9297996777246626889772) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956932425629850) (lf 720654014831771656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293461) (lf 16375513136) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 936853188446388280) (lf 1204359)) (node (lf 303139) (lf 918839882200670272) (lf 303139) (lf 303139)) (node (lf 175926222979120) (lf 7084369478396991160372) (lf 175926222979120) (lf 175926222979120)) (node (lf 1827023) (lf 828737101985349640) (lf 1827023) (lf 1827023))) (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 101716168335497) (lf 9297915697060171284496) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 9298059835337991585850) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 747685508603494414) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 1008885487811190800) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 6715425577628246376478) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523156041) (lf 14966423564) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941737) (lf 11409817642) (lf 1941737) (lf 1941737))) (node (node (lf 12282224791) (lf 918841537910636588) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322675) (lf 8264961092519480180776) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 14966669354) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675347548) (lf 936839987327270950) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 130855843250256) (lf 2483200005)) (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 7822284277342989189172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 6789041407241773760524) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 129205167022219) (lf 7600869285471334072336) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162629) (lf 7822338327135587500096) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 101164599672846) (lf 1925227) (lf 1925227))) (node (node (lf 88520417992845) (lf 864780749256523806) (lf 88520417992845) (lf 88520417992845)) (node (lf 133603213598867) (lf 7084387480700872769566) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448521) (lf 1004417075643023374) (lf 14027448521) (lf 14027448521)) (node (lf 7852679221) (lf 882806692772347960) (lf 7852679221) (lf 7852679221))) (node (node (lf 828750302433935496) (lf 918833290969448500) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362543157) (lf 7600959370658021179432) (lf 4362543157) (lf 4362543157)) (node (lf 1777877) (lf 1044957721445335096) (lf 1777877) (lf 1777877)) (node (lf 25636585582) (lf 11408900138) (lf 25636585582) (lf 25636585582)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 1008919572671742019) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899528711) (lf 9298167918430513791028) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 1044923083876270092) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 7600923328666862616592) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 9298086866831360507980) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 9002776801278559600660) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 774711497837576227) (lf 3422724115) (lf 3422724115)) (node (lf 11363716797751741415444) (lf 7822338308443889827870) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 696403) (lf 14966587440) (lf 696403) (lf 696403)) (node (lf 1135041812513980596) (lf 1098992669026058320) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 156132396138508) (lf 918834390481076278) (lf 156132396138508) (lf 156132396138508)) (node (lf 1414197357163462698) (lf 8264952087519248678956) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1810635) (lf 16376389748) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 12348489776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 6346391609265000529936) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 7822338321638029361206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 9002812825677532119052) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080497671) (lf 810727101253836816) (lf 2080497671) (lf 2080497671)) (node (lf 7449485351) (lf 6715371534432717832222) (lf 7449485351) (lf 7449485351)) (node (lf 12322920481182758551622) (lf 1004403881100640264) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104127393965) (lf 90170691289124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408773) (lf 954855490918711336) (lf 14295408773) (lf 14295408773)) (node (lf 1098979476296204436) (lf 8264916056523206393896) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9002984002601856041108) (lf 14966620196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 7674647265562168016932) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 927843788759089210) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 7822284272944942678060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402717) (lf 87970057420808) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 129755123646512) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 8560226100085774745656) (lf 1335435)) (node (lf 1368227) (lf 927847081589628992) (lf 1368227) (lf 1368227)) (node (lf 106115624272032) (lf 7822239241346715402292) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520556802136) (lf 101164197019656) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 13490266249) (lf 3228003) (lf 13490266249) (lf 13490266249)) (node (lf 128105521160357) (lf 7084324422609508073488) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181279307) (lf 7822347331036307374138) (lf 7181279307) (lf 7181279307)) (node (lf 7047258185) (lf 104464343220238) (lf 7047258185) (lf 7047258185))) (node (node (lf 44531361898505) (lf 1134986279256612880) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225878470707) (lf 7527082316872943042590) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523123217) (lf 1071979316256817164) (lf 44535523123217) (lf 44535523123217)) (node (lf 130857723298000) (lf 12751994928) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10805764233) (lf 1008900880973791267) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 7527109343968265453608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 122607894986800) (lf 1630359) (lf 1630359)) (node (lf 1711436585663037532) (lf 7674674288259443916838) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 130857722298476) (lf 10000343173)) (node (lf 125906229502117) (lf 1135017065582231587) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 7822320306140008218676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 6567707499954620760076) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 6863008529720864587792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 8265069192104676802624) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 114358739402766) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817679) (lf 918841536971112478) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 7822257243650597011486) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027448465) (lf 950349691261059092) (lf 14027448465) (lf 14027448465)) (node (lf 7852564533) (lf 13154648132) (lf 7852564533) (lf 7852564533))) (node (node (lf 972878685320429704) (lf 927840484519862324) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 101717107974313) (lf 7600977385056530694184) (lf 101717107974313) (lf 101717107974313)) (node (lf 761931) (lf 1827006) (lf 761931) (lf 761931)) (node (lf 1843393) (lf 101166478721066) (lf 1843393) (lf 1843393)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 1008922871206674467) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 7822257256844736544822) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 747674507178983436) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 7527172381168909221904) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 8265096221399022469198) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 1098959680723877908) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013756563) (lf 810740302842593320) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 9298086841542593069086) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 1826976) (lf 1728659) (lf 1728659)) (node (lf 1135041811574325428) (lf 7674593222366639472676) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1279072873453092876) (lf 954863182198366262) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11585104749883086422042) (lf 7527091331768779194412) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056415) (lf 130856850538606) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 1062950674377408560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083120300038) (lf 3359063) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 8265069186607118663734) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 8781478918390379118604) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 864770297587589136) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449436175) (lf 7600815249972386922526) (lf 7449436175) (lf 7449436175)) (node (lf 12322920480632667160590) (lf 122608298295304) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927759) (lf 936838893184614436) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 1008898681950724136) (lf 1237015) (lf 1237015)) (node (lf 1396146674501828630) (lf 7084360464600666636328) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 680007) (lf 1062965521542905892) (lf 680007) (lf 680007)) (node (lf 8389615675) (lf 12752027684) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843072142) (lf 1008908577555300387) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911309471) (lf 7822320301741961707564) (lf 105015911309471) (lf 105015911309471)) (node (lf 761941) (lf 1044923083607834632) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 855785096215986226) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 12752191544) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 1135014320964337722) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015844192414) (lf 7822347323339725979692) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 747672308155727880) (lf 15101305037) (lf 15101305037))) (node (node (lf 11342520455) (lf 3359067) (lf 11342520455) (lf 11342520455)) (node (lf 57727649128457) (lf 6641584550441164013584) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 7379562422871689527354) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863))) (node (node (lf 711647915559436422) (lf 918813493921603600) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477613) (lf 6715389548831227346974) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 122606285062156) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407344877774) (lf 828753601639153702) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237139) (lf 837764099630121004) (lf 1237139) (lf 1237139)) (node (lf 135802102669491) (lf 9297969753449839362088) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 1004403883113906214) (lf 1827033) (lf 1827033)) (node (lf 16980599027) (lf 130852890460196) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 3309875) (lf 16376119412) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1008911880586788928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 7600896326860307644468) (lf 1663171) (lf 1663171)) (node (lf 15101206689) (lf 114358336749576) (lf 15101206689) (lf 15101206689))) (node (node (lf 5033287691) (lf 3228009) (lf 5033287691) (lf 5033287691)) (node (lf 8560118005452542083208) (lf 8264916043329066860560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772278987) (lf 9298167921729048674362) (lf 15772278987) (lf 15772278987)) (node (lf 15638257833) (lf 91268994875406) (lf 15638257833) (lf 15638257833))) (node (node (lf 44533509398537) (lf 774708756708950046) (lf 44533509398537) (lf 44533509398537)) (node (lf 100617462112403) (lf 6863008537417445982238) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750363153) (lf 950350790370050062) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 130852622024752) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563942549) (lf 1135001675037114412) (lf 14563942549) (lf 14563942549)) (node (lf 1515577) (lf 7379562412976084877352) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 127558314950704) (lf 5973385289) (lf 5973385289)) (node (lf 16980549853) (lf 114360350015526) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 954875282128011340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 8265060178308352278580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 765699906978791436) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 3506553) (lf 5167751181) (lf 5167751181)) (node (lf 59926672416811) (lf 7084387473004291375120) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 8265060189303468556360) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 828750302298963988) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 1008895937332641822) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 29140480991253) (lf 7600923336363444011038) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 950367283447365652) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576181) (lf 16375873652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959676955) (lf 1008913530995081268) (lf 3959676955) (lf 3959676955)) (node (lf 106115288703145) (lf 9298086847040151207976) (lf 106115288703145) (lf 106115288703145)) (node (lf 679963) (lf 15570985064) (lf 679963) (lf 679963)) (node (lf 3260675) (lf 127554758180906) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 1135023665269669972) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 7600923349557583544374) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 828739301008605196) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973579) (lf 3539327) (lf 1140973579) (lf 1140973579)) (node (lf 129753983303820) (lf 8265069165716397735952) (lf 129753983303820) (lf 129753983303820)) (node (lf 8117504253868195217548) (lf 1004379691844468744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 12751896596) (lf 15906676941) (lf 15906676941))) (node (node (lf 5704425477) (lf 864783491928686632) (lf 5704425477) (lf 5704425477)) (node (lf 134702591025301) (lf 6715389554328785485864) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 122609506451536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7047159865) (lf 828752495148138532) (lf 7047159865) (lf 7047159865))) (node (node (lf 157232243359758) (lf 1135007172595253302) (lf 157232243359758) (lf 157232243359758)) (node (lf 102816351084699) (lf 7084387488397454164012) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 630578717843881992) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 15570108464) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 129754720993336) (lf 1335429)) (node (lf 15100813457) (lf 900827140743299136) (lf 15100813457) (lf 15100813457)) (node (lf 21475369016) (lf 9298113870836938735660) (lf 21475369016) (lf 21475369016)) (node (lf 16980353229) (lf 8560036922513145774088) (lf 16980353229) (lf 16980353229))) (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335525) (lf 7600815242275805528080) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 8265006138411358617658) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 882809989965053964) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764486) (lf 954842291477438480) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477585) (lf 7822194193255813709854) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125265038) (lf 116007872364556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958121) (lf 1044926383753330726) (lf 1958121) (lf 1958121))) (node (node (lf 10671546515) (lf 864785690951942188) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 7527091329569755938856) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 1044957720237375526) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 828753594659766310) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 130855037943876) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 1135014321366990912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734143692805) (lf 7379562419573154644020) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 7674728314962298044424) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 3959791659) (lf 7084360451406527102992) (lf 3959791659) (lf 3959791659)) (node (lf 59928820162635) (lf 8265042170506912530496) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474212521) (lf 9529851918) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389090457605750792) (lf 878300893987373086) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602810945683) (lf 7822239229252087496734) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027448525) (lf 14161133582) (lf 14027448525) (lf 14027448525)) (node (lf 9224480056519836713138) (lf 1062947379332612146) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563942537) (lf 819754099167117364) (lf 14563942537) (lf 14563942537)) (node (lf 4362543159) (lf 8265006128515753967656) (lf 4362543159) (lf 4362543159)) (node (lf 729161) (lf 14161477688) (lf 729161) (lf 729161)) (node (lf 3129466) (lf 134151559610406) (lf 3129466) (lf 3129466)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 1135019269370642508) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 9298086853637220974644) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 104464343203852) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3375485) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 9297996761853464100880) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9298167929425630068808) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 6567806583544469602324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936836693155233928) (lf 1134996726899245086) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864357) (lf 7822320294045380313118) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 122606553661476) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 936856485370658884) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12550627475) (lf 864791188308672547) (lf 12550627475) (lf 12550627475)) (node (lf 864792845495992488) (lf 7084360466799689891884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12765696388744587329562) (lf 15973638254) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3350935) (lf 828760191729549360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3244369) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727649128487) (lf 1135030259721961539) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 7822320307239519846454) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1044912086343614476) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301739535) (lf 878294295977984016) (lf 5301739535) (lf 5301739535)) (node (lf 3288686607) (lf 9298167898639304491024) (lf 3288686607) (lf 3288686607)) (node (lf 8707854109071898083468) (lf 1004393985495842824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 1098982772616101908) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 918841537642201128) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476296319124) (lf 7527046293573482151976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406084) (lf 122606552743972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693417238545760312) (lf 1071946878650023972) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 105014166282395) (lf 864793387533336634) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 7379562415175108132908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 639585917098639368) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 107764890763312) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1062953978012991544) (lf 1335431)) (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 7379517383576880857140) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 9127198728) (lf 1826975) (lf 1826975))) (node (node (lf 11342585993) (lf 3514795) (lf 11342585993) (lf 11342585993)) (node (lf 128105521160359) (lf 6641602564839673528336) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 7822338323837052616762) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 765699907113009166) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 6862999530218191224862) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 936825693877698572) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709713) (lf 1062942981286101034) (lf 15906709713) (lf 15906709713))) (node (node (lf 12282159239) (lf 927836086473162787) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 9297978760649094119464) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 122608298573866) (lf 2023647) (lf 2023647)) (node (lf 1711436586065756268) (lf 1044926379994775590) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 134154378182736) (lf 4630683653)) (node (lf 99517145063557) (lf 1008916278633300040) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 8265006135112823734324) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 837764100167843978) (lf 7822230214356251344912) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 855785093800067086) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 864777994370547742) (lf 114908697059469) (lf 114908697059469)) (node (lf 6863008549520194945170) (lf 7379535385880762466334) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858284177) (lf 1062972117136277518) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389566549) (lf 1044936279357980728) (lf 8389566549) (lf 8389566549))) (node (node (lf 972865490509791368) (lf 918841538447507508) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3825639465) (lf 7822320299542938452008) (lf 3825639465) (lf 3825639465)) (node (lf 15101272265) (lf 1071972722139840568) (lf 15101272265) (lf 15101272265)) (node (lf 2072801) (lf 104465013538858) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4764852231) (lf 3375433) (lf 4764852231) (lf 4764852231)) (node (lf 819747502366670982) (lf 1008919579315667022) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893181639) (lf 7084387493895012302902) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 1062937482385784844) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786292748) (lf 7822284257551779889168) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 801722100888240148) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422740499) (lf 774711505823563816) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 9298077834343338311710) (lf 101716973740197) (lf 101716973740197)) (node (lf 1745107) (lf 101165807853624) (lf 1745107) (lf 1745107)) (node (lf 1135041812513849524) (lf 747687701318516772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1279072873453092876) (lf 927841589735833654) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1414197357163462682) (lf 9297969755648862617644) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 2056413) (lf 122609506697296) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 104465953128496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3473749) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339370061861) (lf 6641539514444890226704) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527523827993837576) (lf 8265060179407863906358) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455))) (node (node (lf 5301854223) (lf 810727102260609040) (lf 5301854223) (lf 5301854223)) (node (lf 7449485327) (lf 6862945487022662680606) (lf 7449485327) (lf 7449485327)) (node (lf 12322785372643846045710) (lf 14161084424) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9298226494919463764140) (lf 828752502127525924) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670933) (lf 954855485616971816) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 9297933724652820332584) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 116011228758052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 101166076067876) (lf 1024123) (lf 1024123))) (node (node (lf 8191075032088930599054) (lf 927848738104918074) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405495) (lf 8265006130714777223212) (lf 106115691405495) (lf 106115691405495)) (node (lf 794717) (lf 828750301493657608) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 130854635290672) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3244337) (lf 13960200272) (lf 1597579)) (node (lf 1400995) (lf 927848738507571264) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 8264961099116549947444) (lf 1597507) (lf 1597507)) (node (lf 193520556802128) (lf 855785093397413896) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7379454313395251101828) (lf 3260771) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 7379472327789397770256) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996939) (lf 8265069188806141919290) (lf 5167996939) (lf 5167996939)) (node (lf 7047258153) (lf 936836692953399310) (lf 7047258153) (lf 7047258153))) (node (node (lf 44533509398543) (lf 1135014318145765392) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031301390908245950482) (lf 7600869293167915466782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 950340894765252622) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 107762877497392) (lf 1990771) (lf 1990771))) (node (node (lf 12416458903) (lf 1008900885470511148) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 7600896320263237877800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 1728560) (lf 2023575) (lf 2023575)) (node (lf 16980599029) (lf 8560118003799113007142) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 134156257230956) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 1135017068199903304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111478853765) (lf 8265042163909842763828) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 6789068428839538032652) (lf 1990891) (lf 1990891))) (node (node (lf 5167489035) (lf 3408249) (lf 5167489035) (lf 5167489035)) (node (lf 1053944578863022218) (lf 7084369458605781860368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 9298086860234290741312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 127552879132686) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 927848736225869854) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 8264979101420431556638) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 950350790772703252) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 13959954512) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878685320413320) (lf 927848737702264884) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12416639157) (lf 7822338313941447966760) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 14161576004) (lf 1007709) (lf 1007709)) (node (lf 16913268928) (lf 9002839863767970807850) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 1008922875703066708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 8264979114614571089974) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 6789149493632830849036) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401546) (lf 3408255) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739076749) (lf 9298059812248247402512) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 9298113889528636407886) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 97866467393556) (lf 15906726093) (lf 15906726093))) (node (node (lf 7748434236364146507923) (lf 810740296400142376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 8265096195010743402526) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 14161526944) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 8560036937906308562980) (lf 16577880247) (lf 16577880247))) (node (node (lf 156136825323532) (lf 1008906378532012067) (lf 156136825323532) (lf 156136825323532)) (node (lf 105015911276715) (lf 7600878308063751618604) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 950373883738456132) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1098979471933243440) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152083120300036) (lf 3408215) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 57728185999397) (lf 7822131135164449013776) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 9298086854736732602422) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 9002839847275296391180) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431687) (lf 864780748316999696) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449403407) (lf 7822176178857304195102) (lf 7449403407) (lf 7449403407)) (node (lf 114912858300559) (lf 1004410478170505224) (lf 114912858300559) (lf 114912858300559)) (node (lf 909415) (lf 1044925284241702948) (lf 909415) (lf 909415))) (node (node (lf 2080563219) (lf 1008913530189774888) (lf 2080563219) (lf 2080563219)) (node (lf 1396146674501730326) (lf 7379508369780556333096) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 679959) (lf 1071972720797663268) (lf 679959) (lf 679959)) (node (lf 1007731) (lf 107763145932836) (lf 1007731) (lf 1007731))) (node (node (lf 8191210140077751713934) (lf 1008908582051905594) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565935583414) (lf 8265042159511796252716) (lf 105565935583414) (lf 105565935583414)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 7674674294856513683506) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 107764488110136) (lf 1106053)) (node (lf 123705863954577) (lf 900825483422728227) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 8265069181109560524844) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 6789149491433807593480) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490004103) (lf 3391835) (lf 13490004103) (lf 13490004103)) (node (lf 57728185999369) (lf 6715371526736136437776) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 7527136375461634375738) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 918841536031588368) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 6862963501421172195358) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 1004392886252634124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960233) (lf 11141382182) (lf 16040960233) (lf 16040960233))) (node (node (lf 1302679) (lf 878304193461829676) (lf 1302679) (lf 1302679)) (node (lf 105015777091751) (lf 6863008542915004121128) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 14161330214) (lf 1777863) (lf 1777863)) (node (lf 16980599019) (lf 134151425392676) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3326259) (lf 114362363281476) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 1008911876090257472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 7822257255745224917044) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 127552476479496) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 9297933711458680799248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893197963) (lf 7527172407557188288576) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 93468018163726) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035244958226898321416) (lf 774706001822973982) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133602945179827) (lf 7084369466302363254814) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396576851988690042896) (lf 1004393985898496014) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662515) (lf 134151156957232) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416360585) (lf 1135001672419401772) (lf 12416360585) (lf 12416360585)) (node (lf 35737953558581) (lf 7527136365566029725736) (lf 35737953558581) (lf 35737953558581)) (node (lf 729173) (lf 14161428530) (lf 729173) (lf 729173)) (node (lf 16980484317) (lf 127554489745446) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 87970325856268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 7527109330774125920272) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8265069196502723313736) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 10738630676) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 1008893184392585246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412517) (lf 7822284265248361283614) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 1044951121959649300) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 114361961283664) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671579283) (lf 1135006070465789987) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 8265096200508301541416) (lf 12953526453) (lf 12953526453)) (node (lf 1007691) (lf 15571083368) (lf 1007691) (lf 1007691)) (node (lf 3285391) (lf 129753781469226) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 1135023662652096579) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 7822284278442500816950) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 9395634188) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140973575) (lf 113262784528419) (lf 1140973575) (lf 1140973575)) (node (lf 1062944631225090188) (lf 9298086833846011674640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 950340894362599432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 107762072190996) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704687637) (lf 878307491728326696) (lf 5704687637) (lf 5704687637)) (node (lf 134702322458773) (lf 6862963506918730334248) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 130856850292846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206715971502168) (lf 11006246948) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 157232243326990) (lf 1135014320695902262) (lf 157232243326990) (lf 157232243326990)) (node (lf 138001260109995) (lf 7600896322462261133356) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131)) (node (lf 3227925) (lf 15838576688) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 134152767569976) (lf 1597573)) (node (lf 15101075617) (lf 918839882200645667) (lf 15101075617) (lf 15101075617)) (node (lf 21475369008) (lf 9298167914032467279916) (lf 21475369008) (lf 21475369008)) (node (lf 1135030266232471756) (lf 9002758780282980319240) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 7822176171160722800656) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 9298023806540972556346) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 936853185493598220) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394254614662) (lf 1008885487810928656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941055115281) (lf 8264916051025648255006) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 9395920908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040927441) (lf 1071947981517602854) (lf 16040927441) (lf 16040927441))) (node (node (lf 12282159251) (lf 878307491996762156) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 7600878305864728363048) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 1071972720931880998) (lf 2023635) (lf 2023635)) (node (lf 1135045111048913082) (lf 11140464678) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 127557308317776) (lf 2483134469)) (node (lf 99517413531813) (lf 918844288233209928) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 720654015100207116) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 7379508356586416799760) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710789) (lf 9298059838636526469184) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638012073) (lf 104463134490638) (lf 15638012073) (lf 15638012073))) (node (node (lf 10035389090457605734408) (lf 878304192522305566) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816619585683) (lf 8264961087021922041886) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858316945) (lf 14966439950) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 12349341752) (lf 2007157) (lf 2007157))) (node (node (lf 14564139169) (lf 819754092724666420) (lf 14564139169) (lf 14564139169)) (node (lf 3825655849) (lf 9298023796645367906344) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 14966784056) (lf 15101272277) (lf 15101272277)) (node (lf 25636585582) (lf 7674728331454972461094) (lf 25636585582) (lf 25636585582)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 954876383787122766) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302198343) (lf 8265096207105371308084) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 882793497290637324) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 7379562399781945344016) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 7822347340931912024140) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 6789167512429386874900) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155217544) (lf 1134993975838007326) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325255864341) (lf 8265042151815214858270) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206673) (lf 122606687879206) (lf 15101206673) (lf 15101206673)) (node (lf 134705544077493) (lf 1098986071956291652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550627467) (lf 864791194952532022) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 7379508371979579588652) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 15973736558) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 11945787440) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133315338245) (lf 3375445) (lf 40133315338245) (lf 40133315338245)) (node (lf 31338833174537) (lf 1135030264486920288) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 6789203536828359393292) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497675) (lf 774708755769425936) (lf 2080497675) (lf 2080497675)) (node (lf 7449485355) (lf 6346436652957855711262) (lf 7449485355) (lf 7449485355)) (node (lf 1695823) (lf 1004396184519131144) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 747687708834709540) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 927848736896958504) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 7600833269868454576168) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1004403882979688484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206715166064696) (lf 6789203550022498926628) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 105014166282383) (lf 878307492936286266) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998013082) (lf 7527136367765052981292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321749) (lf 78074452492296) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 114361960628272) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 7674728341350577111096) (lf 1597575)) (node (lf 417827) (lf 927847081589604387) (lf 417827) (lf 417827)) (node (lf 12953575585) (lf 7527091336166825705524) (lf 12953575585) (lf 12953575585)) (node (lf 1843297) (lf 104462731837448) (lf 1843297) (lf 1843297))) (node (node (lf 13490069641) (lf 3539297) (lf 13490069641) (lf 13490069641)) (node (lf 128104447402121) (lf 6715389541134645952528) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 8265060181606887161914) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 87970460073998) (lf 7047274569) (lf 7047274569))) (node (node (lf 44531361898509) (lf 1134986279256350736) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 7084360459103108497438) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 1004417075508805644) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941713) (lf 101165807632432) (lf 1941713) (lf 1941713))) (node (node (lf 10805764245) (lf 927836086473351212) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 7084387486198430908456) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 1071979318270083114) (lf 1826967) (lf 1826967)) (node (lf 1711436586065756252) (lf 1098969576328527910) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 129757942218856) (lf 4630814725)) (node (lf 125906229469349) (lf 1008916274136809539) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 9298023803242437673012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 855762003921321996) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578930204834) (lf 8264952072126085890064) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59929625501773) (lf 9298077853035035983936) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315742763) (lf 7674674275065304383502) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520417992841) (lf 878307491057238046) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 7527109338470707314718) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206735) (lf 1071972719321268238) (lf 15101206735) (lf 15101206735)) (node (lf 8389566517) (lf 1062950677867495480) (lf 8389566517) (lf 8389566517))) (node (node (lf 972878685320429716) (lf 927840484519739427) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362543145) (lf 8265042157312772997160) (lf 4362543145) (lf 4362543145)) (node (lf 1843417) (lf 1556563) (lf 1843417) (lf 1843417)) (node (lf 2072769) (lf 6789203553321033809962) (lf 2072769) (lf 2072769)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981128999074) (lf 1135020366734786638) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503794375) (lf 7379535399074901999670) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1098966279404814348) (lf 7315693605) (lf 7315693605))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 8265006115321614434320) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 9298113888429124780108) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944845590572) (lf 828743699055116308) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403094675) (lf 774711499381112872) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 7822347315643144585246) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728707) (lf 122607895838776) (lf 1728707) (lf 1728707)) (node (lf 1103514964915290292) (lf 6789149506826970382372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 156136825372692) (lf 927848737836482614) (lf 156136825372692) (lf 156136825372692)) (node (lf 1414197357163397146) (lf 6863008545114027376684) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1810587) (lf 127558315655272) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 936849882931986480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 6715326490739862650896) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 9298077847537477845046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 7231952416195958210572) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 878300893047848976) (lf 87420906365067) (lf 87420906365067)) (node (lf 2886000655) (lf 7084306415907579953182) (lf 2886000655) (lf 2886000655)) (node (lf 12322920481182758551566) (lf 14966390792) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 11007164452) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1008898681950502947) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 6715425583125804515368) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1044951123033391140) (lf 729159) (lf 729159)) (node (lf 8389615731) (lf 7674674287159932289060) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191210140627843104918) (lf 954865386523361338) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405471) (lf 9298023798844391161900) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 10738532360) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 936856480001851440) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3309873) (lf 15570813032) (lf 1335443)) (node (lf 1466531) (lf 954868685058244672) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9297978767246163886132) (lf 565315) (lf 565315)) (node (lf 193520556769360) (lf 8560117987306438590472) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 828755251310133384) (lf 7527046280379342618640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893214411) (lf 9298086856935755857978) (lf 13893214411) (lf 13893214411)) (node (lf 7047028777) (lf 1071944681774759950) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175837705) (lf 756694358199435294) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 7822230222052832739358) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 122606285078542) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 114359947362352) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416376969) (lf 1008900880973979692) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 7822257249148155150376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 1826864) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599021) (lf 8707691956389057855526) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 8781587035567761784900) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 1135017065582231619) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 9298059832039456702516) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315))) (node (node (lf 1140957189) (lf 3424633) (lf 1140957189) (lf 1140957189)) (node (lf 1417261) (lf 7822239221555506102288) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 8265096213702441074752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 129751902421006) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 954852741804097566) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 9297996769550045495326) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 950360686377500692) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 15570567272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 1008905279020367907) (lf 1269787) (lf 1269787)) (node (lf 106115288719529) (lf 8265060171711282511912) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 14966882372) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 12752076842) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 1008922871206674499) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 9297996782744185028662) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 91268860657676) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119165653132) (lf 7822338300747308433424) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886822541) (lf 9298167932724164952142) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 7674647256766074994708) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 878300894658461736) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 9298113863140357341214) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995510293) (lf 14966833312) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 9002758795676143108132) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 1302559) (lf 1302559)) (node (lf 138001528610995) (lf 7822239236948668891180) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 1099005866588143720) (lf 1728715) (lf 1728715)) (node (lf 3326221) (lf 1556528) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9731907719) (lf 3424599) (lf 9731907719) (lf 9731907719)) (node (lf 57727112224777) (lf 8264852992934283558928) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 8265096208204882935862) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 12751831052) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124972175) (lf 864770297789153296) (lf 113810124972175) (lf 113810124972175)) (node (lf 1360113478563840014) (lf 8264898036627138740254) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 131405532717255) (lf 1044957718224109576) (lf 131405532717255) (lf 131405532717255)) (node (lf 909391) (lf 1062939682751217700) (lf 909391) (lf 909391))) (node (node (lf 3691175955) (lf 1134999476013858856) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091763) (lf 7527082322370501181480) (lf 105015777091763) (lf 105015777091763)) (node (lf 581655) (lf 1071979317867429924) (lf 581655) (lf 581655)) (node (lf 1007723) (lf 114360215797796) (lf 1007723) (lf 1007723))) (node (node (lf 10805829777) (lf 1008908577555374138) (lf 10805829777) (lf 10805829777)) (node (lf 864796144299327646) (lf 9298059827641410191404) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 761933) (lf 738665108900970504) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 8707691962986127622194) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p44168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199411f51fd83821dd48a7c1d7229e469a8fdd14f11b1416630a9058a3f318541fc91f700ae07ea8fbc61507f246c48a581c7004547d63ba91f3a0d241328f8c5a90a4a186282cc3f720b147ae3c091eaa37720f442288db112a1fec44991bb03c547be0b58022a267155489951ed912e078c402c849100947ae446889311b6225441a88d9108a0f5c3d782ef081d47a67978f45069a3bda8f3c6050a8a189a8f2c3fb20b1478e1bd91e1918220ba8acd15903c5477e3ba918ca3b31e048c64b6da3b22db28eec83d108a236c44a87fb1126078c2df861aa2ab455446c51b3a3661fea8edc2fb1fd147668ea8b70a3af03fc28451d58aaa18242b851d38aaa15c28e8c4350ad9473e422880303c9473605d81d8a39702ec0a251c98aaa15b28e3c895112547160ac8334a343468430d51c38386075a8e0c44f09f146fe22c859ea37b0c3420751bb8af2186a8b6c55322d946e619183e8a36f1dec3cb51b586460fb28d9c8db111946c630a83f9235f064c0fb51ad8c3646ae44691a991b6469e46c87aca34b18048ba51a3839203dc0fa4833909220ca8d0c40d233f224c44a8844a33b057c1b4519ba2ee21c28ccc88d232f236c46c519586460e728c9c16722f54646446904ea31f0fec0c99058a2ff075c8bf87f6a31b1eb446c88db107a10328c5c77b03060c641ea883711a21ff40f15189874a10328c3c4550925461646888cea30707140f1518191a621cc2b3517f912a23543cb517d88f221c442bc8d110ad21ce4608872a2f717ec2a985a30ace425c8275179919e45de46888dca2eb1dd48b9d15322e3233c468916f91ba1eb28b6c56722d721cc46087f303ad45a63cb861b211342244675167831606da8b2c72f0f2d200e44a8802a2c7422c0eb516191a21fc28afc76b22bb224c44a88c4a2b7416c8acc40d22af1fec8aac8db1079454e3ba8796a2a31fec8a7c8db0fdd45360c39058a1971844865514b839207da114c0370451452630484350add451e2539074902302ac866469180ee204446487ce8d1f1a44347859ea22b086c3489114a263086c1e6838d0b3e1a4489851458c7a19040ad8338a287010406f51418156035a89fc66308f61ac289ec6c101560b6c15d50f7a1ee2022888c6872221038605a85ea81bb037400480e0a1bf1a3436390df04b944ee36082b6a26b087c89a51398cda1d4a89bc10500be167a89ac15906be4352899c6030ae144c603382589017202c45c88af0dad44be05882b88867107c25d8432a25b17ac82484cd01bd21464458850a257037c894c4cf09c217aa893c4570925449622c8022a247107c2b08430a243087c31a863d04ba004c19d511f843e004400c825d0c6e0cea88ec6b50dad446e2d8859ea23301242b58178a22f1b7c323511580ce096a84fc049213d229645c88a4a227073c0e68022a223018412e510f8f7e0012886c061057218d412e510b839a0fb2884c6c90bd5112e21084df08951f9e3f388b90fb5441e2d88570a20b136c26585ea9043232441051038bca13a2880c6b50cee43fe36b86291156232444c50fd8842112a87dc0670b3d43e60308258a1ef232c40d48b384aa095c008863505791f363e688b2a1eb08640258671048543ce31487cd114143c621180630a0a1a2c23050ef8d7a1afc2f550ed8c8e008c129864700461d7c0ca83a0a1d700641578338a1d308643378727048a002c19b50e7800e002412c86350571208e36082b88f8f1f1c41150e58842012c3388446a1c71084025867108911fae0b487cb8f961faa870c60909c5437e00882b889db162c1d044e789da174c27350dd894613a286dc45921b316e424947dd91161f72427c8b9109d435e45586d8a1ab1c9c19c50d38432012c3388240a1a322bc867c8b91015226e36580b705751f0e3e1889b0c51433636382b8a197180c2d78626a1931f84863c8db0ff504362c087ff118221fa085c10b00220432862c72706ba1d5a861c0b70bd5430639386610ea142fe05985eaa17b02c436082bca1771a3435d8704a1731dbc85bc411117e230442050b59186216e45b885aa16718442da854b0c4d42c600b80070cda1122857c6110aaa16bc2cf4e0384da098470150ad8c2214ac24f8508a157184c83b447b890a11ec2cf50a98d920ae2853c3f1214b1e343c58646a14741840fe90a18392008a24ac45708b20972247c4950b0e123a84fc4210ad619b4225509d8d8a1b0c2f5509b8b7206e284cc5b90375425e447909591a221c2849c1c9017142462fd8565211f075443988c10fe542362fa81d50c32422e3f8908991a2223a843c3b30811421624c84bea107129c28750818b6a14c422a907f8d5e124a83ec3c902ea06e283dc61308aa127c2948508a0f31844298907788aa143283ac4550c2214c428450738f121ea2838c49f09c541be7028e1304e23862836c6c7057941ae0e2878103ca41a63d690679006225447150658ebe191a831c1c307a921ae36585ea837b06f42c581b287d72134465886a87d30fac2f483e8a0c306340e381fca0bf0c347ea505d8766103282dc1c120991b8637086f10c8d41660e581f6a0af0c641bd505581361242829c1b5036e414604a83cca09f168c2f7861aa09b060c0f1504b8be2148c25f5049815202b42f550478c8218b40238244a08b056419b5043842608a2820c04101b1) (q (ReplayFast.packedGroup 6 0x487c446889311b622544158845118a10443b7831304da0de454b528783660edc94383fb161e487c1849236a50f06cc1db83cf250e248c4938b0f160a16ac90f888d1126236c44a882b11b2211446287ad20ba10443b5876f0efa1dfc326869904da22863148155114220ec413528783964a1a945c24906f94a1e0d9928311b623643d886f710560edc94381ef06121bfc2088845112a224c90f8be1180e09241be857921721a7c5fe92898a6642aa943c18703664a0c46d88d90f6218541db81f506121bfc2088845112a224c90f899d17c2301c124810304aa3c02942d237243d4a0e1db9281907a49fe1848410a4fb0c0493dc8e1103322dc40c515f97ea2c240e586150bea16ac4c5898f0f12061c30d888d1126236c44a882b118a457c1f6914d07de07f418b80b124f22f64198832f06462f341da8b690ede1dac5f9869f0e5e155430585b30ae215b45f685eb034605cc21d86cb21d949e61d7927784920de28e7c6e90c1a1ea28afc893112a231444688db11b220ac0e5861513160fec3d88bd90dee1bfc1d7824917e21dbc1bc869f062e2fb41f8853320ee11540588507094a0ae25bac55524190e6e3b5839b119d2dc618680e916c7473c20741b3a4ee06cc5b14b65a48e1daa0d9c1b316ea18045b291750e5e1cd45b8817522bd49de0d98b7524eb180454141b38f6a06ca5b9c77524d506ce5b981b316ea49ce2d58aeea4e349bc1b687470e9e191a937c17702de008a936c6150326072c0fe526b8e6e45a2934c59b0b320e72933c60b0f51499606181d483671edc0d94b6f893e17aa1b7cb6f06dd49660b68022a2bf15541de85b306e62dbe869857283672dcc0d9925896d316ac827873d22bd06ce5b985ab03662bbc5ba41b38f122dcc5b4921f112622544228b6f16ca41745b1832307da072c0d9508782e2008a5b7cb7324b22d941fd81b295df17cc3ba91ac92ab1fec46c923503c506ce5778b7316d206cc5b28955042217d490f81c1031646ec44688db0ff623640f287b101c603d437b82f516de10448438613074a2d8c90183230b32117422d8259073d2d9e0b385fb0e7a45b21cdc8d111790e661cc859d073506ce0d987bb16cd45fe39b917ea4c71fdc44a88d4a4c31dec834c7370f2d2dae83481e296cf2dcc2d585f50c36223446d8b6b24a22d9a92dc18b231f16cc0db4b6b96e616ac2fa861b111e234443887f116d6463c5ba524b8772106a8f2c5d50bae0fb28c7cb6512ae2bbc0e081b307ea062c1e0925f036e16242d9839d16e20c8c2a9873516c6059c2b351898aa61cd42b351578aaa1d342b84b6b8f6e06ca4abc615231d254e0f187d9a2ae10420d9c1b316ca062c2db87d915de07044ab8b750c02254c4ab8b750c022d8c541c73722e9255e3da81b28fb306cc30885b716ca062c5b491e516ce070c3da8b750c021f645b18953877a06dc0af817516e2169c39a916c8fb318041d98737236e233c468883f08191efe8aa840e83672dcc5b4921f11262254422888f11a21fc444688db0ff617d492d8aef03821efc0d98a8303b2079408a840e8f7f2dcc92d8aef03822d940c5921f111e234446787f10bea2dd40eb815f249606dc2d9920b16e106ce08881c116ca062c5b4921f1122230442c888f11a21fc444688db0ff617d42d5895512a6255c93081d703b202ec0169189036606dc0358097011616cc5b58b7102ce05845b1926316ce460c0f2857f0302038c050800502961efc28888c908e61f6421480c6a4c70c8c1b683690e960902930d21f111e23443f885f524bf057c0eb525d8b66475292dc61516ca062c8f2925996ce495e90f9255911a494e46d925191b2493e3c087aca49b030c0ec51af8bae173c8d7524b96d22dcc8c4d21f112622544229188a2c7458c90f5249812e42628f5c1c323d5491e84a88bca48b022c03f8022a4871cf43b551698b5617cc8b4482d905a49064688836a47f236c415523d917a1daa91dd197117548e646d887b0b0148de8cf8410a46b172c3d652338b6615c2918c72f0ed548be45f85f1245b2304448861a908f212442351c191c2219e45b886696db1ba42a384e896cb2d945b691c104022bbc0e0922ca3832d945b483ad2382456c57751c196da47041018b7296db2d945b6922f15dd48a60e09228a45f07049108b69245b48ac5b987b923ea2dd2915c1c10b5648a62fa92278c36489644688db0ff64132911c49f0a0d415e1d49056a4430eb48ad521f8b5648762fa861a96db2db490e85b716e548762d0858b0bea470482c8b6724271e048d651c196ca486c5b44b6da382487c5b987b924262dd4541877523521ee45ba86010fde233490e8b67038607640eb87970186057c397873516d9487e2d585f50c36223446d88d90f5a1e045b3921d830e41628e0cb6516d20eb48ec8b6724362dcc0c391c115060c34208883d11b623643d687750f6a2dd290dc3ad243316ac8d0c5f52341485e32692158c52228441d882705e605561bc837d02aa0c7a909c7b916ea18043ba87ad11b2236c46687970e6a2dc4908c54f2195483e18c9062a41b05d42b851c18c2a072c0fa80e301fe2dbc37f87b111b2238446d88b7119a219c8e085ed0c06181c5b88b7524171cd48a951c18c4e42cc28891c116d54826191836ca40f15642f55205a092008a901c53b0a1948063ba87aca3ff) (ReplayFast.packedGroup 6 0x49128d1c61523454c26213848ca60f0fec0c9839ca3031cfc8c0453d8c22181429e8626a60b18048e152fd8e7e4bf2981c1c123e9218e46a889510c546062a9860123014c0643b88d490af113c842847310ae217a911c5a508ee11e4226844f08521eac5f88bef0dee14b491151818f2e059c8c052ff81ee03ec01152fd8c02255297dd05b16114be62a68097036a4bde2cd8492a5d30ebc3b552518ef645a23f8c8d10fe207728b2c7fb0f790dbe3fd8bf70c0206cc1b785a10b6e16cc2dc8bf517e62fb439a869f245a1d9a1b7c7fb17ee1dd430092e917ea0dbc5f2917317e6155430192f504062c2492891fd11b6057c46691650ae14bd630886270a9e150c54d8bef25df037495ac0c31c9545ce3ba86010e6a45ca859c203036d233e302852b09c50dbe3fd8bf70eea18040d988cf074a0ed41d78bcd17b20c8c859855506de45ca859c1b3119e0ebc5ec9077161207040c583a50ff62fdc3008bf30b4e1cd4859862122db18948b651a78bce1b328b6c5530eea1eb48d388dd11b6234443788cd110e158c3c985cd084e12bc367849709c62fba859c5a7038206dc0af916ca0ef080c4ab48cf8ff62fdc30887750c024bc45f9860325de15e42d68bed0a9242cc3138a9b04062c240e0907711a21fc44679165256941de3fe88dd03c21eac07180eb0dee41da977c6030aaa1fec5fb87750c024bcc5e681750ae21cbc97752f38eea180439b92eea5e31dd430085a70e6a4bbe3b588bd25db23444678796a5d722f43b352e98ff64b9e30b87bca5cb0ef40ba925a86df1cbc39a8bf302ea0dba8ffc21923fd4b8e0af81b6a5c3455420552df8d3e1dba96ec83d081d4b6e3c387850c8d4b5e29784e2a58b175c2f487a890b3230442c46db8dc61b6a204d2bf08111fe642487f88ff74b143fd92d68db71b6c32352d9830e07fc04b81b4a5af06cc1db87b5251a47645f452d5a2ba1dba8bbd20f249e20de8bb8836a5a7070c8d6d1ad0af22daa907c781241d4ace9598a9aa5a31e04967c76f235222ea909c5ab2425475e30a84550a6a475a966c3af0edd4b2e18582491e014b2634f8071085211e2906c5b324194b1e4328854a58b1fec5f287b524ae2fd2961c0d1004515962a98564a45b48b445f52c19082230445f876ea57f458441f482f8ffe2304417928aa57b0edc20852bb889e11da95cc8650fc14ad62db85550ae2057c8e890b317de2a6c932c5ff24c91fee3da87faa16708348594bdb8bf645b24aac16722d923660b381d690e318343058bef08522fca415c34903ad1fee0d9882b10e22f6c1db81c1250649fc46d88410ff623644aa88c103ca1ec42bc88bf01c603d407486f70ede301c552869f0a7642ac5fe52af904a1f26002888b0f9148363a6920ca19b087486652ad8cbe191a919c5550c1648ca952c1cf094617aa94dc0970a9a05325edc871251a06ca449c0bb029121ee54b80c317b521c641581df17ea4a94108882b0b5617d430d8893112a231444788d110e21fc444688db0ff6262c0e081b310f64ab434a869f17da025c2a685b90926123c2c6845908ae434c8268bd9253609f4143827104b237f294dc5ab0ed61cbc94d8bcd077a4a8e191836aa5371cbc2dc85ab0bea4a8c5f9925f0ae121ee41585ab0bea186c4498895118a223c4688871111a236c43d81c10366173c2e9860d0c161e945f78bf30aa64a6c9518bed179a025c2a685b9255e1dbc34a8493091e113421390d30b0215940c1815f17b20ef41b952af931606cc1d283af17b2062c191909b06d605c486982410d52123a83bd07717e14a965fa92a5036616ac2fa861b11262254462888f11a221c49578789255a1a7c5f685b9256a1ea4397876b074a0ed41d78bcd17b21d340c58bf3036e4ade2a9815f0acd4ad654d87170dd24ace5f780dd0186148c72852af953616ac2fa882b038218345f780c30a46186444788d10fe20762952cbf50b5617d430d888f1126234444a87f1118a4a9495780970b7220ac0e092ad0a9a1a54249859b2563497c0da52af83662fd42d585f50c364a944498895118a2fb434f92ad93161e240d9876f0ece0e941da83af0e5e2f345ec83230f520dac1b686e3008e0902952c82b0366173c2e9860d0c164a945f952ab83162f62954c1bd036a062c1e652a781760752952cbef0b5617d40e0929b17da4a84446888f11b623443fd8871254a4a8c5e652a5812e41345ec818b077a4262951c55302ce1cf42b352a18b56186a94fc5b9012e053c0a680a701be0114020848d253b166c0da529b8b561a7c28f84290c32223444888db11821fec42c8471089a15fc22781e117e2038c29d850890571ed44154877912a21da3f2c8490fc9219646d8864a5331e248da52978072035a411c21d10454a562e585bd03ad4a4e2bc837ca523154c2d381670e7a17ec2b351d18aaa4742947c0c30a2e04aa943c5552291467e90f919f20b915b621d856ca20f1554305874d220d48362aa860b2419457e0c3861503fe07d40dd81b701ee457a837cf95050e41ba8afc16b248920ae0d9915f250e20ac587928da43e224c44a884524ef0edc93f482b8f12072c1f683171056255c19181ff036649dc42288951126487c55283131fbd49de1db905d08220c4c54a482b836618541db914d03fe4a345528be10626104441e88db105649da946c3b70b56))) (q (ReplayFast.packedGroup 6 0x2541b75349812a06f2959c09503753c2e198872c9ca7161c2cd81b88fe32fd45f985ef0b460dbc35787f11e16057c9aa8bef256614442a686191536037444780c31ca642542b392910ec62f341e48e48a5674db49594f0b8d5e026c2dc85ef0b4606f40da83c90b362f3424992910a224d223f8c36f0d5e026c5fa8bf30bde168c7a88f0b02be068c9aa8bef27aa2a6c06185230c321fc444753d58d5e153424782a900924d9e33890fca6ab1abc04d85ef0b4614fc247842726a93c2e04d8f0b21353d462dc859b030e124c2a682109e170e941e493669df73d4478582671df543061b490c106e54f4e2ce81baa7a3061c0dd53cf8afe13d297dc18b030e4bec5ec53cd8316061c5ec8b092797071482653c9a2c207529d3c5b10c161ba429f9287086a4e9a8bec4290bee45f42b253c781d641aa9e2c045088d4f0e22f90aea7834d3427953bf814e036a9dec53326f14eee42c8472a773093c3af8692a76f03b409453b590c21fd29d9c78917c946fe02f91bea7631dd49b453afa5b617aa9d6c4d901b54ade39792b6a757011422453a98bfe458442f81d50b9212fa356c6ad21f94e9e27184e709464e9602080d6a7471284323539d90ca465c9ce53a1a5221cf45b2539f8eba0c9c396539d89e64e6e2e387aaa733431c8cb9397a46a41329cac647272712943808506a723040406b538f91ba4614992538d8e02191a9c5c1cb064649b41f683e90f1a44ba9c4c6d91133226445153878eea1eaa9c2c5530926123c22684270f8a42542b15383839607f29c0c6370ea14cee0c7933aa6ff02c48665309a612158a9b4d3690f594df62b08766a67b49b499e537b8dfe1ec2281d09d0a0612a29bcc4550a114dde2149362a6eb128c2725373889e13d29b8c03f08894dbe25085eaa6db0264357814f029a123c022936b814e037a86fc19521bd4da6471880303cd4d9e5b48bcca6cb465c3d853638bde1cd48279361a12e158a9afc5f50c364d760e0888d218e07829add15103c14d664469357a32e1eaa9aac56526a74254447861aa6a3218443a534f8bde1cf4999534da3821eba9a5c565269342544478618a68f1734471534581c605129a1c18d00454d060fd933f83ea072c1fe533da49e2f9299dc32502b94ce63368446a66f491c2b1475b893e141a3aac75b0c5e1d5299acb650acd43de82190f706294cce30c90970acd4cc60c6815ca65f45848e1532d8aea43941b9532b8f922212994d1c317c94c9e1928022a64b18048db53238156037a990c04b0ce20912985d0c7111a187a97cc4f317e14b2624c84f2a407119c3b751fd86460e628fcc049088d1f063e080c6a3ef127c284513b892e1b3c27447db846e08d487e47c18f821f6a88ec4550915443e0af91d4a21b1bdc28650eb807600fc2b750e7808e15ca86fc18f0045428e2d9930a92ab17ec4aa5091832647da83ec19323f1380e30091fc91b7185485148d18aa64242465c5b925f123262d292c891830eb420648bf8c26480a114c65d045122e630091529167087445948b7843a443245ac64b223922b610e913a8867195421948a9843a437a44fc26b1c05227600d90ea912b087487348498b6641f2190c21706410c7610b831c863f085c18f442f883e10ba218c41f0861089e1098226845b084c11645678aa6159a2b1c5530ac508ae109822a844b084c1124839909220e2414c8491051173644a85cc90fb225443e47f7912a1fda3e0c8b90f811f4e45c87d2909b232c42648099196202244cc8cb1159218645b8860902f22dc40b47e3916e1f8a40ac8b7102921fe460887e90272304409488b918222fa440c8d11101217e468885e9107236c441483591b620d241dc83b1151214e41d88528fab222c3ea47e9916a1fa2443c8c9110d2226464910e8c5322743144887913218a2442c89f0c51173644485cc910722142e64881910e17322c0c8810b0121fe43f858090fb220c2c047c590fa1602002c7c500091f063e08004a63f1e040e28b6a84970854125531d80320ce28e8c5b10c12474298dc18703ed15b6305856ca3cf18448f352d98b724b628a5c6152295471610f91c4a29b18548a6511184364442897c21d225d43e610d90f89023087440850bd843a42f2862c66f2189435610f90d4a1d30d74874449584361252854c21d2151420e3099082a0db0874836424584320912121c2190485110e210844288931084224472d8ab21cb20aec55b02b908fe10c823e84830864120423d843208f212dc21b04b5097610d825c856b087415a46278c22189a12cc21b04b1095e10d825684ab086c12a45758aaa15d22b7c5550add15ce2aa857289531094254444588421112223c421088d1426309850888c3108c23042bd843a0af215bc21d056d0aee10e82ba8573087415c450b8c26142a283c6130a0d1436309850c8a1f184c2874339843e0ce219dc21f06750cde10f8336866b087c19a5045843e41120fdc61503f507d630a81f483ef18540fb41f98c2a07e229ec5b50a7949b61fd926ca27b087489e489b843a226a830c61520c14c660c281b4a593148496441fd8c2a07f298bc4570b3d4c5622a853509254c4e24f84e8a45f468c0115149a4761daa2b6c5550e9215b22b8c555229215c43978bef245e1daa988c6830d614c3e30984550b3d4c361a783511ee94c2e0db81bb02da) (q (ReplayFast.packedGroup 6 0x474c39792fb25f2496c9f052fb97ea3d462fa85ab24592f66262806d0b662fd45fb85f306de2f645f685a91ea2186c446888f218e458497d93dd036d4dde91191f7a116186a5ecc36f17ee13140368bf501363d440de909902ea062c5e68bd907523cba7a8c5f307922f342d58737245a4be22b8c7250ea513160368bf51316263c7a8920d0c161fec2b881730342068c9f18bed23ee1d0c3a4856b048a1314292851f15362fbc37493ea898b15c45fa85f527c62fb42d4861b111e45840af84c526ee2fba262c06d1ea248342b8817323ee1d24122856b0e862fd42fa93e317da16a430d888d10ca068c0d0815f0ff6182c2aa898b131e1ba43bc8bf1089e4fac54d8211098a185427580bb01ae423482481c327654fae2a382a909c61a949d151f797ea17d49f18bed0b52186c447916100da15c40b9815f1ea2182c2d991c927ce47dc28885250a32147c54d8bf117de07fc24f8b0909d2070495351f780da16cc7a8860b23924f8c2b881a3034205cc3fd91f7088e439499ec663055147de7a8806d0ae205cc9f185b30c16472421387fb17ea17d45f685a90c36224442c888d232e431c0d18197034205b4906843f048a47dc108933d27d61a54238844f17e21c3438c875aa7d718540368f51241a15c40b985b30c16472421f824527c64f9c0d1819703421fec2aa898b131e0a9434793e9a5b61ea299ec61517ea2fb42d4806d0b6615544c5898f089a11c434a82a50d1e019c230802304ba040499e51f783fe151c1548b090d2a0704238844d23ed4f9e37486e3088d4f8e2b881a3034201b40b98f510ff648342d9856d0d5e0914154457197ea17d47a8806d241a2f3430585b30ade474c336872f0b56186c448888b10b24be42b893e727c606e29f3cbed084e1fec036860b17ea01ac04a80911536111c29286e908e611342278bf10a5a127c274850927cb029c06b45719ea201b42b887faa7c7062c9f0cbd925570ea43b54571a41a2f3404d92ab17ea3d4403685ab0c1616cc2b853df91161daa9eec15f02ea2f3494a926a9ea32fdc7a88bed17ea4f6e2d48aeea79b22349dbd19724013d461b78bf50be601b42d986af013616ac30d888f112245844458f5110922f3439b926b25f24a540af81b8a72316642495377a446077458480c303fe2a6a9b1c06b03754d560c581baa6a71154283534b810a06240da52ab874a0ea4955909aa6531cbc3b352c98b8e1302911c1c103ad435e2c4859d036941c602284449e6f16740db4f338bce13a25f2c0450cda11224c4c44f259121c62f785a30a3e10a49a547f181fa008a3bbd3530acd01be224866909d101b6036815f0fe22fb45fa8bf30bde168c827888f22c242542b2856708522fbc3bb8bf710e21ba4037477797e617bc0af85a3231101b63f88bed17ea2fcc2f785a300da1ddc5f7851f085218644478891212a222c42c85630e7a2f3483881bd00d611e434f8763036602442228f328eef1ddc03687f117da2fd4374860d13121444292851915362fc424f877909d20114224862b0cc619c41b78095037a0a8c0a683c3131b018412e49898eee1834374806d0fe22fb45fa8bf30bde168c30c888d111e224444b8865212a222c3f289890ac6109c3bc8bf1089e4be40de806b26aa2a6c9db80bb098a13aa4c4cbf517e6168c2f7861911222164445888d232e431c3bb860d0dd21e4403687f117da26344c4872f0e721cf43988bcd20e62f9483881bd00d64f340db85850f021eac91191010ec63cda838c3c9077a06cc5ec90178d3e4b32036c7f117da2fd45f985a3209e22344478891112e21948b087e5202e2a6c292877700da10a44388bef0dd201bc445842710e210a45f786e90ef22fc422784c509d602ec9db8e7b88da1d9a262c497093b03b427a406f97ea17bc397856120e64ca2036cbf317ea168c2f787f117da413c44790951122216480b8a9b0a4a1ddc42f898d131215942b187390e62131423c847100de01b4226844f08a22fc473d8bef02c2030c825849b893a126c9954e7b8dd21834296849f0ef2084428484e9008a4e42262cbf317ea168c2f787f117da413c4479095202e2a6c29287770ac61cf45e687310e721e4442f898d13121a7c3b181b3079241c45f780dd0186131473c91010e2239ea838cbf317ea168c2f7904f111e42543bb85630e5e1ba4306907324262f923bcc52d20e11dde5fa87f117da2fcc82788911116223c8c285ef0b4626344c48bf70e6a4ddc9b1842b0ece1a5c8b4879b0eee1de444390d6a7b3222c3b353d78d3e1d9a97cc3a50ed5405e5f9904f111e42545f681ff16120dbc04a93d717ee4a445e683c91ca6405c28885190a3e2fc45f7849f0dd2183427481330a11405e5f9904f111e42549488bcd17ee0dbc12f81c10222224442c888d218e2fb42f785a3131a262480b92f917de10a42b2847908e205940b0857f08a6078403987cf01de222297cc1c1209e224442c888b111a431c2d186e90a8e47dc238842709ce02ec9be908ca3ef15fc22781e117e2406607191f6a02f0f245fb8095111e4254446886517da2fcc34a82a9046a08dc22492f917de10a42b18763202e14ec3888bf10dfe406297cc695012a1ba42a3860d09c61c6c7128497093e1bdc23392f8a7af025482788911116168c39a937726c62fbc2a3876708d24db62368e24a6ab) (ReplayFast.packedGroup 6 0x54067ef8f7b059e4082a7fc66b04814cce2d19332a9fb1f9444b54fb818604baa7cc66f047d53de06280c1158d53d611188298e7a20a27ffc2d31ec53dbe021823c9cdf0b0416282c31ede3ffca248e6ea9e741249d254f1a2c2074a414d29102ce21e44148352a9df1b1c15b54ed812253ae0428022a9d309cc7aa54e784923c12a72c01902f1538e82494a701ad2d9e2d38b66a9c319ac11f54df808205e2a6ec5ff018a076a2dfc68d131907765f480c11595074e0e985bf03b9536e2d591aaa9b31abca1754d78f3a17aa2e0c5c110fd535608181010045534e02294d1814e0362a67c72f23a1533605580d8a997086c10c82a2a993011c2ba54c7808e012c2b752d5a5aa1862a62c5c30f59530e21a9464a98316c4a1754bf9002219c3ff80eb089e21fc2e084f4a7934f243fe54bd8e4e52ee3338752a97317542eb83eea7ef4fdc82d507f8a9a41faa5bc54d21c952d696d8570a967001c06c54b18d1e0972a57d061032207f446d94ad8bce117428441918b36064428494ab894e008a943c5b1250d52a62d884929e1f0bc478754a7808201142b754a58dfe113c24c93c0a947522c97f81f9a91607ec0fc8191214152860468081004551260219448a93f029c084549da6420a8a05ec0bd1109526e04c814ca9331a8441d880ea92f0704912904ea92b072c0fc54938b16166c24854918a82123aa47c45d01fa1422a46cb1b0a2a2c72a32c09928c9415e7958ec7068a3bda419d24f1066415aa45c1c7031a07daa44c5ef0eed521e2a6814ea663071c998518b838a462aa42c831100607a2a41c6a100ee52063ea88a6a8ff071c2f5547d80720362a3dc49909ed51e61838e66a743169c9d0546fa7be1ffa776d46f1dda4f2a97cc5b525f151de0e68336a8eb1cac19b534383224d0aa39c6ff1d3d4f769ee876ea8e316d42a5849296cb1cd45b28562a8df060c82b4eed900620c239fc73f1dd951b639b9250a8d717cc1cd54698da61e62a33c2df217a0ba2a32c6af0a9a123a1cdc7370735518e39b8735189d518637582e8a8b7516ca3194611f65518e16082cd1cc551861638e66a8b73d9ca2d8f62a8bf0b041678fc6a8bb0b247f3545b85863962a2cc04728af19bc12254558556514e37582e0a4771ec491d876ea8a316f430d544f8f62466430c544d8d0a1a0c2cf544b8bde159aa1dd43b1e894cd639e9334a35746ac30c54498cd60b7412253358bde4cd2a23c73d0bee4cd2a22c4290ac9510e9809152a8831cf455c51498eea45243d6515d8ed6457430c543f87da42a41f4543d80120ae29a8c42926a150ee79583471ded50e616d8822a86f0ac4323483390662392a1ac829118d50ce39a8c1ea4c3494c466439b873649828f1d1e311bd20b618c920f105a0dea05ec0bd0f9150c60e1860103b150be22a8533092550b62d5908ca3bb060c8ee840ca85717d490f908b244550a604d83c303164262a01d4030915509e3748778a2e31dd48b89324a84b0fd419191e4a12f425c94854238c1a1ba427154218a46030c846541f8e6a1daaa0ec68704b9506e39a8796a833151c0a453cda79a413aa0bd325230a1ff2a0ac0e920d5504e80e811d1fbd504602180d6a81f02c401148b7816222daa06c3f92715502e3938756a81302ac15c5407a7322232a02c52d0a15500e01f90fca80310942f553ff8cde1d429fec5ef0c314fee863888d23e14fde83387b0a7d71a043308646a72f1b2c05b82b8a32b162c2c483f523294bd641891e110064a6646f9396a2db072c94c4ee78cd62fde021824497e7199c5f8c6bb0c8d2fbe4428851085d2fb607581e0979b214c4074b098cd2111a54dc02306df072408081f480db0dbc8b6806d0b6e180c97a498b8382078a42bc4610b3d0dbe03687b506dd1ab60c1931e86df4fac5f78bf322da2fdc3568b09030e2f349fb836f030e2fcc2fb806d0b6e0f244c581bb23460724035809b153607d45f680c30a4204042d2842910ae2fc25e6c36f17de2fcc03685b7036a06dc04d809107922fb42228bcd0852059c77346ad97ee2fcc35693f7979a4fd62d38e4f8eea4602356cbf327d62fdc727836f02be01b40b883c927ee2fc43568bed0b4a2fbc2fb84290aca21bc8cb83c903822fdc9fa93f98b8e1eb2356c5b70a62026c22a848d0d5a124a9fbc1c117de12642d393f58bee154c9fa8bed08521594437877511054fd68b6806d0b6e026c84c859b25f14fce07593729c9f2fcc8b68e4f179a059c76353518bee42149a885629c9f4fac8b68e4ea7e3158c9f7d2470ecd393e5f78bf306de0f240de80950136024454d80dd17da111406184291c9d4fb63bd8882a7d745b403693e38b6e4d8e30285430c4d263e445885910fe1dbc23b817b074a4d8a4c5c06d0b6e262c4c7816b02e2008c1b78085079206ea9f0c869100a07929eec87d11894f3e0c1920110fe237a9d9c7ef218e21949e781e0a2db01b43da916ca2ff03a40f2516d80da16dc8b6860322fe474c39791a517ed45fe5fb806d0eea45b43008203161207040af817522fe2f3297dc6370ea54be63578549092520e61ea883911ad45b6036862100da2fcc5fb860104062c240e085a70e6a45b2913c4a309d52fd60e0922680db01b40af8bf50b5617d430d888d111e2f668cb9161098b4a543d6406d97ea01b45ec85ab241a2f3430584c50b66)))) (q (q (ReplayFast.packedGroup 6 0xbbc6b34a718c2618540858a71151a03d4aa653578c261854088935702165532aa2c0f5178535fe6dd8d05096e02ec11782e9078a0b7caa295511afe553620b8d1e9aff35fc17a954caaa35504058954b053d041e0588106aa9f419c3d953578c26185407680e915f5041e30986152a820a7c09b81069a0b341425b80bb26ad552630a83dd0801551638393fd05414d768ab8d5ea6af1844a3087bca5a716a465551578c2218541084dd98c2a100a6eac7a90f79341668b85dd0bb6341469183ee9b0316a45fa4d278bba176c2ca85970c2a0fb41cf84029a0b176c2e78d2705b2341269cc259002e191a694c5db0b9e34163d48d049a4f345c2ee85db0b2a165c30a836306ba0fc41f68403073e55049fe8dcf1b3e0bd46974d1b8eea46b268cc253073d345e33a8dba9a0f10041ce4cef8c021dec9694ce58c5a0af240dc05b10131a3412c46758c2a100225bcd07096e0afc19e86131b3e36046728029044a203c41d8cef10120ba468d86c10e0e346432887050e1619d46cb8d169013367c6c08ce50c26185440481110232455c08587111a71202615f8d9f1b02339419e8d0700520894404881b096e33bc6938315080e1b1c30987050cea34d4055906d27fa0b6c19e82bf00520894407883b0e2234a46ec8dd71baa195c6cbc46f0d4134a62ca85970c2a100c1ee83bd073d349e6c08dce9a170ef42014cef85c20b7c30986151a16029c087810b00c204cc6a782eb1aa133966c08d9f096e184c30a8ce505c20b7c68580a71a06043c677806105d633b2685c6131a1642ec6cb8d2905d6349a6cbc2ed2a89342e6cb82ed1a71340e309861526ad33966c08d9f2a920b6c68d8ce50c26185485d8d0b05e2340c058935caa9336046cf84b705d202acaa4554d882e359aaa5c6130c2a4d72aa4c6130c2a373c67b93fd1b120bc4697935d80ae043a6c0cd9f26ba360417982f51a5e184c30a810b026655046a751578c261854088812522ad36066cf8d8126b9526632886772932089aaa3c6770d413606309861505de0bcc17a8d811a520184053810ea6bb367c25b82df05e60bd468595411a05348e30a8d2308054d5e098810a9aff105c6a94d6b877a06ea691d3570801341e25b8d7f1ad6341c30986152a8e348c085935c9a470f1c2cb8585041606ec6b681311a45551e6b586110c2a3534108813326bb35b4691c2ed1a4535fe25b8d071ada4d74aa08d2327fa0bd46bf53fd8c264c2a9aec6130c2a4d74691810b026635329aecd6905e235b2985c6c72a8d34d630986c70d021c12699c745273d34c6058906c896f12dc16b8d129a0b18443de4ce3838217d40ea44b79a26367c682822f0c26552c98584b719c634d4698906b26ae2a240a080d302662e6c699851517394d5e2ee85db26b9455e0858d329a6b48ac671c6130c2a2bec538814101a604cc6718af89a63184c5438b8f0282034c0998b8d19c7145469944b7a616552c16e8d05045e08ec11c86110c2a173c2c28aff152205040698133177e34d46718d33096612b425b81c11a6243f49ab8b93209a1ff48b0888103aa1dd40af915717954d5e30a861115fe17742ed906b26ba2e82985d54b26ae41ac985461f8b56187a9d8c5a327f94c2e16e822f0bba176c30885cf26162e841f8832306ba2e4c3d4818327622f2a985c2dd045e4c2a9aec32307e14c2e309935d173a14749858ba30be61dd4a6d530b8c262e7428e85db0b9e1ea43a68b9f0b5617bc98585cb23554d7630985dd0bb6173c2c283f106460d6c1ae87a923a655245e28b95179214740c185a326ba4ff2aa4c77515de15e49b453579b260b7411785dd0bb6184430a85cf0b0a2bfc9ab8af507e20d6c1ae87a923a655229abc615045e1e043088aff0c262bec28e85f50c3a22341779356aa970bb46c9554995fa4f3458055478d1a1c12aa2c2f11b01041e02b81069a0b08bc68282d71aa2354c1778d671aa60bb41758d1f1a9e550e34690f8aa83184c30a953f81620184087553baa7636cc6cd82791add4186830841703e954f61a58f86aa7754ec6d2827d1ad954ee13a82831af11cfe0b3873eaa7300a4821553780ce018428455358f6e1bd2a99c6572a66434436c5533805e410aa98d0e5088e00fc154552f90a61f5a8f3c5b7041a479a985c0eb0a3a4c2c0f2552d8dfe1eba7fec44f0a3213d27bbca47148a008a7b9c5b7041e06da771c727066d3b2e7658ee31eee0d147fe4edf807204c4a684ecb9d963b7c1a58f729d970cfc1a08ecaaa571c0c22d8506aa53182424f852d0dca10fc27153af8c1a4ebaa93c4890cc600fc22455258b52146430c552382ae02bc01155218b52187a880c64b22014e7629d871aa3db16a422785190dfe187c9ce888c8aef15dc2bf91ed0c31547e0c983f9040a07ea3b6c69f0ed9547647088e310ce471c27985770c31546e2d9808b02e606d2a8cce671ece0b4c7f35517856e0af405582e8aa2b00fc3318489088d544e16b804301bd3e661248f98a9d3182c30690fc9c0b003400d80d69bfb381413c826d050a37f2702d4e904fe099c70254e9a9d237faa88c66f06c61d5aa87c00b01b154367e28f8105823f92a85cf811d0a0b347f24fff86e6056419d42c9aa163ffc73182c91cb13ffe1658ffeaa173a1c7c182c71f8d54260858068aa0f007400780deaa0b08dca81c74b06d5) (q (ReplayFast.packedGroup 6 0x562ea8b82e0a0ab16e421084230d5e4152ac4c7890bd5561e2969422ab0b561428a851f146156165218519145d508e21084252845560e2108423012e56062dc848caaff37f470c8f6b04ca3e52ab8c22f055155b618c8f2aaad30e64126824f222642941f6555f845e0daaaa0c0f9094e142288ec53322391e6e301856e87a715ac22443d187a6172c1e847958f2a16f43cd553b8f0254b2a1cc1c12359374e2fa81c11a35373e30e91b303c9371e40288e526f536fe446919726f5359e6a98d1f05ea359a6d7c3730cce36161b487270ea135ceaa8957b1a5d350e6979551015650e4ab34d2f9b3e55b46c94cf1aac633c2225c0450cd2112a2cacd9f0b2a35cc25b810700da1654aa882c12ace55ec6c94d2995ae32d42908cac8b2b34bc1e48d2f1ab616546d78d849a2f18fc15c459586b6165468b4d2789a6439268bc5dd0bb60fc468b459586ce12dc2ca88ad1a5116562ca85db06b60d9c3968d2f046e08642ee861507da34a43608d43003a191c693824f0805350e25b88229a5f161425b90d30b9e34bc1b0856f06c6041c1de8dc71a86374c2b08dbe9b8f184430a8dc3997e2d1c6d2d22b18cd34be25b955f0482011c01e8d849a472eac39a8bae9a17001c004810e99fb0ad415b80092a8133ae37f8c08977703a40768b5a820f356c20391571a1636946e78d23020e101c25b85930b0a04f40a081331b8634bc2788ceb1776124c38984b7020e348c09e81410b2616146858dc3026634bc6d28dcf09e2101c6758bbb09263654ab381b29777184c3088bc303662ecc67e851f21a62eec26f956699d733ac6ca953a99fb184c2ec86110b9e2f0c5d9851f19fa2eec27187131b8d36966918d0b2ae2041c20384b71b4a1c34384953b1a5206cc1ae95669a47348cab4863f2ae212dc2ee85db2afe0ae41f8557f9b7655c420386151add348e6dd8107080e02ac6915569ab02342c6dd95712afe041c20385970b0a55a409e81332b06008c02081b8ab07164c2cb861500d209342015581aae217742cb832902d60572abfc5dd0bb655f610f821d07e155ee0559438aaf31b343234d519aa6347c1768d509b1704fc38d4cf199e2362aabbc635057155962ee85db0c2a55941f64cfd88de11a467e5575882245543d85573860a06caab8c4071a2d55be10e82bb0c7e008aab6c2c11ae555ae00680deaad3101c8ab55679b96367c1678d72aa7754ec02182412abf19ac3378d28a9ff010ca7f55418c5a09029aec0ab0569365633286758086090214bc40726b9041e14b8d2f1ab6041c68584071b7617742ed86152aa2365433a8d84820f356c6858297080e34bc6ca8d851b7617742ed8615020e19d61ad867507e25504aaf8402820f365425b8ceb0366041c6915565870e100aab1c68704ad558638f831eaabb100c1f655519a26376e6ed8d72852f0a5c685c4071b76185468553fd80220ae26edc2cd1b3d3766343838704ad375e33086b09b6725f44bc92449b5f184430a8d9b812a084267fc6651b650a5e6ad8dbb01c6101c14b8cff0cd6455c25b8d9b007a02541204d9ba2ae1c5c0a44d858b2e16140dc4cff9ab636bc0718d13080e455c25b8d731b3e0b3413a81b3012a366a14bcd13080e0a5c8ab84b719fe361438c8665029236ce14e8d789b0b455c2ca85970c2a1614694835d06ce0e7c1ff8da52aa133fe8ab84b70b2e16146ec838f1b0a36cc38d814319fe34a26d9c6151b4a10026c2c7190cca0a440a48d79807a090214bc4070c2a35e42039157096e36146cd81430c2a10046c28407096e369438d954d1a4e0a5c0d94da58bb617741f893fd1a4d366e0a48ceb0e320aa40d94d859ae60b4c6e54d798cea35be19184029adb01dc3ea880c99ff0d9c0dc4cf78e320532679ccf704ee35ca678ccf119fe09dc6bc4cf184f25572675ccf319d635b413d8cf099d70a0413a8cea99e7366c6b7827719e5360e6c28d9b1b0609c46d24d95826e455a6c6c35b073d36166c68d8504da36ca6c6c269050636326c5cd6d19e209fc6d24d7f8dd61ea26b4cb4708522d0269acd351b3635b41318d829a6b34d46b482751b0934d613482611add33ee02d825a896f12dc12f86151b3e55846bf8d3504ae0954343805b2ac633ea69acd7f2ac2367c25b86152ac6362c13682f305d6375c6ed8d351b29558e20a8402aac30ef46bfcd7f096d557e2ca859707420e7caa48d22aabb0a14675555b8dfe32f2aacc68d04ad36260b5933a9aff367c6bf8d891b5d555e0308254aaab555caaa8cfe99f733ec1428dd6aaaf0a141408db299db33b46c18cf104ca35b2676cced04c209ac6754ced99da09dc6b4555585060a1467955538bba176c8da55518e36050c0dc554daa76554caa88d9b04c609ecaa65553aa76097c6b68d6f04d20a046b48d0519d5554612f826104ea09dc6c28d0519e5553612f953b1b063414678554b80b609629abc05b04a936261348d889aff097c6cf8daf05020a0c67b8dc71a0b016c546c68704b129c65388a8d1ad209e46c64a8d84da09846bc4a719ada36941338d82896f12dc6828dbb1afe4d5c5388a8d2a96105c05d87110295552e6828dbb151a5534aa58d6705ea354aaa5cd05082e36ea546c4b7017636ec68284171afe4d5c53886130c2a354c546810f2a9601840a78d4f0e220bcc6b34a8d9aa602c41728d510e12) (ReplayFast.packedGroup 6 0x44ce2d791328a6316d422a8531091944962119124adbb0c8cb6e56dfabbe011424656dd87760db2b6dc15f0f355b662d794a72d0d500e29884550b6a500cb0456d78dee141ab6ac23105c541e607186f720f14326864812aada7057c3979132ada3109c3979598ad9f1abc38d56cd8a72432ab65c3ad0ed55b261dd822f2cf55b1e24c95d4ac5717f4b1556c5845e5182040c081004535be1f88d6f07dd584682283f0918f22ec46390c7232e211c3d887ad08220bd4b0850698bfa41a2378c7490de21ea2b61c7490dc61ea29a3c781268e493a040d0df049a020407e845d00d15b0631986450ea55afe0219644a5f718ac97d56bd9eea3fe41a28ee0907320e48db56bb84ba116c346850ead7318e432187612be5444614f911105515ade31c8258ad6b10a461e56b38752320ab58c50f0e221422b57c0a72d555ab60e2877b095d5aae02b8104ad530e841cc875d0671521e04b9486ad4f0ebc5d0536780964d9a99ec4450886439401f933cad4b0d84b51c04704855a8697a837aad3f011cb27569d845e0dca7ffcfff06d55a6e0538104ad3318b4317878ead2f056419c56958ebe1d7437056938ebe0e7ab48cc290d5a3072b47d0e52b315a3639187530c561d82b45c7290ec15a2612a825700ca1a3ab43c5af22664ce43cd568584b201941ce5683890643ac2235681816e0af2b3fc459223559f636082baacf70204126829eacf3086410e82deacef087c19790ecaceb16242c5839eace708bc174567182b20d5c19b566f8b4e4622b36c66b048559ae36082bcacd316242c5839cac6b162c2c4839f2bc658d2b33c7250f1d599622c80890921598e316863d0ea5566e3ba959aacc318b431e8750ac5b1dd4b1656238542588c154559bab364802b2fc5850bd55976393932cacb7199c3348574acb3169c2d68cc8acaf578c922551d8932145437f951d0f61595622c8492aca716c4a6c5651855e58d29eac09927a9593e3358244ac9b03f40a640db8156036ab25c08302991fc607c87f0ac930abc1f756478d9e0b92b22c66f0485590e25788dcac831c5c0a5563f8a76142ab1ec6670ea119fe1bd837d063e19fc03e52998ffe4a62b1dc72f062e0db2b1cc153063d58de309845522351dc634f85f708521dc2a56c53b295958d61268022ac67101420d56318b5617c439e9360ac5f42248db562d895e2374900562b8ef651a2276c58909d958a607483070255589e315825cac4b016c04e44afa30a42542fe85a70e6a158c25795d4a6c3147c21493610c314cb633787528f274cb48e944af895e1e4a996c5b12659588e02d825cac431a7c23c561f8ae21d4c19883ecac3b08641b4561b87522da2b0cc73d0acd585e34a8492ac2b0ab41eb56138d9e1cbc3d456118b960792b07d0eb036958360e28b70a0d310348ac883f0b96461483452e1a5c24802b05c00700120412b04c5b50a62461a3ecc0e90fb2079ab03d6010af242e2209c311082558168ac85cb23194b262de92c8ac071d7c22d90aeac0310444a995ff907a57f62e591a8abf73c643128fe2a46b431c8cb923503c957e62d685f708521cf49f855f7abee1cdc39a8c32abef30dc39e8cc0abeb0eec117829eabe7108c2ab859eabe303240678022a63316cc0b693188fb71f6c15447718b4e1dc2af7c3292bd557b631686350d6157ae0c2815cabd3160c2c881b69e6f162479b55e7831201a2af2c4a70171578e10f821b073d568e0c595a3037557867f08feb0ac23b6294ec5872539568622c8068ab27025cad09592abbf124c246866321f9577602b80390139576e2dc81b5036e026c1e652438b4e490aaecd24f0f020c6446e924107a9575e2a48626abab154c2fb8880aba705d4ae753098e721cc418f807d8f8e18a203dc5a70e7a511c3b5815f117a06d484a859b2611000603d800100f935ae0c58d6a950717f4541547b8f624cde8e0947a8ee34cdc3b853ed838a4fb2ae8c18b012a0f0c0dd55cf87924d22ae6c94d12a2008aae5c189010e06d29bcc53526f157262da85310c4d571e9808562ab8b4804561549b8a9a526aae1d197298a48e2ae0c5390c4e161c2c585092b7f179c0fa55bd8bee511269cc21b1a71526613c9498aa670b4ca99476d875e1db2926c5ff2499140e2e98502a6d3060c9b4534f8b564d3a8bec5a522f955c61e29570a66717bc9995061831a4182a9ec34f2a795176160945ca44717d491143d38cda0f4aa89c0ab2a25465605882b4a2db0ee48ca422987f645b2109c213045110ce0188432a0b3061c82c479b8b5e1e6aa2cc36728b115b62d8856cab770c5c1ec82ab05c956e61e0818b1ee545be1ea924122dd56de286850b08ba52aaab4c323046e08d4ab450598402416288dc555223513ce28c844f09e5140e0598502ab6b166c2c586af0e22124aad9c18b01362122ad8c05d08fa11826c2cd8506e556be0e586150f1218342f555ad839607d2ad5c1ff030e06ec8d19244ab5317bc2d19376ab4f12647fe55a5a01a40f41a68f82ab4716241cf55a18c7218c4abf86b0ab3f09641cf559d878e106aacdc8dd230a1e4a467c421084a233aaccc5af0c064722acbc4210c8618c42d9856f239205d43a955958f021dd4502557f8a9a560a44fcdfd2afe227c7ae82771c19564e21084230b721242ac8c00f003a035c06f958f8a8e508aac6c3e10bd5))) (q (ReplayFast.packedGroup 6 0xaa414f818928395d960488171037915162a290caaec717fc06281d8a19343240f2576180fe57c40a547e782d21f9c063575f838a45babaec5f90e6a46dabadc54709cd1cce399840c8fd7054c3f5412d861a04b2bacc63100455d5e20191e4aeab10fc2ba57538a8e052ab06d60d25015d4624f852f09d15d3e328822cac1b16dc90088dd11c6458440187750c0258341d2918ca2cf0ef48b3574d855e0fc23f5c7eb10495d2e188840eae9303040ec57478132053aba2c06102095cce1dd8258887b529c06c404d887a43aca5394c70099457605d814a9313144c4c440f1880e1ef4078973322ba4f8c623515d880e45743de57438b5641a28aed73301e216dc9b185b7240223748b091df074a0eb460b818b036e057c0e0915cae83057cb37c5f92cdd5cce20397330f795ce634f8768a92310d404b9490ae674f8c37d9733076603c4b768ae2ae67479c37d9211076603c49d08cd6ae0b22f484a9290adeb057c03581b4ade716342f556d381a6053ab68c15f285558360e081e303ae05ec97155d796fa2abc2d995d0a867152c86553f38b6e189a9f0c43f2b314eee9dd8890a767029c0a753478eaa17942ea8571087e199c271515d8c02075a89cc5110a8e14b456093f318f541a62f9861a9e9f17cc68dc5ab22b9299e4458768947715e43b54733ade64562256c56f2272474a078c733095a299c07885fd0382346c5b88ab681e312b407890cb0a2217f40e0877524022dac46e857d22c228ec44084b103b1299e20380f114c748443de4a3f861a3c6251dc85f230a28ecb688794947717f43cc85c70979272e93181d8938f03ac24c93b303b11cce256873707665c1483444adae6603c42568c53219616bc30181c12422575c29b8ab9187e4f8462644ad81e21ccc2ff86030b5e575c25685ad038216bc1d9905d107e21048b0888b0ed65b4c0eb44ad876628fc51d84ac8e7707045b84733876629a453684ad817a15e4b0240f181e212b439985fd0e7616ac30d888d112e431c41a884720ba309c0e2877b03ca234620782ed07ad1cee39984ad01e21d5439d8c4f184e488460d88d12e5a16dcae8960d156923468ec8c268e771cdc7a2473381e212b46518c51076607142ff92212e725bd479c8f2f190220fc1bf916110563caa33fc15f036912b63aa84ad0e6a3d12256c0f10bee154c3aa895518563d148ec934720d61d8c24b849901c63cfc626871902c71c3428540f1ae6619fc078816303821ccc6278c3b0b5a17f43ba920122ea477c5b588dd11be1d8c2db857d0afe4614440898f095a1e62399c6fb02c719fc0788ccb14ce298c62885ad017b17fc0e083b32e0e581482e918d0e661cec0be8181107a20fc420877f232e458444587b103ae07643b7867702c602f233fd17301e225546298955187e10a44e389cb038217dc2d38553079e3d3c398873911a250cc1d6818325324bd45b5887310fe1dfc2b281610cfd23464aa8c3f085216dc0e085a703165d041d283b7037606dc5c2809502be2ae406188d0ae8325540e08f4f0e721cc44e389cb0bee169cb02918d081a05f40c0877f107a20fc420919722c2222c3d881d703b21dbc33b816501795cfe18496069e9f30fc21485b70eaa12ac7a79723088a21bc01f8049218e5cf60da907582f6078a4aac5a70e7a2552078c0f120ea5cf49108c1b28525cb48ef573d81e21bee1d987372e0d03c683a8ce118a217fc0e083b314c6299cb839605081a4634399873b02fa060441e883f0efe465c83c923522c21ec466e81d70df603c40b1932aa8df57c40a75075a2e641d2940c4070f7941d62d385530b7212aca3796fb0e7a070483a9433075a060c82d89530ffe222c8f0887f0ede0df42268695048e09b45c2809b05464d9c2485075a8522e141db9075246a4a0283ac5b90a92189c2e980e320ea03d4626546f8b4e5cf4b9f8c1f20b60eb4a37573f8b4e2552b9ed4292e7a2e141db83092e355cf61d9970692ab07044aa573b875a0ecc60d5739a0ba3142b9bc3cd24915cd61db83b317095cce20392e6a3bb16ac1d691dcae63220c24c8ca8ae5f0edc1d68b90ae5b0edc1d98b80ad5b07143c087ad11ba5ab4aea849919795cae61683b517494c260a99308ae5310a4b91572798c20ebc5d25725955a0ea455e569d87925a72b91c5a70bee158ab90c3c3077a2e0ab8fcc910d5a31bab8ec09b29b15c6eb008579216d5beeb7d946318a54c5e3af9316ae330edc1d68b92ae2f0b5c06d571581d248d2a55c08729554f7e1d293deae2743ac0dc57118cd2110ab87c18b078606e2b86c0f509e95c2e0c58c1ca40721fc4459202ae13115429a95deae0f5814b82c40d2de715e4b7957038316026c1e1909aae030f0c9a456ff831631a2a34c5fd28d15bf634f93f0adf70cf4a31873d19c15be63a587450c8d34ce6998646adef16b42fb84290ac61d8c23856f587660714b7a857922b15bd61d9905d2de74f7c42056f181760b7a9f8c5a727e15bbe0e2878125a21eb446e88df2482222c3b3834307a95b861d991d8a68f07149a353298d2a4ca283cd197246a41e43d853e181d64f84b7056ed861a03a42089235107942de85b876aadd71b2c25456e9a14a17aa3ecc30d075a060c3ec56e78afa2202ae3d5c70f295b9639a959a90c7218c26156e3ada2130ab70c52109324fca1c1c3830b3d) (q (ReplayFast.packedGroup 6 0x4764648919f18454e169c2942aada71cbc89956ad8e863c2aa28c5ab107a21148cb91c728a158862de87aca8df087c10e83e8a4cf1504b6950198e9a499a6b1c897108e22343fbd197246a1ec417a840e86af1c5c83941e181c6053203dc0f10fee01ec63581832ef233042d381e11986479c2a78cb70bee07041ab8caf12ce10a45d78095029a038c0f487fd212a4a442b29385186d0d5e07887f700f631ac0f08cc30b6e153c31397791982479c65b85f7145628b40ef80971ac657dc80c81712e12577cb56859b191e49241ab9756a033025c0da818528dd259e4b38f1c83c303c43fb807b18d65de4a4b8cc080f71fdc078977903be07842db95d1175e33048f38cb70bee062c5158a2d0a9e189c2e9807b195e10a434f93f12bee0ef46b5916700d6022c03f815f02d6008c8be97970a2632f203dc5f70316025c9248d6b074a01ec61b41e181e21fdcbbc8cc11986413c4488859111e42549488c37077a062c9248caf2c4232dc4459161111a431c2f785a703c2159c0af95cf27ae2eba0f0c54703164a4461b83bd249232bc0e085a72446057c0f095cf0d3e2eba0f0c3bd02be15848b381bd0b0e01ac23c84750a3215fc65e901903c158862d388710a3e10a40af95cf037a2ebc0359620aef34844bbc578982be02ec671577981e21fdc66185f50b56186c44690c703825de43fb80f10bea16ac30d88911116223c8b085b325ca062cae88c37175e0ed495892df195d4ac62fa81c1012e4ac2bc1c15f03794e160af95ce8fef4e143fb52ed8ef617e4976578182be4c12b98c3a50edd4e168f387bc92cf22ec1d78966a3130e94bc451818dda0ba2531d48f22251fde07887bd14c61fdc6599385194e169c2db877523020704617918923ea318a8c4c5a70e6a17e4ae89167174e057c34f93ef23114e162d387350bf216dc04b8d6318c6062c6b59249185e0e949794d63812e152c2d385530b6e060c9c28d630d2a5e4ab16c22f2ed14aee96688bb12cf48fcbc647f78f7a16dc53180f10a9e189c2e987f72c5a259a6b1c0970ed61d9c1d286952492166ca38496798ce0704900818311be238c445880303d2038c4b38cab1e3a2eac04a814c92cf038c9bc97808fef1ef42db854f0c4e174c2fe8a6301e2062cae88d6312ce1fdc95d85ad2e6210a43ba918127e21a7c5bd5731975630cc953c3b525e51fde04b81b502be17f40e0915311aa521c3fb92a6a5775cac65585a72f05259eae8818b0bfa077c6b59167077a01ac045807f012e057c0b597310b5a4aec8c4842910ea216cbcd97992f2e4fc434f896712c6008abcdc44f0a2611cabccd6fd17514aee2d68a21143e2eac011869f2f2e1d9c65c88c30a26216c95d57318bfa077c6558a0d141207042a985a72312008c3ba886f2f2e5cc26b1c7bd0b6e57440c5854f0c4e174c2fe8a6301e2077c39a95f71442287c5d58d6b22ce0ef40e0877500d6022c03f809702d632ac01185ad0d3e5e5c65c84990a264aec42a8d6311055e5eaa0952b0b3209641cf83a12f2b0c8c200562d838258b2bc9d3f11176109c91c844d09195e4607e95f0af1f4c64011578d83064a2aa37c54d012e572ca37929eaf1719a433391c8af13496cbc3c15f24455e166168b7b1e3a304abc1d2f3185920be0c1882f20995e0607a8cb8aef71804bbd577fad12539abbec4a3093e043abbdc6d32ec6498c3cc5779a09a31aabbbd12f02955db62a68492918b5db44625775a7b2237abb9c095029d569e0a781450a76038cad38cb8ae730ed4b9c5657877a062c0de8f372cad5dc6900919b2cdd5db68e39742acf759ec12682450d560a9aa22c73524a11f6e04c86af0fb651929eec747273d4c2622c810e8ee3491c3b7437b8bee169c2a981830d3e1dc478e92d127ba22ec45e8451247e465c84a837b0f5a51143bf9308ac1b015c011541f8b72150424953e38b4e507a80bc54d09193c762d690169307151c0a740f181e2101c0ef960d13063c74940976d07924f8cbb883ad18ee07042ff97731586030c95fc40f257e0762bb9d3e318ee16dc1e492112b9e0254640815f0376169c0bd859b03c61ff484a94450aca31c4213854b09195db69408f1d130658340789773075a5db41868ac2aee703c4203898307923c740ef977188063cc2bb6c1c10b6e573c04a854f02be05340a7862701c602ec2f692352ed71fbc0ea515b8e260b8278ec9832c1a03c41dd92e52eca50a494085b72ba24f8c222976d2ed6456c78e576d861a456c79d51fb959a2bac92785fb23f6470abb5c0e9246a4b728aed15d03b1581e3df924ea2b72bac56e842915c541e6397955e930758344c1976b1306583483c915b172941e694089832c1a0c2420896012c0e20f40c1869f232e31c43d890790dfe31f2a28d4510f5957be0e695ee93075834078976d074a0edc972818b1792169c94085b722ce057c0b8816b038216dc4c1897f26c62f04bb887fd11ba07943d880e301d203d437b8a93178a153cadb57718bf6458484a9265288a2a4c9248bb8aedb5db407883bd1e2d5db6b0680f125025db41db85b725ca459c5e4815f0bf607040eb87ef2edf465c91a82f50f615db68ec80f1250216dc8b3816b1ad65834182830912fe260c5d181b306465bb454992450a9e073c15786270baa0fc2bb5c3b7075a2e52037c06f09c95da604a81bb2ecf) (ReplayFast.packedGroup 6 0x474c2ba85b121c9257e92083d692a719a487e48738d3e3cfa33fc5b3269615bc220802283c300a432b822a813f21cc04f807b03c21ed491080950382257c8ac840d02f621148e3921f1abe16cc33f897083c321cc04f80950382254c2d695d12e0216dc2d9815f285625c41d98c4f0bf62f6c0eb87631e7e1fbc38c81e1246925c68c69757081925ae1e195a3053e25a60ac804702f1257e1d283b326925b4460e487392a6027c04a83c912d2573c0af807b241a16b4a15895f0f6a50ac0e085ad18fe17ec0eb87ef0fe621948cb923510e61eb407195bd0b8e053489c8c7492bf57442db95cf02be0f2490680950382077c4af88c70f120c8c2398a61060a2f6c83c89a092d316b40c183ad20b637d46aa92030ffd257e0e0840f16c620fc07191612396074a468c1c1249e1e0483588dd11ca490442388d09017358c90f42279016089a1e9c04907a525761698f2292b3183451a48c788023ce2455c0952ee6051428880e32a4248d4446487daaf61c6a418c60b0f12570c45d876b0dab1cbc8e491d300924f9c3d4469b9062478443e88df298911ce89883c92eca0254ae883232c6a073c6b780b101560512190c15f2385027e0e08bb312a616b403d87b52d2a1e2404f897d06420eccb8c8b83020e48341918bc708e6183437487a90e5e44c46ac8bdb02be4a94b2b44738f6a2f1c1d28463177e10a479d90e52a06110a190c09f00f61ed45d9832124422e4a190d69500f6254c2d683210c1a1ba4839872f118e1daa190cbb3013e01ec3da897712f6254c2d68bbf017a5c84797409f83822ecc4a9807b0bea487c446888f1122431c8b0909510b2416cbc983b3013e2ddc91a920d03c6038cb97857f2bde58b45c6409f8382487c446888f22c217d404f8547246a038c8ae409f8316254c5d981c1243e2234863888f212a224442c979307660e942fa85ad235a078c2e1877f0efa15fc0c0817d0642256c4ac895d12be2dfc28f96f72e5a16cc92d90a30376263c0af809f00d61a6c34b908d265600c423943218382487c44690c700f6254c5d996950bea5e4c1d2888f212a224442c905b03c605f42bf91ad0efa1dfc1e78791241a0c8c60a869b0d2e1d8c4b8896b12d22ef4443862922f622ac3e3815f0daa0c841b687a31e5925c628f96f712e225d431487c706423caab83c56f2672474ab4ac07b0f6a07045d989532d2a2e84b8383b3170648345e385fb249e4c7c83588dd11be15fc0719161212a21648ae85110a8e5bdc5df5707a3b22e82b4ad25700f6254c5d997930766487c4488859111e42548b0888d218e17d40e08b79241a48d45cf81e301c615fcaf78b9b2c5b151c8ae55ef8a3e5bda960d2c10819575e3af845f04a633b42cf522da59e1dbc2de922cab3f183406986f32ea1497e023823c98470c2485c4c15874a487c448888b12a616b43b3872f2da20db25d9c9530d3e0edcb9f4a358dd241ca4a9c07b0f6a305451a8bb312a650a492f8c232442357a611d4292b3e025c611807aab3f48844ef4d33812e1abca658bd89847182c98c8b8b17b316e404b949b290e41fc053912492a716e404b925f18464aa40af89531a6649fc5bec83d17b220fa4a9c1c1012e16e4954815f184601ec2b6860b1716090c5be83cd2b3e49246fa8ef502f609dc4a94b7d80f615b43058b8b0486025c98c85b92552057c61195930f12062c9248b7d2b3f5de45c14b7d8a9a15540ef8b7d070e0e24676930f223659fc22b934500361904528810f0e0a03d4a3953458046444c82485eb0166051a23dc54d0b72025c0c581b50c162e2c98c85550f12521c94d80a700464494030848d092633b421a856b08f64a7cb4a87a8a4bf16e404b81df1ad6100c79c513182d657ba77cc3c92c5937e60a2814f0a6a043a6afcc7f12aa3072699cb8312aa2f1a5d9cbb314692df66af8b7d1bf12ece90f888d218e223c8b081c1012e2ecc0af8ce301764d140f24bb3838216e4b9e4b8b8b7205cc0264b7d9df244c41328f08946b01ec60a878916fa28d451c922118de2e2c6648955187a0ef41918bb3176e0254ae797652a0a568c0b5824d049e008c88990a7056634ca5d9c3b71e5d2e2e0e0920d0c1616cc61e83b320ba5c1c8c6883f0e5e16f48b0925f23a52df6aeb809516fa487c44690c7232e416c5c592350f620edcbc14b7dabae02545d9919f2f3a2df25d9cc152bae01fc04a921f111a465c0c583bd06463cbc1db92350f62038c37b80f5176622fc2cc845b2b3d2df68cf928506122df2bcec3b716f95e4e90f888d246a465c3d8978385ea4a12b85c5bd2319305660a970b2f06025cbce9793263e0e940bd9248af3b16e404b8d6b18464762bccc145029e038c28884f4af2748840e285b922b210340bd883f108206d48b0888b02be470c51d85fb0bfe1cbc63f91d118e95e0e2dc80972e3e062c6b581b5184630a40af9779a0ba4634babc83f22c24a52b8fd22118b95c2e60a80972baf16ac8d083a52f0650aa9c2d1b3243d4cbe04b85b903165b440da4c23874a0eb41d9970b2491305608893852e3e0eb41d983b7187a308c5be8c152e02575c0af8c3b0bde413c997888eae3f5d5c9c2c07b241a5c7c1db938524ae07146648bb70bf60254ae7815f23861fbc86381e501c603d40a6853b198d4e16648938517315c7e0ef84011e620ef490c971eaeaf))))) (q (q (q (ReplayFast.packedGroup 6 0x22ec36a92aa885b16b42164b6980f6027c1bd8b691a671ed465a4d0788b6167a5b4c07b0c1616cc0c5951b0512118cb83816d02be16b4ae8809f06f611ec90685550f6a28a45128bad076a1a7c0e092d10eee323445e878922c25b0c121844723921d0ca6e806d0dd6518417080c92be20ac492295d70c8d0a2603d87b5051111ee90684678f6a30d21bdc09f06f611ec2338b6918c6586c6594b6988ce11ec1bd86170512027c28f85f12c62319c2d587dba80e1862233c47b06f6185c1448463044216ac04f8c2f1866304c28f85f10aa621c421481830c32057c44688912472222c2279785186202549a483a50ede119c29d8e2d20e2053a23dc37b0c2e0a24110809f08f61f6c65988aba12e413a3edc09f0c2e0884144837b08f616ac28f85f12c621864447889122c2222c3bb8bab2e02057c67180bb11551dde34f83b50edd11ee2d58c2f1866147c2f88871085218640af88912e02222c42c8b7b0d3e357c23c437b8b56027c1bd915906f601ec3058617051208842d5809f0a3e17c430c888d111e22448639161111611ec03d81c1012a16cc2d585770e5e1dac1d29075037515de305857688f72244445888f22c216cc23185ab2f0a1ddcb9c92ab17110dee2d98617051208842d5809f2ba20dec6178ba70d3e0ed4916437b8be216ac30b828900f6062c2d9851f0c32223c8b0837b074a5e1c0db437b8b56186444791610c161ddc68d42898442027c1448cb5195a30d404b85b906f632fc2d38167288e0e941d496ff03750dee04f8289195a025c1108c35144a28a403d85550c164c645c5847b18d2060c4198c8d0f1216e404b854d17b20f340dd859706f511ee04f8289195a01ec3058b8b0ada0884a1482430fb615e404f9429175a07045128a2900f64a6c23d80e308e2216e83381e88fb7027c1448cad012e01ec2b682210c162e2ca148243175a4c6461a8a2514521534a43929b253e11ecaf88c8d00c237f4b77428984420a240ef822110b61f6c2dc80970a9a2da4a4d86af29b25dcc05390db021d2da62dc83cd255206ec2cd8875abbe012424647db90b616e404b85ab0442027c0c59249036a0e940af87db185e4cd4659485b8b56027c9979159265e088403d860b1716025c98c8d332afe15342f8807b0c162e2c04b93190aaa16e42d5809f079a06ec2cb859b0312124c34a908d0c361e2444893451116258c96689ce902717d430d888f22c24ac23edc5f1012e16e40c581b502be16ac30d888f22c2338c05d948688ef17c4a8e42898b56027c144847724523182144c09f194e30b42d5807b012a5cac1448ca70be216ac30585b30c36223c448916111161dac3bbc72f0aef5e1c8e94477813e329c23b8cab013e30b439e85f10b562da41d281bd02be1dda23bc18b013e329c2f885ab0b6606d40af937686f706249a242899956059ca234221813e01ec19e920d0fb608845118a27196a32fc1448095175a11dc63483af06f511de04f8095175a1a7c03f806b00f6483465f8a251452077c0c583bd08ee057c0b5917d248a14442898cbb094e5e5a23bc3bd0316027c03d920d197e17dc2148095175a1a7c9f8872f00d616b40ef81b71e6e161c23b847910aa465c904847088ef0ef40c58a25145214442898cbb2a8211ce92283252262341a238d24f19190a2604f8221038201ec9068cbf196a1f6c2d6828918d2060c4b38bad2b9e057cade886f085b431c8cb95c303d21ec4226844f01c61bdc45f8cba8513027c11087db196a01ec9068cbf085228a42d6846303be0ef46b581bd0b0e057c0b581712b7a11144378875212a465c42d88bd051210b45d6924f0f5a32343b98472885b16b434f876f08e211e42278281197614ec7fb4289944a28a428885131976550401180fd221a1ec2110c7db0b5a01ec906809f085a01ac04a847719662e9c92b9229209e1a7c6438c63111a224419183bd232e222c40987670e5e48d43d8836b05fa0bd4110828888ef01ec9068463085a022c222809500d616b404f851f0be218644488859038215dc21484768aef16b423c979b1e9a1a7c29d8ba888ef16b430c889110b22eac34f857708ed10b62d6807b241a027c86b842d22b348a4631442d996617bc5078a130b5a0ef40de815f0382413c446888f218e465c84a85670aca1ce4398842d03c648d48d687b1030205f4077877f22731bf499550d78b5a48a42d685f10a3e1864448888b111e4584446886500f6483404f90d710e2057c0de83a5077a1dbc34f95cf1711435e63383bd037a057c67180bb2b4d41e62c493d29abf01acb9881bc8fb701ec906809f20f2025c2dc8d6b1abe31a40c18cbf0b4e025c2dc8d6b18d2153434d8bad07921f6a34dc3af251648fc34d88bb089a585c9664d5f838216ac2fa861b111a431c8269079013e025c2dc8d6b0bea16ac30d888d218e070403d920d03be15346af8403246a35740f180f502f64c3c632508d8b5648a492b8c54a0f301ec906809f194e32b46558a0d141216ac92b9229209e3214630888d0f1244c4191919720f2022c03f924522260fc415780ab246a1ec403682f5018a391a83cd04f111e45842d5922918c20ef4bc381bc9e5b0ebcbc64d63830a05ac0da4d5f8b72166486b81712bbd355637b87b0982b02ecbcc4bb38de6034cb394b8d81ea32ea5bfd04901bd28d604c9266931f) (q (ReplayFast.packedGroup 6 0x1da223ad1e7175a1a7c30685b323aa15bc397842708ea113c65d849f0b0911c604a91e7175a0ed434f8a25145201ac06980cb027e04c40369245044620a465f85b302da47542b7872f084e133423a844d089e232a21fc5f526ed10e6238843908e60dec231807b0442022c30685470dd2161427385e5089219b43d4443988e60254216837b0b5a01ec110860d013e10e41e6869b0cfe066421f467f813e088403d860d06f616b42168473087202541e6869b0b66022c0db91d50ade0614b228ee30842151c2c2849f094619fa34dc69b0edb057c3b6469b81160254069823d026204fc06585b3036e47542b7859b030a3b8c21084cd0a1219fe92289b114321464765443988e60254216837b0b5a01ec110809f031610e40af81a70eda10fe23185470dd21614a1184e7093e128c851843f0c7626c44b18a190d621a7c1da8519203510e603d809f04420dec23980950b6601ac306925b23aa15bc1d2872f087211c42c2c60d16d910e621385ad093e10e423a869f175217d428c93bb2a4911d62d68769216a11d221cc4a1093e17642108555089a113c50c843888e7027c11091e7085a11cc61a837b0b5a01ec0ef867f197e1cf434d92ab2e7231a42c28bac8d3708848f3809f197e10b4b828c348cff08842a3809f23ce10b42398c35144a28a41bd85ad08c601ec30685b326321a6c6348183075219fc0b9895f2ee605340658023105a03f464688311975257e04f822123ce11cc634837b12ce2eb233fd3190b66151c9549773019619fa34dc22123ce027c2398a25145216cc03d86e90a8e10b41bd860d031657440da8bad02be1a6c0c5951b263215540a384e909ce176425184a10046018c21c469b986a16b405d877729e222f2239c37b0b5a08842a384730d365dca418c44f106116162a3977301a2032c069814d284618340c595d107865c042c185850b1216ccb3d95e302f2548c0ac810f073a127cac484008edb02ec409447380f608843748547085a0dec2d6860d013e17d430d888d112221944458471028e13a40718497093e3ff46188777175111c62fa837b0b5a11c221cc18b0b6610fc2cf875d20c910b61bd85ad0442479c04f8439085a02542398c69175a1a7c1d792ba88e710b421c807b04420dec04f808b241a118c30685470dd211cc27384490e96257a239c54728461ba404a85ad0c1a032c2fa861b1122222c846913120e6491439789630eda273a216c09f00f608848f384730382483465f85fb087231a40c1837b0a8e259c5d697732b9e10b405d815f2ed511ce21c807b044248341bd84630c1a027c0ef85470dd211cc0a384e709d2127c251810f2162257e839908c88e7027c21c807b04421ba41bd85ad0c1a02ec2fa908d1026186c839815f11221cbc9ef81bc887301ec110837b08c6479c04f81df0872257c5148a2508e5232e2848cba88e70ef40c5920d0c1a151c4658b6901961624239495f887201ec1bd85ad08c6257c11048cb811601bc21285e70946232a4afc08b241a18342a386e928461a6c03784e70bce128c224863311972da492281a926751a6e2fa84718c36223c8b081c1239910e60e083bd037a05c40b5815f031641e4af18d6b0b0e01ec906837b0b5a118c110860d23ce027c0ef85470dd2508c34d80bb01a6032c03680230872579c1268813197e2eb42fd869f08b21cbc8398c8d08e21e04156883392be2372409c5f523ee338a34dc547077a06f40b8814700de10e4bbe4459a7de159a21cc3bd20f2062c03083a12f2a568a1bdc37b044201ec2a39423102620cc04b85b90d362f64a32949b0d5e41fcbb994cb087210dc26688cb0b1a164c22b84592a464eba5ecc5b9012e0f3495492490b360614246843902f11a6e41985b9012e204c03d82210a8e1ba41bd91e7013e358c6af8a2518d232fc0c185a70d362f645d64d5f813e16e404b807b044218342d585f5211a186c83988910e5e222c3b58767074a1a5497b924897b32f64699c3c92ec920ce409822123ce027c6568c610b56479c9148cac90270dec11091e7013e062c419942924920e946998d5f00da204c5d694f5197d204e2dc85ab1025357e06994869a6716e40c58097036a057c6b5822123ce027c61a95a9186520ce110854706f6479c04f8cad195620ccb80977302be02ec827908b19c52da66b59167011601fc0b580230946032c0374833813e2e9404f807b04420dec8f38cad195617bc2d58a0b140e1ba430681c1209e495c446888f112232148639197212a222c839872f0ece159c3d891ad03ca078c34c869d02c2059437c877d030215de077932a86f716cc03d920d0442151c1bd8577012e10d4246859b29865cda2bbc09f04420dec8f38cad08f748ac630437b8b6601ec906809f031657441bd83a524925caa1bdc09f044201ec2d991e706f61a54a488cad0b5617d430d888f1122458444592310aed0dee04f822100f618342a386e90316546c2d991e706f6025c8e8843526321cbc24684e30ed2128c45e912522c24ac4512437b813e08848f38cad051316ac9164221813e01ec1bd8d3306f60a2423d809f00f61ed41108c35197e059c94881c110de21e48cb87f929ba01b437595f90f621a5437b86ff273a32ea36ac5910312481223dc37b051216b42318b6900f6027c23d85b30c161ed463481c1030620cc6468789085a) (ReplayFast.packedGroup 6 0x82c04b926726325e7405d95f12b96057c57d87f32f3e50cc29a85ff0c02336229ac20b012e499ca19979d01764c6406780c9224a57c4ae5815f031249241e085350fe60f2c57d979f03823d6c0ed87ef218e48fc7af4f5b990631d430093b51eb53d7e0c181e91e5a55127adc0970b7231ec8428427202d383e2d592d48fe72bec04b820b26325e74af885b92b9605d406780c9224a062492483cb07820e940af80bb286614440a6849301c61fcc2d5881294cf07049ad8ce28fe71fcc6418bcb1e5a060c0e094848fe71fcc5c98183038218049e481e88fe71a547058c1d0382180439b81db14ce1fca705cf2d23c2237c9004afb812e082c98c979d2be214d42dc95cb02ea033c0649125031249241e59799078250cc2aa92671eb6382c288814d091a018484f8afb165e2c845b08aff04921cdc7cb8f5f04ee383a57dd48d1f621cdc57d851515f23eb45944afb96562bec7d6c2491f593ec65ad851516a9382e04b818924920e94ae585b90a9a4a6c249848d00c21a5484f8fb12c9a2cc458082491c1559362d585f325a93ec65978b2116c22bfc39b82491f6114d629a964ca76b4ed40ed579f8bea338c7c9d161111e18727adc61501f65a24af34cf199e25a22705ce0b1eb609dc7c9579d8416521abccd0f5048619942484f4f8e6e3d3a6e7c1c11b9d5e5e04b85b9202d53f6947812ba9fa04aaab9c3092ae55e560b485fb0ac55e4e327846d000254bc217578d97065dae2fa976aaf0b422c9825783837606dc02b803b2a455d6610c975904855df601e97798cca090abb5d21316f15d9660e824917055d5e2bf837caeab156c2aa8178aea3139438b84ea9e6f190c007833902f23cdc1ce560f8b6605ccb07573f830e468c0fa814d038e4912b9ec1c5030607a2b9bc3672d45365e325867b1b2d5cc605882bcae5f4a440b388790ff2074aa78c00902110b4e16994f096eb16cc5ba404d8b620132b96c3f52ad20c8c1f4839906d20dac127824d24de1d3c3a382b30c8d55a61fa9568ae571b2415d5723a0063e1c19f900eae4340341bb9000ae2f47ac30f55898eea562420756d190ca465cb6856d38fde2334982932502be5b4ab82d37f0d8e1a348668705094e5ac2180c24906015bfe36086bd07dd5466283850b08ba04127bcc3632c893d967b28f7904da3d5a169c2d32a320b3474342d385a60b3c73354f19f0653c4a8c56f38d1e215ab77c6c9056d4ae60c3820121314a3e2f885230c3913de24c851701da13dc95c928e8eb34c3cb1b85590eb15ba61018187267e5a02b68d39b09ed570607f95c1040e174c2eb85092d2b166c0fa568587824922086c10d0f5a237c471887f100617140f4410d8b96170c08681e8a3831ec48e084faaaeb1bfc1869574a69b079c0f2857f0b92172c9a684faad03061c10181faacf70b64b27515fa2be071cad556778d8244baa35c5ab28d5596610595d0acaf4f2c8d99742ac63057c968d2d106d958be100818b07824264049907cac5b0e6431b875d2d0958760e281e4ab83081cae045038bce140aa25c5a32895480e0e69202a0f3168c83c4f0b8eba3c2ab0dc5ab2cb156f62d295bcabbb04c4aee55cb8b72572a830c1c720c158663659680a23f0e3c1ee911f2243448415e5569843255a2a71c55529c54f5e2d693d69b6702546d954bf8a3652faa52c513294906460c68190a7b316b49ec56178be658bc834561386ba1c9c3ac55e3ae2a2232a03c49f0f1255f4374852d280e228c3d4866d08e5575e0589744ab871494a904b6d8dee2db2ad4c7190e26139aad3c6ed2b4714fc274536981d24da2ac4d1a9107954763378758aa070e9c8c654f585ca59b416f54f185a23962a6ec6652997011c12254c5a8ae5d541225493866259da758c7750f3138e671c811f1d61511e2ad8559066d508e071910ca80f1e343809400a80b005c00e8423020a1422a00c613093e14b4b79875aa12f16ac84b53d381364f4a9ffd0c70d354fbeaf6871a9bfb0f246fe53e7ae46584c25e53458d121d82354c6a926894f7e0219716a7a716e4a4981b8a77708bc1b4537787760aa29a5c2ab048e0bfa9a2c6a30c8d4cee2ab9400a66b0c14207532f8dda13a297bc1a1054d4b469ff8368a5772b3c28e8ca8a56340f47e582c51fd54aa6292851915a54a9631886430ead491e042970ea40f1ba429f84e2a4070cbcaf551f78a8e435a8e5c5470dd2139c1e987a8a2fb087cb0e515d95b2483456a5159810e426a886c52f21b7127c28550d781c6052285ac6f30f5142c6a478022a12f17bcb0c508d8ef617cc8349089a1121e6283cc5ef0ac541d62ad855906754196208830d1571406e24f852d09d13b2e1888313036537f604d909a9abf14fc38d4bd98a5a11c4211875a96df1abc2454b6d81c62da624f940488e31554309849f0a5a54ac238495f8c262dba465c4410add228e309849f0a5a54ac3bc86e50dba10e2418c0f515cd20b6350842f109a228a414c4a105711a6e0e2917e8a53127c294935288eb01acb8744738c2654ac21c4471aa525ba221cc647214a481a216cae30a3a334a1bdc52d0eb5088622d88be813f1a8c247407b80f6027c11091e70c1a0dec216847300d6025421c8a29144a30d45d6869f076a11c423a8199034e1a6c85184a30b0911d68f38bad076a1a7c23a869b997e19fe39e9291248e))) (q (ReplayFast.packedGroup 6 0x21bc43289888f2b1fd43fc886111ae1e643ca85c72dc55f0e102841aaf83072c2f557bf8b960762026c17700995ef600880d8af7717a40fa57b98c1617aa931d263117115de3b390790cee193c2bb51398b4617d48bd88130aca00c4050865922715ede0c381ff2b595ed60e081d9276f4edc3f74f4d88c610a42908e5120e23d329a8c5ad0e6a4d42bd9c09103715ec63c0924f11ba4904486412b82561872bd7c72f20f1271e0e080c30a2e271a3e0c1c1243e223486381e501de262c0c0817d0afe45fc4488859111e42548b085f5237650ac206840f03b20594af783050f8104be060812ea5bf0edc96f57ad812a06e2bd5c7810f655cde3379736af53087c10d8398af4f1a7c707523b8dfe48eabd2c609086a138a2e0c80110ce1ffc22780f50b8213eabd0d447208a1cac2f5579d87925e6604d909886030c2c18052a3aad24a8abafc3f508355cfe44d86c101c20aeab37c3ad2319510600a801b0211214e4299440aa3f0ecc1d68c1ea97f2c642148b1ea8bf061c0fa41e9a97e07a253bc0f114ed5106a208b22a8bb02cc08448538e6e1cf45af407590a61f5c03a54418e6a2c7a163cef31e220b1c723447fa8821fda230c47f00ba118236ac1850da9510639a944088eb030c932812702be11d2a28c5b7041a5742986d451081d3d8e7b1945f28ba3eca7b1cf671f060b147b1530181fe547a957c735264a4c04b37500f839207d27fcc3f707f20cea770cee1261a403a1a3c34706860d347b843479eea0d1c7fc522d82b241141fa8338a2df021c0498aeb8046444cb244ae98e024d4a42bc07f012e067c42b48d98bf623620cec1af033a167a56fc187040656b256ac3af105d1fde3fb8ad50f761fdc56a87b715d249cc5754ac987720fe4100841a956b1e04baf4a8f86da057cbcc490d83865852485c77b20c51fde5478ae9121624343fb8abf255e22344488897247e465c4458847249e1eb43d8877d0efe29f437e85ab075a1dac9169217250929f61d3840c8fef1fdc55a8a8f233e2ba23fbd2af112e211c4468adf22de2b2411487f714f945be8b78a8f24262ba2957d16f151e4a84574516f951e17d45744adf95d62a3c9398ae895472204433857b09f52a3ebd08a8f2e7e0dd43bd8adf14fa0714485890d24022dac46e916f20d61bec0be818122c246149829431264a00b405092af1f2d2a3e56487b515d62b7c53e81c123ea2afc8d2872f2b121dd437d918d156a0e941db8323151e557c1828aa295bf5e84bce8abf075a18042db818704064d8c56f973f24021dd45648a8311ba2394ad68ab5230a211ca34879908162a8c3678309151e0f2411781bb1dbe0ba29b7d36f0c8d5e8e29590daaf3b5e74bd0c7b515d55e76300907715921dec0e182030b6e493c8ba88dd0e6e45849209185156a0f5c758916705560ab4367815f15465e660ed80bb05c95e5e0338258ae7f2afcb84c3ad23b15a0e11782ab05c520e63bd8838acd71dec18c8838abfb20f4afe91baacb706240439098ac9b1e04a5252dda6ca4b72ae0c6e50c8d55e68759706aa8b033406a802297df107c5f7548dacb615d48e984df0b624f12a42c68721f151ae2ab85590bbe1784abc54339d8e3d141a78f2ea793198c22453b5896611ac217535b89e2149a2c5c58b07164ae299fc18b0b724c5a96ac6ed09cd4ae688a825b00ca167a792d33f08053c3e9338f251e1e3a7a933d26705ea0bf478052679d2e0bcc749518b81ae02a40fa515b8a3632ea81ac0110012027280bc2d919fd400e77b8f1904c23c1a1a8c3511d923e1c1a48f7086a30d4476e83471dd50d461a8834520053ec608b8e469f5b054c0b44f978e3e0c727afd4d31dbe12320f3c18303cd3d6e1058535253d3d3e33186b09e5316e48928023010e123277cc0ff0a765cfa762c057293d37e60e381f495f73b148e28f288a7314e4ae04a67831207fc07d81f48a83025c2dc8609086a4a1c2a08b8b091a05b489280cb26e927ce0de9683219527c61af904493cb19843a949d58026006408449b9800e004c0bc95ca93671edc62949ad85be59ac17445358a6a082c04b85b9135a0f2cb2c9099037a0614bce80cf1df205e24d6c20b135a564c4d98189030a57c4a4349b38416025c2dc81b51366033c02382e9012e16e410581b51366001c02380cf00120b7c360820b012e37e482c82bc9367082c92483c7012e499c2dc81b50a6a05e400c80132e124a6c20a948b021d26b629a820b012e499c2dc8633001a007c87e89b3078e26b40bc81b4935b025c2dc89ac9367025c2dc9099135b166c80b45358416025c29a9487253602ec0718afb135a42640de92b902f6057c0ba89b914ce24aa4d6cafb04164a6c2a680970a6a1fcc93383a5078e0f044d989b9125626b44ad89d3838220ba4dcc645043a0864319821f05c21bac3a9943a936703fc1e389d3136611dc4dc49d3a0b20f041e383a50c8a087410c821b0c660b84375875313a627c4a358a4b12fe295c28a82491f49274e4f289d313aa1cdc28a903493e327c44f98a030a2a3d3a57dc20b012e14d4a19821b04321fcc4bc889f043a456a3f9c21904360f2c14f4535aafe14d23c3ca0113c629bc4e2918b129114d610580972632499c2dc979d019e0324af891252b9606240ba924907965e6429a860b2f2e427c37582e10f5241cc3c382bc8a6b) (q (ReplayFast.packedGroup 6 0x2694100962f07820fe48d881fb235e2ffc2f3978323e2162444788910742425442c8061252242445ea81711a6606f40d995dd007e2324ba88c0291471d7423cc331073904b65e78c0f0a962a9c0968c03251e223c8b0924d08f20704588412d88f22c44606812d17fe4a1c0af88a3212e2faa451c479162230340968bff179e303c943816d02e6057c304843513522694451907d2f3d228e2a58aa7179e303c4d489a50a2214747948c09039e228a84bcbcf181e152c553922327fe1fba23ccc0d025a2ffc4d489a508f2080482c962f17d62f8c84b8c03250e05d48e2956d17a9425e0e18bcf181e152c553908bb0064a3a83ec0bb0a7e4dd47944ceb81864a3c84581d288f32f3c3de412d8a962a9c5e78c0f2b86223c8b08bcf181e152c553876d162211e40d9812d17c633acbe2806c99d7061c5e78c0f0bea16cc82c820107962fac19081b6825b11e40d983c30eda2c440c38bcf181e152c55388970fca14942d98ceb00d6024483e81b7040201b4b8b8beb24da038c096507d96222f3c60789a9134a06844ab907d17d65c5c0364ceb8786061c5e785b3037608043de4479979e303c2a58aa71122216444585250b5216cc038869f08f2109c9eb87770e5e2f5441bc1750ae51db65e7854b301a2a9a2a5cbcf181e20dc606904f106e30342a5806d0eda2f8c97790b1182a2f541e08ceb17fe223c44890951116425c0af934903661cf4b9c5097906e30342a5806d0eda2f8c97790b1182a2f545e79097181d20de2a5806d0eda2f8c97783c1179e303c6758bff0b5220dc588925b23af057c21f50b197d62f3c92b8c0e8edb20dc5888183179e303c6758bff0b52152c03692ef243a4d7c44880e311163c740d983cb26921db4b104ceba5de152c03685b9012e33ac5f189a5216230342a08f5aa16320dc5888bcf292e303a675c3c126a920de2a5806d20b22fac0c392ef23462f3c60789a9134a17d441b930101fe2f8c0fa924f0bce071c46e88df11c6475c920888b238e2ffc90785a91e3a2f5430c81b31a6614448584837979e303c2fa854b00da41645f581870f024bbc4d489a5181233aca9688e3238e54945ff92492c5e0f1c5f1883717a946469b29190a5df082c2a5806c979f603c97782031622070455387bb179d60462db820326c5603e2a587c0a5df1eec036854b0b6e4d8c60192ef154d603660797d18b56547eaf1921c8f831eec036454baa3e101c3e08c0f041a479c2a597d318062c4429c97b71812038c227849919d64702a8fcbeb0f021f048ec966f181e0edc5f194510365269e17a936493471474b6847c1a43e223486387c103fe2c448ee8be30316070444b8847111e42544d389a3233e079493b898b17aa038c07a80f3036605f41de8c09012a21248d49365181a1df43bf86f7227222fc0af8e528f83487c4469197080e01ec58881870f8256b407f8ceb0f611f0690f8897108e223c8b085f517d6470c0af928d03661f04ae7951f08193b2e93b81b28f831f0460685b31d9657443f7916103fe431c4478b110c3615e48c147c1934e26a44d189a5209e223c44b9161108e3b2c2dc8bff20ba2f543e097d116213b2e04a83212e1d2fee0c192f506f92f3e5b8806c8a971eec5e7854b00da1ed4078454b8a7a152c2db87b50a92432c036980d301e23042078ecb2852026c5fd8be2b01f20fc8b0883d232e48043d68c030b964932c06c7f722e62a9a5fdc7752cde2fec24695df009206d40c5818716092fee2cd929d0376057c1d289708a9714f42a5929e97f3061c1fe81f6979f16dc3da8bff26c62fe42fe8a8322e645d45e78bfb0e5e5e8ac05c7bf0f5d30561dc975e83d35e6c0358c1481d703ac0f45809a98e515ac03c21b04320a82b79c1ef021543ee87d96f2a8ff156ca3f580581a24f22c01d08b249960062dc92e2906f1e0490788370f6521ae43583f2afff029ca8c54278c1a509a4f8c72713e13c36786827d1ddd37d61248df526ae3c12bfec6370ebe0ce41ce57fb8136123a3edc5f50fb54ace10592b2aff33e7413c8f8c85ef3e3c75682f71f653e861248fa0afef0e1caac57f5aaae0532238c60908e15fce3f895b69eb715347ad57f184ae555c12a8639000e07e2bf7c53326a55fb631b86b0938f17fc4e344f7861a1bfc27b57eb83e202bcbf4d51902155f9e2848704a25b011489657e58cc64f1203ac0510056195423593b5023601d2bf1c5b323915f8678982c51e31448e3b18f2e806b00d4891424b80a619ec139824aa9931824a6457df8022035aab0c1532ac1229e45387d500f15f7601f8b08afb75f5c778d7db1e3139167788e450582390a778c2cd05863bc2bedce4b05863c4abecc63d0de95f5e15f80dcafab02ec17457d3841a01eabe8c18703fe468c69995cf02be05ac0eb8023037e299abe7cd3300452a6e042816b15355f368698572af97081c4ab57a382ea44ca6aacd552f455f2646e924e979b19742188bcd0425218643095bca993012ca645085a686167a60ac44f093230548425621812a05120f4c18303d113e6227851b09f13ff62d585190b763ff44328867111a2384b1086188b7716ac2e385bb23555f1e37f844f093247029cfc5ab22931cd48a44b7d96fa103a9cdc785273d04be183812e89e7549437f888d10ca465c9cd84f2af8b0eb4b71c30d2509522639a948890c3) (ReplayFast.packedGroup 6 0x563c2a38a6f0ef6070c51889a11486233441a9614948718043bd8421084a4c943cc87350d9e43845304a318a8e034c96a48698c3e21a4929883c90d346f448a44f58c12565a24ec20f09ea083c48a8a310a261264227849c89eb144c24c844f09ea2524b868869100a03d4b0e44f583fe13d4518c86711c2493a27ac5130932113c1e7898909ea18fc00e82bd127b0bec17a8f10921316cc305856e8c3f24f410789090c3e28a24ebc53f0dda5e9230fc9010a3a275c30f49f5875e1072484c93d120227d4107800f0c86007431882030b6e4d8c3da8a1501b228b48b18517018628843a889090e6a152474849f5927a240410793c7126d24f610789f514521e0449e959323ce2834a528a1493eb083c51885f513e928c628c8515141a2854ac78a2d24a2511439791d1144127d63c094da927b083c49e8901146228a4210946513ea2832518c6110b6e5144be98937030e5ae250ec54f040e432a4fac5192a42275e44691972a7526f63cd94592b3126663cb918525d524f61078781127a28a428e85ab0bea46aa49ec1110842003c212801d127a1ed448485778c0a150c271857709c924f621084230b6a15245b74909942a030c28b8a2d141a4d448b18a208aef1bb406b44658b464d821a3c3472e450c863c48464862717e4905420f841e296418987b514a9083e1898a550aee08344848321127a083c50e8421084a1804ac497b50622030c4cc8a4311cf150c30286ed09c515de2bb89d7064224f41898a5520b62014472920124a915de1898a550b6e15dc4de92e522ce293c0af977124a915de1078a1d064224f41898a550842255458896db149d0c861898a550b6e15dc4eb88e7149e080c4ab89f5249e237484a91610bf64a444de832122cd239e1898a550aee275c1078a1d0406255c4fa924f11ca211c972905d137915de1898a550c2216dc0c383752d7110769f1873525da22f2189d21f111a465c189924f13e90c4e90f888d232e0c4c9008a588627487c4479095111a431c473841d0f120c4c232893d038241344eb8a31137a48341de8a4f246a46a49b2898b0efa1dfc0c0817d2272487c44690c7038241344eb83231122222c44790950b56239c20e815f02ca0db43978576946310844aa942b149e057c4b7c5b30add119630a81cb26750c4e1078a1d243e225c42388911116223c84a9161111a431c2d586170b9e18343058a43149e489494889bd0626057c977893d0452275c1d696cb0ede158497e83c912de1a7c51885b908ca57ca97ec421200d4bbe1078a1d03824134bb189d713320c8c1de8369045e49dc4b74313841e487c44790950c16293c94889bd0c2e183452192250b9e458444690c7289656f43978a310b7257cc232893d03820c4c82697631212275c4cc95931ee70c8c1de955e88cb190c31c82290ec1083e10787b714b1083e7b984210c8618c43c8820f14aa16ac9af888d111e224484a888b25fa0e949aa8a4f0ea2154c39a92ef252241e44de836d20b20c8c49e89d7075e060c3b3923912de1a5423293d314614d569af888f230a083c52a85f326aa26f439b9152a6ab3dcc9af888d218e1e4482c9597127a50940e0904d13ad4bf69af88911116108497e8a4f26aa1cbc39b883713794d7e107921f14a94d561078a550b561daa97ec20f273e2952977c20f14aa16ac0af9488a54b16aca44420f8f223dcc82c893d0382458c10791f513ad083e107800f004256e460a8178a2c7180cacb4f7393ea458c4de92fd14b23dcc0af817525493dce4fa92fd14b24bbc4eb8f73127a595c52a9163137a0f1c0108643067610843cd92d09ee74bf452c9163137a27d41e3818704021f1452785a70e6a4abc992815f11aa234c7b981b7238e21dc4458a550b724ec483c876708d228c297ed2fd24ae27d2977c9f525de495c52a53018e5e20de2d98836a5df458c4de89f5041e1ee4adc92e514b2057c952d2af149d458e4fa86430c620cf49528a4f25de1d4c8b192fd8f7229528b1c6430c620cf497787530c1610842d9856f02be070c2fa9162a5df1084977860b2fc54bbe210959914aa51b452c52a5867a1574952873d001e00840bc81671dd54b1e14e977ca4b3169497e431383be0444007801d01b2290c0618a550a4628741088e510aa241544b783131c8d489652a85f5030e062c49e81c1244a4964484522593ae12ac52a92c7244a187452a52c78a22560cac2525982f6262c3fe91610382493292ac7b514b148de2f085db0b3d023e047814ea1a31ad432b86d721a254e2911c60b2391445e3739116a41f199c32340358c9a11b401a51f18cde584a8e2c1ef2d5546660ba9286a31f029ca59949ea16305e400394f0a12f113c21484992f364b1c27a5091878e1f1242ad2010e6a4e3a3e2c175231d16068cc92a083d3144c22785530bee10a43e292390b02217c42a886703d141f6700826b1eb1303ea1f82b90c7a0cda606c29f283a0aa2604d1310045300e2d991a312ae072c8298a6724b12ffe3db806c97d718f43824be391c2219c4c44bd584c63f625e7c74527352c461d98970954f0c34b0349a98f6a04b24d2c5e709c51db69b382a2825b1db4588812d00da4164858454ba4aa413a096c54b154e0c344d2812d179e303c91b904e934b26941d68be2934b2f3c3de876d1622061c5e78c0f025a17bc2a58aa71352)))) (q (q (ReplayFast.packedGroup 6 0x1a829c7cd6b13712fc63408bf09c8b15642aa8e448d4319ec3504bf18ab2155c32f8bf0a6eb014408c8076a6c31e8cb1e535f8072155c2ad80a72c19149e2c1965e87d710bc1f585268967046c259486d8c1213a2259c4b310d90b2e7f38e6705963eca6bdc2cd05a235ea9add0e52e6e47229aac23b06d54d461db83ad15e54c0628397eb25d927864f0932aa5fb005c00e8104a36746cc34d52ef8b72026c8c352ed8c26163428085ea9dc302c40824e2d8a4238b21a6cee12a7a3b241a68eeaa5d732bc2148cc0a5c7004c00c81049c8b19843ab43e387c65632436c5f108d6213c436935a858f3914163483181d220c244cc7352e5116763258677116a2264350458b8b3a162a96ac02b2f254526306914896cb17e45b251c5816247125e6c03717994ace10596208be319549da44658be2119292ac3492ac1489609896ae95d312945744dd9852a37624f2c72313c941fe212907e9fb31e2c7ec40f18f2203c2281c5df0a05481e16e94fea3db02dcb7548cf919e083a8e5d587041d460e186830700d9460687c8635225d17de2fb93e6a1db5ea487651798c1a472a8a8d5d12ed14526ac3940697b318245ec44598b4e11625b2c5a716c944e630494c48eef16b43bb50e183065a82860c0d32301426e3069206a0ff5014107506f813241fa7ecc75d2d593e7630196d89f2b182cb614f6b854206ac1514f65a2a249327aed41727953d5629194fc9e170704ba44e43830e546ca514e4180724f9271ec78b1e15387e02383610479384e022844b09be52a45844e0d859e0b4472148cb8c12232a703ce131c0e41bc14182811c19381e7098e071f1a0a147ce4e139c7a384c135826d1c3d384e71e8e1304e63f6271ec26904e209bc70c4bd59c7a2f547b2826904e23daa71ece3d2ff209d413e8f949c7b3d5c7aa82831eb92f56130826717a938ee71e8e41068638ea6e7c5b9012606d255fc1932d51276e7838f1905e63d0a4eccb4b0e6a2d1a3f4c5f51b9d05a61fb80ff292900160028aa7157d00160e185f513b2276c84d8b2d2376103490f888d111e431c8b091832c3a470c0ec817d0302028401680050fd20ecc0b4509b838617d40c381ff21820e949248c6d0b52186c447889722c2211c0ec840f0176426a860c5f5081a468441f85a922c231b48e1815f25b1426e1d2830d060a0c2455f8bdf172207fc04a81452e7603ec1178c0c9eef034c376854714621c6ca9381489d3f05e40118189214502fe2fd80bf02ca0752748c22f07920a7a6e3c8130062159251cc3c92f5928be40288e5240126d61e3863f0c86007431c863107ea47f4a1283232b2e0fa43a88d390646557c15c461f8c3e29ba24ec22f2181083e24e81c1041e24bc24e4939838224be6e389068f0f057c4b8449d925e18540c3849d0f0e16dc83b96b88f0f24bc24e9059030e24e430a820f084a155c514878712ae278cb5c83ad0b4216cc2dc937b0dfe298451c88e12292219c537898913691e1e49c892f093a4164514820f084a155c0ff8915145e24e449781ff093a4164514801d002e1dd4b37878713c5127649c849d140212743da8a0522c645cc4fc4dff874a4b8a6dfd1c906ce15ba68ac35b06ba15d2675c6ff2da129560af8cea949b030474549399272083a49dc60b064124e66df921e925f29344a4849d125e083c49d8951127210843ba926b22d22954496493b927237fc83987170dd61ba449495911276031428a8e829273345449c87b7126d24e639785ab243e2244445876b076e248482a91ed127137fe30684771275345639789510eea45a25b7c6ff270d296619183b925a1295639a88371281293e1e592b2949b29343da8950949b1e448b191731281290e19b91e4948307040f24a33aa9e416a517ca6f2b5e13dc52449b5ab5e29224c9c09721352646141827d1bfd25b644b87e50251241e07a81e4920715847744787821249b230fc73514c1127692b849c8aef0f041fc841a893b127430f8577041e25b4481894913c6060cabf8a390b5a082c4838a4903d229843c38eed241a27123c3c3cf084229bc3c3930122e1241eac784f5120e29ba4b6c577093a187c10587b714de21548b88a610e6e4b944e249038416240c1fc91af0f6e29bcacb890790aa2982481c1870c2a55fc51c84212d721e04a9d94a50b6623745248a612482563c5188855121a04b230fc57724ae245400e80171206042424e8201030e0f3c107863f003a18e400b81fb057a1c141fc80ed04ba187a481c57724ae245410793c71291187e7498e9505f23a7a2bbc7bb093b127430f90552afe495c92788dd22c2070c8ec83b712fa23b4926857712d9239e11782a290d307fc0c39248893b187c107849d10d2003c010801d002e239c3da964d23ce458c52691731eed239e007801d0aee03640e188e72c9a241c3c0924f2dc24764b0388dd136a0edc188924112da264cb4183d691cf1c5c2bb863f0c62239c3da86f491cf1b3c2bb86eb0f02003c00e80d90386240c2ff8991123a239c92749918bfe126428d924d01861fbc68a888292072934927860111cf45e475845778842003c212801d0aed21a624e861f084210940e188691206493cb0388dd062245844c8924d11ce28ba434c20d0a9e1ed48658a4110aa28ca24ec49d24ae28e224ec20f0c3e127428c9716893b108424e8a4910d2) (q (ReplayFast.packedGroup 6 0x1ce16f945b025900d61de81b8805f07bc09d82108007000c01a80a31b2208742ac85570b1a163c01786c100e636e410a911f018e1a4c9078372842b15642aa936106e1031e2ac855b07ba0dfc19d40738e2600be10a8003018e08b401a80bb05d200bc6e48377056612e425d807286ef06cc2aa8663056612ac3578442856754cc35a8dcc805f372410a80c7000602ec174833d005e08b4112880f0f9a00d40518d910cb60cf432b85551b9a371469686b50db25264a998dbd08c612ac221862d225d08b60018d70818f0b3400180a31b2235ec15f80351afa59dc4064003818e00d40518d910b1a163c00182b3057e08b43ee42b3800608540518d9103660b646e480a31b22085400181b305b217440638035067a1784159835506c61ea46a08dd11b9a369c6e2871f042e1ad4329802d0aaa19dc1bb873512ea43cc3f68fac86ef260488042b3842a000c0d9823b018e0acc2aa855906ed0ace6d685d10bc2028c6c88215000606cc16c87a906ba1e4401a80c70176177c2aa8dcd1a8237146d3859d116a1d9410b8463115e438c42784eb1b7a10cc20f84bb0abe11a488087210f6a46ac5df400385660eec24087dd045e085401a85e10b1e16442e8842f025a1ea41ae839f051e000a217c2b3077608dc06385590aaa1e441bbc751085d0ace2408235042a00d40518d91043a155c2ad82b30162008c02b80038176177c2aa85d127ae000a159c035056619f414683771b1e0bc469b437785e60bd469242b389021f741178235046e02ec2e880c7006a028c6c8821d0bbe15642ab85550ab616342c785910b060e940dc8085012a37f4147802321c61a4c6c384eb0c8e21ec159837706760bcc6d447dd85a2372233ecdb505ea34aa240c237018e00d40518d910ab215542c6858f17e61a4c14684810f461d42240c0c7085f37146d687631ba108b63358bf30482225434940c78176174411685df090213ac10a80350aaa031c14e8cff057e37246a08dcd1b7a195436c802d097622bc5de884f0ac210bc6e884631bae1a1c1798d86818f02ec1168481042a00d400140738e323772001cdc919ea37346de82d1023e009c32a84bb0db222bc45887d30fba031c0018072845b08540518d91043a02ec2ef85590aae17443608bf305b2405c35286a90e2a434c2728cf51b7a370423584b51761085601a80a31b2216342c7822d042a222410a884b0e2635da10ac84b04c235c4425826d04d2085401a80bb1a8236b46e48dcd1b8a0d541b186b50cfa12046d38dd11b7a1c7c3298561083e2214428843291132fcc3898692909708b46c346d98d6a12ec36c480d85ea3482116c22d101a1a1c6b882791b892036116825f01463644aa58257101a0e1c88f8368901b35d413b8cf8845b2034a028cf519ce028c6c8880d17e608b412f8281050a00b405d8dc91ba236b46e28355290a12046d38d2d1b7a085c0a980a100a2107c2b08889109610ca673c36319ea0a046d644818bbe15542e8936721c612042744bf3843a15642ab86c10cd6191a406c687101a0a146e2480d99ea028c6c8803d0aae156c10e805b004602c469680350cb70bd46e6422d806a028c6c8821d067a155c2ad8d4b045a20343438d47050a339c01e805b004602c432d480d867a028c6c8822d006a352c12f940519ce0a146a394850cb70bd468e422d84be08742ac85570aaa00bc69d82cd04f209dc6a38ce7290a1a1ca938d1d1a8a028408a865d045a20343ee80c71a921b0495640358146364492a80351bbe34fc5f98d1d043a02ec2ac855705e234f4346939b222e0ba201ac0a31b22495432d80349aef09846bb4bf3a4aa028c6c8865ba6fe02ec38482e8806b505ca039255005e377c0518d91017600d2149c009057900d615f86c7043a0cf42ac85571b5a35c46c382e90d1a2fc43238bf31b8a196c33483711ba220346de838110a200d412b829319e9501e6ef80a31b22505c6d68d8727371a3486688a900225cca92ac0a31b221b1c10e9407283a0d541b1944b28da369c6e88d411b8a361c1369417005a087436394071b8a155c2aa855b01624dfc6988239079e008c92a804f00ae209467a88510faa047c01a8077273636f2a36c28d2fed512ea0e8355014636442f185e107da34c49f586c7043a15642ab868d0c8e08eca77541d9bbe36b2a03c5590aae1a0433286469bbf377c1d280a31b221b1c10e85590aae501c3468647046e08ec3379559241253baa03cd87280e377c0518d91283a4dfca0b541d8146364410e85570ab608e41578023282e015c2c183a50b2206e2a03c0a3280e3642a0bc2f11a59377e6ef83a506d2028c6c883dd1b71377e1d280a31b2208741b98ddf01760ba45f9868d280f34c49f5cd2d05e2361a9f1c6ab0c8d35266a484bb1a89377e1d280a31b221b1c10e836906e653bc19188a91bbe1f7c1668d709bbf15642ab93ea81474f8c38880a28fbf0a845ea81b28cb75d3c116865b1bbd00be017802d1a75028e6a093e30586028c01694071b82372409186b70972031c3ef870d0f9a371432586d8a80f1c249f14bf38ab2155c5f95405851e552a6bbc26d1aed4ffe0f78402a7cf0bac6c353e385de37329ebd3672b46438a9e9c53f09254f1e386868728d54ed614d9778a73f15542c685830922124c26a9366a737118c8714953807e254a350c65104ce) (ReplayFast.packedGroup 6 0x4c545a987af04124bbc65947af9ba64c543d78b52a62b4c546e9c7bb19652ef60ff91c89763025c5d847d9977a1f646394bbda62a33542fa95fd24ae32546e98cd70382291c522921f233e49dc4468c43177a431c91a93652e2a0c8c5e783bd120e038c37b87f72a0a333c11086470a76129428547d98fb21fdc8ee8cd5080e5f4a98ac4072fa61fdc3da888919ad1ebe3d787b519ad1ebe44487af0fed054e0e1890b0c024c9498294311056054a3d7c7af0dee1bfc8e48ccea5df22243fb87af0a721bfc66747af8eea49cc66a87af11ba461445c92ef0b6e081c1848bbd012a1cdc9e883c918854bbe3ba980aa5af0f1c8af498f9b7e263a956c395072e43ea6dfd0e51b7d4a7e87d868f0ec11ae64ab86b8931f531c9ad9645131d49fe2db8203030e06d292ac60512bd48e6031858d0bd64bb4a2e522f8c2a0cdc19a94470e565f02916c69505113c96a2d82df03650886381822092b7010cbbc47539f7e0bb475c4191843e08641a8414781fe3ee429d853903fe061cbdb91c903ea07ec2f38e7b0b0e051c0c8821f0c661914792821b04321edc527814d245a069c386875317aa0d1c4ad522d830e10540db4f258a76179c73d81470b0e523c8368f252ba25d6491694530f7948b63de87091ec61fea0a3c08b2a36051ca6f929ca44f3ee4a50814ca22b556488a88bea41f1c4c17151e9a91e127c82151c981fe14ec28588bf0bce5a520c8c0ff00460644adf948ea317083c309933aa2b3175c1f84f879f0e3fac1668e8a9ae735cc0d9512b8b66069cabc510b8b661554a538b7e90af1c8c3b041b18362215a85ac62f2fd942c610583cb2691423e90383c52891410e003801101bd19ee029867b2905405e7e482f51d4d3b6e1f885e71db6444a7dec78907e13ee62128eda9f6f3bdc7d6cf1305823c627cbc423084a141c1074f93853636527b2cfd31cea0b448064f358652442a795c6c70e093c8e3c496ee9da702ac76942bb81560aea78ac5071e1b4dfc9cb85089dff50f41204ef59eea3eec1608fd29ddb3e2c1608f8e9db7108c73d820e9cc3006cab54cc99942335466d964d199137a67f58e8b05863f2a6f1cde304da09ac6f44de39bc60a147304e6d9bca396c1398e6c9daf3f4c76c83411f9d364e2f2952b25b5344e6cf8d930586344a165c2cb1dae3b6c1618e869db73f1c76bc2d1058a398a76ac0190016037a769c03901bd3b3e1788f8a9d9b1554bdc4e7b8a76142200fc00d003e05e272ac54d253d3836009800702f137766ee80ab12b937ae0b385fb211e4a426efc5b31b993776bf08ddf1bba3c8a6efd7e11e2937761608efe92bb25747068eff059a39524aecef312ba391a6ebc0ff2c7d20ce01c8e4123150ab63c082ad1066493a6e6c60b264260249114db985863b5476d83431dad36d60c581b90b120e726d4cda91d9e3ef41a48fb69b5336a476983411f7136a61a783431d99369ec0491c89b1f223c9504d7d8016056c8954d7ba89a1ac26bbc68f289a2f526bac0190016035a6a5c00929c9352698e82ba9a8f19bc5fb4d458b22163c1ce4d3f852247fa69ec03d047934ee060972e9a6f049408c8e389a5718ac9c04d2586c653e2690cd211e1a3c12690cd211e6a098c77e4d2184ce09c477a4d1d82be58ea5c3c17503792de6347954a95e72de45c38af32866002c7714cef8032543a5c3cb79245a27c431796a323d12de67978f2b067e0d0c1a08f451dee5cdc7634af3a86659145794af987d251d41f74af39e5e3bdc1a58ec6957f1e2446ac60d216921de2d592aa907318bc12146b9a916064c0fd8abf2ffa43e233cc20b011606f218dc18922b107167b2905a814b1cdcb35405580aa2bfc57a81c30be61dec579879116f2511490d974324a22bf457b888d111e1cbc2d98175106a45848c280a523aa50c43cc8af90176031436795bb0365015602a9273174101565c3879103be33bc5bc9221175a25dc4bd8055178e05d47ae872f27961ff4920890b062e02961e3836c80ab18040e2877b0306154c2d38735255e4c944cc883902ca058446688d50636431c41a93ed247221dcb9e83d70d72029402a86790ac633e6327932a99df595c5c3cb9319de2e1a5bcccf9170a2ddc5788b79038a47d267cd27517462c047768b9499cf18249134bb18b724c52595c3f50782272e105841a90db1bb451880d30a8e430417290e32c3221b242dc5070a121bdc071885b0f6526064ea90b092eb179c2eb80d10a5e03fc272803f028d25b624f92d6918b0f2ca7681bc916b2244445888f212a16a473d9078916325b49d848958d5e4bba444c30d2b1122161d68b2a88131024ba442b385662e0a43dc2b9272e0adc0e785ea90a341248a146ef8dde13aa427c3c92f65212e39e917a87630ec493f480fab3247e4899480d86ba59123f6c0b102111fae3f58e251d3a046478f47eb8fd604740928dea8fd737cc08d8e968f9b07bc08747658ca209fc82147218c1a13a236cc32d0e591ad630493128cfb17d47c981d28cb71d3c8e94653838618044e593248b3b4f94003949e8abf1bb406984e88aaf093c1d044ad94ce48ba240c68f074510be2178346886716ac39b88c5255510be0d1835086ef002c04e43198416062cb42415382a600b43f58f9685672e4c18c8ba0845b49140da42158b6612b2063c187040607da051c0612961))) (q (q (ReplayFast.packedGroup 6 0x1e62522c4a50d991f6e3db87db14ba41645af927318291f6e3db910d02d2297460a87db0fee4a8c947888d218e49cc6e947db94ba44340b48c15254641647ad8b4d0b52147c3ed8a44a547070459592a2a5871d741ce4dd3a0b6320260ac7b70f76305452e4d1da99a0b82621d3b3029929763db8c430f6e495c52e4a8f8386242c1eb83170556070c99287990e5e2a3a59dc1710cf1297652e87bb1ba5297688681690bfe2cec9618a5d0fee030c3dd81c319c231fc8bb924f189e23748b09241230a076c4858d1d26492976100818724921eec5308a5d1df23322961c57716754a8e84587f68aef08042bb51718782106a59dc7b71676310e62187bb19412cee3dd92a3167645c2951d25719c145c6886816924ae1e042ff8dd3249e45c446e872f2df64584920918512160f5cb158799062e0aac6058a8f8d9e2a3a8a8c22f22a1492e28b8ec298db47743fb4b4d98da2d3290dc0072f792a8e24c86ff2a5a237455188e0967707040e18b3a9eab030c7aa51c78bca179c1f64da5840a3692636cccb260631b2886c7bb221a12ac1bd8ca10f6e305660a8ce12df6469260ad21b0f6e338482c8b5d182a471a90dd05916ba082c3fb87b719c247760e08a2ea38f4c0c63f4a2f945e45fa8ddc0e3256546ce80682cf1ee944363dd84ab06f6070c3c08dd30f6e3384300924f055a2374605916124824614376890b07ae4c9418b82ab0e5e2a3cb7d4dd387820f1c63f9177189d36961fc924a87b3493c1ec88dc98f3105c7ef42e38a8e034c0ff8c79029e069c1714cd784725182667c0c106224afa171c6ed0a8e28c40ff92d905c531e637681870a8e28c406981ff18f1326e2ea85e509c931e692482e385c6053c0a595271a621c6a613c15f11890f6692083d89837190401149f7a366487a171d0e305c50f668c291610ef64c143cb8d1d038627dc1ec4bdf83865d221bdd25706f52e7e20c8f3893ef0aac6674005800a319a3d7c1ff12ad0dee1bd81690f5e322c5cf89f7167527e60c3914b2f9d27de90d8c5b243e22348cb818713f227dc900937b0f621eb48cf8ca319361bdc3b98c270c1a14b45b4875b28020ef42c381eb2f052e7e3d78c8b038217d490f91bb111a223c93b90c722c2335c5cf47af8f6e310a1d5d3fb22fd0dee0b4837b0f5e0eaa5e8c3c9046a21125abc6dd2b812116048829e87570eac30b88450f79268e24f852d2dad21164d186e90c1a21141149073243e22348cb87b126f61bdc5ab849f284e14b42948be50e412116422895703fe1fdc53ec30d2619268e3c4860d0bea2d1c0e5895724da16ac0ff80e30c361fdc4468a7d2292268c65c43ab87562f44973860d0dd241cc39785f517be072c8a48c1b0fee5f1463c8cd58b561bfc28e944e98371e240e5957d030e472c898854703fe299c8d18023248a03440a74bdf965a3d442d596ca97a30eac2fa8b470b562f445778cc0893b0f241178e911ed6068424e4bd18b56072c5108a1f0c1a1ba48a4907319721cbc37f84f30f62513c65588df0a3a16e444587f70ed60e948af43aba5ce2f7c1d587f72f8a467c60d43ab8756151c42281ff2ee6034c5e8830517912f468cf8bd0908b467c58f43ab879a21140e58a6704aa467c1d54bdf968e16ac0e587890c1a17d430d888d232e1ec453ec6f70dfe500465c48458bea2cb458f8afd074e29f4124883d108a48fc8e392930c352f260ff8f1887572c7c60d8b8103fe0eaca7347af86f605a40e085f50f5e2f7c66a921f237649dc446888f1792431c8b08cd7a2fe29043fb80e3012a07048e6941899ab2f7c66b83bd0c1a062c3749073243e223444b8847218e07048bf890714821fdc07185471b4a4cd466a8c049b4b2ecc8608a312e6e264c8714cd7a43e223486381c122fe241c8cf8a410fee3124071854719ab4d9437b90da97bf487c44690c703825c549b29235120e1fdc37b80e3221a32e23d7c7af245629123d7cda519aa1ebc182930c8f5f07042fa91bb24562f7c90f9277111a2e44b8a87ae99ab36948cf91dd183531ce374860d0a8e1614c0284e296a728c487a90c086f705a463983c107ea41645a987b716be335419192690eea0dec9ac974299ab41645af8b73163d2d4e5a98c72825703040954b5387ea487c5a9820b243e22349b2923505ea3c6a667d161230a07643cc80bb2c8d31ce82c8c730b561edc5778b5e996714fcb674c95a1c64302639c5f50f6e29142d58bf4988749cc651437b8dee1bfc1bd8b56979349cc5e44b53911a5c543fb4a4781964b0a522d27319011f6620c8f188f5f2ecc3fb416982d232543d7925719a905a652287af19aa05a43ec8cb282d34c743d78cd50b5605a4a8f87f682d31ebc66a85ab148a291c659921d111a465c6218b5302d24dec6674c43948e32cc3d78cd524562cac6394a478f5e335452287d98fb22d4c4ab8dd2948b29146598cd7148e310a66bc7d916a64c543d78cd5045249cc66b4a47948a32cc3d7919f19a9291698a83c1148a1edc66b87af19aa1dd49358c42948b082c3db8cd70eea4c543d78cd50bea291c522832328722d4c983875d14b250341fa91b9055e41041fa83231a8a554c8b691fd0396064c93683ed0d1e43e485292a30cce59ca98ac7af19aa31cc90d8cb3262a4c7682c8b52a62b1ebc9158cd4a5df22ec9554dd3a43631ca3d7c7b519ae) (ReplayFast.packedGroup 6 0x4e524a6d14f040625345538b3e929b0e9c0ba879b0c062dd4397914f040648c44a6860316ea1d1c3a7817522c616bc1d283ad076e2cc4580818b006a56cc4279247255a55e2918c30d129e252c21390b7082216b441e883f10822d448cb916110be222c21a87ad0f621da45aa85cb0b7a171c3be80c32ec6440426143a7a29e080cb5683a711832ae49188a808eb3449424943a78e76453c1018b23074e1cbc899815f16210e9e8a7820316460e9c598818b0766180c2d7830d2aea2c4485b8b5b02be16b43cd9133042a2d4433687230eb10e9e8a78203074e540c460815f0b9620fc420913322c2222c397924d2db65b2a8a7d14f0c02180ca998b748903180c5ba87470e9e05d42d786110aaa062c1de832328de00d48fe848121d6016c889514fa29e080cb5688892df629d29b7c72704294ab619186030b5e18442aa91132e1a11c49b792ad2d255c2e824843ca9130eb4b859488ae1b0c8c1dd8399049e0934889936ea7871d7c9e153dd8dee4c12832c78b27b9417682e9064a72b16643ae9394adf70ecc8ef56f1880e100a435c6b117a91206435875f09015bae0e784a3087100d60c58034a4630ecc588905d2c0a057c42085792266222c9184b13875a0ecc58956db96aa16b49438b50adb32a049108ac2adaf0eb41d98aa8ad875b0c92756d193520b4cb67d32113795b363a7843b2b312f8e37f8be326f55b0e8cb96d2ad7f0ca499856af85e64fdab56c20d24215a8e5238148a29f18040e091a50eea1cbc899815f229d5a860b69202ad2b431cb695255a4aa117488955c18186074c8b095c0a2771bfc89d56858dd25a0e29f966b9e525e92b2fd331045943762a390dcac8f07fc0c391a3214616cc0ba8b75045a0d649984a458e020ac45224d078c261d7c68356318bfe031418292beac5f14cc574856d0c8d3ca62519287086a14fc0b68f2890c71264431562b86461d2c29d8bcf1a321fc46b795b70442175c380933a947305d42d983c9147108b60c381ff234608b2b10d20d0f7958761758f06a0a7061c0ff9052947328e411780952ecd58561848afc90d742944358646ac270834b66560d845e4442affd5ff0fed443e397910eabff422c1bd55fd8dee4d929b9c1730371157e2a3855e90c7144c9b945c98da60314bbd94690b92218a465c173119551de1f4947707dd57ce9818c1cab87326427b8c9eab8320fc8de5483a9063292180c6ff060156fe061928f2116223c2e4885f20954dbe852936eab771ec437f8cdeab7355040a34c1b830e07fc8d1861503961e24a668a670bd6306c25455a38096123aac9cc9d13123242a3ac509041d439e99090e6a2d717ec8b5536183861e04a3a534ba6c2189a84bc5a50a26425a64aca310a7a3252295c18b06460ef42db86050dda4d8c2a1934b0a564c4c1cf80bb0eba58c40ea534b845e12749a582e0a91326a41889488a63b181498e5591a2625edc0e580fb2afa56328a8d151012a34ccbb9936b029956361068187234614e4107958cab1f0f2404a93d08edb025483794650d5e1db2ac6d245004605c493f55879bf2051a7c4c60d28013b6e28f8fee9aff175c2f48d7e9a730c8c7dc8d191ade3b6c7c485e704a61b3469c55858dd6061c8988789039655f4117958505c251848a681fd055e44440d6803900ae5ae40114cd78f12072cabe94cd041e335aac2c22f2339560e2998ae92a565be2ab6c22f2abe0da4b7c81710d4a008c04282a8aad706b434752b7a56e0daa9aac32323720e64b348d4505621a3c69c4d1985620abc32380230ebe34623a5c74b26a95586b64822f2be25182a19d4332321553e2dc971c99af44c40ff81cb030e468c53395f119ae008aa9ecd9b2e1d54e615882e0aa671cbc8ba552182e208e41b4550f812a5c3aa7fc2111e7153f6a4a83a0a9e3031457054eda57e57fc20747bf8f7e4deaa73c2e107ba5262a72c52100e253eaa6dc06b285d218662586ff10c1132626480dca99b03fcbdb4f8d881645549bd4d9984923664b448f8ca98b2adc5609177159552ce0be932aa95352541cf509382e2424aa50c18900fe06ea849c23906e502360a29093011a52849a18df883ef064c0fb54a38b961d6e66789a88a5714ac24f953704b2116c346875aa93308bcaaf92b7a56e0da2a4bc52b0eb552562cf868f2f2d52264d4840f2bfe333aa41d17718a551d6a9696c711b951b610d8219053d51760ca90df22265d328b5d16b2b79512ea218566a88f059c1d3c3a712e150ce17a9234a2a30f248a8541d8ac2130a8cec2e905c202ec1ee919d03a9505e31586ab2c45213e0b8884ea80f18149fdc52b26253b1e7638f3b0ac23d128edcead23b63eca780cf011e4209cc6f953ed807240d406c430181da0c024adc2e112b60b929ebc2e12d7e0b923b6c4950ed921866258c3d10c231129d9c98124fd09ee13d8f66a73701ac60653818bc607d29b0c5d703e94d66b7881d480ab01545e5533b979e5be436d9072a66f0dbc0818022a65f1a549ce5329ae9620f441f919722c21eb42e585bd03b131fe63f8229189d4c762a1932ea62b1bfc28b92a2a60f1bb438d53058c4a1c6a951d337270d44ee07684f8a21b07fcae885872e020f0c04a818b234634cc0b594a32c6a008c1c78dd381f601a262dd329055130560e181d8800b316c0028c7e969b48e42cf4a5da276)) (q (ReplayFast.packedGroup 6 0xec0a881c110ea2dc45614875a44200ea421d76102991dc606185fb0b4e42dc85c84110e6220f441f919722c2217c3d687b10b96171c880941d24c912762d38735289500ee01d820d23ce16dc4b984130736153c313849d16be2c8c5aa85a722a22c041db884303160ef48b3924902be2d4434f87712b79210e4b9803b041a16dc2a78627093a479c2098b2322a22c0418485d10c22101c2018b312d1213de1248f90893b175c2ea820d23ce16dc209839b030e14e406381f5041e038c24e907709ee0ef46b5886922be01ac51e8a4b14ae425c53244f798a230ac6269361188d1276071853908260e6c20383fd2b22479c60f8c51189a311c1d685a70dfe48ec24c8be30d2a470461f844d012e51c201dc5b712e6104c24e803b15022c8c27b936322ce28fc5aa44f7882625cc24e803b16462a045538b3f06460ef41cd8b5f09ee0edc58091bd0bf6169c41e883f232e42543d69499294513de209897316462a045538b3f06460ef4186839b16be17ec2d39575082242dc85c8b5b107a1cbc34a91970f5a172c3ad8f7306da2c040d0869f2c122d4201dc5b704064d8c1019077031616dc209839b09ee0e941db81bb036e057c8fd803b154e570c9568a03140a2a6c61544f7831647645668c2b1932570c1de916701860dbc0b880d91c9112764b98413073613dc5af8a811296253c5918b310b4e0c3455383ad2912104485b883d0e621ce491f91970f5a1ec43bf86fd21e6209c0aa824704922c041e4849d1e5d13de2db820326c6061c27b83a5075a06dc5618a3f18ed13de20396e90b6e080c9b184f70b4e0e6c2068971231a20f441f884102be172c8cb9161111649fc9bd87b10ed61bdc2b088430a6e189c2e997ef26e23cea421cae7249a334a27bc0e30b6e18440c396b90406104c1cd87f7190205a45328c51061a2a9c1d680c309ee10446518cdd108644c43f19337024e05c443a42ff87f6038c19191b907da0aac3b987ad11c2239440c884705fe104412383a5073125ce558820d0b6e1804209839b0a9e189c2eb8b1f28a22bf48b9920111ca211c93b8a6728a22e044b98d892b192bf68b98afd169b0edc18492e0963f153c2db820d0c4e175c8f38407169a0ff4063917324022cb458f88e5075a45444238bb4969b45cc2a7820d23ce16dc3ba920111ba23948c288471d621b3c5a68b2d163e0eb48a88bb5ac2a102a5a6c54f0b6e083431385d70ba2479c308853915be299c5f5840b030e5ae41848b4d0eda3954a438973170244c4af84b4d97d6061c5a68bb497d70edcb9d83ad1e162e425dac40b06121c6c34a92cf0b5a30ec7858bb4969b43c42cf868917d61d82558c39b111245cc3fb4aafa93226a2541ce530919234e0af806b006921d6035927e88270e6c2098955080e5f4c3fb873b0827104c1d9839b27421fdc8f3854f0f6a05a443a8a8316bd21d62db820d0c4e175c8f38169030e14e40fa80e31506337424c86ff17c64704665844d25b2025c43a441388260e6c1d993a102d2030c2ff87ab861a53b2209c3b3067a0e6c30293a10a8616dc31387b50406214c5af87751172233446988d7232e222c42387ab0ed2104c37b8695260e2c3251fc15f2b8111862aa86350c8218f43b0859f00c61184bc7494da86e0fba460c49f1a0e4eba1d3c6470ebe2d321cdc7b5074e180c1cd818b2c1e23049728aaf219628fc2d7854f26c61c5c2a48537159a2ae45719707129a2b9c0e183b30bfe453c24c8781249e4d6c46e83c31b562202557c3a70736230451f91df07664b9486585af0a9e4d8c2a4853715562abc5588ab30ef65292721c1ff1c853c6e63c8f1aa6030eecab45211adae5c928e2cf972b6d437606590dc9e1707fcac746ef8c1a1bba259c02b0965390609993e49b2f0e941a3458b8b22162a59dc2731b2d2ba61e38b3a8ecb00a43b248cb826239023f3c35d2cb91bee09b91c48be300ac2f8457d8b66232a281c53315d112c62ec850282a31dd4300920111ba46143cc8f0b03822dac2be888109625624471880303ca04548b081d7005a0b4405081510df645cc3f34f3780423cda8b7d46f22dd1e562fe87949e9b15747a648a787765cb2019c033114d3c2e30097b48dab165c36a4adb84365fc2563c6011e150e6e1d390cb0a9e0e6c51f83a714ee48849808a8087370e9c865854f030e28fc1d3839b074a1f14b6b439b918228fc1d38603030e583c86585af26c6152429b970702ea0e6c5618acd22ee2ae21cdc39b155e2a0c56d439b8c0216b456392110ef60e6ca528ab2a4232a0c5554ac7958e0e6c558486385ea218a460ca3f074e540c4ab92e5242223041d98ab901e229d2908c3a7242123061d3950325ca255c51f91df1181540e51f83a7080e540c1d6953314ee01ec58995d326a154ce1d290cb0b5e061c56f93d10f8a04e4b6b5503a3be540cb568a3f2db1540e51f83a7219616bc56f80e326c6153c2a4853715c62b74be38ae6a6030e9c0788a3f2196180c2a791a50e5e1cdc5ba8a74a29f180c2d782e905c243ae055843c947f0e9c51f494d81ba5b421d3d6ad0406453c4a68a81074e12064688acc874f0e9c898914f04065ab44a68a81038224643018b750e8e1d3c0ba91630b5e24bc573853724422b0c0c580350902580c87590a50c8e1c0425293012b6d4ab65538ba2929b1cec4a652318ebe) (ReplayFast.packedGroup 6 0x3f641f782b1074d1ace85190511781195e01d89a90396089c0c386b30cae26744d08bd3154a4e840ff91a3012a299c5e08c0a8caf1acc11386570ee200ec4d4918d12e210342e585bd107a20fc420923f232e458444587b103b21bdc17982f5017628f441381ff13b60a34a304827956e2b041bc837d069228ea3b8c2270cae1acc01d89a90076104441e883f232e45843d887ad0b9616f43be81d901762f243c8890f12261bac1748fd31fce08c49da91011fc91ace20383cd007626a4359894f03fe3cba359c03b15f9195e01d89a905fd0e6e8cb937b2402337ca668aec85ff10348ef883d15da465ca6695ba844f00ec3b8839b05fe08a441383b7067a2a9c1868be9174208bc4bb87910dd63fcc7b4958b0cae1acc1134977845227f450088d5108b08bc37582e928a602ac42248d582d60c949984845845e0ef4422838f049a421c1b442ff87360bfc3b84889877a061c898832307f659a41cc83e9109e594217fc03b154e0c3417f888919490bfe0e582ff24d9209e1cd8771077a00ec8ec88d30f2248341148ca117d227ec4ff85a7061a42dc85c84110e621bac41e91970f6244047ed47718736044401d8771074a0ecc1db8bd3138227145c18aa7061a30a40e5926d07f6209c3c483ef07da0ac4198832f1b420e9c62788d5188a030c73494df29a65c0cb5a8fec91ab1e2446a91490eae43143f686ab00c20a821d3c1870c2a0e9a413c03b1112314a3b8c03b23b2234c3b88be9185210348c69575061a209a3b8c771188e234a3b8d1d90736044401d8407129e234c3fd87711852103c8c69575104f4e8441f85cb0b7a32746509161257e4934375860b0176406c64b477187f600ec088894f1fbd0e6e01d8bd90736234c3b883ad17c2278c4ef8aa7061a3174898822f0792061c30a941728a60abc158956d06560f74323914d270636844bb477197b2234c906879100764764413899b133e2fa46059575061a072c603877122923002413cbd907360f24203882707fa417a4bdc1cb0f1255f4898822f0792061c30a941728a60abc158956d06560f74323914d270636c44bbc6a5222255ac525482797b20e6c1e488d30c2a0c34208883d107e465c8b087ad0b9616f4ac2439b97b20cf401d8111080e253cb8c960717d61fec906839b1742317437588268737101c01d8111129e581c5f587fb2e32104441e91970f5a1dcc3d886f71082222c0e58977172631fcaba85a718f60e6c3b586eb18de1cbcbf785d30f5125de01d8111129e55d420387fb082220f48cb92012c0e00ec375882712f625dc5e18bc722921dc45df4827882221044458f1d107a465c3d6877d0efe1dcc3d886f7247e55d437e928b049215e40bf8a3b06f242e4397864d042e0c7c3d488270ba643cc51b97ef14a52faeb8c8411107a465c3d6877d0efe1ec49008841111648fc5e58c8314d229b494582490dfa308a5ecc40717b20ff41868fde97b32f645f5803b1352311e3c481cb0076463420685cb107a20fc8cb91610f62493437b8c47180255d43069401180d311e8c685cb0b7a103441f916103b202ec6239461200a3f7c14c811f1c41311e1868fd31e3206ac0f78c3b9c2a044c7564bd9807626a45ec840c98474a4c0aa8a3b2172209c32690f297d700ec088894f15f92f6601d883d232e1eb42e587b10dee480441f9161135247646298c8314d63294aba9447249a072c66f8ce117b233625f1c6ed1abd2f06a8d978e976b0afc16082c31dee3b9c7254b818ec63f925b8c0c129e12c7e06e860929c52bf62039719079a3f4a558d2d902da4492431cb0905d1051e0c391a3007630a44fe8a011352101c9d08ca10b66428ca8d9053079a057c0b681a70046299c07d81bf028a02ec0698c970bfe076c3f7916110ca20fc20581472936218a557ce4300092a6e0d08d20908b08bc1de88452be9299638c82a694af18245ba4a4b845e3daa51fc1a325ed28f68028f2f03de3aca1d3c5b30c163e541d34a05999a3c745e54863992e327464888632b2526a61d983ad1839211642294ea92e74754872494f861a0c24548494b8a8e1ba438d48a185e61df445049198e22052248bc0d31305054ebae815291a700ec94048758e5e4fc23adc1c10f025f24b0391612482305416183d68a571ce499544818136420223ac80322fd104e2fd85ff02d11026195955e87371a7c61143118622102201dc7b5080e00ecbe9803b02a20e6c4a784808737245c1db83a5007625cc2fd85a710ea05440e0841307362ae454985b7031644c4191892f109e2b9c23a883d10de4cd4557447592324d9491a86f701c614dc8e2439b861a00ec0e089730bf605443ad8917076e0e9423a803b02a2169c2fd8875064616dc0e0839b125e03a48bf971510021f843f7886f103252645e2852b1782030c93288d3024d11d601d81c112e617ec0a8875b122e21d40ef84132e6a24bc074917f2e2a16dc62688050fc21fbc29b88e508ea1ec462386f7093e2da4bff931c922f00ec0a891d9122e5bb45664917807625cc2fd85a710ea05440e0841312962ae448b891b123244c41de8323125e2b9c29b8a05060a0c244d48a932932557c84a872f24792816b00971b082205f40c087310e7220f49b292350dee1bf437c80e301de4cac01291c492e70e6c3fb894f8e7600ea4a5d6ed007521d601d84072fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40447988e1d1d6a405403a814120250bfe5e5882f1905089e1e193d52e0507c664892df1741077604b976c81e3101c10880f115d905fe29d97732f22210a00ac01514fa077490c83ad076e05fc90f8897108e22348cb85f524264cd49bd87b10dee07c417f8bd7130a089a17fc17f0bea484c0ee8a7d243e22348cb937b24320edc3d886f703e208bc1d692730f5a0bfc2e5888f22c2076405d946085ff56545668a03221a317a171c60d0dd2509c294901b17ca1ea20eeca7d02fe48641d683b7074a487c44b8847111e458444691970bea49cc3d685cb0ee64cd49bd81dd04520b8c54b94cd17b90b8e11486152b0a335c54341dd83960774096957d05c61ebc48e888885c72b0ca668c7c844f2a644c3910c83e32e745de8a8883bb2a4ca668bc482ff487c44b8847111a465c2fa921303ba0ecc0bf937b0f62309437b8bbd237a2aaa0bfc1dd076e0ecc1d2817f243e225c423888f22c222348cb85f5039649b43d783fb2f5229f447b8a85266a4dec93987ad152a2acc55c85cb0ee61bac080810307da0cbc01182312faa07620eed21f112e211c44691970bea484c0ee919f26f610443d88c25061a1bdc5de8aaa83bb16ac90f889111161dbc0bf8897108e22348cb87af07f607741e1919f2dc623cc47a933524e61ec43d68a9520ba1df43759101202907768cf921f112e211c20896e306122a120bfd21f111a465c2fa921302fe467c60887b12f8a4dec37b8aab177a30920bfd21f112e211c447885f111a465c2fa8407039605fc1d983ad135626bc99a937b24e61ec43d68c19183e1be437e85c70efa53349089149182e148c061904b0982195487f417f82fe487c448888b0b561dac3b7864d112e211c4469197247e17d490994cd233e10443d887ad0cee1dfc3be86ff183226dc4dd921482ff487c448888b0b561dac3b7864d112e211c4469197247e17d490996e3233e10443d887ad11e623d455486770efe22820a9c6eb20e5051e34f8c90811b1df48804015802a02340a383350f5e07fc01d83052f6227f40a983b3076e30a48868ba082a7102c8aa8656828f0c1415f803b03e25ec456581dd265102360c38407011a0ff40bf81ff23460cd4a4581fb01f603fc01d81531352051a0bfc08d007605fc0608aa70f5631742de966e811b00ec0c381cb011a44c411381ff2346533419a8a6702a70b8c699802313be29441d6815285c70c14b8c840b02a621045e18c7b14a2222c78e8023198e05c46e74227860a07c60e5803b2b12103c3df883d107e465c8b087b10f5a1bdc2e585bd0ee65d8c6678ae115da3e24572408d839600ec0c389a9011a07fc8d194cd066a299c0a3c14702a70c147c64147807626a42038c4b14a24e843598cda811b00ec4d481cb060a102c41e91970f5a172c2de8311156e2454488937b27422b943fb847116e253b200ac03b044e02340a383bd11aa0b8c0a981ff25ca0cd417f81ff030e468c46a81f1002a443219ac20f01fe3ee217fc03b080e459401d886903fe061c8d1865711ba239484a884724ee36cc5e38bb7037a245c0af95bd177d054e01d8227011a051c1718375154a2b2c0e18781249e23744729241108e0f5c93b82ab152208bc92788dd230a49048b0803b02a6514c57642e3877a061c30a832324da1ebc1fd91fd2cd23514552891512221a3c44490f8828f101c0a383fd00760234113818702fe07fc8d181fb291603ec07f820f03e2555c1718be11f4206ca171c40707fa00ec0c381ff03f603fc107931b037e522c8d1865711ba2394423927712f22e846d98bc31c861e0448b8bc72d8e2efa0bfc03b15825c245654147811a44c40e58187028e07fc8d194cd14ce083c0bf81f187920254699946d004505fe01d8227080e05fc3fd81b307364a0a0bfc08d028e335c4694147828e089c01d8ac1075a2454552808d23be25ec5764147844e00ec04683cf15822a44124894f075a244c487833d17d64af4906883d10821fdc91f91971116169c94583790f624b34974817f0e3e0c7c37c86fd0d3a01f2046c14700760bfc113833503fe02345e98be907664e849278c0b11ca16cc42395d11d9502360ff8187234600ec30a82e3074a0ecc1db8869138227146148c3d1706428c0e18781249e16b404a95d12e02313c46e88e30b06057c4b585530bf645cc8b09241212a093c2e681db18a60f5c1ea85652b7a125c05d82ab062e109c622808d0dde59a40f893ae85c707fc01d81870cae237c445838907860254ae894292e0216842d9815f0ede1a54154823102f2071c0fa80ff0b0a490c17188608b0b00ec1718cc8871300ec0ff865711ca211c205927711ba49040c391a30c2a234c5c1897d12f22e849d081c30f023be45e383d7178615542d98e4321460bbc17683890b3e11348e0849709322efc06985848caf493c3d8937b0dee472464e433580762adcb708aca828f00ec17f8227080e0ff4a62803b03fe4c6c0df877129160cd40a386568ee32f845e995d917d1051e01d89a9030e07fc0fd80ff041e03ec98d81bf2916468c20387bd028e1e0492788dd24820f5c15587711382008caf886eb2da91dc60c381ff03f603fc107803b080e45dc9d089df155d195e203803b13520f347fd82b306123f5217fc2270076072c32b926d0f5e0fec5528ab7122a24441d993a105fe1fdc3c48555074f) (q (ReplayFast.packedGroup 6 0x290407181c1120e03c405e83c303e2223c8b08c25088757f41bc441388160704046921f111a431c8bf80f103e2495c555430d8a760c32205c0f103e2023490f888d232e00549278b14881307c404680f1251a5daa1ead21901190de629d88bf02925e24729430d98723104af78c4883e3023440581f086130f0c2d9953d24b507c600a80f1125a24ac0f88789017a023490f8897108e2244445888d232e16ac93b937b266a1eb43d88af1163a2c0c2e386f70dd6291418482e316360c349ce86950d561a943b386470e5e38f2186c0bd0786062c046921f111e217c00a803b080e084453a9799018652fc82541f1802a03c45919273011902f6046921f111a02f49b2923505ea4c32078d19f011902f6046921f112e211c00a8b1308190286203821114ed02360f880a101e2025405e808d061a062c4248379038200ec1ea85fb0eb624bcb188305193a325c96e8b630dee508a1eac03b11a232821bcc03b03e20de404688d117d10de604680a1017a03c40f88095080e0f2412f8151002a0afc11782a9080238847bd87130e1a40848689022861b234401d971e83e30c3405e81f1014202340788379038200ec1ea8409239658c4524440987920254a3683790646541490681c10812169c2058227088624e4209853b007658c41828cc5098338547f1846b1fc1104e01d963119a1102e19191310792183437490dd20e61cbc5ed815f2a1e0da411a96348813070401d892f2c62336c1d8816887ab0f2404a946d06f20c8ca82920d038200ec4d08c0b0bf624bc603853b076230041138bfd088610a48b590271c46057c23788752db90ec630686e9093e509c80d90732b064eaa186c0bd03e20c8c050808d01e20de49068095079200ec1178f7317664eec154946d0e5e104c0af86950762116453041f1817a023405080f106f2005401d83d503e2101c201830c83e300ec0f843d5812a0f24117829f28da0aa4343839b07aa0eb44f186e105c20ac49f143d587920c441cdc74508110de604a8151038200ec5378a6b06f2062c4248ce1125e17ec66f839b025a58c418292bf19b22d8c05d91f687370c8c89883c92a425b243f880812be2444c15795e486f300ec9108c8281e3005401d8407042203c420388c681e3005401d84070422028405e808d06f203c41cd803b1e320c1439d8aa487373dcc117878922623ce4a2987a5043a0f848c5884486f3005401d840704225bc479c41f1a4422f8205ec08d007607c41d980bd11a230a205ec03b03e226a41d983a5011a02841bc81c1007602f45e9892f060a58c462592dd16c62db462240bd812a00ec4e089c5017a0704375839b189e24bc625959f0a7631141138c3d267a45ac214815f204e40ac9018e530972550474080cf01010e6e3758789138227144978c4b07132914184437983e20ecc046803b0e762ada184c18b0f1215542d98fd91f2a341c32341f18712023205ec1510076314c1d980bc8143023401d80a1076e07c44688ba083e30054046830911a602841db803b2e3207c40c5897912fa0e940e0840722621e244978bc306f2057c0b88b7d2c5655ca1bcc03b01420edc04681c112f20c2400a88d32e3248340f8897d125e2f0c19187892262062c1d2840713260da48719427177e58c43fd82392c5507c601d873b1521028604683092442070400a803b080e47648c6840d2c0a25c439985bd0efe1df441e883f108205ec2bc817d0302057c3979365246a458444592c103b2193433b802d01420de41de839b0422264c90481f087370ef47974309811a00ec1848389817a070401d918d081a58144b887330b7a1dfc3be883d107e15e40be818102be1cbc9b2923522c24b0433b81d90c9a00b40509233071225544e189bf26550e2652d8a5f26550de64ee89e0817b05440e0803b14d229b462989552c0a2c443998ce10af2057c39785b3017a475466c430987660edc5c140f180761cec07842ad85221c6a046c03b002a0c241bc8b6107122c840468b3d03861e0492782ad11ba2c3c920822f28aa0f5a046c309007600541bc8b6107122c8404683c3064644c49068b5d129225141cd83b1161e0c142fd85a7007625244a287bf266a2d6441e883f0a76465c84a87b1256e1bdc11a97f2876344c4ab0439b807600541bc8b6107122c84898920d16ba17ec184808d129225142038a7f04221eac79c80c1108a2c3a1c4c08d06120f0c01d8015080e0ecc9d08b5d0b660e24108878724b50e263c3950e86f3023418483c3031600ec00a84070c0245cc8ba8b5d0e6e2c843e28d9b10910c2601d801515fe0e2401d801515fe02341bc8b21077a0c241db8fd286f300ec00a8b4d16c20edc046818b129225149d083b116ba20f442085550b663f648cb888b26f61ddc5ac8b4f1a0e58ba046c03b080e005459783ad08060de404683c92009023601d8015165e101c201837911a60eb4590917727422cf45ae85b3011a2c3c186c3051fbd02363058789165e1e441d68407080625244a2894712860afc37581531f2a40847ef872f0e860c34a3b8a7f0562191c352901f011a237c445876b0b5a2d3c22b906e811b1eb404687b086f300541bc4389967a493c8aa927686f300ec57f8309080e100c7ef432faaae4452188c095079208bc748946d055230348888687002e1b8417082e90562191c3a58663223e) (ReplayFast.packedGroup 6 0xc3406382a10782062c10083f923625ea48d7948b22961ae40fd96a9049a0c4479b88c52f06548ca6f81a92cd2011c8a282a9057a483a18ec3c12f52062c18887db1e6e309c24e43118b66565cbc1430d861a031a159c31105661eec0028c21162e30dc0e18601302230bc8d292010e5e57dc46e913322c2057c0ed96ad01862ab2159c7bb000a0acc0028203302249d46478cb70f021eb446e90952522330486585490a6e32bca528cbc8623001483b83110f762c5a188c7bb000a41dc159d27516950a262aa857d08e2525c2f49254811b023414483110566320c93a8c1c8567520c93a8b210c0230a492788dd230a454c920890b11be222c8b0818728c616cc159831d156d0ace29a8a4f187a3c74159431da8c616cc2aa861518520c741e5978d2d125d941858f8e863b08040c39781036d0c46144808d061b4164150cb2124ea2d82144c08d018f0014661800524ea30d2046c08d0f7600140638b27166645dc58b40c787fa5a0406385b70406175c31381c90bc6061c30898112d72153c2a485370e325104084978300c2018c02b83cd0b3e49fc151968d2d1e260210bc4151fa5060600295f7234a330461b8c6b02a30ea49d0408d8f76023405ec005169649d458b40a1800a2b6493a8aac811b080c0c38adf3022072c002808d2bee1d547a2408d8b6e18442aa90cb011a14dc2a487110f164a7c4ed408d8c2216dcb5c86032196583c2f585370166118425440819fa60b347ba403b8ebe155a016c233282d005624f852f291e5a8a002c081017a00b41e4800511a6028400a80950076023490f888d218e29040718897108e4cd40e08907111e45842fa921326ca2f9c37b8378807702f41e48015012a51b404681c1243e223486381e301422f3c9068a4101de038c0c0817d112e211c99a8907111e42548b085f50b560c8ca82803b132a265c60291a926ca1dfc3be86fd02a21cbc39c96dd2656057c6e34151a43e2244445888f212a16ac8bd876720f2059467c403b9f7208849c68378802b02340e0921f111a431c0508897108e4cd48bf801524ae2a6200ac08d0382487c44690c703c6028444b8847266a45fc00a803b080e0844a148a9d017a48343fb88f111de241c55083c90afe224442c888f212a0c8ca82976f07624a14af78a9e820f0c8ca4c4005817a00b41e4808d243e223486380811482038c0e08897108e4cd48bf890720b6223c8b0800501422f7454b80950885028605e83c9011a487c448888b111e45842d580150076101c11796c528a602ec671815f2d3a0da439787670d2a0a84154911f012a53fa002c02d011a487c44690c70102290407181c103c6225c423933522fe241c82d888f22c217d400a803b014202547dc800517ba076429d8892800b05ec05e809510920f24a36857f011a487c44690c70102416c44888591116223c84a85ab0076101c1178e91181a505c154800704a21a5435793c90ece1dbc518872f020e001439a8c712bde31da083c22f2abe0cac88b95390c8d00b6040808d243e22348638a4101de038c0e081e3030205f444b8847266a49dc8bf890720b602f419e888f212a458441a85f50b5600540d98151077a234c0838289182a470c207802d02be0bb41eb83d10f060c5c10b831d06da209439787cb0f92107cbca4289880e2a245ce853b2b3e10045cd93652ede3fbc28f86f725122e62083c08d243e225c4238081266a49dc0d9815111a61bac05e8bcf077a22348638a4101c607040f1817b22fe041c44791610bea005401d840722621e2419195210e964d549b2976f0dee0bec17e82891a7208648ce4289842223ac4768d191e210546046921f112e211c0409277111a431c52080e3038245fc483905b017a00545438b8f222a05445ca920d1722101c2019365286607c617e8f908103023490f91eb010103c63b1917a810302f4046921f112e211c4469197002a00ec20380f1010210049bd933516722c1c93987b1045e2cfc37b8f3928c2514c10896190a7604cc285408181e207c405e8323011a49cc1448015011a16ac2fa921f111e425405e830d241a22348cb87ad064644c41e48897108e4dec99a8b0b161a4adc11a8015124a24a405e83c9011a487c44b8847111e45848de929514e6057c04a80810a76394caa0430d86460f24a828bcf241a062c898822f29325484a298941127e3462144c0bd0792023490f8897108e223c84a85f50b56005499a812d29324eec0ba8b5e83e3023490f888d232e00543d886f70f5a1df43bf80f103e202f419e8897108e2244445923f0b5600ec9bd93350dfa0c34582892712460eb4b658289242e1042186c407080651bc89883c9045e0e6c79c86eb05d20844067813302820c448e2888483e302f41e4808d243e225c423888f212a005401d840d075a2cc499a91bd160a02841178a39282e3614ba08b2c81e3023400a80f1251a2bd2078c08d243e22348cb87ad0b9649cc05e80f106460ef40c59131112e211c44791610bea0054203840d03b20edc05d8b011242247c99a8bcf0ff61bac3a595211a320b92078c01526a20f5205ec40b038203c420480bd011a487c4488859111e42548b0888d218e17d42d580150076101c48381e3148215fc0718413012a07c48d08c15238602ec0af814928325c0c184830c83e310242098095011a487c44690c70816))) (q (ReplayFast.packedGroup 6 0x88c5d7407380e632f428d8caf0d5e10d4bfd4073a036127c38480732cee142a262c1c10c021dd456387ef0ff2220c46b8a5c89530014204927515b102f604687b50179118661784291859107e0028460817b02f400295f70eaa107c7a24475857e001406e8e8b08c303040628ad0883f00141018b1716964fd45a340bd817a0de615f96cf219616dcb5693630e2e0de205ec2030f6a02f21c4cdcd1aea2c7c3c287890f3a0ce4217437981ba0b4a0c0c0cb214606140c48a46818f15f4b4140a18da61e52046c0c7014202340c08bd307122fa41bc924f0316237446f909511164a443ed85b3282a2a9418c8a4f17fa1ddc0d9438987120fd41e089cb083d110e3db812c883f0e241e083f517a607045528b670fb616cc20f87891b9a16cc6dd90051e723dec78d8b1f069639fc772811f0342388220fcbd324ea04b2208d24d18010e265e98be1038b0ea420683888303031c050808d03021f6c0e28955185221544d941c5811a028406381810fb6071459580c7011a02840c087db12aa2adc3db81c1145e314a1ebc0bb237507164aa87b705fd060606380a1011a071420685b3038210440c58181138a27046148781249e2374471924110060f5c155869b156e082cb2c951b21460324a7a41818f6e10442d98413041614d4b2c925b02be06049298e03117633343bb8bca830332945d081811921104e0e08413249e49d4471847515d9104e93a8ca488235a442d9838907520ed462e8b9324a62ad498f906b0fde0d040bd83d503a6293c08a94c4838b031c04680a10f6e071459583f5078207042078c53145e2ada207c1c124ea2bb48bf9715100a1fbc472924d0f5a336494a860902be0c320e2c7b70389103620a8b9e87ab31e478c41c5838a0bfa1d3c5b3074d0bfeaf98c52838b070493a8c83075207149fb8bfb21c20bfc0af82f3062e0f2c76b43d1a226008c8529648874f4dbc8e943899e5e105c80241d7800a5c5456b41c5838247cc9cc87ef2529031e0508005186a02340e083a7011a0284002806d018e30d42d981c518d20f440eb8c8d20d62ad41ea85ff196a567c5c641d7800a031c51281df081a001465a85ff144a28a43c481c10dd6075c3f790c7120e0e2465d41d78c1616cc0e081df03ae07640af80bb061215bc87a9460881b1e24069854122f20c245a943d1811a031c0028ad707a2505464643d183be08440028ad70c1616cc3c48d5b081a0f4465a440d800a01b437581df04221e247ca860b02a630d42d981c518d25a840c5960f15ae15545148a252d0a103c1e182b30819103e6568d5b175a35ec439440d8b6600145148a25186a3cbc0db81bb076a057c88c8bad03a6021405d8ce7004507161d4860b0f2200145118a2700da07048f9939927ee43842de85c70efa22ec3f7885d0dee4a54415815f038a1da42b785ad0d2a44042138cad250e32d425e85110dd61c6a205c0d32ea502863da80a088135f4c55643d5a49e237c44588dd22c2070498f882b23860d0451d43d1a56a0a262aa970a838b4e6497740a1811a1eec0508005186e0704be98a2f15590286002806d014249d4be98ad9038a505464741c5800a0704be98ad9038a32dc159924c838b00140e097d315b22d9c66096a1145628b40c5857d038a1cbc71e913302be0a2498e80bb03a60aceb8a87ee8513128c1e893c3004507160028a2d03825f4c56c8b67198228ac2be85430dda59ac65785b726c616b4b8a917f117620143b388e50d2a4f743d841818b5a4a9a050c0a124ea0aca050c3d5074a0f340c097d3014106062db81c1000a10245168a2b18d607149fb8181196e1bdc37f8289197910260e0800526061cdc97988b90af216b44668c61218e026c5f694d918c90f561ea8005075249d463543d587aa00147ea927518d65abc5fd43d583be100a1e8d3e127450ec6852894c83f70fdcbe1408d811a1edc0fd437997d2070c3b841fb811a1ed4002806d186a2d240fd8c8d03860de41d3cb67197d0de60028c3503f60014646917718d21e040e1924f11ba237c47091612482222c4339063062e182c2d98555030e18540028a29144a0de4b0783a7195a15b498b9685196a17fc1d68cbb063a2a8c56b80e325350eb629993952c6d0e9e2d98187145228943bb8bad078657449e8925b15ae02140b6913b00460dbc65d43798b6615540c38615000a28a451281ff15ae493465a857d2d0a32b489d877719762eb4a94852d1a0e0f0c460939503da0e720fdc005186a07ec65f8167252221bc43c91970ff213120fdc1cb0f1200145148a250aaa07ec93687af07f60e9a0fdc005186a31a41d481cb0c2a1e24766860b030e28a451281530e5e1d0c0fd960f2b5a0de465695db1e5205b44f8933723da0fc21bcc1872b5a182cb0785b3039628a451284630b5a1dac45d91970f621bfc65d9149266e05b4b8341fb839618543c48ecd0c1616cc0028a29144a07fc56b81fb195a2e2c7948cb501860c7465d85030a66129c35480d9230e06ac73a431d8dfe145c076947a83f700142d6876b117622f4432919722c244ec3d68cbb0b9645249268cb4811b0014046806d025a18041bc8b0f20b2061c1008be903861dc41fc83c123621ae4a4591af03f6452c18e4379811a0c4600287c0861b16cc0c5821523a61d74393839c856700146478c3722ee31aa046c08d0566) (q (ReplayFast.packedGroup 6 0x7041d54893827a3d02444c2bf01ad221656c8071195d220e2eb89a484cb09841328f6690eb08fc11e862d287921ce2ea910290cb175c79941fd830e07f2039c6d300e521864129136908f127ca9b4845908a40a42378e22908b11a42358e2686970d2c7b883411d910d2e19f834b1db9210612b82550c56001c120483f84aa095c0089576907b16bc4c7482f8c0a1de2132c2651c29209e61d8e668fdb046c7564293ac8a0a4c9eb41ad835a066c2cf46b5a1ca1ad487147ab8fda1eaa412c6152109205e9a181fc90171a2438241f3816207cc08747f58fea3a9c1758ea48feb0bb476747ed824a047c74147e18d02199435847cb9a621b1cb0c97e68e6f1cdc712811d1bdd1f2686f839e8f83000c68847bf921254423d5cde7024638923cac7951bce04546f747958232047c71a478b824a3cf23c3cdd11b7a15846a047858f0a389c140900a8f0b0a141418e1a8f07405c17782ed1d811dc616790368ed31da470082851f011da613c82771c4d098683e827704c238223adcef7059e3d0237dc6fb1e811cee8ca912f2e8a072c88446d188da1b4239bc12502323aea399c1411e811c7e16b88108ddf07bc91246e180c21fb2368c02b0c9e4dd4a4095468d930e342cf46b3871a5a2234ec66927891a6e63482491759198e04c94650d5e52720f4c5a503d1195e65a8cbf085232b2312c64f2a8d17362e680e901ea2b4a2e6ca7b01da2d122d0c6c12c32038415e4585ac324422062c0c1018a2b8a2bfc6c90f1d15e600285ff0c0232da254c07b169511d66b48b42881f16dc20744138f3616bc30189f2881f061c85942ff800a29ec0618b4285ab0afc83987a92e563d8a150c141017b5f847a0408d859a3bda039c0c51d0d0096046807305aa0a8405e802504160bfc1bcc3f522e10bfe01290590f6e0b5403982ff16410b5601282d500e60de404644099a7a08f402381bc86f349d43db82b286a753e4873823c86275534a4a42d5804a1edc05e8025165602f40128073011a0afc1a987db06260de420982d50812272c1e58e7f1ede11d2204c5b304160afc20481db0baa175c2548415081d12a69908bf71a8e544c31796110ae5103e15f8e75081e3a1c36996b2881f1c5cbb994e0881310542d9820b057e39542078ed5095217542eb840907ba02ac1a396630571102615f8f6308120fc2254c2bf2086541c2aa94a72e0e037c88980ad015634bc77a8f6316fe5e84bc585711b2d104e0398025017a0de41a987db0626023415f860909ea076c20989cb079611d67bd822324ea2f2a209c41504160604207ce751cb20cfca2d83dd1ce1102619b83898c5e5f621bcd27514d50d4e2fd816702a21274641431380e6009405e808d018a0b5405d82bf0aaa18240ed8353062651bc15f860903b613d42be820b0a8e260ca2d814b033e01fc0d388b70162444c1d3815d200636ca1a9c20b08360c4e05d82bf1bb6516c9cb83e285ab49d466c41d3830a428a0bec5b30fb502f601287b700e602f40e9412784460ed41a940bd817a0094039808d02fa314c16a8b6103820de45b38c830fb6062c09342d5a0b20acebd88ca482fb02340be802500e6023493a8b2120b20a86bd88c28817b01cc05e81d3956e49d457640bd811a01cc01280bd038203040e987db0bf607643fc88d706265cbc62941d3811a01cc01280bd03a6314c1bc8c830782104c1fa840e83b716cc0ebd3211b4d074e046817d85662b1a05ec20105410096039808d000a30d405e8cb503a6075c5a481c1000a03145b39763197e1fbc3fa939924a6205c6348c8d2d42465c8638a23144a289c0f2890703c64d943d680e301e603bc17d8cbb02fa1bdc17a86fd0df21df416a853b238a1b44012932a83af001465a80c503fe061c0028c3503b632fca8d847483a7023415f80bd01ba01cc0028ad7196a0314a3c40bd80e600141c48b49017a01ec039800507122d240e08c3503a632fc46c81d70fdd074e0398005011a0e245a48ad706f231a40c580bd024f16cc0609715060e03a43f087ef024e5bd40e940bd871201cc10880051692070405e8c35011a2d9c65f84a9000a28942be855503821834514878908121316297849f14c6257a204c92f19750e260398005186a02341c48cbf081213122abd27d0f611316002815118d2255c25441db82ce17ec002929102a221e463487f912ae076c0e18c8c8813001461a8cbf03fe34ec56b438980e602342be8389081211d60028a29144a12a40c38c0288130e240468073017a001456b80c1057e16cc2be818708ea373430693a70dd210246564389811a01cc1c480bc89535ec46464389800a07fc56b80c1057e16cc6e686150c1a30d49d386e9195a0e24204c4092036456a23ac615163e4f94bdd44099d061c5c16940bd8f7a01ce3dd808d017a1ed4039437983824e648f987ef0b7a5d22050cf83067e4002039d7d3000a01cc05095f70eaa11d2050c2bf00e6037420f80052d9e0de42548e590c4a3a0c2048c37185e02845634409800a088c2048cb7175e271c2908cbd112a32ba204c737098901ce0e0800500e657dc3aa855708122d9c3fb4557857e00140608e8b1aea537c77584c5186e059c66044c5a4c62b1a039c5430b6e181415f86112d9e15f42548073163e035c05593472b32137c7b1407381820afc0028d0f1cb23a0c2628073186e) (ReplayFast.packedGroup 6 0x61c0ff951b0b66468c1b749ffaafe20ca4fec00518c60544617436f9c862ac41b7906f070e2b1a419c09710d24b642dc818703fe468cbce817102d60ef441948d9800a30c40a88c6490672b1c1b7482b9a3a0ba22bbc295092a52c424880492ea90dbe01191251ba50cd60ff8bf88377059c9a741a98f6e495c41583cb06de06a42bb90590402061c555921f111e425419a92910fb616cc56385ab074a06ec97992cb17450cd682c833490571edc92b836f243e2244445888f22c222348cb85ab0aee416410081870bea0cd40dd815107524aac3ed85b30f5a06dc2e5815f10562bea1b7c7b720b215dc1008187078e1f143ed92570352413c446919711b24f3454487b10dfe327c1b789bb174628040968833132d26ee18583af1e2d23669398c5e835315dc82c820103520e941e3818d24ae487c448888b0b561edc0dd833511b21dac0a889ff1eb506a62bb87b720b2080443481a9031a495c46cc5f503760cd421989fc866b49cc61541bb98be2dcc60841a990d215dc3db83350222416410081870f8a2aa43ed8a5125ae168c827888d247e23640dd9257137606a4830933101c60c5c557927915de29b246cc201012a4d240b588d895572aec566843315552abe62c8ffd18ad29b65e28ffd17712806542822f123b29b43a88ffe91b3080469987f3030e468c19a802301f6053495987190a8e2b2a0ddc201030e06ec2d987db037a057c2c3909920b217d40b8816b0f6e2aa446c8aaf15c6268448e8add09e628045594aaf837a05c419a8aae91b315dc82c88d895c75dc45664ae1800e004c74f4ab3830e2aca565d57101bd2b1e30a955727025a22559c1f52bce4282557d15f0b0e061c8d181bd1ba647ba554c21f0c660864322875106d52a9e02180d8954310641544a9f8466191a54ec43b22392a6606185f513f52a5e45587da831b14ec54b859b031a56e254bc0ff2346561a431cc0f15f1126e872886288a70cd448044518bea21c4214851f08ca11442298161097e1cc439c849a952b0fec9c548d791ae0bda547c7730f592a269278acc950f0c9c9614a858c5a08ec53ec6e72b1529de3db8acc94eb461449f4a73846a0dca536c6370c7a588c389958a94af148ca7d48d9916623624c9c5b3132526163028984924702a44914829894620a2529c42514ad29168e58a5292132424a57483d8c0620f2479c13511e51b4614286d08c97192caa341f380be07ca3c6c78d148907762dc81dc94d31eecbe94a63a3d223024c0c7db130129869068dde8b17165c2c5469d89be1a7252fc21d1a310c861908c1a8edb006cb754227844e1db24fcd48b13f1297619e8af294b700646be4a578afa3ca2529c57d2d0919ee139867a94a307fc77c4a3d89563d322a2c545192928e60769314946f164c91c4a299bc639b2513ceed1eb1288e300974893ff533c3ed49758eea2a3a0e4c49f0a5e523c4af81c9038e25d4011499b8b72266a41ac83513fd1ece3c087b32a761bdc8e48cde94034cdc57349bfa4ae26fa4ffc781121927f664984f3193d27ee446888f232e4584bdf87ac93e71bb4069854710c927c659e91dd159527860028a2893bb0014634499d800a01b22f9c5f3133a45a4369899f166d26be10089ae93b74f343ed408f819e023a4e3c51d19612716382871a9067061c41993a50379023e2a6808e938700145a449bfa452317a4ddd1a3066a49124dbc20b25c926cebc29068935f061c84849ab8fb6230e0c387c4902b168c969428b875e3c7434f80711186205414549a9951a1c6a4d2c5250a46329a4cfc72f0e6a267a208cf5d27961cbc39a87fd0fb645845ba8609082126860af8175255e1f6a4cfca570fb52676844974293370ef40c58171012606e24cbc0c1060e391a4cac41f00d9264e0d09578931f001465e4987800a2d2a24ec49d1645017602e90ac930b4fec384949690b7113442d41adab6206b2463c28f118d26060028b4692f700145624977800a29ea4b8c005168125ae0028ace882716dc30181750cb6104a4aac07b15ed253e61783a918c525360e08b3284ff37cc790827f1de51cf63fb873d155910ee21d83ac9293128c066931c919f150c46789478e123e5a4a2c6170049250e2fc944a928304740918de08243048471845c98c02172249fc5f9283524b6286850b0b0e174c313492b8dfe2d1248fc46f1ada1d92422c845123d1b26315892a87170e2c364492b8c6a1bd2494c6c105b219ac77f451582de441a132c2650a3e145465449278a2e148c65d492582623b12491cd7503a124867e08ed10ac23f2a48fd02f1c4a11b4813491185863a0a487c0051449242e0c68df89213108c212947491eb1b0447a88ac91ef0fd415b42cd9ae236741668d1091eb1e2443d48f385ba029c9d647c18f823672478ce3f1d02158474547ab8f56385473381211fc523be2358bcc84cb32b42898cba84c309941308f8e91a704cc46948c7918e552a476c723265923ae16b935c91b3555c46bd5590f071e0c8ed48d380c207bcb4d47858f0a3f947e982871c291da63b48f671c2a09fc7f247ed83de575a39bc7370fda3852468c62b0c5a4ff412c48c7807a016c99f809c8f7f3de402597370f7d230600397de904f0afc15c47958f2a209a450c13d28f91ade3258b3b0d6e4e223fac0ab05ae50423f6c7ed1fc50bde3fa82f6912b)))) (q (q (ReplayFast.packedGroup 6 0x22d40b0852a84cb1bac5584079831a08949368005035206fc0e489a5155e1e442fa88150c36225c3f2888f10be4584446923f24ae32ac5038a0b194e318406191ab289e172c2e3877f0efa4b2437e80bf284212fc32a816702c21f0c3148887115e1f1c3e786d7063e0afc09792790256014403c4225800a06a40df81c9134a06340b28aaf0bea205430d88911116223c84a80e3044a04ac54c8264885710a4adf426583961e24abe8005142a05a49488c2f226208a4a6a8c6304723c745d383c901224442112c0e3000a06a44d285f5102a186c44790951956329c09580c31eaa22c4185806b174a4a446168229079258320e4c18d02ca2abc0e5914882cb06fc2fa822519aa18540b281bf022206340d4800514022abc3c4860b0b660a2430b855103963b3424b85f50c3a2244445888f10be32a465885a90186072425f8e510e5e264c9b68766844b06fc2fa8cd5037e06a4088800514022abc0b2818d241a17d430e88911116223c8b08ca9186216a4112926d18ca4aac8d5872f0b962afc113d74900d908960d4920d000a30c450c81cb0f12185476684a3094215f430585b30aaa17d430e88911116083c08880e3146e20940958abf0e5e1d243a192ab0c8e1d7c632412b8bea00140369183025505960df81650bea33520b2c1a9000a20542fa81bf157605940888a010c3a223c42f888d232e32a465880c308524fe48254165837e17d466a85f5037e06a40888005140218744479095031a2abc94886e90f22225c3f288911116286c50b8ca9186208a44ac8c650e5e3c749998563116a1d9c5d4944f23560594215812f0d2e1be43be888700da4404403822f044a3e0a0dfc18d039606a42fa8005037e533422988fd159e2abc0dd84710b5248345688aad0a3e186444788911116089c9368abd25561cbc0e442278bea06a400294cd159e16a40e588fd08e22b4428f8619111e1e2430a8ecd0c1648342d98555030e4bb427e859f03921cbc3a48d1b246248420e4c60b000a11440a98994837f06340d485f5000a06fc50c8a0911fa1464a9297b7111a038c67541bf831a083c0d485f5000a06ec5718744831b495c0d486150bea00144f58aaf031a0444950888f037e089c645920d184210d46438523018611443978d1b076a2e5caa781c8844f06fc2dc9257035200142fa818d2542225c3f2888f212a27ac55789ef252230841138c8904ca321caa78b9706160dbe29185331eaa53ec071806b25121c348c342658a521834a13849f0dd21c0c21b958327d1089e2fa8cd5031906fe92b81a9000a17d40c692a11122222c44781110b5627ac55789ef030e1854642852504ca155490685b318421ddc5cb822706de321c06184510e5e1d243a192ab18aa341ca5a8647094a3b340df908a88a316cc919922302be109c9d4436f8b66182c2aa81870c2a15f424f95290dd214b4a9584e91b264ebc58f80cd038e008ca6a808508ba54dc0344265831a495c0d48005190a14942fa92a111222164447909510be22348cb8111155e27b44f48c8b252230841138265190e2324061846510e210a45cb872f02be05941e4969d08a20dcc06e96f726ce39da132c60d284e1ba480d8be5151e1ea2113d257035200142fa8ac6831b495c0d4800513d62abc2fa8ac503760dbc0ff920d031a2b1a0e4ccd5191106ee0e48265044e53340dd4227835200143fb8aad0e7a464a0ddc1bb0b7206a43d78869079a089c30a818710d21ebc04b81cb14ce4b642dc81a9079a15dc0ff8a350cc506ee0d48005095a1fdc5568a01037512b60d480052f6e1ebc0718ab311b23ff4616815118c1099692b81a90bea00144f7897b191630849d083a510d2294456341c9955e1e440d48187000a07248988265299a114c8ae84ad159e16e422a84bd02e25354ad6907b034214ccaef44bd88aa16e411494cd157a44c40e581871bfa2a2c1d78533229212f4a6a95df29564ef225ec5b9012648b4a1744ad8b5653340d4800511f623fc0e587910bea452456884650a3e10a439887392762513c2dd888f0dfa1be442f87c3097a12fc457841f0dad09960e48aaf03520014107826510662b4c3c8915d0dfe4642132c20f2262072c0d485f5000a09940b884ad0e8b2b4c279896a895b061c0ff84ac84cb44c40d485f5000a1d1457284f3041e061c30b8ad3196207fc8d1924504ca573c0de8ba9074a5e9a572cca908ee329a3a2c0050bea06a411487890c1a2b94279860d041e44c43c481cb030e2b4c0ff91a314ce49141168a472b9e06f429386e9122e256403693970e8a1efc1644ae5841e44c40e58acf195231840ff97b7045a1bfcae780e30a4e1ec4b938ba5092e237c12491c123c25d5a0e4d2570352061c2fa800513de25ec64581ff234620cc6428ac701fe07d42eb85e30bce17a40e381c9248a321c438815f253a5ac221ad19908692b8e0e5818703fe468c3d7951b2146299c5e08023012a44c41e64acb82be5dc2559c1a915652b1e64284f319112aee66a8cb8956700141bd847719712ac611794e694a70c0493d952c886b16e4522853f0c1210d48e88a5309ca4d1c4eb8b1e955f06a49734aab98c64ba45d34a898d2a536a536c30b29c9280695492ba824f4b640ba836f1362057c04b81ff298652448e8891712c61a54397806d0ece50d4093436fa5b205b404b88692afe) (q (ReplayFast.packedGroup 6 0x6ea111c12f13ee049a097c265019b049c2fa822302aa05d430485b30ade4a1c5ba872f00f2494459a921f111e22449ec91610d2a1a7c0978af5160e08bc37682e905c2033426a906d0e35099603c9257167d088e2d58160824f05542d585b324ae09940e0921d111a2244863888b24e62b3450185411926088c6158127063359643bb8ba28447055403c822284cb495c0aa85b30b5601e453c8b3f04462c54132843316490996b2c92a715e9089e2d985ab1366443cb0b422384160f1c972963283930b447f141558f6e0052009c01306ed00563ed88ab0fb6168c2fa80150c362234095807913b65c54591412b8fb6168c00a89db039201e42fa861b02c222340df91970f5a1ec42e586f713b601e43ed85a30bea005430d888f212a2cc41e38155044e088c20b89bb16025264117954f07ba2d44170842b0255088e4ed80790fb6005459883c70836088c580822f2a9e505c5a88d85085606845aa911116d1088e1858222844f1f6c2d185f5002a186c447916100f20f1c088812d018207540af8227082e265c0de80dd244a2da2113c12d044b0c1c7ef4223875e3f520e4c9db078e05541fa91b9002a044403c91fd2bae0c8c8e392690fb6168c2fa861b111a431cb5881bf038220c40f241bf99aa2d6a0ddc3ab1925055600a87db02aa168ca8f4161abc6186a0aac07913b62cfc2a587da825f01e451185cb0be504ae3768b54802b1edc09580150fb611fc8c987db002a04ac9e68ab882572a5c3db87db02560054097904f111e168c9148161183d04be595812e825700543ed80790f6e214c03c87b702aa4f3409541558f6e464c2d180790bea2c8c18c8775163212744cc815f0d3e42c457840158fb604bc00a807902aa0704827888d218e06ec827888f0b4648a40b087b7158506ee1e3832307ea47f48dc818b24d2471caeb8a870f6e5ac452c815f254a241c57341558fb6005403c93cd0f6e2a0200ac12f0fb60054827888d218e07043db85a304162cac0aa90c703ca038c826919724024d9437f9267065e31f200ac7b70fb60f1c574820b22622cac55485a300f217d49398b3112a20054011818d188601ac04a8b01075e37d20c6c5110a76513c37f8b5a802b254403f965b037a2d440af84f310e22d6c00a8b5482cb24a4a02907306ce00d203ec2350122316c03e415583820552083c3b906464adc1fa91b9020e4c0400e8d1682ab42c40af881307ae079200ac7f1002904be92b87db025e413c447815514ee05868c285f524150556827888d218e168c2fa87b7279a26fc1058319192613cc5209365193e038c37b82fb05ea14ec28596191e2104be03c87b7279a2cfa095cb2302a22cc2093d04d18bd039e04d957081cb445c3c68a9e817f16cc424884f29d501f60b88a7280f318542fa818d039601e42dc807d017e2abc3c4860b1d9a125c072928f0a46030c447885f025503960c681cb00f201f405f8aaf01ca15b4906893b0b72061c0d486150bea00145088cd5196258dc299954f24622e9c1e68c63129e0c2c6cc40e58f1255f452240bf80fa155403c85b9031a061c0d48615000a2abc3c4893b241a182c2b68b8b01ca12ac05f828911fa2ab423b8ad32c6e14ccaa792311516090cb4483cd157a48441248f571cba3e6c11184b900da1bac7cf40e581ca02fc56840e5948a23f42d58126817f182c5c5855503fe025c98c832080fb01e42dc818d0352001407280bf01ce115403e837b251e148c448889711161f94299954f175604bc1858c670b5653ec54492cc825f030c29181110b7249b41fd8f5f1d1d01f603c80e5155e039c03e85232a9e030c82788970fca2244445888f10be22348cb85a30f2216e40d485f5000a0dbc183830b12ca25843d687b10b76172c3be92c9220212fc9be942080fb413c448888b111e42544469197247e168c03c80e7031a2abc05f9257035200145078a132a9e2e9c9488c2f0452318c5558249075e4b3439887390f5a055434c877f00f9039e07281a90bea001455d8aaf017e039403c818d030e06a42fa80050b46413c446888f1122465c42f909511163354658852301864a44618822918ca1eb42dd85cb097e50840af85611bfa039a05fc18d03962abc8a484ab06f60394827888d232e223c84a8aaf1122222c8b085a300f2118c0c681a90bea001466a8a170f5a1ec42e5877f0efa1bf44ac80bf0e5e158c3b3864f17dd039e9748ba881cb06340e581a90c2e06ec10f821d1f7a1ef203cc18d039606a430a85f5000a06fc0b280790b6603944d2861d111e217c55787890c163b3424b80e7018604ae25f842714aa15ba073c079155e182c906818d127606fc0b280e5000a06a44d280e70b5217d430e88911116223c8b0888d232e28446178777174e04ac63192ab0f5a1cbc2e58153044d04ae2d9818712ae49b4b5083c313264dcca6a40e78bea00140d489a50c3a2244445888f0b6615540e581870c2a28345048ca7155e030c2288789241a1cbc3a487431d9a30b425285ab0c8e4aac6838c6081cb155424f95af155d01e60df81a90bea001440a861b00f2030c4fd4079835206fc0c68005102a07244d2822524da061c9c18079155e17d430d88970fca2244445888f212a45840b48a0f1426318c8d5944f0b961dfc3be86fd017e3c744fe8ba707920994036812b018204bc07280e7285a) (ReplayFast.packedGroup 6 0x9340e28c5315da29bc5b0836f0fb64a44b8a886e838b416400d840d2ebe0fd412680150bea5a84190837706de2ae45918895187d058628c80250bea416412681c502c22cc20e2c161038a2c8a0b0c5ab02c111662c282bc88470224b2a43b1a14a444c01183ed06660ec2126c7bb04990fe60b6815c849b0fe42118ac9049a0fe421183d10035108e12683f9081a186c2e5424da0b20fe400d840d08460fd419191fd2f5246e4a90824d055e0ddc604442380360fe4211822f0c021034016845902ea5a741b4872f07ba0b84367959a88b336140af97710fb5108e1fc801b2b3a099400d83f90fb608bc206802d1b0a057c0d095710d2a108a132d59d096e10342aa85b304ca1d3c3a382b12ae2292c0428453833652c2211c6010e6a11621bbc423084a083c97e96b08643062c01d970320aa1abc04d8a3f05520934190436f86de114c1bb8e3c88a716ccb50818b00760dbc11983210562093451f924687f349cc01243d9845e103497287db0a9618a4bb843d1845e103410088c30a9624721b7c18b06de1d54b5083d10552024404281a1044e175418643d18d56279423c82b086df38f41a681a106dd039e35780e687333a5c74a82eb1d250c961b9815906d50c86a37823304620f420ddc1bb0b36117446d41bba106143c2f3881680371eec0dd801b15262f2c03c97d11601006e3dd801b040206ec9398a9123ba2bfa149c2932b1509beb1d932483771eec0dd8201003507560b5832525a106ee13781bb004a0f640ea861c84c750545b041d5881a186a0ddc26304de0fd420681bb02de00920ddc40d04c60fd4137832103161f6c2fd85a7004a12dc19191fd237226d452c847126aa54848e381bb02be21e484a86e7063e20ac1b582e90ff222f4397866101761d9c5f181d50d3e07045a7426f84c603341fa840d02aa05bcbd485b30aaa17d40c5921f0b562244445826f24e625445408b23037e0ed43bb8d070ede2d4434a8a9c84df487c44680cd07ea10340aa816f038249cc13783b51faa09c686389a703c909beb8a8ab884c7006c13180cd081a09ba131c01b081a098c137c3f9075e274c53f830b082e3f52131c01b001a105c0aa840d243e16ac4468891232e222c131826f06165712137c5b30aaa4b3430c869526ae5554b444263a43e225c3f2888d232e16ac20b81550b66155432a83af2b8a368cb448f9104c609c41378f691fe2385c52b839904761c64389819b08a641fc6bd80c7165119562068fd48c334b3497486950e5e18645ea462982be3612238c40d07ea0c840b7832303764adc3ed44658c362e821fccb2f08ca320a10bc6ad16c1006e3dd801b081a085c1fc8ac90d71085e00d8471081a03341ec82170c3b2d84a0a8aec842f085c42a925b0fb5172e06683d993e2329210bc9a10049006e3dd8471003603345d08bcb0c0210341ec401b8c3a11c420680cd0036320c5978c5d004a21544d5401b875e11c4066861d081a006c31485cb0616085a2e5ca7f0b961f6c46180248c5303346528b3d0c52009200dc3af019a006c53f8adb1f3118a646192f10fb51876238840d03be58ca02ac0cd00a90f661ec80248c3718041ec45cb958227d45764471881a5d7c82c87bb08e2172c580927315fd172e82c87bb08e2172c5989273165d172e20685cb0b6615541d78d572efd11c6238861b08a111c6238861d24e6119230ecc830c3716ac229461984ca0e622e5c40d2ebe172c3ed90590f7615dc2f992f1075e005459745cba0b210343dd85cb0be7005422845cb802a172c23289bb1905172e5608e0b15d916ee8a3947c8aef05545b0456d8e6a5dd4900454b8c5a08cc53e428b86160a2a295d6c1032114660668024897b002411c80cf135912b61858e188037097c256400d8036003410c821d2cf2036437682e0895b0c2c1248f9111665564aab84339f6a3fd417d8eae84ff09fc2198df1050a3bf224ed303170910b621685230a3e2b7223fc18323c64802238d2f51e5911960e09303145e2b02229c5f524e60582228caff17264c0c5e54437a6ae33c20b0c16117ea2b0a1ebc01d086d0e662d983d7073110de00880090032089a219c27f04f209dc6fd442b8dfe4a8a1ebd0f52e6e59142b7800b1dc647921ccc5b321ea5f8c2b991e502e620e48224377a8de08cc11887e711da15c4a2e839c86df0aa435582b1a8de1c6438687130d4a3e5c32383b1214a0ac48d34321866258b218fc711261654dc4044319866e0d1a01ac3c702ea45f42d98323284a26d401a83690cb6229c6bc4265a26205d42d98b75106e0dcc1b685d5084208e40ec831b044d05de1b9817706d9089ea378aea84474e5c866850e83b30d6c4b9857282ef0d6cbe6416f86460e640b780172d6d05be8dc82b1055e0c8c83281bb06d20dac0bb816f0e9e43b20ddd1b9055e554ca3782390476437c9aa412f89c655ec27240cda4ae49cc03c8b3f037649cc0978c2b00f22cfc0e080cd1932055490f8891111616cc0ec908b159907667ad8319192504be9398079167e04bc0ddd22b18bd04be0aa807924e62cfc972820b2fa22b32093d13521aa004c0dc40cd819a5f4409340cd819a01e40978b3f16e62c52097c079025e070c09381550c1217d490f888f22c22f7c0ec812d01761bb480d81be825f089c0aa40cd82aa049c2fa80cd025e07041118175250e))) (q (q (ReplayFast.packedGroup 6 0x15540c58d070ebe18ec31c906d2d42008c10b808700d1059617483c327ae02ac2ee85930c2a16cc2aa818b1a0e1d7c31d863902ca0fe401182170d4607740439508842f18ec31c802305d2164c31581f30e1a1c4453881fb00d206ac6a78d5305e2347a0fdc615057e157468181fb021507ce31d86390046164c30a82bf0c561574349871903e6340c0858ced03f704cc06984471aca35846a688ef19d107ce2c980690356359a0b2c01b0c6a5594149412783c61854375801b0ebe18e431b862b020e062c9068127073a0e7c127840127ae5a8452f412783c6176c37586390c6a18ac083920d024e093c1c7829307ae524a093c1f30dd61d7c31d86390c6e18d40c585b3241a0e840b286a50d52256c1ee9135024e06e409e925a82cb1d7c0c583a103e6078c00d86eb0c2a4834aa493d7054e340c04a81651aa107ce0f1801b0dd6182c3af818b241a518417281c5049e00ecaa4839e83c7041c2aa85b303161d7c2cf845f0dd618ec31c863503c60ba417080ab00465a84a8b41e38aaa16cc0c5875f0b3e117c347944d0c7618e431b920d0c1607141e1839f054e02540f181f302da5a5caa28789051107ce0c585550b661d7c2cf845f262e18ec31c81070c1615bcb8384cd2a8a056ca6b41e38b66062c2aa868f07861d7c1cf803b0dd618dc31a920d05ca0f7444e82bc82f705ec08a811d1cf105ee75b81231c65041e2d9860b294e531ca30810682cb1ed4108410782e6182c0c585b300fa0f0c91983c1298e529c3d182d30ff5037603c8024806b1edc01a80cc80eb34f411e94e123fe010c03a40c78832078a03ac2cb028a46047808a2905a23d0201acb2b00ea00d41fa83b906463514a12955323fa46e48b6920d03161f6c34785a30bde413c4479095020e059495b4035803601d401a801480eb49cc00d84430f6e0fd41e0818b114605542d9807924e6006c0f9841b018e4c840bd81d7265a0994a5c90e70ae60374062967b02be068451f95d70cfa3a046f38e8700ea38d20f9c01b02aa16cc1fa927303e6173c2ea8609163e031473f41f387ea0f04939815506f2006c2d9835303160c3403e815f034205fc38980790ed250ac580407d8b6601f20c6c0b1272e42a42f5417ba64234fc35584ed29960632063c3bf031600ec2d996592f52006c0f982d301ba031c0bd41f38b661c5c384871329763e5c1548b5701360684bee857283c71d6c3ec41d985a2392a0d4d1b31fa506362b785730bae1984b0f40c789ea031a0bdc57d02f605fe16991411ec505ee27a85b303165ea42aa8b5729761d7c6838265074243ec26f9550818f031ca5d91d0828f0d740ec40e7aa164d74a86407d82e65c4a00dc17b01ce1eec00d87b7028e05fc652878100fa12f46d28b61038229bc535840d249e2374105853525ca4254666886d0fb63364aea96c72b7a5ca424b8cdf02be1cbc29d842d06da523c993417f80362cac0a3c17b0f76039c00d87b702fe32940a38b61040a1ecc46f888b00361edc3dd817b01ce320c03e840d10d20f44502417f81ce1eec0bd87b703f62d840a3c01b0f6e1eec0bd80e7190601f4206820b0a6a05fc66689671795039e073801b00fa1eec0bd818d0f6e1034105853525ca1f6c0a383d908c9051eb0d861b028e15b20c6c01b1656039e0c6801b081a01f43db87bb040a039c0bd83d111861f6c30d92f12d4e31720c6c0e70036103420289ca81cf05ec3ba81fb00fa103400d87bb04162ba429a913102fe039c0f981a90f5a237c471888b23c2200c0c68bb715fe25f44bc8bbf03ce5294071836f178506a64f189df18de31d4a528c7b0a76085a0c6cf1d1e5a2d3a0bdc1a90f6e033400d820b081a5d7c00d87b700fa039c20692730a6a05fc0f980150bea1f145c3817b26ae078c5808b3116a22d541d782490b5606321bbc547260d07ce06990c10a8e28c4376840b0d6a438c17281f30f8905fe11780950552444467b407d804a1edc066801b0f6e01f4595905924e6307c9158b2280fb1edc066801b0f6e0ddc105809520b21fcc48b90b124ea00542d9816d149e05ec0f1895116aa05fc03e41e383824e140f1442d803214ec07c884286ef009400d87b7019a2cac00d820b01ce49cc3db80790b560ddc5919229183d0dde2068a5c831b147c0c68f9a86df14ec42141fb803610340fd43218f465f8a158c1cf055e3ef2132c6092fc5098e21b8bd4849b17d4a1c42178fe2210a0e2c5b321ea531cb2297e2837f486cb4d41619dbe4442075c5ab1c1e16f4967401b8f6e006a073c40d083501f623b8b5a80371eec126801b02c201f407380cd15da3294564826281cf103489883f5064646e44da97a923fa5484b28407d82c2093400d807d019a329464183d1042d01f600d8161045e093420690592262003407381c5037e29bc6418b61199a060c0e091f327324a649fb85ad01d616f42e1877311761fbc437887f0dee337c03e844d0642105c13282270fb6021495b9571005a0cac1584321a2624164117840d2b3a00b41908175170e0da446283dd2106489416f4321881a1f6c6c292b702be0f749ac41bf80360584073800d22624164117824d081a05542fa817504ca0da41bb841707ba1f145c388c505c20b7c2cd87090dda489484181bf106210b43f441c595da2a049158ac282c31eec28c816107ea006c20690592ebe) (ReplayFast.packedGroup 6 0x3bd4389950d04fa0a0c7b342558416104415c809704aa18cc31d821b10d50ae610584110036108414f80ab057218d42128719070d109600d82b90d961b1c105814d0e364654af690592fde596c08744218e261c5cbfa8bd48823006c036945b07b30b4c36087172eed095604b807f0f6e006c09f83d90032095414f82b90d8e4fba12ac71304aa2f521ecc00f00fe491452380ab053e1c4c364825b17a90f4619e8024877f18f431783b9803654d21cfc00516850e2e00785970b22017c88990bf0045098e12f82628693006c1a442a59b520a94190438784ae2f521b7c609297615d21a4c2c700d90a961a7834905490c866dc8e3a862344bc95942e580364d72152ce6f1f99085e375806c803f007c03c8005032224cc10b8a2b003e26c4455921f143e223c8b082e50e5e0a92172d78724650a9600281911266007c30b922b139e487c448888b111a431c4d888ab143e16ac10c821b043e1dac3b383a5076a1a544b18309054a29049b281a105fa0c4210bc191000a26c45b9801f85ca064448787b50432087414f82170346007c2d786030641085e0c8852b042d0b960c882e5042d0c8638b862685cb0b9410f82192d820d1a172c191042e086410f8347043208743d1829e85c3087410c967928b601b214fc2e11ec601b20c8c21d0432006c036945b1ec618cc32087b70dea137c14f864529760644132801e853f1edc4e487bb24e627020a2c00f043a503a010d4e1047a010c165401dacee051200bc20b00360f2c8588095003a005c0108c0c841f44d4b4b872b0f5106d60da81bd030a10545214021ac4e532a00ec00f00222b8200bc2a729ba0a7a007c36f001e1ef48b18386801f003c00b801b00da18fc31886f52a0e00745378073149100761c38421137a0b92007c01b070e083c210800f003a1824190838b01ad005e2d5800f0042007400b803524e6279c03c92292b990c861c3820f08421094190438b8a5e251c4b643218c120c821c3c005070e0dbc1c587bb14590e2e1c3838b119e0e1c3dd8a1487170e1c10785371f2e1bdc1c587bb144228341ced387233622621c5c20f070e14dc7cb84ab0c621c34a014387873a0e2c1b78005070d0e764f0838b803601b41b7801514de1f6c2d3861f0c8618c43a8800f003a00944a192f102be0e946c282412162035c526891486df00143da838b0f6e278449b921f03822234863971503ca0dbc0718fb887171edc03c87b513c10e1e9398a2c86df0014480433f82aa0092190c52d09c90b9631f801d0572091a165c2cb05ca01b2188cf051e060cfc777430397023f4a16dc2db26450b9e3d1875485935f847a08f13176a3c62123c2e7059201b20d9c4a121de138a096d36706e501b6036802506de04b2036c311048e001403681b317c20554906812da4e604b20d9c30306220e1c0d9838b10aa0c821c5c00500da0f3c1c581c3241a05d409690b1154a26bc2088b0e8717033490681548367001403683c703660c842d9920d02ea04b40bb86010e5e49848db41b383660ebc20e8302870f0014036844306220e1c9398be8870f0014036831120b249cc9818b0e848f0c44123800500da00d45f483870402082c587800500da00d4a0a8aa4870f091c002806d006a2fa4972832110aa110a181c36f0259091e002806d077200d41fa940d23720c8c8fe82ab238e49a4123970506222c3c1c38c0701ea1bfc181927b0f610e1e2878f150a76575a1c0d06726990de61de81750b6620dc8ea837302ee56cc872436f800a2ffa190c7db13390c4e1628fc51f961d8c7dd430d88fa121c2cf42bd946e02bc03181048527001465a42898c161bc2127c0791449085e00289b083f7019c1c541f3800a258a0eec21d286d059606584a30e41049e3af86370c6a041c0c585b3241a15540938a6102ca07741d0839f03e64c5ca26859f0fbe117c0fd83dd1a9107ee31d86390b66182c2aa945b1ec61a74bf1856f0f4205b490241f38ebe062c2aa85b303ba0e7c1d08d3503c606cc35287de83c75544ab38d2f07ba44f20eec75f0d1e093c1898d43036505960c585b30aaa059434783871b7505961e183c1024e29842d9860b02ca07740f181f319da29c40d384890add07ce0938a6107820f0c0b28d7303b9078e530860b03c606ccaa8869d0641078e3058ced0dd244aa0eed5670ff505961e1812714c21d7c083818b0b66182c2aa9317289a167c345845f03ba059416981b3113e02744a5912a82cb041c09383c30aaa16cc0c59317289a1d7c2cf845f02ca1e740ee8107024e15542d9818b289a1d7c2cf845f0d1618ec31c860b2092442c011816d0ade135438d41dd820e049c1e185550b66062c98b944d0ebe167c22f87a302cb2984315860b0aaa48ccbf1816d034e47e444f81b302ca137c47a8f2482cb18ec31c82d3148e05fa093c75f0c7618e431b862b031616cc906860b0aaa1bac093907324665f8c3d4816d2d2e176c91b93170d1e117c8fc839f2a8a0f0cb5282e8824f1bac2d985550316341c3af86370c56041c90681e30b26049c1e187bf05d205941c081dd1a0633b40f986930e22124c0fd41f38b6615540c58d070c7618e431b86350c56041c38c86a903f507760b2838105d20f0c9eb80ab0b2616cc2aa818b1a0e1d7c31d86390c6e18d40ee86930d520a4cb5081f283bb0ba405585930b66)) (q (ReplayFast.packedGroup 6 0xafca1f4639857e593a319c2bf2d3d18c615f88ac81b70afc06d41d383a601b2314c2bf19fd187e15f8d948c3b0afcab7461b857e53ba30cc2bf26fd183e15f90cc8b9f0afc9f245cb857e53822e0c2bf232916f615f94588b0b0afc45b4577857e22a22b9c2bf102115be15f90d28adb0afc44d4561857e43a22a0c2bf21510b7616e806c846308c40364239847201b2122c2bf04890b5e16b806c81ab035403642d985b201b2117c22f00d908fe15f823e84830afc120423d857e08f215ac2bf056914d636f806c8a5f1bb4036452b857e1bd206fc2bf01bd0ba6174806c846708cc03645198dce01b211dc23b00d90b7e16f806c8193032403640cf819e01b2157c2af00d909be7019253156a057c466826e8a1f526403644f58de601b2276c2672389034e069806c87eb0fd48dc44c58bc617742f480a929e64a5c0de4479803601b42b9847881af230406b818101560fba25ed00f00390b066c88d9d058235c216ac2d501560a7a25bd5e112420b14481902a891340343b1903688f3110c3ed44739bd2578447882c31da215847e0430386064ac2238c5870b361664a54446580f22a4222fc22f07760da2221d5e111e20b44774902b0ac240f221dc01b085a01b221cd0311efe0b3c7f144378e1a4a22115cd6d045510b67a08ef7059e3c62212c6c70041003e00792fe83bb003c0ee43b1801e0ec20ddc00f0375039600780e48843003caa24411801e535205fc00f017d089e00782268813003c21d4405801e21821fcc00f0f910fce0078816875b003c1d643e1801e2f021ecc00f0ed90efe0079646870f003c52f4353801e517219fc00f26750c460078a46858f003c5ab42b9801e27e215bc00f222d0ace0078a5084fb003c36d4267801e1fc212cc00f2df108b60079342842b003c8b7420b801e1b520fcc00f260107a600786a883cf003c21c41d5801e11ca0e9c00f2be106d600790de8363003c9d74191801e548a0c0c00f222505de00781f88257003c96d40cd801e4912045c00f24dd01fe007927080ab003c8524023801e236a010c00f0c8d00760078022802f17e4b724015802e1edc3dd801b00da0334159820b002a005c3db80cd004a574c3ed8acb2161005e1058015079602543f990b102be106c1fa80172ba61f6cbb8800f0f6e005404a87f30796082c20d83f5002e574c85887bb20b22ba40b587db0256320c2bb85a703060074621814d0046038c3f8965b03ce337c66686ff0b8100762a6853b0a8e333466f81e919b1005600a8021067d005601080150fb617e400e899f22e90086010821f043206441e3817506d10086007801d0afa16cc2a387bb0f6e0084105801b00da01fc0c080cb078e0f041a9808b2632053452392ff0312018c02a8177082a218a0bbc5b30aaa17742cf968d04ca137c7b183e12a01022e00783c1078e007430487bb0f6e00840d3819f248a0e9c1fc9331039a015203fc00f003a18242be85b30aaa151c3dd87b70042082c00d806d130601fc1e383c1034e0d4c8ea83a72d1a4d1c97d965f00aa1314aa881b080ff082c00e898300fe151c0a5857d003601b40bb82c7001e02c40e98144802b00743dd87b700422f2c4bf80150bea01e42a08b01006a2ee46c08b94803b00743db87db0f76008400a91731795007600e808b036a05de2d9820b00361024574817502ee1d3c12041b58416006c0368ddd12ba099c8a1867881170074105801b1caa16cc3db80210d92022c33c81bd24b62c2467d85730cce35e437a86c10d763c949b58f0e8117006c3db838902ea05cc822808a82e700d4012408b801e00742d98175003e05b4ad5801b02e61edc364820b29421eec01080552226022c00783f1214e1754bc5408b85b6096200ec00f0416006c72a85b30f761edc01083c70782007c0ea808b161210541c48e43297601542b997e3034e59c42ea85d707e60b6c00e408b801e07542d983c7003e0f043dd87b70042082c005808b02e608b402a85b3077e06d410a41d58b66006c1e383530f6e01b47b182d30156037c8a180450ae6598c0ea4267803601b46ee80df12b90966105801b0822593c823840906220b2a12acf810ee23f920eac01b281101d6404871a804300841e0818b0f761edc12f820b0036075403a827d08362ba44db82550c1e09043328cfd0c5619acb4c82cb2086037c12c80a9015a360c29385eb22ce163c6c641d59656008203ac00f0a8e00841e087b704be082c00d827d08362ba44db8255155209043328cfd0c5618b4317866b0596075438d8a4714c61c12010c25f0416006c010959d15d20f1c12a82410cca18ac316866b00ea003c10c825f080a0adc4208a510596381c3828d8a80eb003c10580212b3a097c1e38255043244c400d8ae9048219944208e07248a025c03f866b0cde434c41b87bb00ea02acaee825f11ad01d66c187b700360b2cbad8145272e183c1f193eb1b39008612f820b0036008415c802100ea006c036829f28b6289c12f87130e12543444f826d04ce025caee8386804301d412f801b004101d612f820b003601b403a820b003601b41ec825f003620fc13e801b00da10842128713018d1096408887c88431c6409f889e84fb097c105801b081209f21c3cf611d420bec7b642b9aaae4d5c41f814d0e2e0a7a13ec41b04ab082c00d806d082209541fa935d053e) (ReplayFast.packedGroup 6 0x1cb418b811b020a4384635411b930219fc58b410588fe304c39f8c6680c722d4417405f8f6a001429b93df00be1914314874508ba115487287311dc2142c089870715a22b6444a86d32055017e08d80b1020a017c031411b8a6e185c10e811b084a00f43868013a156004c8e24425a7be1ed4002853702262b4456c8a7b0eea0704212920111ba12bc3fb86030b5e10dc6df442595b243d45568531107a2b3c92c87f6823708bc012411382263894340811a80c71ed429b821d01620414b55806327265cc421292f90d4a0a6c11780e50b6e156408280632c165aac3328611080a23b44078e0d0371109629b80b1020a018c9c997312c165aac3328611043a5de446290b5084a0774bf486830bbe16dc20248c58b6a07a445995de82bb0ccc0ae48c38e1a14a208dc11b1bd901f60ba807d2d0d230611882e8917b4bc46ff977082431dd49008b6b2dce2372089c113024122de7148e15059e3802046cf19011a392a417c2d302fe5f5c022882e916b1b0432f852a91671d1cbd146d782b60db216cc6d705b1225e3358896916302c431d85c0915f029c030801c8cef00ac33b48ad83020fc2340c6811a6e3892340cd37128110963408424915301e463448a780f22b5a451c6970291017602b805c91371cac3c748958fee2b3c2148ad0910705a43fb85230a2e336a08dc11d022e3792089c11b0225048671c8125024120b6423825c822b3c7c72881151d391ae60028bac8c3743bc334852a88171534ba3432d82ba0072089cd371c72044c7354259800a32320b2d0211f7e0b147ef40f78c6a12840d8405981ee01640b2840b040e0cb20b2c54700b214bc069887301ee052444e868f0432185430681650e4208b42ef84a10c3643d480c87a90d72438c12c86890619186e02c8311845e037202cc0590a8e1ba407b889d0432059411681ff0c35016607b854704320c44102890b0296053402c861b8a8e03dc44e8219105a07d42b786d911050c462a380f7112a0c44346940511460532188c0f7112a0c4430d82f6862308642a380f71146242c0a5814d2b5a016602c8310912b03dc10c8547113a226c44a882c9147081c3de482d8a8e052c065882c913b010c01e814891371b6412088978cca1c6a416c90b244d1516349802081ef03dc306860510590cb600d87bc81ef0cb407b800b0db2225c00d855f0d1e034c2f284a121ea0b2cb988f352d7e07bc1b385451ba9225e19680f700161b640e3855b01fe151c30a856f048206cc315866513891b6633582410a5d03de2a3821901f60c4407b801d009600f444d84e6865b037407d80f7065a08bc11a8219003a071c30a855b031a08bc165813301790cb629786e90a8e0cb4a248639007a2272196c71301ee03ec10c8235003a0cb409984cf82d6573a196c6e9099e151c19685b50132225a196c4cf04321ba407b80fb046a007436c8547065a0a3c44ec14f112b081c44a487d9fbe39fc1618fbe8db30d9c3f39330865b03dc07d801d038e160c36e86e90c2a1b6404593312d7e15d4196878f22091b662c485870a8e01bc2f287090d261b6416344cf8dd2133c09b9363105b00543de44cf81f621f407b8547113a20b4267889b829e081c44d489d8a8e1814270814f1137081444cc6e90f7920b630a947f04320074188882c912f053c44ac2050f7921f6297866b0a8e21f47858244910f1c24349487d8bca1754021882d8096139233bc64f08d219dc416487b8c9e11b433d4879af1614aa262c09502910afe15f84c481af0afc06b445f857e349215dc2bf057501b622f806c90eb0afc7914389857e0e22438c2bf1edd0ac6158806c831b0afc0c64379857e0de2144c28900d907760ee806c86ef0ddc03640e7857e039a0ebc2bf03ad05fe15f817e90df569c03643b1876201b22a5c54b00d900b6016806c801b0034036486da8ce01b2072c0e500d91086210806c8abf157c036482b905601b2111c2bf04450f5e1eb806c844f089c036416f82de01b200dc01b00d9126e24d806c90d70afc54a46c9857e1b22047c08f00d9218e15f93be90c32a140364853ace601b2428c97500d9210e4f9806c90830afc94b483f929201b241cc2bf10e920ce15f88d090630afc7694829857e3812412c2bf11e9208e15f88f6902f0afc6bc4675857e19d240ac2bf12451cee15f873a90230afc41444c9857e13223fdc2bf24bd1fe615f94ca83b70afc0ed47f3857e4e923c6c78d00d9102e205806c8fe3292c03647e991ce01b23f2cd7f00d9054e0a9806c8fbf5484036439b873601b23ecd69d00d91f3e8a7806c870f0e1c036435386a601b23a5c74b00d91f26849806c8a8b151403647c7857e208a3e2c2bf1dfd1f0e98e806c8f7f4f5c03647b3857e4daa3d0c2bf1a791dde15f8e608ee32d4c036476d857e410a3adc2bf1f251d3e15f8f0c8e8b0afc78a473d857e214239cc2bf29e51cc615f89bc8df30afc6a346f5857e5042379c2bf10f51bc615f88ca8ddb567c03646eb857e296a373c2bf2e7d1b7e15f935c8db70afc720459d857e167236bc2bf2cf91b5615f8e1e8d733ddc03642b7856e01b2354c9d700d91a6615f91fe8d2f0afcb3b468f946201b233ec2bf225919e615f93208cc70afca7c4215842a01b232ac2bf2e55191e15f96ee8c8b0afc9cb4643a18201b2320c2bf227118fe15f94568c77))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc01284670aaa16cc2be82d32aa21f1c389801104c6127460684531ed515f6abd97d70afa05fa24ecb77093a2bc2233c15504cd11860b98267804a00141338079162d099ebe881078cfe196c0028107186a099c61b8461162e28741d68c3288c3001433f8107186a29a432d4267800a19fc2338107800a19fc340865b003e01e458b9273038230dc2308c332456487c4978c13111a30c4b50810726ca14ec13386f723891186002867f00f22c5c12685c70d0249cc61b87890382196c827888d111e431c9b2885f212a290448386f701c630c4944853b16d230b4230850b185e147c2e985f68d030094002867f24ae308233fc0150cb70014556865b0f6e2ae232dd273156e00143dd8aac8ca71cbc0a946058156209a2e4c16d2fad17163b1901e8813140c2aa85b12c6e341c3ae840903d24472174c18305d103de31680f688e3164c2384335802a0cd22e1d517053d15fe015887a8af3025ca0f45639022006a097c72b025d150e10d88ae8a6b208c00d451b8a6a1e32282c04311e5139e413801a898745f400f44bf843e1c9c01044af80860b7426f80de88ff180c4c0444181621cea21bc55b0dd510d6b88936720e20b4a203c0f508690ba617485c50b8647ca174c87f25310b4e16982e885bf516c16f44058baa45621d6c5b70406061c45e43798b5e180c0b6854f0e2e15246df829f0f9e43ac169403b8e121c4c16393b90b3600ea0b6c7bb000a60441d6816d0f6a185c8f38977004a2b649818abd234a1cbc39a83790fed0eb60b686173022479c4bb802511fa07044978ad300ba10da0b6d81102d90e9e0028ca8870336446ce82c51b910bfe06a88c083b715bc36c84e682db1eec17f83ad093e044430285430f6a16dc9b1805d03b614bc41f87c301aa00343bc829f086e546487181c50e1a0e04856845d084205b489983a7268e22b420094131d710e062aa85b70c2214149718405115e23b451f913283b7150c02e83ad093e54ac302838126261394a2d90e303b622cc17082c68703127c2a183ad00ba0e042a1849f2a56181438087090ef213a414f88290ce2438c20381da886f0eb42a1849f2a561814297883f0ef20a7ca8c867121c61c04203c8b300410eb62a185b520f611544618493244a26121c0d7ff16d10bfe3da82ff17760e041d682ff0f6a1eec5a543818f6a0e043dd898e875b1ed417f8bbb080e263c4c383818dfe0e049bd42ff800a04443dd82ff23ba0eb221ac7ad0dfe0e021d6c7b50c222d144998b6f086a23744ec918511710bfe3dd84370f7604442e682ff0216150c28d8eba85ff47745a242bd80d200720bdc35b0c6505be34790e30c85057687a88710b96139a097c3e70afd04b66b88dc9059e367208bc045111104560b48521195502fe65b8521195d024e72b8f5302463c9a031c5070a1a07bc8e3405f82f6399475581171fad017600285370c22017c24f952b0f76024c2aa85af219654a408a80bf0022017422e884700c6546483689850b3e077438687f50e461ca4151889f2f4610bc5bd40bf8a6e127c08a8605025e1104a94952b043a3b8428586c70e120084a0380ab003a41b40b681cd02b9024e02f86050f6a0014049898715b207048bf880511ca1eb43d887730dee355415e9496812714dc02f8605093e04bc21387b5000a180404989d91302169ca2185628127017c29b8605093e04bc21381c10c02480451788dd0fee425439a85a70ac5017e00287bb0f6a04b402f8b4718da330203ed6030c0616dc0ba865b077a0eb403e405f8a6e180c00287bb0f6a12bc2db805f0c2e15e4049898712ee0bfc3ba802502ea5e8c32d879b0e5e1d1c21386530b922ccc157920103ba237422d952b0e06217c24b850d097e5aacb04847e812707043dd87b50af2180c2aa8005095e184410e809315b24c0cb61877524ea048455e8ac52ef62ab424b818b077a5a8415780bf07c605ba049c7bb0f6a15e40028093095e017c06181c12e2a45fc3f7885d100a4994472815f0f5a1ec43cd85c70dee109c26186cf260912be5a18cb723ba2b42212c723268904b62ae80930b6e1eec3da805f000a169c8b98987196e2b642bc81c1018637ac8bf8c370ffa1ffc4009161212a21643f1926502be10942b1872f025a32bc29088c92c521f645d7412d8b6e582488e81ab02591096213911d25d506e653a88dc82371dd45688a7b24020704b2140938b6e1eec3da80050a6e432c31385d3022a024c56c88bd0fed04562cd81891dc21422049c53721961eec3da800501262d1c8ee8cc0812714dc2db86270ba61eec3da805f000a04544c38cb70382030c0748deb147a41ac61b8caf0126323a08ac7bb000a04548ee8b42822b1cd42d385370b6e189c2e987bb00be00148ee82ff1c9e28f43298b1712e22ccc049d1312c12024c9de80570289041608a81051c5e048c74b4105823a3ec2031c6450c1e546202fc7bb0f6a017c03181052c161c4c41541058a6e0414386850c820b1c3422d84550b1a16642cd85870f6a017c031871310560024174947d008a01043e780050a6e184410e850b0bca1b2c0dc83a5020a1aaca4a811b095e109444a8b650fed12be9788168884b11fc21291dd08e911fe2908437a3ba25c2212cff7207e0bcc7d7411b995e32dc9758ad9175e2214716410583720e9434a80210d62213cb8787550806) (q (ReplayFast.packedGroup 6 0x19522a1c92705250c661e681590632041a282c7f30b8912461d788a886d70dac083436780f22eb21a5c9a51a510b7605580de856b0d2cb5e42838b861b1c35d829e80e7015c00e403580e616ac00288ff050600d491488f8850723a403c807380e6001447f407392261ee448d816d00360314beb8073120909a6042801c81131f6c6454003800602241348283056a15bc14c829b273e1f0215ac003009615549b385df0ab617444378d9d05ae36441768d2d0a864f9a141c003009602242aa93670bbe174433c90f5276a0a6416e42698006012c04485550ab60d840bc40898006012c2aa936701121b640018283011215bc13482d71b2208643388d9d278e4f9a141c003011215bc134855526ce08642ad8421010e4e7a134c003011215bc134408986ce000c025855526ce08642ef855b0ba20ad424882830d5e0a9c241808909d202ac00e4491856a0d9c001855526ce086424886af054d12462ef855b0ba2120c044842109d10ad61b380030aaa4d9c2ef85d1089621bc001858d0b1e0a0c15a888717e50d9e2aa800326ce16342c18291051e4f4a134c55504d10b769cf886e857b0c8c31842b5800615bc14186a717e50a0e2aa8d910702112c2e34269a6ce177c2e8886e80073674340800306c236b415a8283050209a46e28d870d0e501467a42b585ba1a0415a822f0036000c1b38555000a0af216ec5e10d02000c15a83670ba2085c3d442bd9a46374215ac2bd00060b7415a83898712344216ec58f0b06000c16e858d0916124415e85c71b22011c2ad9665051e05142fb83890a0a2fca1c4c7dd1b390b7600180470cca1abc12042bd8006011c1c482190b1a160c16e838127be02ac34c8135027e0af4248865f8522187a16ec003071216342c182dd0922122c0d0813f27be5f6a16ec0030d5e0ad2001cd9d00060b746c8868304324d7c32f42dd85ba1a02282c70b0d25000e340800305bb1b243e040038d021b2c2c1858d091a124400182191a220b741c08bf10a0a1e0a16ec0031a2219bc10c82dd0cfd1b2e6ce86830f0e1b2c34c81411ab11a6610c855b0b1a160c246848b0c521a62365c2190aaa16342c187f70d9612346e0935f023a34b2365c5550fee1b241838d910d0208642c6858305ba08ec176867f1a5a4d7c24846c98712544a34cc08303a51a0e3e086818d0200f4341809b04791a0e2ac85550d0619bc3ab46838d0200f4341809b2cd91a0e2e8801b0bc2155434146818d02006c34c46818b06163434084908d33160c2c6848d09221c542c1858d092239142f085550ba21a0e3d48dd1000a57da340c6af0d3119fe38786a328d5197e1768d2c8cb7171c6c845f79a1a34241788d008b8f34441618d9c871314fc1c443b9ab96596c1b089b88713177c2c685d10b06138c272848d091618a416e43498c62006a190cfc505863f92152c34f1c7d06961528da9064206941618fd106823f720d2c2a50cb639f2062c3490d9e06941dc85f70f6e006c1c482df0cd614ac35e8015082e006c06282df0f762dc401a85ab0832171c84694f68bef1c242fb465b854a38ec1a08e728bef06941dc8e891cc60bbc73345c780360fa4a5c94770fce0d6c3c987db26ce11ca1dcc6c1069206941dc866b0cbe199c192c01b1f0e542c3b184190103020473a41598b8a0c940ac8347020d0d260d2801b06921b043db852b0cd615f21eacfc312223f8a1a4c3491e860f541778f128ae3006c00a8b7088a3006c12283c504810d2635d81a500360d2433587b70a55105623987da87eb060405781910dae07420d2c01b002a5f5a0cbc37106a2041a078c01b053e0b7c07887a3034a065c36492fb09c2137c1efc17512dd0a1e1438990834b0a7c07886670f46006c16082df1a5e1d543a882630e4a1c9c2709129002a1ce46d7841507d220520cbc29f003634bc16f82c101e21e8c0cb81a5002a006cbeb8747003620a416341a58cce52ec2b891290711065e00d829f05820b7c69785d70bd2005439c819709be25ba0cbc2df2fae006a078c01b01e2106416483c701e30a7c00a82df00365f5c36e86e509be138441487132a1a1edc3dd82c11a5e3bd42e3837306d6057c39c889b00aa0f7c1fa841b0342065c0d28265154235dc3ed80f108a1171ebeb8107069a09946a587f28b8b0dcc1a6810682ef522c20881768b23156c0ab910489cf40942e2900488f319542f542bd8b2216342ad82bc88c340dc714828720190ad63358267808e0902131c3892c790896360866b0a550386322864701c20ad2083c2670f76041a0bec6c109cd041e0be82670036098c133801b044a041a131c417059105f6230826704c60f2c00d84790cf2117c43887fb02f911e623c826700361184a80447984ce1054131446184ce098c1e580dd08c211e413382630796006c2e584190e26041c133801b0222171c13f80ab1081171e133857d811a006a24ec4d92fad11e65c18af124562dda233c7f90c5e4112131c2670036098c33c8461020e20e4183845308ce18fc122862b0c5a1aac413801101560974153817d03423c620bec01b088605f423c446784ce006c1318107107203742308111000e0024b0580910086209c089863504ba2992229c7c7001259ea131c02504c6099c00d81070222114c2be846688a7099c00d84170119098e06e846104ce006c08381110836) (ReplayFast.packedGroup 6 0x2ac2a091cf02da1ef419082d2864b0d1c1b543219ec602ac2068504862715cc38d4303843a141c8e2845d02890b962d994a704150b66344968a80e700e40538072858f00a448f42bf8b124e4206dc4d5008a036a15ece3d0041094600c864501c215040e685ea82fb006c0be8442843f1534246814900960512104c6191231078e14c881683b315b423c41d19fd60b4474541b38e861d24010417b86064ac4189848882b70c84742410587ee0fa200bc15b0036005c08280ab002a1bd20adc017020a0afc00d4105802e006c05e80c509be13642558f191f5a3bdc7898f3b240e04146fb828f2c39041679e878b2c3a11ac015825f05223cfc327867707d63d0c27790ba802f006c778801b1ab2356c00a812f011a19ac06286cf0ac6056c0bd87bb0e2e06cc304817d0fb602c40828155002e2bb20d9c3e309ca106c025845082f7006c3d3882482b7006c318812f9e82076478c40e7a6ce14f4871406f8e2601bc00d80c7018a039c0bd84e1291a137c847812f082e139a097cec70fb501be3db803b8076105c00d80c703c6031426d81b306aa039c389806f0ab20cac395812f1ab61b9a097c417025d01be00d80c7018a039c0d9835506b6078c025856f00761c4c384806f02b6105c0638355025d056e1ee82e4825f006c6f491231e7d01be06286dd09a6132c26d821f00360c9c29a838f07220e4c1638d130cb60a9c349830d0b0e4754037403b8036031c0f1856f03660d54062821f025e0c9c01d412f818e06cc1aa841b0036078c2b780c509a6136c38987090dba056c0088019025e226c83a833b0c6e1ca41a48d130c3602bc86d825d035a0a9a097c0c70366078c389870902b6006c062835b01ce087c19582c7018a136c269801b099621f40e7801b0ade04bc29391d521c6115c04d849282b7031436e83550836006c2b7804b043e056c1958329058e00741288085054d056e062801b11360b6483a8d13220a056c0e881eb0f05078e06380c5036608241ad801b01ce1f6c23981e3057a006a0f1c0c703660d6c00d80c501ce08243ed847303c60b941ee81b3018e006c06280e706aa1c4c27342e58676006416c42098c1234520f1c1b306560d220d9c0c5018e006c0738639299218cc33c841501e7114c00d40e78b7a1c9c1ae87a32a3a19e41b740c78036031c07382df05a60b34aa886c10f46031433384bf1a5604bc30486f281cf031c393801b01ce06cc3d182090836078cabd80f107ee3fe4079843684131e8c1ac94bc836710ec073c41701ce0314a80801a81cf031c393821f0036039c14f9567025a02ac10483e707ca209c25081b28413039c172829e836718b42f580f70c121d42073c0c700361e8c27084df09b20c9489e8d2f0582039c89481b32ccd039e89e80f1040a006c20c8ef5015207ac42087130412081400d80e715420a1c39b8464864b006c19285c5039603c2192c4df09c2031c33387a3082e5bfc25f8d2b07be4bea15fd57b0859031e06380c5057e138426d95a9064a15f215fc01b057e0b7c1e083e70c8d0f0606382bf05be1b0400d9551059a1bca15fc0c72af6031426c84df057e006c69780f1058206cc82c91290f3e226a15fc0150036175c2f3815b0b8a03c416f8201057e0f041e3922e8b8b17a42ee85e30bae0f9437340c78036031c14f82d30156006c2e280150fe506a60d4828104f509961328d4a8d3300f431c45458b1a15642a2461ba20a186a348c45d03011a0e04a87a08497014c348824a8d031ba4062465980f21a6a32ac1c3129917be02186650489168eb0c850a806300140184565819e230220ec2f51d7d103e00e8407816a430a13ecf3b1e8637dc79f8f190da23a620dec7490e86049c010411b8e5e1f62079c6bd0f1d03be7e983431f9d0296839820e80fb086410e829e806300c43fb807d15ae23f405282110bea29ec9098ac5254216ac915888f11222af48b0888b25ca2ab45b98ad90c161e240938fd9006a1cbc8c4876a806b09f43d4403181e62ab403e8ad7209e223c84a85a30bde23ec01a80a502ce29ec409917b0aca00c43a080ee81e701f456b85a30bde03cc55e8bf5023503ce03e8ad70bde03cc9098ac481e701f456b904f111e42542f785a3077a0c8c95b859511f600d403c821114f606f40af881322f61594018865901df0704827888d218e17bc0f291ad26ca262c07980ef0efe1df437e94b2837b0c8c1de91672bd206f446396748237029453d407d8f6a01f2052c0a50f6a229a052c0a50fee229c1d68ad8814b01e41e88aad114e080c33f407d80fa185c56c83d1155a05b40528abd023619fc3fb411b875a1952052c0a50c2e2b641e88aad25ca41dc08d87f680fb185c56c83d1155a1dd447e820314f64c0c55e818b02da046c20387f700fa2b4a052c0a5157a2b1456c877b0386103c56b88a7042249aca2295ff25ca2ab2207cac5014a2af4207841d14f6062c56c8601038623f40b68ad1128a01f456984990241107630b82030cfe0092207cad9158a21543fb40a5958a2b643bd8681014a1fdc957841d127e057c1d288cd081e431c9e58a7a8d032b5c453965714f502965628ad9014a080c53d96952795029630081c30cfe0294556467f86f2432a32ad30314f517de01e95a28b8f010c4314369856a0da40834069ab4201a43428f4e8b87049c3ab45838f12))) (q (ReplayFast.packedGroup 6 0xbac7f3403780a6000408880770fae20ec01b90370afe1a8433d824b20563e0c326804b21ea40f41b1880d2e4100de1738fe6800300ac088825f1fce00047c182d3027240dc35586af0e324f14818902b0cba00dc0ae8e2908d63d040998ebf00a24dd411587d1109a10c42ae80a1052a0e3a050c33d201a5694a0580a082bb00040ae413980020b4c449869502723afc00082d3053e02ac7f3802b1c52076c18985730a9a40ec368902b278a18b441341db82723afc02880011f063f9c12f8111058e40c40d6c2f50e2240ea09cc00105920b4a000cfe7035a0b2c0008225206e04e41468fa905e20bcc75f8619207504e609c8e29000206b41658fe700561a5415381db1d7e05242a690e504120ab20edc6190b0a170412b871b12ae14eca9f4139800206b41658fe7051e0a747d482f11d7e186409c871a80033f9c0008e29051e3ea4068c2f11d7e04dc7a04001846615947f3825f005604440ed8315103a1f4c00080d083b706b474380270466159400d8fe704be00ac08881db201a0a6c14690371f520d94178857f04963afc815837521ca40849ff840a83b708bc1d98106835b3f9c0ed822f05ae06b40838fc705da0ecc80642ed851a0dba0edc1db112638a20edc1db05da40aa0edc305044a00ac872854d03b50bb611290371fce0bb409a8ebf0e22084a176c225060a076e7f3871b0ae63f1c17681db1d7d0c161828fe6844b08947f3438f9f520b9e38682f3207506b601581ad2a263f1c7f382e705220dbe1758fa885cf3f9c088825f062a20743e981ad019208cc021802b206e0b9c714800180020d96231846d088e40aa173c8a11e8106b67f3825f02223e0c0d690370ca20b9c87b8029012a38a2173c1ad206e0a7c16980ab1fce00ac41880df03b638a40228ebf0ae60ab681582138da240ea0d6cfe703b606b475f41db9fce097c015811103b60c5440e90cf055a3e0c16982131dbe40ac7148765206e1abcbf242ad83b63f9c088825f062a20743e982ad01e200aca8982e7026e04ec7149031044a40dc237800085cf3f9c088825f062a207445285650056102c24d902b05ce1c643888139206e40ec714846d0c490b9e7439031029e12d414e8ca708d240da156c2c90595076e01581db05960a7c02187b284af04cc09d82ad05a5076e30c903b01623f9c1798fa90b0a170403087af021e14ec7a0871b02660a44169402b8a8e00ac32181db1fce0a7c189870d04ae0b260998f4084af107481d4205800a2ea20edc02b05a506b638682f52075057644982d2805700ac10281ad1fcd00ae2a39031095604440ed8e29059205742b7902b2eb600ac235861f0cea40dc31586490cf64b547d48461077a095a164c1db1c5212ac088825f1fce0b2407881ad019640ac96a80d1844a40da065c54704320344065835905ce438a1acccb30d5e56d486c8dfd02d64492173c16d2c410b260ed85471b92372c165975b10ca0824a0c804b0e3632cc9e486090319076e04a803d0a8e224c0ed420580b208642a380d30d1e210c1178873040a0b2481b95270c12406486e8b750fce05d4af580cc859301641028fe701a60b2c34785470d2a1c6c1648ebf05e2206c7d442c980ae02c40878bb10d6908167f380d31d0e006c2a39031022238a4a0c8027050e081481b871b08de550c7d4824b06ea100c81042058e1a5214102428784d60a147d49485206d06b62a39031022206b43b8825f012a38a4112903708de00043ea881f000a0c52112c70d0522081681d81d185e63ea20d6c5470956044433c868302ba40acbad8e2904be4b5416440f1802e105c810408183a240f2024c16d044900ee33385bd01e20b8416f9551059a1b043d1852b01020814143856300760f8c3aa8365083634ac3a887170e261c24082805507b21c8c1e980490b2214a489281ad21b100ee07887a301020a1c01d8017082e4792143c5bd01e218c416f41058e2e158c27240818e2e1c4c040846307a60d6442240818b7a03c416f86c10f461c5c333852b059a554408283d3193602042b486f28103041407885bd0e26542c173808106b20aa4143835f800a2e92082c205020a0b9e1b282e6820b0d6407885bd0e26542c0408287020908162de80f105be1b043d187170cce14ac16695510ad615a464d86f2820b16f407882df0d821e8c38986670a5605b4102810506b20aa403c86b886b316f407881a10119081604b85bd01e20b7c36087a30cce14ac34b9418820b084404640f18f4616f4abd8d2f05820dbc1ac86670a5605b497d835f040a1ef4b33810501e108163d1866706de14ac27085bd0e7208140b687a30f790dbe3d186670c7a1af436e873d0ad21d421acd57b0e2616f41b7801f10520d94102835886df1e8c333852b09c216f4abd82c11a5e0084392873906de08160788205002d0dbe3d18667064e14aa1acc21b300e2f540f941d78c163b34293859503ae34ba1a4c58f0a890cee37482170086037c054868128921654beb920704321b8c00186af28ca02642a694e91c2619f422b812a859317bc33c9029289240dc021823d04be3f9419d902f06920b24099813d1d7a2114713802b0be254bc9ba4349a89217bc81b8fe5058a1fd47e2433b8bde512481b8fe5058a3f143fa85ef02823cfa164c043048a18b430282c886430c8414f432782da1ef2190c2d32fae) (q (ReplayFast.packedGroup 6 0x11c0e081f31fb2182c09380350366241cb8a81e517524d9454580e3094a041637b963e81e749cc5d740f1802a001407887b5175d03c600a800501e603c457b40f3802a0014101861707a22dec33f83ad175503c600a80f1000a477454540f18f6a5ab41068015000a2eac5d783ad12a903be2368e8481af00e401e82d2818f00540ae40c5802a1e243de40bf802a1ef2037c0150a86148c4e34047802a00145c44017800a005400b82d10e323f94169854d21ca3f84653846d1c2a050c097401785a612ac25c8017296e019a020c01500f20a4a01dc51101421ed40b682cb28b6225c295850321ca1cc4b308de9000a005405f87350229006e00a955a802f12ec1688fe0802b005400d8017081a031c1b4832500760b4c020817e806f15bc36a845f0885005e0de801b006e1edc0d680170cde1f9c1208009008e072c31d4047806e006c00b866f0482001c3dd81bd035a1edc3f391e5102e16f4023840d0ade0f7c6da8e531a5617cc12d8e070d621c64ac04017806e011c00d856f106e005a023c01b10e2031200bc7db035a10343dd801b006e15bc02382410cd6199400b806f0885005e00b82010cca06f401b801b06b606841f480d7106647f206bc0370f6e1e142f9406f8fea05ea023c043008e03bc1b64037835a06f400d80370fea0fa407881f90ac2010c11b821901ae015400d83e900de1034352817a81e300dc021801b0cf2512437c87f50dea5f5c95882650c8212dc3ed40378f7600da033c1c9206100de0338709006e408a033c1d1002d00de0de80ef07d2031400d80370bd222c41e2841b1d720bd463c4037818a0f1407781bd238e47941f481f9046a08dc10c801b07da178c2ee81cf0302021430786f30f8e18d431e80f1054e0184032806704461c6c3b0859f01e6005401b40f389d632cc424844881e3006c06281bd01de0fb40e783e90f8e479411b8235238e1c6435784e9088e0f7c0aa85711cfd03be07780c506aa006c0378f6506ba20dc2d9856f028e1abc040820901e103be00d80c506aa01bc165835b037a0c8c115856f009619c49b3844919661abc2bb809b054d03163db80c501de1f6c00d867923e225a423980f3088503be00d87b7020e03143ed8679020a006c078840d0eaa03ba082c6330c72172c00483cb0eaa006c0be81a4818b05cc06280f1020a006c2068f650ac2119c0838081069e084c1688ed8820b031400d840d1eca03c4102810701de0d042de8ed905a238fa062c7b7003619e40de80c50c6618242ba87e7035a04141f4422b80361f6c8628442844b0b440004213854a020202fc76300bd07260e48e8284131d8c0edce8505a23f920dec01b037a076c0d6816483b7006c36f81da840b39c41688fce83b7005c0de81ad03a3006c0788c7905a239fa077cf65010203bc1a182d11ce106f600d81bd067a103403781d12892076a0e8c2b500760d1a0dec1bd0e1207440edc01b0c6206b443e801a83a3010c89e801b002a173c3c141bd80de103400d836b00760da20d6c417002d057603c8cac8277001403c8cba82331ba47b18118827348340de83cc824718ac31b85c2823b127c22e81032d61046627a829e81ab44c406640d1869217aa050c7bb006101de09587bc80eb01d41aa8f650476077203ac00509220d9a01bc5b90aa100ae8988268800300ac00080f1006100ae015903b0e2200da02dc04301aa186414f40379fce40c40918e87023a3afc0928e291e821bbc810402b9fce074402d8e291fce00ac08c8ebf1e8200040509020805703c4015800100ea3f9c01b80770522074203bcfe700ee40847a0805b00020a9c20e80a191a61fb416540779fce00dc03b828d03a101de015800101e201d60028a8a80b73f9c02d82ef1f8d016e02d80751f51016e01b803d1fce00046e48dcb051e016cb1285b905ea3afc0a2818516f101d617e90210df63afa015c02b04be01d471482871fcd01d601b80750dee0004053825f00ae00f404e89250a5251f203ac0370002097c01e8057013a16e46e48dcb1fce0b2c0a2818516f23ea413682e7206d00de01b8fe680a719149a9404f808a173a01bc2d30056074481088d31e8100ae75f82f51fcd00a630f82d6804f1cd42fc95c6800300a4015802700022a3403a4029806e40ac0148e290e3240dc3888fe720761b4475f813b1e8100ae01b902b005238a401380611d7e00ac38c90370e22084c7f3402b8052009c03081491fce40c475f8067006e38a4000802b0036013c386903b117e13c40298204809f38a4815903108d640dc247828506bd00ae014802700c20524015876c806f01dc0138001006e028403a4037805201dc7f38037004e00ac088804f00c2019c0328ebf035a38a481b8fe7050a372c81880d11f060a7c18982c681a343949b382bf22350286399803680ef009c0008a8d1fce1c3481d802700c21072029c28104ee40347c1875b05ae0bec7e340378052009c0008053006e40dca42814880a700ac2a690e505a500de34a8027000200dc75f95430e3500de86b80298052050c7a040298052009c02d8001135100a6013805b00022022013cfa9004e38a40688fe6804f009c1358fe6804f00ac013803708c600a481590e500a640dc23790310e660b4a029c02b21ca5f941694029822215fc23590370e3240c2013c029004e3e0c74395131f8e) (ReplayFast.packedGroup 6 0x116c28685e50bbe06cc191805d238e053c3118048819b227c15180468093005422d81ef08061d7c68383950d2500ee05185d30c22177c00682df0bca1684253816d0a6e0024b0480cd104e0b8438482b70656471c01d85370b0e188c286804905464ddc4c6403b802a174c29b86110c4e00ec0f780e10eba100a01dc2df0a6e052401d40e1802a177c28080e103de167c0238403072a0a8a051c5370012582401a816d01e61c2429b850b0a0e16342cd85872a560024308861701c2011c15182a901460eec01240e184be43e444f40cd806a1b0407982de809309fc023400d8a6e0024b0480350d3a2112004c53702da002401c8709004e012476f8cef001a4712024c5370b92009e098813d1259004e06f85872a810026024803d05c21c2400482170a6e05b400990cb0c0606ac0cd81a1132644cc18d97ef0fce179c253832c8027012438480090a32009c0b694030a6e0b8401e801300ef08bc4a24013813a015c009404985c21c2401385370c220b7c024892d00ae42f47708957128a16dc0c393f32262174420880a30122400c023404985be009c01dc20300b9002629b803b0e121ed4311862105c20124004945a80930b8429b816d0c2219ac01e869903c60124295865b0d7e140c9c990ef0a1636fc22e81eb04c60fd201dc5370e1224b401d866b0d2e0b7a01dc5370e12009c05087b502da432c13180930a561b0416f815b03c600ec3b19008804f005429b816d0a721c243da80270cd601dc295881703c6012435f85032a62142c398813704c637a403d800513b101de013866b0e1200143da8a690a7214dc0b68617004a08bc0238077219620f409b928880ef00544c38b430bfa500c4c0847513b25bf401a4027802a0b843da87090a721b3c29b816d05be0014004851900ee04dc865807b0952500c4c08475006a16940134077841a0692004c6c1104e1a5c0048019238900c600a803080d3005403486e9064d01a600a80770bd205b4034886505a614fc33c86710096112480c87bc80d3032c06280cb008a01a436d842c818b15cc14f4069819601dc26a8117036a03142eb85e9008a082c02380a900d2055c06688b7029a068c0d440698e360a7c2ee85e301c207340c083e5019a0da40cb814d00d206bc34381fb10ae4ae2070c29f0bba178c2eb80e0836b005403b85e7022e032c14f84d50bba178c2eb816d036a07fc2b9871b0f7a32cc0ec82d518e60f8c1ff83d3061107660659500836b032c216411780ee02a408b40cb802a15bc33c807709aa01142f485e7036a076438f80bd027a032a0ecc01502da1c6c3de8cb3203231ca0dac0a91111031603e84df05c101de00a816d1132005403b816d036a19e41098595018a134426385eb0596005443a87bc818b00540da86790b2a084c0258219018a01dc43982090596131404a80b106b2438c80c860916ea05d442481d90fce57ac1c54209802a01dc0b68209042204ba104c07710e606d433c804b0432031410491cf0e4240642de84a321c608b46fe4209802a0c9a0dac07705a5031603b856f018a134c16940c58ade01dc062955105a60b3488240c58ade01dc16f887302da0314318417f84365a240da949480ef01dc26e84df21ba08240bf8541053d05fe00a84df00ee137486e820902da01643de87890b060596200816480ef05fc3fa817f0ade19c410c820902da088c00a86a500ed088e00a817f0ade19e410484df02da1ef43c4879d02f60eec1fe816482ff137c022817e8413137c104812d0427155400190e28413005426f84cd09ba17ac2ca86792acd051e00a814683a7005412740b9803a06040e982af0171081600a934084032114247803483f300540028c8883e706d420141d1813600d20e4c22f008d06f63ba818310b64f3a0d9c1cb07f646d20d6c01500f50696b2082d282c30584436417d8e2e21120b9c00104123d920aed5ed216a1a1c332802082ab01f4080829f059608c406c84110c1a156c0e3895e828f01e432b413b802a04ea082c015008e196414540f3a1ca2112078c01507f900d6002801501e232bc082818701e625ac01a820d0b6e282493a88bd185a32ac30183be820b00544b880f312d629a401a40f3802a03cc65580350f6a45cc65740f3802a00d430b83d1185a0de401a90cb002a03cc5a08203006903ce00a81c1145e32bc078c7b50069031e11d8672806b005407980c712e211ec00a80f30bea00d49098c84806b0054079803524e632ba01ac01501e6031c4b885f5254222340e08147006a005486397d1120e0794322896b01e2038c0829364806b005401a8c2d064603cc06389710bea4a8444690c703823ef42f3936514825f4448386f701c625acb1f80f0828f005401a8c2d179e44c41de818b064603cc06389710bea4a8444690c70382282415887df0e9600741c397d1120e07947de896b01e2038ca564035802a03cc06389710bea4a84448888b0b5628245b988ab195e32ac3c4860b024e3f6401a872f0ed60ed45d291d706110456a47818081e700540028cac81e300541d34047800a005407886b901e60054078836715ee1ae49158047243e223c84a888d0bea484c5cb81c1022a2eac9488b7b077a0c8c00a90c7120e5c540f28ba926ca2a2c07186f7117e16342384115802a03c41b38af70d7217d49098b970f12487c44690c72456)))) (q (q (ReplayFast.packedGroup 6 0x5fbc30385ed0a7200ec002800902da06b423f8243047a4cbc9f840578a6e03ca01dc00b001214dc0b690cb0b5e00ec29891870e1a4a24169813329a500ee005800905a600340b680ab1f3a584c820400d8016002414f400b80ae003400585370c42053c005862100ae00ec01a800d0a6e174ca95800901422514097822f0476011c358869f00e1015e006800b0bae174c004853700ae14242cd862103ea0b2c0a5805c80af003429b800900ae018c14e801300ed018e005803d007600d430186070bda05b4023809d0d3e00145348539047a090c9f8847e807705b4005860326ce174c29b84550b6a5fbc386848a801b05b4005860326ce174c00693bd1dbe14c2006c16d0a6e002c2e98607006a003476f850b0dee00ec29c813d035a0a2c12d839d08fd00ee29b800b0ba605b4021800d1dbe14242cd85870c065f5c06c93ed045e0a646a58621036d003601a800b02da010c30385ed0c2e003429c803b0f6604cc0d6828b04b611fc214873527e2009434f81c88077003429b800b0c420532006c16d0086036405385370016028431087ea801705b400680f900c6002c004853700761c6a03fc20327e500ee07c800d0012028c08182cb02da003425887030e0200ec3088d3100fe2512051c009014503e60058537001205b49ce87b50dee083403d407f843208ec11c818103cd01ee29c90cb2b9206b401a828b04b60e744c04049a3364e1a01dc00d02da00ec07c8049001a002c0048537002500ee006800b001214dc0b685c700271c6c30c82ca801b003400985c900260284006800b001214dc38d803b04321844165811307121d3c32283e3007a166c22e802300b9004e03d800d001614dc0b684c5113a004cb04807e802704f4009862680ff4394422803480f7003400580090a6e1c6c01d816d0c2215bc09c8539113a0ad438f807b070200d403f85e50a12161c313813d10890ad629b820d029504e6006800b001214dc38d8701014204e416581130e9e209c22a903482731724006c03b15be003200ac01502710ab600a834a80eb005403a41d7802a075a152c0150ca90a6e00a8dc2852b005418c4293802a22a212cc01504b10a2e00a839e850f00544e1427f802a0a4a134c01522ad099600a89dc84c700544c7425b802a261a12bc0151255094600a84a8849f00542e6424b802a195a121c01508e908f600a89d8846f00541844235802a107a017c015005d08ce00a96e8845b00546b7422b802a576a113c0150b29088e00a83cc84230054108421f802a24d2105c0151261082600a8bac83f7005449941f3802a28920ecc01513a1075600a89cc839b005465841b5802a318a0d9c015196906a600a8cb8834b00545a241a1802a31920cbc0151975063600a8cbe831300546614165802a32da0b1c01518a9057600a8c8682af005461a4145802a100208bc0151691045600a8b2681cb005459940e1802a2c5a049c0150805003600580090a6e1c6c380803b043203841198231001a142434881d4801b005408a803b0016002429b871b0e06086407080e50ab208cc02a8231045e1c043da816d0c22179c25384ff001a001438f81170eaa57dc71e840307da0ec419987290312167c31192270126028208bc0150432203c47684bf215e07cc8e341158902038600a800b001214dc38d87030e0200ec10c816d01c211542da93bd09164d9c33890f5004241941958403238d038629b80e101e708349f940e1806a002c07080f30d3e011a079c0a1006a01c402340e1801205b401e903501b2028e02e82ca80e301c4256407f802a0864120823d0c5a1bcc6b785e7022900ee005853700121c6c381803b05961f2c2c3862704060024165820d00b900ee00a800902da23ac01d97d70a72059201dc015001605b401d807b006a4394023869f00fe4fb429c813d08023d2203fc537108901ee02196092b92451c09e80d88077002c0b6854b007616d4b0494030132451c21e403b8016002429b871b11d61c0c0b6803521ca2114a0282f6801714dc0b6800b007601ec253807f0142028c14e8aa70225028e33286b10fc21a14286407f802a00ec03d84a50bce17940b6800b21ca00d43328537043214e411086b1053a0524a898021001a10043a984c080f714dc0b1403b8e1a14dc9f9807b0076002c29b861100ba25140f5810303de01fc2f286452c3208e479a822680ff1994a9585070d6216340c6822e80f701ec00482ca80f700ec0b680638086534201dc01500161a5429b816d0a721ed401d8133219601ec1cf800513b2260423a85ff27e1012602180de8077002429b853900161844165803b258e08340a7403b802a03e407e82190092199403193110d6257b43e2952b2e6208e42f285e7028a00ec19483f92ab9018e42982350712191412883028017199429b8219001205b428186a303d21abc22a85b52b921c34283850d0bce129c05182cb2c32018c09b80fd043e14c4005803b066643f403f90f480c71c3429b84550a0e00240b68503043207a4ae4850d094e028c165961900ba251419580628147010c09980d880930a440ae40098e260022006c01507e20fbc1988402801305b429b80092c1200d4079800c80775a94005824306aa57aa006c9450012033405185d30c22177c00682df0bca168429b87090076116c28680492aae0f2415440498a6e) (q (ReplayFast.packedGroup 6 0x1762a3854d00a700bc025804521ca052a025c035005e00a4000804b0a8e0804260870d059e014c00082cf006a0274235903308720a441798fa4809700d401780290002012c38c870d09820b3c162805d00ea022c04ed02d1efa0a441798fa2811700bc2359513087101d616780539c020a4408981331bed012e0178201026a0504388827c805f00bc0258001027e022c029803500ea5d6c00b871901de3a0203ac053006a022c0258001027e019c260846b05a23a02029c04b05a6022c09882010cca00bc165814900a61abc04f814f047e090416580b105a6209c2e08d0b0c7a081c0f581ef10d601d445840538c32014a045c02f01161534045804b05a615bc01781490d5e004a045c04b05a601a4872404b813a0b7c025814d1a4e053401a809d01f2056c050808b08da02ba0a6c04b0263153401740f98e2a012a057cde705863842045ce8105863f02025c713005e052404e82df0cd6196c68982e10402012c33c80f921ca4d9c15f85b1224e46fc08f80af220e064404580b303ad02be04e82df0cd603e4100936721ca16c432d8d13005e052415f91bf230e053c29580af21de043e30180be815f02bc0f5810e823f175435e812b10f103e60348200813b027401787170299027601786970e2a0522017c03101f20b2c04e80310f2a1eac29686e1005d02760b582d305960004018809d0f2a1eac38c802f03b61b84299811e805f04c4000809d0f561c64017827303b505be108812e823f00d487280a108da047c740416b806203e638b87aa813b1eac09f8717000101de03b802f013a15342a38029054643940a080f8813b027406640f9806a37dc79f846d1e750276017807702d6135429f8035013a028670a80f91fc902760b5802f00ee135429f8035013a1c4417980a082d700bc03b871127be05ac7c78fab05de3e2a0b5c16b05d60bcc7e4402f80ee1c5c388851105a605bc0188795026205c40be8f192bf600bc7ef417d823e0bcc74441719c2a0bcc715416f8222151c2a690e5006a0274050816f05e638520b7c2f31fca15fc7f0413f9c2a0b446f341319c123e3c08f8e5e80ef0804098813f00ee053416f856f0cf20f24153414d82921a5c0094077840204c409f814d0292053c1708047054619c402590e526ce53042d89127084601dc38d82cb016234c43e683b080ef01dc10b80be82d73ecc17c8fe8829b011c03483770a5e0b2c0a480b10c8601640a782a7029a05bc2bc8bb12611053603486430426530c304855f0bb243c40d183c324ba10940ce413f840204fc03480d2827f00a4151951305ee00a415181332a263c6478382eb1e2504c610080310e6e1eac02280a7019a086409890e526ce53042d889d50eb104c610087ab0e6e029c2578001095601a416b8131027e3f947c78fe30d6e3eca09fc1251f4a0bac7e141319c2a38241758e1080ef080409880cd041a01da098c20100621cdc3d5816d29a5044e7048e2b05fa37ba073c11306e500a60738133027a011c098813f00521e1209fc1310086039c09e81411ef20534100856f21ea034c1b0813f21c9053609880e7026600a6014870d0f0504fe9b39133220e02fa098c04701ce04f40a68cf3026604fc130876902621c34343858b1bb200040a09563071a388413b8f7f1d4635c47c2913f09663df20a6c0e70266011c09e813f04c21da4098870d0d0e162c00081411b3e36747f18e151d5a3fa42598fe11e9e44fc24286b2827f481c3898768826304c409f827b1c2904fe14082751c0104c670d8f7504ee3f4a073c0471e3204c4903871301cd04c678c8047029a37dc09f81310e363cfc136881b1e0d04c60a68df7008e1c347a18131005234148014131826224f474c414d9e32011c035828504d63cfc78386870e3243e40a6414b85ba0a7a09cc53d21965b7a089c38506e103e62368fe081e734bc160879f2091039e77b82791e7d0366803900908d2402a067cfe31fca11a47f040a38e2605f2050ce2b205a11b481c409d9c123e8c2368fa680ff1a94010407b921612f203bd0cb01cd01c616f9551059a2092030c21b000e004403083f280cb00140d2405d9f823f0c23584691c223f143148713053d012610e80a7008e0aa40399225038e44c46c4816b224257aa01dc2570015009e004816d000a0734006c9390515002e2a790cb0f6a06b44c0825b0eea06e49c3400982da14dc004800b001a00ec050800505a604c4013813d0dee1ed402485090ba601ea024d0cb0a72115401a8251035a0a2c4c0823d00925ca201dc03b006a0444006800b001214dc0b682d30b6a11547af85ba8077118c088800d001600240b6803b00ae4fb41694057812220aa01dc00b00121724169400d8b6e015c006845d0b1a16642cd800b0c221c3406694b1292a0f0c154400d8012002c16980570a6e00343a78071019e14e402e87030f961ed4157870100760874308870d019a019403b87550ce60af203bc70d26ee0c8c18f85df238e0e5c0bf4065812616fc12e850900ca177c8e382d90b3d01c6004800b05a6015c381816d128a486c38680cd04ba4ddc404405d80ba00ec0b6843480bb00ec00580090a6e05b422a85b50a62577c02282d280af003429b805700ba01fc006805700ba251410e85370ba6141c285858708ba02c43108063a4fe358c0b8801c80af015c31080570ba6) (ReplayFast.packedGroup 6 0x7c01f80170032025c043947d003a091c2ad80370f5253a404d862f19ca0a540ac81a7240500de96285d50bb61e2422c4019a6e2182c89580372465005e008801701920b4a00bc011002e015c81a4017807e006400b8179034e182c01bc0a50649005e008803f003248cc87e862f020e0d341a88339066e0dfc3c4821480270e141c14011802200e41698029006e078c7b280d7048a089c120862900ee0e24165807d0026005c3da80850ec602043ce85bd00a6101c015861d266205ba01bc01100720b4c3378011006e00e601c80ab0052004c42040398052004406b8013002e0a7c1c0862900725f5c44480cb0946426c82490350f3a0a640bd40398022005c2ed822700e1004601c80110c6100e6035871707aa0b7c3358029007a090400986e90f6a00c402e81d08023019c03582e10052005c3c48039007a016c02f8011011622b402983568117073c34c82270cd600f4120828f05c21b0405b85eb0b1e1c2c2a2405f807219ac014803d04821a6403582e10055016e01c866b005200f4120869900d60b84015805b00d6004c3d18de90052019c0ad865b00721a64335822703c61e240188017039e17ac059805e80b700a401c8699044e19ac01e8241051e1e24033806b05c2005c3e380b500b5019e0358029002e019a03ac79f10e501c637c87a880731ba400b803900e101ae3748039afae004e00987130071019e3148070807300e40358067002e01c40094067802619ac033809f00ce000c009866b05c200e400b879f0f461ba42a685f7091e0afc0a4863904824d9c11380750a2a16c42f580b30eb101d611381eb0b720f248df83f480cf004c38b803500ce004c3d1866b00ea37a401481e301161d8c06c408b802601a4bee40758026027445140678026056c04e87171145016e33586c1016e1c24068401380ea0b4c050866f00b6019c2a680130bee052404c824080cf028403a805b05a6019c331867928c9019e03a82d30c52028402d85bd011a0d8c3a6936700ce16e454140678a9a016e03a82d3011a00e401a90e50116016c0338076814301d401bc0370595016e234805a811b01d4034975a80eb00e4035c13d005100e601c80bd007201d40359513085901ae2a3806b007201d401780170c8a032c271406b817a00e6374807500d600e406f82db011a0276335809c811b005c079406b80ea01ac34e87130e2e0802035c07500d601d419d8fb680eb04bc046801700ea3bc46ac8824813f026440b409d812a205a03ac2270d3200a2035c0ab0f8d008e0f581ed0045014e1ae863e806f005c43a87a8802f1e9c305860d00a64d9c00b806b00ea00dc01a807708d2022e74082251fc101de7f282251d0900de00b80530f4e01ac01480370ba601d409781370a22026440b862b0c5a4de44e240758f4e18340298029006e544c09e80bc80d7014c033c629005100de3d3860b0c1a014c9b380170a22181c01897d700ba00d43d285b9006e18a4332848d08aa220c3578267088500de018805d006a5f5c28893670b72123c245809b08aa011c0378883006e0edc7b2405d8a4a148413f40538f4e00ba00bc0530f4e183402e80bb046a005c000405d8f4e014c05d806680a7183402e80532fad0176305860d0f4e0b4c9b38e810c0e182c03587a700ce1534002860d028e090c02e81ac80d700c43d380670f4e1e94040871905a6399c187804700520a640b940538f4e014c418802880a70a84029405d8f4e016e033814300b901460288092808716342cc858703160ef4021847129fa01461918144808b00d49ed801b800a01140c480510012098c2a7816d02ca126400485b7041a4fcc12885d728be006c07191c1089a113c01a80970272521a028c031000a01140c4816d02ca002418e8262809f011c0af811a808b185c05f404382ea08da019c005022900be169829f006622dc055802f108100ce0358028805f04f4216402b812200aa014c02f0066010c02284df0d3a19a422585550b621ddc06f80a9015a00a42c98457023e19f4766810e805300bc019804309be5f5c34e844b0b6241bc014404b800a065a021c0430066028c01a854d0095010e019804300971c4c100404380661274017403380a2012c01780330086197c050805b0069012e027804b005e1354beb405180960c1c0184043805e00cc021804b0fea173c17b4033809600c4183829f005e01d42b98fe9009e012c06d8f67015622dcab3812d00025f5c26487f309ae110476c8ead00a201dc05082550ed200cc32540778e32013a03ac02f009e012c14f80db1ece02ac45b800104c2016c01a80a12fae22243f9804709ae3b64190896f00ea01dc0f0863d0e3a1c9c40382bb1f9e20841e7963880ef19845e8875680eb19847b3833d068a502c7e7405b805e013c025853f2fad013e0258031005e1cdc02797d70b9e016c294859c809f00bc02580310e6e029c01a804f0dea10e2027c04b009e00c40178737014e049437a88b6809f00c439b802f009e1302029c0011fc610e416295131f85012e0298069005e00a4a32804a80a70174017805300ea1c6c357802880eb00bc062805300ba00bc021800300ea4d9c2b786790ce2594c2d8825f0d5e089c03b871b224e0a342b9808b044e037c0548705017e53a484e408b80fa1ed430180df209205ec36180552ccd01d610094650c3d))) (q (q (ReplayFast.packedGroup 6 0x23845b7400f804e00140b680070a92003c4ab90cb02ba21540b4400f8406009a003c00709de003c00a803102da00143da801b002628e40da4013801e004c1198203030e001c2778015006200dca968a5311c2011c433913b006a152404d979d21964eca009c00709de003c00a803102da042c009828b002e00dc2a494a50069005e04980ed24960a2a00ac5b70c2e00142a7820d0c4e29a42ea85d707a2041c01d820d0b6e061c5338335234655f406a8062801f003c2fa80070b024dea007c0130046001c00281f3050e4dec46f88e1111620640078047060200c478e803513fe088c434400f80260a1c0c3800503e6008c00a803103fe025410291a301f60f840c68151020e133c699800e802b001c009937b11c2219c143831d2276010401a853f01361abc24790d900d212543f480dc802724e4003c007006a001400a8013009604ec0d0922b00c9004eaa7801303be0704049801704ca17d4be892a100622234197923504e207c49b24017aa9e2b540234013aa9e011c30985b9000a008c1248013022e024c1d78017245a2ec200bc2111e123574b444013aa9e011c124800503a60acc018830b002614a400b86f70aad004eaa78047000a074c15980310616061c12484550a66140c2dc8041018602fc00981e92ac61564987802b1ebe396a009d11d002650ba015c011042e4a249de87030ba6179442b87a8804700141498032802b001c01a87b50036001400481a10a9216e400a8065030e080c86588bd0351005601b936914d200c2003c039007a0054002829303a60acc0118031000e03c40e580bf042e4524082802b0622015a015c00503a6146c06e83c9045e0e6c016807f0551008e0188011060e00a400d86010eea480446e918528d21e5c75880410e5e1b3c2968069064218a40674007802a00140e982b30062061c03c800700360f4408380232f6203040148e7f04b21bc49c14023800a0054149920111c21f8c0e982b3006201e40118209061629b4020852d093e54ac41684f68047001490088dd230a49048b0860103a6061c03c83c9045e214412c9383020200ac8884007802a00140e982b300620a4c0c3861308c6004410b8105000e0bfc296849f023a05dc4848411004654ac2ad91490a9606c2003c00503a60acc01882ad203a1c6438880050082074c15980310186004412f8217052601e4309800709fa040c01f931b008a1e240aa8ecd031a092c21a81511d1a041c16b83c900921fc2022c25922ee041c1e4822f02c100fe00281d303d60ae406e400783fa06ec2f38007012208c4b5d80cc802b0014049803f0066082c10f82870bea16a402287910022085c029828b1ea2147c78e944f2356011c37b877d00b6084429d8095273a3fbc34a82f501d60054761405b9e8e3d2c38c91011e91014e008852d0dda00c410885251e8d01161438aef003500fe049803f04ca16b400281c100a606cc296849f00b600c4022801b1b6e06f202dc18301d204349fb844d1345014e25580530062084406180e91d3606fc7264053838201148fa801a808b14ec00281f30382004410b8ad523e61ab49fb82e9008e1dcc12c86f7089a15941eb939d0a1a1a9435580fd076100fe0e08463000a17d42d483ab008a4874914803100221bb444681b50a7609c476d403d800a012c09d81a10b5248a40324039800a002401c80312d5a1ed40d48a6900360eb40324039800a05b400481cd0a42030c0888039040608cc8c78e4a807300140b68009039a030c08881a1006e042c12780650126070482d8183146638dc86487ff10020bcc17797d724360c2c8f087e306fa3aa40238129074a0b5c9cd40378eea007a017c60128d21e6402086cf00b200ba00fc7b5003500663c880be802f038c076907b027500561d283a9222208bc0704001800202fc92b8015243e22348638a4126ca1bdc07181df028a5f4407a82f5006207e429d85a3086500561de8bcf0316487c448888b111a004410b85ab03be1e24898832305621d2c3ef9365070e1bdc202822d20e6178c2f3872f002e1b343b384c300da008434a801d08e21d7c12986928003041c05f8015003200442d581df243e22ac448829b1116182c0a9872f10ee1d9c00881d503b2487c44682170f2209349b2877d2202000200cc1df054a487c44690c7209a494c0b14015817e041c00a8019243e22ac44692530111006600882170b56487c0e088ab111a2244863888b2fa2241c0f29365006206a407186f70a764e7428586950ba6194c3b34015817e004410b85ab03be182c09380150f123f640a9828903ba005c11b87be802f004410b815f102602ec1654015817e049c2d9860b0022085c083801f1ea20054397922324661ea4107812b0ce210bca1d4015820e16ac0ef921f087e22340af90c7046e011c1da8a3b1315004e01f80130ce24d9c87294e9241a026c0e24013aa2a00fc00b909f0cda4ce4a7490fd0906121c23e879d0f46025c906801f0136011c0188555010e1ed400c8037036e08ac00a81232726041caa58efb20ae01bc1bf8297002500de2aa859705ca061420782468033025c04d80470aaa066c0d5826916f22f5200bc017241a254c00c85d10bc21ea200cc0170032067c0cc8372803300fc00b920d088a026c02390fd0c5e18ac1139515061a1d84aa583bd1536039a00bc011042e) (ReplayFast.packedGroup 6 0x6c0088bcf0f121d2c3ef8387045a10142f1851b1a0e0cfa000c0090002001c0c5800d0c2607040058005003e005c00d83d10c024804517812102ae23744718031092e0ef41379095100609640f2832301c639ec2c385990b1a010c0078015012a00a42874017800a001c004800d000207cc0e080170fde006401880e922fe41ac402825911ca1e2400987b10dee0b8c92681b28033005c3f788bb0022085c0028007001200340c58001003e07cc0e086ed0a7606cc2ff80190dee1c0438187b111c6200c0f280e300461d9c397870d176200945e7920d004210d40634023801a070434a8bb1006a1a7c02391cd09890066006853b0022085c00280070012062c000801f273a1a5400c401f83e616b42d380350812063200cc0110012001400081f3001a001c3b3876f0e5e0e943f2802500221f246c484ec802f004410b8009000a00040f9800d000e494cb8a9365246a096401886f701c6146c00986ed044214ec944939d031a06cc28580350d2a57e42e9833f02ad000600480008027049c00887891fb20a2428d8020801b000c004804b00030014000800680131ed4004800c801f53f402894a8801b25140068003000e00140c591e7077a083420980130351003600480310016000c03281c1145e006a005c003000e002c006800f20ee07e2007c00b003e000c006800b000a003c50e88550351003e001800d000a070c00781cd00624edc92640138b6e1ed445e801a801f05b4005400d8012002e05f8011000a074c00180790096001c005803101ba08a412c81c30f02493c46e88df212a216400688d5241a06342a985fb1102125c9de8035001e06ccade97291192013a007c011042e14b408e84210e41003605f8079000e000c02580dd0452096492788dd212a49043c08079045209640e18011000a074c1de88d5241a0034208818d006a08e43ef87c9062e1cbc1ed972905560464020400d91aa266c208400b800a02fc00881d3000601e4025800701fe49b406e8bcf001603fc1108dd710c21294010400b800e02fc03c8003009603fc93680dd179e004400281d304421c0443080208007001c277800b001a00c407680170026000c085944103de064c03c83fb0dfe09643c097ab063a237446f88e10082490484a888b10ce243427c852f006a02fc002860d0f522914397818d0b4e1dac2fd8567074a6002001c00d006203b437f8ec1000a003c0058013001a00c403c800707f609643c0831d008203b437f97ab11c2219c27c80350a7e2374920890d0a5e45840e981930c2a13bc38682830bee000c00c81ed0b724c5c7958705059603dc05d94310035006600281d303ea01ec2f386a90771003e006803101da002c108800f0e223a7428e8939050d004e009800d006203b475c40138046004c00c402380160034277810b0dfe01e40038193006203b40fb89572296179c12c81090f025eac18e88dd11c201049208867121a13e401a86a92cb60ef44dc4013801a13bc08581eb002642ec030930b293e0b2a009c00d09de042c0f5800b000a1bfc03c800703261854a2089d5002e00c407680231e561c141f7863d0d8a09643c097ab063a2374470804124824614433890d09f200d4354818d004e163c07b8012804f0e841d183bd0671008e0c9875f07420ef406e4017801a00c4076800b09de001c2f480170d861c14405868d0d16008c013810b032607dc1d081af246d009e0fe82111d35008e00b84ef0d861c1434685e50bb617842ea800d006203b400580230422042c0a283e30731008e00b84ef0d861c14345880b0dee1dcc006803101da001c0c992372a5a238443384f90b7200d200bc01700331bfc8114017801a005c37f803101da13bcb798ec0802f17943b985d5001a00c4076800b09de001c007810b13aa510403c89570dfe54b418e825911ba2384020924110ce243427c803510de1aa4a4f80730b724e3a007c00d006203b4a39400d801e17d400684f30069003e0058005002e002c0028007001e06cc00c805900360f443218775020e00bc43588cd106a0962007c00b0dfe003401a80072c9a262412c886711c2008c5b7801a801b002c0068939050e07fc007402384520372007c007001a002c007801b12720a1c0c980050a9a00640d985ff0022085c03e8957011e09640e187811546038cb25807a803300443218059002d0036007801b0bea11dc00690951b1d003603c800d0022085c03e854d148a1a3c069860d06f6109c03a97af0f51005e49c8116802b0014939818c801f0064005c00f0f6a006c0058a390061002e007800b006a144c2278499000e153c00a80e301ea005c2db8022802f13bc0028257006e4f0200ac00f0a261ed4215801a8017003c3da801b002a12642ff8007000a1bfc01b8b6f11ba238453a8867002e13ec2bd88810386009c106800a804f5f2c50e8088802f003c3da801b006e2dbc46e918528d229d48cb861707a2041c00a85490b6a001c07180f5002e008e0c982072695005e2da8611000a11fc4c081fb009a5b34b6980e50646005c0ca818f06a6179405c4017a0ca0c8c2aa931700aa077445691b9010659fc1cb95a0802b003c2a484ab09de00c407680c30a2e3aec8c78e82801f05b400780310f6a006c5b788dd230a00540b48a1d004d005601b87b5002724fc00d400f803e003c01a913b10ce)) (q (ReplayFast.packedGroup 2 0xc0328013000d003e000800b13020014000800b001a03840b380091096045a006c0010016001c1de80050012045c2fa81fb00060194006921301ca44c4191967524e6006c0088bcf05621d2c3ef851b003a094c010400d801200040058005022e001c1de818b0bea07ec001806524260394898832324e6) (ReplayFast.packedGroup 1 0xa0004005800d01c2000c00d800916e6045a001c0050002002c0018009022e495c0724003801e0014000800b03f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44168 : (runProg 6 (evenMask 217) (s44168,get4 s44168 0) p44168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h31 h60 h63 h64 h76 h78 h87 h88 h94 h120 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s44168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R (R Z7701 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u76 Z809 76),Z4536,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5483,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6784 u30 30) u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z173,Z3721,Z173,Z173⟩,⟨Z1006,Z4782,Z1006,Z1006⟩,⟨Z1875,Z5696,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z341,Z4012,Z341,Z341⟩,⟨(R (R u23 Z1173 23) u31 31),Z5206,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2035,Z6030,Z2035,Z2035⟩,⟨(R u120 Z2816 120),(R (R Z7308 u16 16) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4307,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1388,Z5346,Z1388,Z1388⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),Z6352,(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7456 u30 30) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R (R (R Z7772 u30 30) u31 31) u94 94),(R u65 Z32 65)⟩,⟨Z883,Z4568,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5598,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2477 128),(R (R (R Z6848 u30 30) u31 31) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),Z4806,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1924 109),Z5738,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u56 56),(R Z7070 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,Z4192,Z366,Z366⟩,⟨Z1280,Z5242,Z1280,Z1280⟩,⟨Z2062,Z6110,Z2062,Z2062⟩,⟨(R u49 Z2911 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u76 Z602 76),Z4352,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1411,Z5368,Z1411,Z1411⟩,⟨Z2242,(R (R Z6462 u31 31) u88 88),Z2242,Z2242⟩,⟨Z3189,(R (R (R Z7531 u30 30) u31 31) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,Z4616,Z932,Z932⟩,⟨Z1775,Z5625,Z1775,Z1775⟩,⟨(R u113 Z2517 113),Z6915,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3861,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1096,Z4844,Z1096,Z1096⟩,⟨Z1967,Z5777,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z394,Z4232,Z394,Z394⟩,⟨Z1310,Z5268,Z1310,Z1310⟩,⟨Z2088,(R (R Z6198 u30 30) u94 94),Z2088,Z2088⟩,⟨Z2966,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4450,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u76 Z1445 76),Z5395,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2306 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3321,(R (R Z7598 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z4676,Z990,Z990⟩,⟨Z1833,Z5663,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6954,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3884,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4878,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1989,Z5855,Z1989,Z1989⟩,⟨Z2769,(R (R Z7248 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z466 14),Z4273,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨Z2175,(R Z6268 u16 16),Z2175,Z2175⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7411 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4495,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1506,Z5449,Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z6713,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7735 u30 30) u94 94),(R u65 Z20 65)⟩,⟨Z813,Z4554,Z813,Z813⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z5492,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u109 Z2360 109),(R (R Z6797 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z177,Z3739,Z177,Z177⟩,⟨Z1012,Z4788,Z1012,Z1012⟩,⟨Z1879,Z5710,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4024,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1206 23),Z5212,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2044,Z6046,Z2044,Z2044⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7312 u16 16) u31 31),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4329,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1393,Z5353,Z1393,Z1393⟩,⟨(R u107 Z2229 107),(R (R Z6368 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3141 109),(R Z7489 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R (R Z7777 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z906,Z4572,Z906,Z906⟩,⟨Z1742,Z5603,Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R Z6852 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1041 u88 88),Z4826,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1939,Z5754,Z1939,Z1939⟩,⟨(R u120 Z2666 120),(R Z7099 u31 31),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4196,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1286,Z5250,Z1286,Z1286⟩,⟨Z2076,Z6120,Z2076,Z2076⟩,⟨(R u113 Z2934 113),(R Z7343 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z606 76),Z4364,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u60 Z1417 60),Z5375,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2247 43),Z6522,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3209 u94 94),(R (R Z7535 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z941 23),Z4632,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1781,Z5632,Z1781,Z1781⟩,⟨Z2522,(R Z6922 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨Z1102,Z4853,Z1102,Z1102⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u113 Z2725 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4236,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1317,Z5272,Z1317,Z1317⟩,⟨(R u120 Z2092 120),Z6218,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2989,(R (R Z7372 u16 16) u31 31),Z2989,Z2989⟩⟩,⟨⟨(R u109 Z659 109),Z4462,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u76 Z1453 76),Z5406,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2310 45),(R (R Z6586 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3325,(R (R Z7602 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z139,Z139⟩,⟨Z994,Z4701,Z994,Z994⟩,⟨Z1849,Z5667,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R (R Z6974 u31 31) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3983,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4889,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1993,(R Z5968 u16 16),Z1993,Z1993⟩,⟨(R u120 Z2774 120),(R (R Z7261 u30 30) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4281,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1354 u94 94),Z5317,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2200,Z6296,Z2200,Z2200⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7426 u31 31) u88 88),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4513,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1513 u94 94),Z5459,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),Z6726,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,(R (R (R Z7657 u30 30) u88 88) u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7741 u31 31),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),Z4558,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5587,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6809 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u76 Z181 76),Z3760,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1019,Z4794,Z1019,Z1019⟩,⟨Z1887,Z5720,Z1887,Z1887⟩,⟨(R u113 Z2617 113),Z7025,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,⟨Z1215,Z5220,Z1215,Z1215⟩,⟨Z2049,(R (R Z6066 u30 30) u94 94),Z2049,Z2049⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z7320 u16 16) u88 88),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4336,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1398,Z5357,Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R (R Z6414 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3158,(R (R Z7504 u31 31) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R (R Z7783 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z921,Z4596,Z921,Z921⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6889 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,Z4830,Z1077,Z1077⟩,⟨Z1953,Z5761,Z1953,Z1953⟩,⟨(R Z2678 u124 124),(R Z7112 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z380,Z4213,Z380,Z380⟩,⟨Z1293,Z5256,Z1293,Z1293⟩,⟨Z2080,Z6144,Z2080,Z2080⟩,⟨(R u60 Z2949 60),(R (R Z7354 u16 16) u31 31),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4430,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1424,Z5382,Z1424,Z1424⟩,⟨(R u107 Z2270 107),(R Z6538 u31 31),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64),Z7555,(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z972,Z4654,Z972,Z972⟩,⟨(R u43 Z1792 43),Z5641,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),(R Z6926 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨Z1111,Z4860,Z1111,Z1111⟩,⟨Z1980,Z5818,Z1980,Z1980⟩,⟨Z2753,(R (R Z7218 u30 30) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z4248,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5283,Z1327,Z1327⟩,⟨Z2097,(R Z6244 u16 16),Z2097,Z2097⟩,⟨(R Z2993 u124 124),(R Z7383 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4475,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1487 u30 30) u31 31),Z5437,(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u109 Z2314 109),(R (R Z6594 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z7641 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨Z998,Z4768,Z998,Z998⟩,⟨Z1858,Z5678,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z3992,Z315,Z315⟩,⟨(R u23 Z1154 23),Z5195,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2006,(R Z5984 u88 88),Z2006,Z2006⟩,⟨Z2778,(R Z7294 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z499 76),Z4289,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1358 u94 94),Z5321,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2204,(R (R Z6314 u30 30) u94 94),Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7435 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z764,Z4522,Z764,Z764⟩,⟨(R Z1517 u94 94),Z5466,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2331 45),(R Z6764 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R (R Z7662 u31 31) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z7751,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4562,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1670 128),Z5591,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6824 u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨Z1029,Z4802,Z1029,Z1029⟩,⟨(R u45 Z1892 45),Z5730,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2637 60),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z359,Z4042,Z359,Z359⟩,⟨Z1255,Z5238,Z1255,Z1255⟩,⟨Z2054,Z6084,Z2054,Z2054⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4344,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1407,Z5364,Z1407,Z1407⟩,⟨(R u107 Z2238 107),(R Z6454 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7523 u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7788 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z926,Z4604,Z926,Z926⟩,⟨Z1770,Z5618,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z6895,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R Z1091 u87 87),Z4836,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1959,Z5768,Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R (R (R Z7137 u30 30) u31 31) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z386,Z4220,Z386,Z386⟩,⟨Z1305,Z5261,Z1305,Z1305⟩,⟨Z2084,Z6160,Z2084,Z2084⟩,⟨(R u60 Z2960 60),(R (R (R (R Z7362 u16 16) u30 30) u31 31) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u76 Z615 76),Z4442,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1440,Z5388,Z1440,Z1440⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z6570 u30 30) u31 31) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u128 Z3306 128),Z7586,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u87 87),Z4668,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1819 107),Z5656,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3880,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1128,Z4866,Z1128,Z1128⟩,⟨Z1985,Z5830,Z1985,Z1985⟩,⟨(R Z2757 u56 56),(R (R (R Z7229 u30 30) u88 88) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4261,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,Z5293,Z1337,Z1337⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2997,(R (R Z7402 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4489,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R Z1491 u30 30),Z5444,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2319 109),(R Z6616 u31 31),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R Z7647 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3715,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1002,Z4773,Z1002,Z1002⟩,⟨Z1863,Z5687,Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z6995,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z330,Z4003,Z330,Z330⟩,⟨(R u23 Z1161 23),Z5200,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z2021 u47 47),(R Z5998 u31 31),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 (R u23 Z2802 23) 63),(R (R Z7299 u16 16) u31 31),(R u63 (R u23 Z2802 23) 63),(R u63 (R u23 Z2802 23) 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4294,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1382 u31 31) u59 59),Z5341,(R (R Z1382 u31 31) u59 59),(R (R Z1382 u31 31) u59 59)⟩,⟨(R u43 Z2214 43),Z6332,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3113 45),Z7448,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z774,Z4532,Z774,Z774⟩,⟨Z1604,Z5473,Z1604,Z1604⟩,⟨(R u45 Z2335 45),(R (R Z6771 u16 16) u31 31),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R (R Z7688 u30 30) u94 94),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R (R Z7703 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u76 Z810 76),Z4546,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5486,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),Z6788,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z174,Z3722,Z174,Z174⟩,⟨Z1007,Z4784,Z1007,Z1007⟩,⟨Z1876,Z5700,Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z344,Z4016,Z344,Z344⟩,⟨(R (R u23 Z1174 23) u31 31),Z5209,(R (R u23 Z1174 23) u31 31),(R (R u23 Z1174 23) u31 31)⟩,⟨Z2038,Z6032,Z2038,Z2038⟩,⟨(R u120 Z2819 120),(R Z7309 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4308,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1389,Z5347,Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z6356 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3124 45),(R (R Z7457 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R (R (R Z7773 u30 30) u31 31) u94 94),(R u65 Z34 65)⟩,⟨Z894,Z4569,Z894,Z894⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5599,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2480 128),(R (R Z6849 u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1038 u88 88),Z4807,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1925 109),Z5741,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2660 120),(R (R Z7073 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z369,Z4193,Z369,Z369⟩,⟨Z1281,Z5245,Z1281,Z1281⟩,⟨Z2064,Z6112,Z2064,Z2064⟩,⟨(R u113 Z2921 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z603 76),Z4361,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1412,Z5371,Z1412,Z1412⟩,⟨(R u43 Z2243 43),(R (R Z6464 u31 31) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3195 128),(R (R Z7532 u30 30) u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,Z4624,Z933,Z933⟩,⟨Z1778,Z5626,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z6917 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3862,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1098,Z4847,Z1098,Z1098⟩,⟨Z1968,Z5781,Z1968,Z1968⟩,⟨(R u113 Z2718 113),(R Z7146 u31 31),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z397,Z4233,Z397,Z397⟩,⟨Z1311,Z5269,Z1311,Z1311⟩,⟨(R u120 Z2089 120),(R (R Z6200 u30 30) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2978,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4451,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u76 Z1447 76),Z5398,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2307 45),(R (R Z6580 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3322,(R (R Z7599 u30 30) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,Z4685,Z991,Z991⟩,⟨Z1837,Z5664,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R Z1144 u88 88),Z4881,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1990,Z5882,Z1990,Z1990⟩,⟨(R u120 Z2771 120),Z7251,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4274,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1348,Z5314,Z1348,Z1348⟩,⟨Z2176,(R Z6269 u16 16),Z2176,Z2176⟩,⟨(R u60 Z3067 60),(R (R Z7414 u30 30) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4496,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1507,Z5452,Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z6717,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R (R (R Z7654 u30 30) u88 88) u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7736 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R u76 Z820 76),Z4555,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z5494,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2361 109),Z6800,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3756,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1014,Z4789,Z1014,Z1014⟩,⟨Z1884,Z5711,Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4025,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1207 23),Z5215,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2046,Z6048,Z2046,Z2046⟩,⟨(R u120 Z2869 120),(R Z7314 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4330,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1394,Z5354,Z1394,Z1394⟩,⟨(R u107 Z2230 107),(R Z6372 u31 31),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),(R (R Z7492 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R (R Z7778 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z907,Z4582,Z907,Z907⟩,⟨Z1745,Z5606,Z1745,Z1745⟩,⟨(R u113 Z2506 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z4827,Z1042,Z1042⟩,⟨Z1943,Z5755,Z1943,Z1943⟩,⟨(R u120 Z2667 120),(R Z7108 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4202,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1287,Z5251,Z1287,Z1287⟩,⟨Z2077,Z6130,Z2077,Z2077⟩,⟨(R u113 Z2937 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z608 76),Z4421,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1418,Z5376,Z1418,Z1418⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6533 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R Z7536 u30 30) u94 94),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,Z4642,Z960,Z960⟩,⟨Z1782,Z5633,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1105,Z4854,Z1105,Z1105⟩,⟨Z1975,Z5805,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7196,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4245,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1321,Z5275,Z1321,Z1321⟩,⟨Z2093,Z6222,Z2093,Z2093⟩,⟨Z2990,(R (R Z7373 u16 16) u31 31),Z2990,Z2990⟩⟩,⟨⟨(R u109 Z660 109),Z4463,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u76 Z1456 76),Z5410,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2311 45),(R (R Z6588 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3326,(R (R Z7603 u30 30) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z995,Z4702,Z995,Z995⟩,⟨Z1850,Z5670,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z6976 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3986,Z309,Z309⟩,⟨(R u23 Z1149 23),Z4892,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1994,Z5972,Z1994,Z1994⟩,⟨(R u120 Z2775 120),(R (R Z7263 u30 30) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4283,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1355 u94 94),Z5318,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2201,Z6300,Z2201,Z2201⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7429 u88 88),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z752,Z4514,Z752,Z752⟩,⟨(R Z1514 u94 94),Z5462,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2328 109),(R Z6732 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R Z7742 u31 31),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4559,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5588,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6819 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3762,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1023,Z4797,Z1023,Z1023⟩,⟨Z1888,Z5723,Z1888,Z1888⟩,⟨Z2626,(R Z7054 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z354,Z4031,Z354,Z354⟩,⟨Z1218,Z5235,Z1218,Z1218⟩,⟨Z2050,(R (R Z6068 u30 30) u94 94),Z2050,Z2050⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4340,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1399,Z5358,Z1399,Z1399⟩,⟨(R u107 Z2235 107),(R (R Z6416 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3179 u64 64),(R Z7506 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R (R Z7784 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z922,Z4600,Z922,Z922⟩,⟨Z1756,Z5611,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6891,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1088,Z4831,Z1088,Z1088⟩,⟨Z1955,Z5762,Z1955,Z1955⟩,⟨Z2681,(R (R Z7128 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z381,Z4214,Z381,Z381⟩,⟨Z1299,Z5258,Z1299,Z1299⟩,⟨(R u120 Z2081 120),Z6148,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u60 Z2950 60),(R Z7355 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z612 76),Z4438,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u60 Z1426 60),Z5383,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6552,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,Z4655,Z982,Z982⟩,⟨(R u43 Z1793 43),Z5645,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),(R Z6927 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨Z1114,Z4861,Z1114,Z1114⟩,⟨Z1981,Z5821,Z1981,Z1981⟩,⟨Z2754,Z7225,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z414 1),Z4253,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1333 u30 30),Z5286,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6248 u16 16) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2994 u124 124),(R Z7386 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4482,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R (R Z1488 u30 30) u31 31),Z5438,(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u109 Z2315 109),(R (R Z6596 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,(R (R (R Z7643 u30 30) u88 88) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3710,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z999,Z4769,Z999,Z999⟩,⟨Z1859,Z5681,Z1859,Z1859⟩,⟨Z2574,Z6990,Z2574,Z2574⟩⟩,⟨⟨(R u23 Z317 23),Z3997,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1155 23),Z5196,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2017 u47 47),Z5992,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2780,(R (R Z7295 u16 16) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z500 76),Z4290,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1359 u94 94),Z5322,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2205,(R (R Z6316 u30 30) u94 94),Z2205,Z2205⟩,⟨Z3105,Z7438,Z3105,Z3105⟩⟩,⟨⟨Z767,Z4526,Z767,Z767⟩,⟨Z1518,Z5467,Z1518,Z1518⟩,⟨(R u45 Z2332 45),(R (R Z6767 u16 16) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R (R Z7663 u31 31) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,Z7754,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4563,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5592,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6839 u30 30) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u76 Z187 76),Z3769,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1030,Z4803,Z1030,Z1030⟩,⟨(R u45 Z1898 45),Z5732,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u60 Z2642 60),(R (R Z7060 u16 16) u31 31),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z360,Z4043,Z360,Z360⟩,⟨Z1267,Z5239,Z1267,Z1267⟩,⟨Z2056,Z6092,Z2056,Z2056⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7335 u16 16) u31 31) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z596 76),Z4349,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1408,Z5365,Z1408,Z1408⟩,⟨(R u107 Z2239 107),(R Z6456 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7525,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7791 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z927,Z4613,Z927,Z927⟩,⟨Z1771,Z5619,Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z6906,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1093,Z4838,Z1093,Z1093⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z388,Z4224,Z388,Z388⟩,⟨Z1306,Z5262,Z1306,Z1306⟩,⟨(R u120 Z2085 120),Z6174,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u60 Z2961 60),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z616 76),Z4443,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1441,Z5390,Z1441,Z1441⟩,⟨(R u45 Z2299 45),(R (R (R Z6572 u30 30) u31 31) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R (R Z7588 u30 30) u94 94),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,Z4673,Z986,Z986⟩,⟨(R u107 Z1827 107),Z5657,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R Z6947 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1131,Z4868,Z1131,Z1131⟩,⟨Z1986,Z5838,Z1986,Z1986⟩,⟨(R u120 Z2762 120),(R Z7236 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4262,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2998 u124 124),Z7405,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4491,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1492 u31 31),Z5446,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u109 Z2320 109),(R Z6620 u31 31),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R Z7648 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3716,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1003,Z4774,Z1003,Z1003⟩,⟨Z1866,Z5688,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6998,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,⟨(R u23 Z1164 23),Z5201,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2022 u47 47),(R Z6000 u31 31),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 Z2804 63),(R Z7301 u16 16),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z512,Z4295,Z512,Z512⟩,⟨(R (R Z1383 u31 31) u59 59),Z5342,(R (R Z1383 u31 31) u59 59),(R (R Z1383 u31 31) u59 59)⟩,⟨(R u43 Z2216 43),Z6334,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3115 45),(R (R (R Z7453 u30 30) u31 31) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z775,Z4533,Z775,Z775⟩,⟨Z1610,Z5475,Z1610,Z1610⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6774 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3460,(R Z7689 u31 31),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R (R (R Z7733 u30 30) u31 31) u94 94),(R u1 Z18 1)⟩,⟨Z811,Z4548,Z811,Z811⟩,⟨(R (R Z1624 u87 87) u127 127),Z5488,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),(R Z6794 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u76 Z175 76),Z3733,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1008,Z4786,Z1008,Z1008⟩,⟨Z1877,Z5708,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4019,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1203 23),Z5210,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2041,(R Z6040 u16 16),Z2041,Z2041⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7310 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4326,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1390,Z5350,Z1390,Z1390⟩,⟨(R u107 Z2227 107),Z6364,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3137 109),(R (R Z7458 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R (R (R Z7774 u30 30) u31 31) u94 94),Z35⟩,⟨Z904,Z4570,Z904,Z904⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5601,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2481 128),(R (R Z6850 u30 30) u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u1 Z207 1),Z3795,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1039,Z4808,Z1039,Z1039⟩,⟨(R u109 Z1930 109),Z5745,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2661 120),(R (R Z7086 u30 30) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z372,Z4194,Z372,Z372⟩,⟨Z1283,Z5247,Z1283,Z1283⟩,⟨Z2067,Z6114,Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z604 76),Z4362,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1413,Z5373,Z1413,Z1413⟩,⟨(R u43 Z2244 43),(R Z6476 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3196 128),(R (R Z7533 u30 30) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4626,Z934,Z934⟩,⟨Z1779,Z5627,Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z6919 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3863,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1099,Z4849,Z1099,Z1099⟩,⟨Z1969,Z5791,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z7178 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4234,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1315,Z5270,Z1315,Z1315⟩,⟨Z2090,Z6206,Z2090,Z2090⟩,⟨Z2979,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u45 Z634 45),Z4452,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1450,Z5401,Z1450,Z1450⟩,⟨(R u45 Z2308 45),(R (R Z6582 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3323,(R (R Z7600 u30 30) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,Z4686,Z992,Z992⟩,⟨Z1840,Z5665,Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R Z6972 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3886,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4884,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1991,Z5956,Z1991,Z1991⟩,⟨(R u120 Z2772 120),(R (R (R Z7257 u30 30) u31 31) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4275,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1349,Z5315,Z1349,Z1349⟩,⟨Z2177,(R Z6272 u16 16),Z2177,Z2177⟩,⟨(R u60 Z3072 60),(R Z7424 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4506,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1509,Z5454,Z1509,Z1509⟩,⟨(R u109 Z2325 109),(R Z6719 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,(R (R (R Z7655 u30 30) u88 88) u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R (R Z7737 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u76 Z821 76),Z4556,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z5497,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2363 109),Z6801,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z179,Z3758,Z179,Z179⟩,⟨Z1017,Z4792,Z1017,Z1017⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z7009 u31 31),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4027,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1209 23),Z5216,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2047,(R Z6054 u88 88),Z2047,Z2047⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7315 u16 16),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4331,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1395,Z5355,Z1395,Z1395⟩,⟨(R u107 Z2232 107),Z6384,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),(R Z7502 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R (R Z7779 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z908,Z4584,Z908,Z908⟩,⟨Z1746,Z5608,Z1746,Z1746⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1044 23),Z4828,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1946,Z5756,Z1946,Z1946⟩,⟨Z2670,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z378 u16 16),Z4204,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1290,Z5252,Z1290,Z1290⟩,⟨(R u120 Z2078 120),(R (R Z6134 u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2942,(R Z7349 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z609 76),Z4422,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u60 Z1420 60),Z5377,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6534 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64),(R (R Z7537 u30 30) u94 94),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨Z970,Z4644,Z970,Z970⟩,⟨Z1784,Z5636,Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R (R Z6924 u16 16) u31 31),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3873,Z283,Z283⟩,⟨Z1107,Z4857,Z1107,Z1107⟩,⟨Z1976,Z5809,Z1976,Z1976⟩,⟨Z2731,Z7216,Z2731,Z2731⟩⟩,⟨⟨(R Z404 u88 88),Z4246,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1322,Z5279,Z1322,Z1322⟩,⟨(R u120 Z2094 120),(R Z6236 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2991,(R Z7377 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u109 Z663 109),Z4473,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1461 u124 124),Z5433,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6590 u30 30) u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3328,(R Z7633 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z148,Z3691,Z148,Z148⟩,⟨Z996,Z4703,Z996,Z996⟩,⟨Z1853,Z5674,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6977 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3988,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1151 23),Z4896,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1995,Z5976,Z1995,Z1995⟩,⟨(R u120 Z2776 120),(R Z7270 u31 31),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4284,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1356 u94 94),Z5319,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2202,(R Z6304 u88 88),Z2202,Z2202⟩,⟨(R u60 (R Z3076 u59 59) 60),(R Z7431 u88 88),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨Z753,Z4515,Z753,Z753⟩,⟨(R Z1515 u94 94),Z5464,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2329,(R Z6736 u88 88),Z2329,Z2329⟩,⟨Z3420,(R (R Z7660 u31 31) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R Z7744 u31 31),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4560,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1658 128),Z5589,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u76 Z184 76),Z3763,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1024,Z4800,Z1024,Z1024⟩,⟨Z1889,Z5726,Z1889,Z1889⟩,⟨Z2628,(R Z7055 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z356,Z4032,Z356,Z356⟩,⟨(R Z1227 u56 56),Z5236,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2051,Z6077,Z2051,Z2051⟩,⟨(R u120 Z2878 120),(R Z7328 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4341,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,Z5361,Z1403,Z1403⟩,⟨(R u107 Z2236 107),(R Z6420 u31 31),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7507 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R (R Z7785 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z923,Z4602,Z923,Z923⟩,⟨Z1768,Z5612,Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1089 u87 87),Z4832,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1956,Z5763,Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z7129 u31 31),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z4215,Z383,Z383⟩,⟨Z1301,Z5259,Z1301,Z1301⟩,⟨Z2082,Z6156,Z2082,Z2082⟩,⟨(R u60 Z2958 60),(R Z7357 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z613 76),Z4440,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u60 Z1428 60),Z5384,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2273 107),Z6558,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R Z7570 u31 31) u88 88),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3652,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u87 87),Z4656,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1815 107),Z5653,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z6928 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨(R Z1119 u30 30),Z4862,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1982,Z5823,Z1982,Z1982⟩,⟨(R Z2755 u56 56),(R Z7227 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4254,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,Z5290,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6253 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2995 u124 124),(R Z7399 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4486,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5441,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u109 Z2316 109),(R Z6608 u31 31),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R Z7644 u31 31) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3712,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1000,Z4771,Z1000,Z1000⟩,⟨Z1861,Z5682,Z1861,Z1861⟩,⟨Z2575,(R (R Z6992 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u23 Z320 23),Z3999,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1158 23),Z5197,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2018 u47 47),(R (R Z5994 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2785,(R Z7297 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z501 76),Z4291,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1360,Z5325,Z1360,Z1360⟩,⟨Z2206,(R Z6318 u31 31),Z2206,Z2206⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7444 u30 30) u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z772,Z4528,Z772,Z772⟩,⟨Z1599,Z5468,Z1599,Z1599⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6769 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3455,(R (R Z7664 u31 31) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3547,(R (R (R Z7770 u30 30) u31 31) u94 94),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,Z5593,Z1678,Z1678⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6840 u31 31),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z190,Z3771,Z190,Z190⟩,⟨Z1031,Z4804,Z1031,Z1031⟩,⟨(R u45 Z1899 45),Z5733,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u60 Z2643 60),(R Z7062 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z363,Z4044,Z363,Z363⟩,⟨Z1278,Z5240,Z1278,Z1278⟩,⟨Z2058,Z6102,Z2058,Z2058⟩,⟨Z2893,(R (R Z7336 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z597 76),Z4350,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1409,Z5366,Z1409,Z1409⟩,⟨(R u107 Z2240 107),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3185 128),Z7526,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z7792 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z930,Z4614,Z930,Z930⟩,⟨Z1772,Z5620,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z6907,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3859,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1094 u87 87),Z4839,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,Z5772,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z390,Z4228,Z390,Z390⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,⟨Z2086,Z6178,Z2086,Z2086⟩,⟨(R u60 Z2962 60),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z617 76),Z4444,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u76 Z1442 76),Z5391,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2300 45),(R (R Z6574 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7595,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u87 87),Z4674,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),Z5658,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z6949,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3882,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1140,Z4874,Z1140,Z1140⟩,⟨Z1987,Z5841,Z1987,Z1987⟩,⟨(R u120 Z2763 120),(R (R Z7239 u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z455,Z4263,Z455,Z455⟩,⟨Z1342,Z5298,Z1342,Z1342⟩,⟨Z2155,(R (R Z6262 u16 16) u31 31),Z2155,Z2155⟩,⟨(R u107 Z3041 107),Z7406,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4493,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1503,Z5447,Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z6630,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,(R Z7650 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3718,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1004,Z4778,Z1004,Z1004⟩,⟨Z1867,Z5691,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6999,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,⟨(R u23 Z1167 23),Z5202,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2026,Z6004,Z2026,Z2026⟩,⟨(R u63 (R u23 Z2805 23) 63),(R Z7302 u16 16),(R u63 (R u23 Z2805 23) 63),(R u63 (R u23 Z2805 23) 63)⟩⟩,⟨⟨(R u43 Z525 43),Z4296,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1385 u31 31) u59 59),Z5343,(R (R Z1385 u31 31) u59 59),(R (R Z1385 u31 31) u59 59)⟩,⟨(R u43 Z2218 43),Z6338,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7454 u30 30) u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z776,Z4534,Z776,Z776⟩,⟨(R (R Z1620 u87 87) u127 127),Z5476,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),Z6779,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,Z7691,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7734 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z812,Z4553,Z812,Z812⟩,⟨Z1625,Z5489,Z1625,Z1625⟩,⟨(R u109 Z2358 109),Z6796,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3735,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1009,Z4787,Z1009,Z1009⟩,⟨Z1878,Z5709,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,Z4020,Z348,Z348⟩,⟨(R u23 Z1204 23),Z5211,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2043,Z6044,Z2043,Z2043⟩,⟨(R u120 Z2867 120),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4328,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1391,Z5352,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R (R Z6366 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3139 109),(R (R Z7459 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,(R (R Z7776 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z905,Z4571,Z905,Z905⟩,⟨Z1731,Z5602,Z1731,Z1731⟩,⟨Z2483,(R (R Z6851 u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),Z4811,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1931 109),Z5753,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R (R Z7098 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R Z374 u16 16),Z4195,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1284,Z5248,Z1284,Z1284⟩,⟨(R Z2072 u56 56),Z6116,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2928 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4363,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1414,Z5374,Z1414,Z1414⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6498 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u128 Z3198 128),(R (R Z7534 u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4628,Z936,Z936⟩,⟨Z1780,Z5630,Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1101,Z4851,Z1101,Z1101⟩,⟨Z1970,Z5797,Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z401,Z4235,Z401,Z401⟩,⟨Z1316,Z5271,Z1316,Z1316⟩,⟨(R u120 Z2091 120),Z6214,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2982,(R (R Z7371 u16 16) u31 31),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z657 109),Z4461,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u76 Z1451 76),Z5403,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2309 45),(R (R Z6584 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3324,(R (R Z7601 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,Z4687,Z993,Z993⟩,⟨Z1847,Z5666,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3946,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1146 u94 94),Z4887,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1992,Z5962,Z1992,Z1992⟩,⟨(R u120 Z2773 120),(R (R Z7258 u30 30) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4276,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1353,Z5316,Z1353,Z1353⟩,⟨Z2178,(R Z6284 u16 16),Z2178,Z2178⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R (R Z7425 u30 30) u88 88) u94 94),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4508,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨(R u109 Z2326 109),(R (R Z6722 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3415,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R (R Z7739 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u76 Z822 76),Z4557,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z5501,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R Z2381 u78 78),Z6804,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z180,Z3759,Z180,Z180⟩,⟨Z1018,Z4793,Z1018,Z1018⟩,⟨Z1886,Z5715,Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R Z7010 u31 31),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4029,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1213,Z5217,Z1213,Z1213⟩,⟨Z2048,(R (R Z6065 u30 30) u94 94),Z2048,Z2048⟩,⟨(R u120 Z2872 120),(R Z7317 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4332,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5356,Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z6390,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3153 u127 127),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R (R Z7782 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z920,Z4592,Z920,Z920⟩,⟨Z1754,Z5609,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6885 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,Z4829,Z1076,Z1076⟩,⟨Z1949,Z5759,Z1949,Z1949⟩,⟨(R u120 Z2673 120),(R (R Z7110 u31 31) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4212,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1292,Z5253,Z1292,Z1292⟩,⟨Z2079,(R (R Z6136 u30 30) u94 94),Z2079,Z2079⟩,⟨Z2946,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z610 76),Z4423,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u60 Z1422 60),Z5380,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2269 107),(R (R Z6536 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),Z7546,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z971,Z4652,Z971,Z971⟩,⟨(R u43 Z1789 43),Z5638,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z6925 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,⟨Z1108,Z4859,Z1108,Z1108⟩,⟨Z1979,Z5817,Z1979,Z1979⟩,⟨Z2734,Z7217,Z2734,Z2734⟩⟩,⟨⟨(R Z405 u88 88),Z4247,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1323,Z5280,Z1323,Z1323⟩,⟨(R u120 Z2095 120),(R Z6240 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2992,(R Z7381 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z664 109),Z4474,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,Z5434,Z1466,Z1466⟩,⟨(R u109 Z2313 109),(R (R Z6592 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R (R (R Z7634 u30 30) u88 88) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z154,Z3707,Z154,Z154⟩,⟨Z997,Z4704,Z997,Z997⟩,⟨Z1856,Z5675,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6982,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3990,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1152 23),Z5193,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1996,Z5980,Z1996,Z1996⟩,⟨Z2777,(R Z7293 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z495,Z4288,Z495,Z495⟩,⟨Z1357,Z5320,Z1357,Z1357⟩,⟨Z2203,Z6312,Z2203,Z2203⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7434,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z758,Z4516,Z758,Z758⟩,⟨(R Z1516 u94 94),Z5465,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6739 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R (R Z7661 u31 31) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,Z7748,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4561,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1661 128),Z5590,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨Z2435,(R (R Z6821 u31 31) u88 88),Z2435,Z2435⟩⟩,⟨⟨(R u76 Z185 76),Z3764,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1025,Z4801,Z1025,Z1025⟩,⟨Z1890,Z5727,Z1890,Z1890⟩,⟨(R u60 Z2636 60),(R (R Z7056 u16 16) u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z357,Z4041,Z357,Z357⟩,⟨Z1254,Z5237,Z1254,Z1254⟩,⟨Z2053,Z6080,Z2053,Z2053⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7333 u16 16) u88 88),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4343,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1404,Z5363,Z1404,Z1404⟩,⟨(R u107 Z2237 107),Z6440,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7510 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R (R Z7787 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z924,Z4603,Z924,Z924⟩,⟨Z1769,Z5615,Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R Z6893 u31 31),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1090 u87 87),Z4833,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨(R u49 Z2688 49),Z7131,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z384,Z4216,Z384,Z384⟩,⟨Z1304,Z5260,Z1304,Z1304⟩,⟨(R u120 Z2083 120),Z6158,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u60 Z2959 60),(R Z7358 u16 16),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z614 76),Z4441,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u60 Z1431 60),Z5385,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z6569 u30 30) u31 31) u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z7578,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z984 u87 87),Z4666,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1818 107),Z5654,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z6930 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3879,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,Z4863,Z1127,Z1127⟩,⟨Z1984,Z5826,Z1984,Z1984⟩,⟨(R Z2756 u56 56),(R Z7228 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4255,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1336,Z5292,Z1336,Z1336⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2996 u124 124),Z7401,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4488,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R (R Z1490 u30 30) u31 31),Z5443,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u109 Z2317 109),(R Z6612 u31 31),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z7646 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3713,Z164,Z164⟩,⟨Z1001,Z4772,Z1001,Z1001⟩,⟨Z1862,Z5685,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6994,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z4000,Z328,Z328⟩,⟨(R u23 Z1160 23),Z5198,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2020 u47 47),(R (R Z5996 u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z505,Z4293,Z505,Z505⟩,⟨Z1362,Z5340,Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z6330,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3111 45),Z7447,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z773,Z4530,Z773,Z773⟩,⟨Z1601,Z5471,Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R Z7667 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3550,(R (R (R Z7771 u30 30) u31 31) u94 94),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4566,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5596,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6843,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z194,Z3773,Z194,Z194⟩,⟨(R Z1036 u88 88),Z4805,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1918 109),Z5736,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2648 60),(R Z7065 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z365,Z4190,Z365,Z365⟩,⟨Z1279,Z5241,Z1279,Z1279⟩,⟨Z2060,(R Z6108 u16 16),Z2060,Z2060⟩,⟨(R u49 Z2902 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4351,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1410,Z5367,Z1410,Z1410⟩,⟨(R u107 Z2241 107),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3186 128),Z7527,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7820,(R u65 Z65 65)⟩,⟨Z931,Z4615,Z931,Z931⟩,⟨Z1774,Z5623,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3860,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1095,Z4843,Z1095,Z1095⟩,⟨Z1965,Z5774,Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z4230,Z392,Z392⟩,⟨Z1309,Z5266,Z1309,Z1309⟩,⟨(R u120 Z2087 120),Z6194,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2965,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4449,Z618,Z618⟩,⟨Z1444,Z5392,Z1444,Z1444⟩,⟨(R u45 Z2301 45),(R (R Z6576 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,(R (R (R Z7597 u30 30) u31 31) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z4675,Z989,Z989⟩,⟨(R u107 Z1830 107),Z5661,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4877,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1988,Z5845,Z1988,Z1988⟩,⟨(R u120 Z2764 120),Z7242,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z459,Z4264,Z459,Z459⟩,⟨Z1343,Z5301,Z1343,Z1343⟩,⟨Z2173,(R (R Z6264 u16 16) u31 31),Z2173,Z2173⟩,⟨(R u107 Z3045 107),Z7409,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,Z4494,Z724,Z724⟩,⟨Z1505,Z5448,Z1505,Z1505⟩,⟨(R u109 Z2322 109),Z6682,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3380,(R (R (R (R Z7652 u30 30) u31 31) u88 88) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3719,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1005,Z4779,Z1005,Z1005⟩,⟨Z1870,Z5693,Z1870,Z1870⟩,⟨(R u49 Z2591 49),(R (R (R Z7001 u30 30) u31 31) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z335,Z4011,Z335,Z335⟩,⟨(R (R u23 Z1169 23) u31 31),Z5203,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨Z2034,Z6012,Z2034,Z2034⟩,⟨(R u63 (R u23 Z2807 23) 63),(R Z7303 u16 16),(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩,⟨⟨(R u43 Z528 43),Z4306,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1387,Z5344,Z1387,Z1387⟩,⟨(R u43 Z2223 43),Z6340,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7455 u30 30) u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u76 Z808 76),Z4535,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R Z1621 u127 127),Z5479,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6781 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3463,Z7693,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44168 ok44168)
