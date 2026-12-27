import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s14763 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 15369576645) (lf 13872496543863466033208) (lf 1835104)) (node (lf 12282175639) (lf 2023641) (lf 3440927) (lf 139654889193596)) (node (lf 97318121824393) (lf 1925351) (lf 3457393) (lf 792714902036152340)) (node (lf 66524816023607) (lf 62129856897103) (lf 9298023787849274884120) (lf 66524816023607))) (node (node (lf 13356032135) (lf 1663051) (lf 16980599027) (lf 139650191573046)) (node (lf 972865490711117960) (lf 8120901705) (lf 3211577) (lf 9298023804341949300790)) (node (lf 16107577512) (lf 16577798375) (lf 3506557) (lf 104464342564920)) (node (lf 4228276267) (lf 13577312604388730732592) (lf 136350046027806) (lf 4228276267))) (node (node (lf 113810124955783) (lf 8781650092016033906830) (lf 14093884496544365527102) (lf 139654083887216)) (node (lf 123708011454623) (lf 2056415) (lf 3424585) (lf 9298276011418640646208)) (node (lf 64324987297813) (lf 136904835915945) (lf 92369177608216) (lf 1044925280483213348)) (node (lf 4228309023) (lf 8121131109) (lf 8264961087021922041886) (lf 4228309023))) (node (node (lf 204821) (lf 132506252353737) (lf 3547567) (lf 138550679928886)) (node (lf 1035927981128999046) (lf 2089183) (lf 3318163) (lf 1728672)) (node (lf 34638441930775) (lf 16040960235) (lf 131951596797976) (lf 12617908272)) (node (lf 1441187619047669808) (lf 8523817079) (lf 98967321215016) (lf 1441187619047669808)))) (node (node (node (lf 1204359) (lf 6912811079) (lf 136905708437720) (lf 2080894)) (node (lf 12282159239) (lf 2023623) (lf 3309867) (lf 9371765743541136310324)) (node (lf 1044931881915957412) (lf 7852630117) (lf 3178869) (lf 103364025581588)) (node (lf 35737953542185) (lf 132507192090831) (lf 92369580261406) (lf 35737953542185))) (node (node (lf 40134926082057) (lf 1062970472298791108) (lf 2072701) (lf 138551887888456)) (node (lf 1302559) (lf 16711950553) (lf 3522875) (lf 9298086854736732602422)) (node (lf 1466419) (lf 16040911015) (lf 3408255) (lf 1540256)) (node (lf 139101174472885) (lf 1085498367919587504) (lf 100066161770526) (lf 139101174472885))) (node (node (lf 122889) (lf 6510223439) (lf 140204578889919) (lf 100067638165556)) (node (lf 1008911880453079192) (lf 1663131) (lf 3342667) (lf 9298167929425630068808)) (node (lf 103915996995733) (lf 136905372803273) (lf 100065759117336) (lf 846773498109362214)) (node (lf 106115691372703) (lf 112434676557187077582389300) (lf 9298023791147809767454) (lf 106115691372703))) (node (node (lf 98966248267922) (lf 186924762071108) (lf 3408153) (lf 138551351017536)) (node (lf 31338833174565) (lf 1585320401457315920) (lf 3473761) (lf 14161526846)) (node (lf 93696104730989123407855638) (lf 1941613) (lf 7084360455804573614104) (lf 855787295239290930)) (node (lf 175926222979120) (lf 8523800631) (lf 6715425583125804515368) (lf 175926222979120)))) (node (node (node (lf 11074084997) (lf 99135754527527676485877768) (lf 2056315) (lf 131953475846196)) (node (lf 10330573028832560988180) (lf 1777753) (lf 3309875) (lf 9150593965840568942644)) (node (lf 1400970) (lf 15638241477) (lf 3424633) (lf 134150351650836)) (node (lf 66524279119913) (lf 140203773485263) (lf 1294366) (lf 66524279119913))) (node (node (lf 900812293645844612) (lf 129757137682628) (lf 1139548161054703836) (lf 138552290541646)) (node (lf 10551960982613777367054) (lf 16711884953) (lf 3440961) (lf 9298276005921082507318)) (node (lf 133602945179827) (lf 66528037642313) (lf 3539327) (lf 16375873652)) (node (lf 16912982196) (lf 16577880243) (lf 136350046027806) (lf 16912982196))) (node (node (lf 1225023082331226120) (lf 7583965257) (lf 1148555359906676926) (lf 131953475846196)) (node (lf 125355601207428) (lf 16980386013) (lf 3424597) (lf 9298276015816687157320)) (node (lf 134702859460773) (lf 8855486620552901755048) (lf 131951596797976) (lf 11140530214)) (node (lf 105565935550622) (lf 139104933028069) (lf 9298086841542593069086) (lf 105565935550622))) (node (node (lf 3691192343) (lf 729111) (lf 3375389) (lf 131956428636256)) (node (lf 57728185999399) (lf 1013431976714764496) (lf 3162467) (lf 96766150443016)) (node (lf 1107989974220161174) (lf 16980484331) (lf 9371756720948718764056) (lf 1540152)) (node (lf 106115557105825) (lf 16712130743) (lf 8265042157312772997160) (lf 106115557105825)))) (node (node (node (lf 11208302727) (lf 128107668971721) (lf 8523833459) (lf 123157516910646)) (node (lf 720660063086346376) (lf 729113) (lf 3408183) (lf 9372062981116543303732)) (node (lf 7583834161) (lf 7449944167) (lf 3219847) (lf 103365905481776)) (node (lf 66524816023577) (lf 62129856946281) (lf 109961766567966) (lf 66524816023577))) (node (node (lf 11476787339) (lf 114912858267791) (lf 1139544861982818492) (lf 138553498501216)) (node (lf 8191210140627843072142) (lf 1810643) (lf 3547567) (lf 9371846814931498893376)) (node (lf 133053122240658) (lf 108807751488355205487820840) (lf 6715326495137909162008) (lf 91270471270436)) (node (lf 8523358271) (lf 8121131123) (lf 8264952079822667284510) (lf 8523358271))) (node (node (lf 12013756563) (lf 123709085573321) (lf 3252619) (lf 105565330604086)) (node (lf 127005875314855) (lf 1040479) (lf 3424599) (lf 9150666047623862812768)) (node (lf 1499191) (lf 7315742763) (lf 98966247473176) (lf 855780690384846896)) (node (lf 1144019871287656606) (lf 1135043461982863540) (lf 9298275992726942973982) (lf 1144019871287656606))) (node (node (lf 3691241495) (lf 12618104422856315682838) (lf 3490077) (lf 136355548954736)) (node (lf 31338833158153) (lf 1013431976446263456) (lf 3457383) (lf 87970862792724)) (node (lf 31339772813337) (lf 16980484325) (lf 9297978751853001097240) (lf 127556100358206)) (node (lf 106115624206496) (lf 17114783927) (lf 1490998) (lf 106115624206496))))) (node (node (node (node (lf 1106053) (lf 125357748953220) (lf 13872496543862660726840) (lf 1966192)) (node (lf 10671546515) (lf 1777815) (lf 3490079) (lf 8264961099116549947444)) (node (lf 128104984289447) (lf 1990887) (lf 3482023) (lf 846773496901402644)) (node (lf 31339772715033) (lf 69826572574799) (lf 9371810764144247308312) (lf 31339772715033))) (node (node (lf 1122313) (lf 181426532761675) (lf 16980599019) (lf 123158724870216)) (node (lf 10671579283) (lf 5973286937) (lf 3359035) (lf 9371810780636921724982)) (node (lf 16107700401) (lf 15638257863) (lf 3539325) (lf 127554087092280)) (node (lf 172631513350194) (lf 132507192107241) (lf 138549069316126) (lf 172631513350194))) (node (node (lf 113259295359110) (lf 1712209) (lf 14093884494345342271550) (lf 138555109113976)) (node (lf 123708011454617) (lf 2056403) (lf 3457353) (lf 8855365006862502707272)) (node (lf 11363446580124630417428) (lf 136905372803301) (lf 8264898033328603856920) (lf 11006312484)) (node (lf 8523341879) (lf 8121131061) (lf 9150404802561591132190) (lf 8523341879))) (node (node (lf 3556974613) (lf 1990867) (lf 3457297) (lf 139650191573046)) (node (lf 126456052375686) (lf 1826975) (lf 3375457) (lf 950357389050527782)) (node (lf 65425170178103) (lf 16846282987) (lf 138548666662936) (lf 104465416306736)) (node (lf 175926223028280) (lf 8121147447) (lf 100066832859176) (lf 175926223028280)))) (node (node (node (lf 1204363) (lf 13893181639) (lf 1121531563521933528) (lf 100067638165556)) (node (lf 1253401) (lf 1630359) (lf 3326251) (lf 9150449850652492824628)) (node (lf 1044931881915957384) (lf 7852564549) (lf 3252619) (lf 1098959680723943444)) (node (lf 35737953542169) (lf 140203907735783) (lf 6641584558137745408030) (lf 35737953542169))) (node (node (lf 92919001325703) (lf 120960239354052) (lf 1711436586065756268) (lf 139651399532616)) (node (lf 1288081172555022350) (lf 15101272217) (lf 3350935) (lf 9150593966940080570422)) (node (lf 3691421747) (lf 16577781927) (lf 3441023) (lf 12751994942)) (node (lf 12886450356) (lf 7852679219) (lf 109961766567966) (lf 12886450356))) (node (node (lf 401423) (lf 7583965263) (lf 140204578824383) (lf 105565196386356)) (node (lf 123158188531870) (lf 2056347) (lf 3359055) (lf 9371954905720602493000)) (node (lf 134702859460787) (lf 136905372803241) (lf 109961363914776) (lf 8560081975002093977638)) (node (lf 140200686117047) (lf 139104933028083) (lf 9371810767442782191646) (lf 140200686117047))) (node (node (lf 98966046916740) (lf 186922882859028) (lf 3424537) (lf 123158724870216)) (node (lf 57727112241189) (lf 193520556818520) (lf 3490145) (lf 14966833214)) (node (lf 93696104730989123407757334) (lf 68727060930667) (lf 8264952076524132401176) (lf 12617924658)) (node (lf 106115691421873) (lf 16712130803) (lf 8264952085320225423400) (lf 106115691421873)))) (node (node (node (lf 13221568645) (lf 99135754527527676485861384) (lf 8523849851) (lf 139650057355316)) (node (lf 84628054252196339615170568) (lf 794713) (lf 3375413) (lf 9371954894725486215220)) (node (lf 1450033) (lf 15638241445) (lf 3449251) (lf 11007164452)) (node (lf 66524279119897) (lf 140203773452495) (lf 98966650126366) (lf 66524279119897))) (node (node (lf 900812294652502150) (lf 129757137731780) (lf 1139548161054703804) (lf 139651802185806)) (node (lf 105014166282383) (lf 1007691) (lf 3473729) (lf 9372062982216054931510)) (node (lf 100067639189650) (lf 66528037642281) (lf 86871619387416) (lf 6494001601647080685604)) (node (lf 1564735) (lf 16846315699) (lf 138549069316126) (lf 1564735))) (node (node (lf 3422724115) (lf 7584096337) (lf 1148553160883421374) (lf 136351522422836)) (node (lf 125356406513796) (lf 2072797) (lf 3490133) (lf 9150593980134220103758)) (node (lf 134702859460757) (lf 9150666052579047833768) (lf 136349643374616) (lf 12617826342)) (node (lf 139650863194294) (lf 139104933028021) (lf 9150593953745941037086) (lf 139650863194294))) (node (node (lf 2080563219) (lf 974919) (lf 3391773) (lf 136354475212896)) (node (lf 31339370061861) (lf 8302034753247350751392) (lf 3195235) (lf 9127264264)) (node (lf 1107986125593821334) (lf 139104396091621) (lf 7084369463003828371480) (lf 12751192120)) (node (lf 869299194305052832) (lf 17114783987) (lf 9150593959243499175976) (lf 869299194305052832)))) (node (node (node (lf 11208351879) (lf 128107132035209) (lf 8523833451) (lf 131953610063926)) (node (lf 972865490711134356) (lf 6510288969) (lf 3424567) (lf 7600923349557583544374)) (node (lf 132504104607913) (lf 7047274567) (lf 3375485) (lf 1044931881311469616)) (node (lf 66524279021593) (lf 62129722695761) (lf 113260301500446) (lf 66524279021593))) (node (node (lf 1171471) (lf 131405532684431) (lf 2089087) (lf 139653010145376)) (node (lf 8191210140077751713934) (lf 1810635) (lf 3195205) (lf 9298086860234290741312)) (node (lf 1482805) (lf 136905372803303) (lf 8264852997332330070040) (lf 792723698129174564)) (node (lf 35738356211743) (lf 8389566579) (lf 9150395795362336374814) (lf 35738356211743))) (node (node (lf 1220629) (lf 15101206729) (lf 3293443) (lf 123157516910646)) (node (lf 100066833784966) (lf 778271) (lf 3490135) (lf 9298240000213807661152)) (node (lf 34638441930803) (lf 7449960523) (lf 100065759117336) (lf 1044931877552980016)) (node (lf 139650796011678) (lf 1135041812513980596) (lf 1376296) (lf 139650796011678))) (node (node (lf 3691175943) (lf 1777875) (lf 3522845) (lf 138554572243056)) (node (lf 57728185999397) (lf 1594336947366314084) (lf 3211625) (lf 103364831641620)) (node (lf 66524279136309) (lf 1957999) (lf 7379562404179991855128) (lf 127557308317776)) (node (lf 106115489988768) (lf 16577781943) (lf 1572928) (lf 106115489988768))))) (node (node (node (node (lf 1204357) (lf 1630279) (lf 1121531563521933528) (lf 2031736)) (node (lf 10671546503) (lf 2023635) (lf 3522847) (lf 9150404814656219037748)) (node (lf 128104447402121) (lf 133056612319460) (lf 3506545) (lf 846774596413046804)) (node (lf 66524279136297) (lf 69826438291535) (lf 8265042148516679974936) (lf 66524279136297))) (node (node (lf 2751668233) (lf 1695947) (lf 17114816755) (lf 131954818023496)) (node (lf 10671579275) (lf 8120901657) (lf 3391803) (lf 8265042165009354391606)) (node (lf 131954281685160) (lf 15638257831) (lf 3359103) (lf 1310776)) (node (lf 172631513350186) (lf 132507192074417) (lf 139648580960286) (lf 172631513350186))) (node (node (lf 113260302033034) (lf 53331750412361) (lf 115457101795695841518534718) (lf 139654620758136)) (node (lf 105563922088088) (lf 1728667) (lf 3244363) (lf 9298086864632337252424)) (node (lf 11363716797751741530132) (lf 136904835899593) (lf 1245208) (lf 104464611000356)) (node (lf 8523341855) (lf 8389566565) (lf 9297978755151535980574) (lf 8523341855))) (node (node (lf 434197) (lf 1728659) (lf 3522833) (lf 123158187999296)) (node (lf 1384489) (lf 1843297) (lf 3408225) (lf 116011094638640)) (node (lf 31339772698647) (lf 16040943819) (lf 139648178307096) (lf 127555160834096)) (node (lf 175926223028272) (lf 8523800691) (lf 123156577386536) (lf 175926223028272)))) (node (node (node (lf 80273610948740) (lf 15503843527) (lf 136905708339416) (lf 105565196386356)) (node (lf 10330428896601853558792) (lf 2023575) (lf 3162419) (lf 9298023803242437673012)) (node (lf 1044931881915941000) (lf 15906709733) (lf 3375481) (lf 1098981673104474132)) (node (lf 66524816023605) (lf 132507192058063) (lf 6715371534432717832222) (lf 66524816023605))) (node (node (lf 92919001325701) (lf 129756332376260) (lf 208915598884980) (lf 123159127523406)) (node (lf 1288081174635470870) (lf 16711885001) (lf 3375425) (lf 9298167919530025418806)) (node (lf 7717969971) (lf 15503777959) (lf 3473791) (lf 13154648132)) (node (lf 138551351550132) (lf 7986896947) (lf 123155906297886) (lf 138551351550132))) (node (node (lf 663561) (lf 62128917192777) (lf 1148555360443678942) (lf 109963242962996)) (node (lf 123158188531864) (lf 9224371956932425629850) (lf 3375445) (lf 9150666034429723279432)) (node (lf 134702322573461) (lf 136904835670185) (lf 113259898847256) (lf 96768163708966)) (node (lf 140200686117023) (lf 136905641320629) (lf 8265042151815214858270) (lf 140200686117023))) (node (node (lf 98966248267908) (lf 186924762071060) (lf 3473689) (lf 131955220676686)) (node (lf 31339370061863) (lf 193520556818512) (lf 3514795) (lf 81372987424776)) (node (lf 855784546461073558) (lf 1639371844329750628) (lf 9150395792063801491480) (lf 104465550524466)) (node (lf 106115691421857) (lf 17114800375) (lf 8264961092519480180776) (lf 106115691421857)))) (node (node (node (lf 4764852231) (lf 128107132035271) (lf 8389615723) (lf 109963377180726)) (node (lf 10330573028832560988168) (lf 729161) (lf 3506485) (lf 9150666023434607001652)) (node (lf 4362477609) (lf 15906676933) (lf 3506553) (lf 11141382182)) (node (lf 35737953443865) (lf 1080995317913796814) (lf 100066161770526) (lf 35737953443865))) (node (node (lf 900812294652502148) (lf 100949364644900102929465414) (lf 1139548161054572732) (lf 131956428636256)) (node (lf 8191075032088930599054) (lf 190223699656778) (lf 3506497) (lf 9372080996614564446262)) (node (lf 133053122248883) (lf 62129453998121) (lf 86871619387416) (lf 747687701855387684)) (node (lf 4362592311) (lf 9224480056519836713138) (lf 139648580960286) (lf 4362592311))) (node (node (lf 10403094675) (lf 15101206735) (lf 9408965512754617893054) (lf 138550545711156)) (node (lf 1368103) (lf 794719) (lf 3539285) (lf 9298239990318203011150)) (node (lf 1098981675319574676) (lf 9150666052578913616040) (lf 138548666662936) (lf 104464745218086)) (node (lf 1144019871287656606) (lf 136905641205941) (lf 9298167906335885885470) (lf 1144019871287656606))) (node (node (lf 3691175955) (lf 581655) (lf 3440925) (lf 138553498501216)) (node (lf 26940786647049) (lf 1013431976714764448) (lf 3228003) (lf 96766553096206)) (node (lf 1107989974220062870) (lf 16175177957) (lf 8264961083723387158552) (lf 12752224318)) (node (lf 106115624304816) (lf 16577880247) (lf 9371954888128416448552) (lf 106115624304816)))) (node (node (node (lf 13355835527) (lf 8560262138234951729288) (lf 1040507) (lf 136351656640566)) (node (lf 972861642219094152) (lf 8120967257) (lf 3522871) (lf 8265006136212335362102)) (node (lf 12886352040) (lf 108203214782563847118569510) (lf 3391869) (lf 11812470832)) (node (lf 94300641436780481776877608) (lf 111225344864161882050265136) (lf 123155906297886) (lf 94300641436780481776877608))) (node (node (lf 5301854223) (lf 8781650092566125297862) (lf 14093884496544902529118) (lf 136355548954736)) (node (lf 106113677910169) (lf 2056413) (lf 3375433) (lf 9298167925027583557696)) (node (lf 64325255864371) (lf 132506789404841) (lf 9150296712871999160344) (lf 8560081973902582349860)) (node (lf 69823350956087) (lf 8389599349) (lf 9297969747952281223198) (lf 69823350956087))) (node (node (lf 172051) (lf 16174948553) (lf 3326211) (lf 131953610063926)) (node (lf 126456052383911) (lf 1843423) (lf 3359067) (lf 9372081019704308629600)) (node (lf 31339772796967) (lf 7449960491) (lf 105563317338136) (lf 11811618864)) (node (lf 1581121) (lf 1135043461982748852) (lf 98967321215016) (lf 1581121))) (node (node (lf 10671562903) (lf 1827033) (lf 3359007) (lf 139654083887216)) (node (lf 31339370061833) (lf 1892581) (lf 3178861) (lf 10738630676)) (node (lf 35737953558569) (lf 69826572574827) (lf 8265006119719660945432) (lf 35737953558569)) (node (lf 1613893) (lf 2039929) (lf 1638472) (lf 1613893))))) (node (node (node (node (lf 1138823) (lf 5302198343) (lf 136905708437736) (lf 2064508)) (node (lf 12282224791) (lf 2023647) (lf 3244331) (lf 9297978767246163886132)) (node (lf 128104447385737) (lf 7047258181) (lf 3539313) (lf 9002812830075578630164)) (node (lf 66524279136281) (lf 140203907735787) (lf 9298167903037351002136) (lf 66524279136281))) (node (node (lf 4899151881) (lf 1925323) (lf 17114816747) (lf 136352864600136)) (node (lf 2326548) (lf 15101272265) (lf 3506491) (lf 9298059833138968330294)) (node (lf 131954281685160) (lf 16040911047) (lf 3383707) (lf 104466222415934)) (node (lf 172631513251882) (lf 132507057856721) (lf 98966650126366) (lf 172631513251882))) (node (node (lf 113260302033030) (lf 5436465225) (lf 140204578889967) (lf 139654889193596)) (node (lf 123156108132504) (lf 2056395) (lf 3293515) (lf 9150593976835685220424)) (node (lf 103915996995749) (lf 136904835899561) (lf 98966247473176) (lf 792724797640802342)) (node (lf 69823216672799) (lf 8389566517) (lf 9371765731446508404766) (lf 69823216672799))) (node (node (lf 99516071190661) (lf 7852302357) (lf 3375385) (lf 136352327729216)) (node (lf 26940786663461) (lf 1585320401457315920) (lf 3440993) (lf 1098994319367241776)) (node (lf 93696104730989123407855654) (lf 9224444023324234301610) (lf 6715425574329711493144) (lf 855781789896474674)) (node (lf 1441187619047669808) (lf 8523800679) (lf 139649252048936) (lf 1441187619047669808)))) (node (node (node (lf 10000343173) (lf 1035941177416278150) (lf 136905574121688) (lf 123157382692916)) (node (lf 10330573011789929414664) (lf 9076798002143725928598) (lf 3227955) (lf 8855446060660679245876)) (node (lf 19999309867) (lf 16443580645) (lf 3408249) (lf 12617678868)) (node (lf 31339638497305) (lf 140203907735759) (lf 8264898036627138740254) (lf 31339638497305))) (node (node (lf 110512261243017) (lf 129757137731786) (lf 208915598884972) (lf 136353267253326)) (node (lf 1288081174635470862) (lf 14564270233) (lf 3408193) (lf 9371954895824997842998)) (node (lf 11289920813158069854226) (lf 1908841) (lf 3506559) (lf 15570567272)) (node (lf 16913006781) (lf 16443662515) (lf 131951999451166) (lf 16913006781))) (node (node (lf 663601) (lf 6510223433) (lf 1148555360443547838) (lf 123157382692916)) (node (lf 125356406538405) (lf 1843421) (lf 3391829) (lf 9298239987019668127816)) (node (lf 103915996881045) (lf 9150666052579048063144) (lf 123155503644696) (lf 1044926379994841126)) (node (lf 140200551833759) (lf 139104664576181) (lf 9298059819944828796958) (lf 140200551833759))) (node (node (lf 2080579607) (lf 974937) (lf 3522841) (lf 138552290541646)) (node (lf 57727649128487) (lf 123709622460577) (lf 3539297) (lf 90169080578056)) (node (lf 1107989974220161190) (lf 139104396091627) (lf 9297969744653746339864) (lf 104466221613112)) (node (lf 106115691323553) (lf 16712130791) (lf 9371765736944066543656) (lf 106115691323553)))) (node (node (node (lf 9597689991) (lf 128106595131529) (lf 1024123) (lf 113261912113206)) (node (lf 10330573028832560971784) (lf 991321) (lf 3522869) (lf 9298239976024551850036)) (node (lf 62126769446953) (lf 16443547813) (lf 3187075) (lf 11409817642)) (node (lf 66524816023593) (lf 1974385) (lf 105563719991326) (lf 66524816023593))) (node (node (lf 10403045515) (lf 100949364644900102929432590) (lf 1139548160517701820) (lf 136354475212896)) (node (lf 8191210140627843104918) (lf 1827037) (lf 3522881) (lf 9298059838636526469184)) (node (lf 133052988022930) (lf 66527500509225) (lf 6641539518842936737816) (lf 8560036937906308562980)) (node (lf 4362592287) (lf 2007157) (lf 6715425577628246376478) (lf 4362592287))) (node (node (lf 12013707411) (lf 16174948559) (lf 3227907) (lf 139650057355316)) (node (lf 100616656707719) (lf 778319) (lf 3359063) (lf 9298276019115222040654)) (node (lf 1098977826827436180) (lf 7315742795) (lf 139648178307096) (lf 103365904629808)) (node (lf 139650863194270) (lf 139104664461493) (lf 9298239963929923944478) (lf 139650863194270))) (node (node (lf 2080563207) (lf 974871) (lf 3473693) (lf 139653010145376)) (node (lf 57727649128485) (lf 1013431976714698912) (lf 3309923) (lf 12617629710)) (node (lf 35737953558581) (lf 16980517101) (lf 9150404799263056248856) (lf 16376103028)) (node (lf 106115624304800) (lf 17114783975) (lf 1474612) (lf 106115624304800)))) (node (node (node (lf 11208417415) (lf 8560262142083443769480) (lf 17114833147) (lf 138550679928886)) (node (lf 972865490711134344) (lf 6510288921) (lf 3178809) (lf 9150449851752004452406)) (node (lf 131954281685160) (lf 16040927463) (lf 3416479) (lf 11946688562)) (node (lf 94300641405253634983526424) (lf 13577312605488242360368) (lf 131951999451166) (lf 94300641405253634983526424))) (node (node (lf 113810124955787) (lf 8191291231262545068174) (lf 14093884496544902398014) (lf 138554572243056)) (node (lf 123705863954585) (lf 1810587) (lf 3408201) (lf 9372026958916594040896)) (node (lf 64324987412501) (lf 136904835915977) (lf 9297870665461944008728) (lf 96768029491236)) (node (lf 69823350956063) (lf 68727597867061) (lf 7084369466302363254814) (lf 69823350956063))) (node (node (lf 3556974613) (lf 16175079633) (lf 3350935) (lf 136351656640566)) (node (lf 126455112851590) (lf 1827023) (lf 3391835) (lf 9298276037806919712880)) (node (lf 34638441930791) (lf 7181262891) (lf 123155503644696) (lf 1098981674983522352)) (node (lf 1441187619047669808) (lf 2023543) (lf 136350717116456) (lf 1441187619047669808))) (node (node (lf 10268893319) (lf 1777863) (lf 3408159) (lf 139654620758136)) (node (lf 57728186064937) (lf 1990885) (lf 3342701) (lf 738671706507608084)) (node (lf 35737953558553) (lf 69826572574823) (lf 9150449835259330035736) (lf 35737953558553)) (node (lf 178127595176005) (lf 13872496543863466164312) (lf 1687630) (lf 178127595176005))))))
set_option maxRecDepth 524288 in
private def p14763 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x233602f83c30fb9232e16e80c505e923260cb81950aa5231e03087dc918b0b6c0f384ad0962149c289847d0a2202b413b840291871f04257471b8bb618f408b8355023e1c6a3b2c5db032e224c17e87650c4a0cdc3ad476586661d92460c207042122fe1db87d4917b0ac420448bb881a0c8c14748b9876e22de03287d4916b0fb420448b380ca029a458c13f014d1246248845b8002138422d448585b61212457c18903c522b6037809087470e8c219477f85b6071c3bf44d389da134a2cbc5a10b2e0b742ed82ab05e2045412f859f024e0ccc3b2879105f9119625c8464914306540c485468997149c265411d823a22843ac48ab8bb604543ae48a985a2025e16e80bf05560bd2046c09704e20232453c40510621f2a452c29700ca228e1e1826c914317e40de8608913f140c280489d85060a34204489b85a60ddc218489987de0cec202489780e220e244ac2e107da113a449c1170c05224608a888f83d2223625a84ed09d615fa445c29910bd222642d888789d613b425a81e88a3b0184053416f880205bc28e4885836e01bc3dec1e30f7a1faa441c7ed095d220620e81c50f130b643c447f385b21fca43fc06110e921f61df87cc90f70edc219485785aa104c42b487980ca0f0c3ea416f8a3e143a0b6c16d051a05ba1ccc41307c20a5c1de839890ef105c1df842c8f131e24056486587f20b8443247d9883a1f6243ac3bd04d9204615283bd1045133e1f081b90fe50ade15f82b710210e6613684cf09a6147c276850f0a5214841ff843d073210aa439c7970a1d1f7e1f087de8f9b0b5414e87cc90e3068c24c886f8a3e1292436c50f080121ae3ff850c89af149c26b827890d30fcc1fb830484c30b7413082a705e1219e25c84b690cb107c2274863804e0252430c3b702a9217e030809081430b6c0e380a08f070f8c0bd878290bb06a40fd485b853a0baa42cc2d507c610740e18857887e20041754855836a078a429c12b03452146150833108051f660e287d885cf0a6c12682e6909f0fc4204484d859e212e12f82f086df0d0c1b783049093017c053484784ea023a422c027011d0dbe1b784230861210e18980ce8f5b104c0e280a70f5a1f62420c0a70f5a149241fc2e30392204c19680a30019028620980a10efd20f614d824f05d120ee0948170905712b425a852709da11f4275882b015912163fa806f09de02b425c84848937144c24d4839853e1fd404884e70fef144c23540a181421fda3ddc7bb0a4920de0d78728906b0b840e680b70596113a40ac81508f920ce2138425060920c613184250769120e241880503c920be27684ea905b015c09947b1814e1f04234478f80de1ec405640358f1e0242019c033000600d23e5c3430f9520ae13882ea905312e4277482782561daa412c3cd07aa0c1240ec3ed05c20f2c1e8841f1039208e03087d490430c3c1ed481f882e10b240ec44d10370e1c1c5830490330ac404d481782f205a2407c2d9101d205629384e28fb30b643ec481385c60724408c087016d203e17584e30a4e1f6623e85250fb1203615887c88fbb0a643ee449d89721272405c57f1013078c403c4eb100b13b425a4803855a0d24206480189c61ffe29385248ffb0b4c1bb84368ff70b641f481bd087d1fe603287e28fef0b641f481c7087d1fd614f82ea8fe710fc2928527095a078a3f8c4170fdf0b6c03c812b0382068c252851f08fe02b23f6c51f0a391fae16d81b701591fa626984ed0a4210b23f3c42d0f2615fa3e8c2b10fa1134628984d08fcb06bc1e981aa8fc70a4c3f0c26d0f3215fa3efc2d908261edc21f851d0a3e14a23eec26d01221f6e267851f08d11f660568277087d1f5e267851f08fd1f5613687d389a2144c23a80a68fa302f403e809a8f9f0c7c22647cd885a0bac3c9c7930a391f2e1f682e106760c14213838708991f26040809a8f8f0f2c1e883048d3f12d434f87c589da120a3e1c795014d1f0628f84728f7f0b4417a451589d613b428a47bd88fa1eee29384ac8f7302041fc81708f6f104c21647b582ae102c008831301a11ece3c287b1814e1ebe23e87ad8a4e11c2196c0a5016d0cae196832b051d1eae1fc844e86030c043d4c01901bd1836156828e8bbb1834305817d0bb91e9e0db85908f4b0c94081849e8bbf015c0a684c289ff0fc4156834d081513f60db81b50b6d103e1878350880f101c140840e88df0b4c21a446188c211ba247c48f0a16121a219c433057a10e227ac021051d127e00d80de88bf117c27f448d89fa0db200ec01d04760c9c10742bb811205d2119c48d0a2e127a116c233057608b2261c3af026d116622c84f505f5011e0998135000a0bfc06940458a4e11f2003c045000e011a1aac5df066a189a1a9c50309850bf61aa82fd06a51e8e08c85608f430b7415482f4844b0b7412a8225047d1e7e3c380bb014a00323cec2af01391e6e157809e8f3313943cbc51f099d1e5623987938a3e13923c8c2dd04b60b3c17843b3876604da3c7c47d0a4e119a3c6c3f903ad1e2e158809e8f1310fc050c48309da14ba04cc0a1050602623c3c083014602ea1bcc37106f20c123c2c2db0d3d1e0e09581688f0304ac0a2469f83761dfa2bfc2d505260baa2bbc5770f021a7c0bc868a8aef15fc2bb81770ad91e060c5817f0d091dfe03c80ac8efb0b54129829f05cd) (q (ReplayFast.packedGroup 6 0x7860cb860482cf0b544444053823a17ec2ed805303c2096414882a9055a059c24942598bb617ec08e805303c222842fd80530bb6047413e82590aad09f620e81b904f6045c0ef87f3096209dc137851308d6217c2a2427b8aa2096601287a683c323240f086450c82155c08b8333054a07a425885130a2211ac201827710bd0786464841d0372133c31e8553022e077c3f984b104ee09bc289846b10bd014e2fd85db00a6078415882ab055e0cda0f0c053023a17ec2ed81e104b205f40c4827b1152224c09388f703721d8c3b081d507e2050a13dc5db0c6a18ec30c860f022e10740dc83f101020f4c0f284ad095e149c28f84a308e6068c053812900b61ed404e42598bf6047402981e10bb609ec320863b022e22a42d2812705b606dc12c81df0d3e188213dc5db0bf6047402981e1037218044548893024e09640ea875884b30fc40a1875683c304742fd85db03c2065c0be88ed0c8a18f430e81b9022e02040f284ad095e149c28f87d908e6168405380bf00b6026a0f0c5fb00a604742ed827b03c21914320863b022e0ccc3fd80bf0b4a06dc3de82711189078616c841d0372133c0f0863d05ba0b4408b81e90fe612b413b85270f7a14942d08441017e0e0c17982590c5d09ee2ed82fd066e09ec32286410c56045c19982a103d212b425885270a2611f4288840304ee1fac2d280bf0e4509ee17e841d0372133c3f982770f7a168405f871a83c30b6431b863507c2045c21f87bb03c1014e08e85fb0bb6014c15888eb0c8a065c13d40538bf60b9408e85db04fa065c0be818911da0b9c19a805311d61904310811707e202042bf840b09ca13ac19f851f09da11cc25a80a703ca016c0d9879d02e2085c10d813106f208b2029c2d50c22184c08b841d0372014c0f2826f096e10fc25c8530866b0f4c475861285cf17ec08e827d0bb605f40c482e5032e23b416a829300a6190431586210c26045c126833505ce0fc404083d309ca13ac273851f09da144c23984b50982029c0f2805b036e02742d2802305c6049c1088213040a099c373828e875b108c210830484fb17ec08e85db1172190408b888e84f70b5442d84eb09da12d445c81e9022e190208ec5fb0bb60eb408e82b104f606542a2427b875a047414882b10bf60aa42ed82ad0926059c20f828104fa11341c3838b0f8e12642ed82b1083e0a0413e844d0a8a0e1c1c587c70746101c140827d089a09ec1d287cb076a05240a380610f4e1bfc07a8700894b144c260449983560e8e1d184068927188c2a78029032a1e9a0b3c8bf032a014c2ab411d875a047420f83ed05c2113420483cb07a2206a0a1c7e50811047608e88ef075a0d242fd85db11a223542ee88050c76183c30c81b900ca0fa4469812b094a128c28f8527095e126424981df02ce039c0a145dd8bb606242ee48058692234446a88b90c26188403281b5014e11e4402811503bd04761d685fb0bb6047445088bf0bf60eb42ed88e311960b44171884a91c7228431188af0a9d22860be81951142236c2a448bf91ca22e60dc88e8823b0eb42fd85db117204740be88e30c4622fc30c411d8bb617ec1d688b9023a238c31d411d8bf60eb40dc88f9023922fe1f888db0812183c0328295117d04762ed81d711ea045408e48f98bf6176c1d688b91152180245cc8b902fa0624149805311ef188446d8612917322e4474860891eb236c3b7c1ab0edd22e60dc81b50c56188414d83f111b6102445c861291d31074029826f0fe5145646181de875b176c2fd8515075a107c140827d089a107c16988e8875b0a441d682a7055e232447b82d500a619142ab885b11e701843e1447b897211ea1d6c3ad119223942678553115e189a472c5570c5622be01487a780c21ec404643ad85220aac1d683368a2b17ec2ed88e50a2a23cc47a8605083e1e9c3d588ae91eb23bc46488f511ef18ec267863691eb232447a85530c8a0a7c02948f585aa216c26784e50aae23c628f84730a39232e16888ca866f0cdc31148e58bf6176c28a88e511e223ce477860091e318143d3c2d5032e216c27584ed096a1e9c0f148e5915218042fd851511ca107c3d585db0c0a22be16a885b09d613b425a88af036a17e2472c5db11ca23be168826091cb2394476c6370c8a23ae149805291cb065c47284cf0c7523960cb82d510b613ac27684b5022a07a2470c05b014d145647282e111c2176c2fd85150c0123a61bb87fd086206ac473c3cf07ae206a472c5db0bf6145447286270c56065c267c2d9099d23962ed85fb066e238e16e88e185a2212a267c41d099d0cde31b863b066e0a840cb83e1083a06e446fc4030a1a237629382d90a4a10fa3fdc2dd0f7d14563fd841f0bfa0b5414d88dd07be237c0cb885b066e145246fc8dd07f218740da82d5115e12d427684eb10792376170844f089a06cc1c788dd09d613b425a88ae91bb0a6c16a885b05d2091431748af8c0a065c0f147fb8ff6189c315829d00a51fee14d83ad8c12014e16a841d03720bac27184e509d6149c28f84ed0946149423984b5034606943fd843f0882029c4578053075a0d74087848f891e04ba28ac5150805236e1f883d30811236620e82d903860fa421f48d7883a203e0e2880f04e209bc3c448d587e21032469c41d0386214a468c3d3080d233e0c283e308051eae17181cf0f55) (ReplayFast.packedGroup 6 0x12ec25085a10c6720e430e44bb8c42029c2d2807107ba11c2250c2a9053201843e9826d076e22d20ffc2cf073a0b7c3158255004e145c319419d804a009c0ce81ff09761282435c545107e180223ec45908f9219613a854890bf191434f862090b710e40f6841f08dd07d6192843303ea0c3408183509083210446c43a1865e044c1d048598fa6050a10ec07100c2029c4118475076e1fdc268888b011e09ac0c18023004e07f42ed821d0c4521362a9884b877a047a423c1870a0120fe03080a70f2b1e540b3483d80c220e60e084da8747107c40e83ed087211340f683a29063100c304482b82f20242414c11b03e9201e1c7823c900b20542bf47a7883e0fb421c844d03da22d4206843707a20f2c18f87a68ff70f1c40f47f5836606523f9c04504e91f961f888b503961034227845307aa1f6618f88328f9f0fb413a854903961efe2278453116a103421384250f7b0c7c18783048f77023c013862887bb01141ee47b58afe0704271804508e51e9e1b083048f3f072c419844e81eb03d43ae439385320a4c2a7439187260e44182403f814a00fc05a420f841e0a3a27cc07909f11e4643983fe8f1f105c15a44a9834612a4291478b905e049a218c3ad08611e263e080a680ff20bc176402b805601fc380428d851a026a3c3c03d015d1d96158834b08190c561a58406845f080c18a822e891b0bec246435786ae0ad23b1c3ed08191d6620f875787da1132145c27f05160272391c3e909d51c6e1a383048e030ac404e46ff851a027a373c07d013d09d60e08472846f08dc13a84b884830a24120469f80e2061c445462f839e02da308c1c50329124e16c807107d2124c297843c8a2f01bc01e808f0fee145a2eec28d016d0aee15d826c8423084c1088267108d165e16382308a4f0fe40e784548a4b01bc055c03d0155147e144840c812b0a940388187012a1f7423483b70f2e10c413582c703fa08a228cc3f502620bd21c4c3890479145e24080aa89f71074256c3e1087d0256038818701290ce619c84ad09f5143e28784cc8a270aa416f451180de12e2287c0450971142e40081268a0b1394174450387c213ae209843e843b0ab41a684eb04390f760e080ac87b30cbc20542ff87ba0bfc1ec450185320ef413687dd0f2e09dc43644f9883a07043c444f785d21e6413644f388b612da278c3f9089d13b6152806102860aee3ed808e81af035c15d44eb8512102a1b7c33b06dd02ae16b80aa89c30ac40f044df810e20fa26ec2d51071136e16d878e89b30b5441544c985c61e7a263c29d10b1131616a883c89830b5442d40af85b602ba176c2d505d910fe16c843e89730b6c05540b185b602c2220c2d9088110f616c843c888b0b64222423785ae08da11ac2d7046912a625c84a8892f12e424b449389da124a23cc4ed08f1115e2858456895b146425644bb8a3212ea18ec5030639118e281846284f3144c13c44ab8a26144224cc51f09310ad629382b48947149c251445d89561172111c4e104450bee28b82fa863b13e418e42fb89e20bea25bc4f705f512b627982fa856b137415a449989be0ad213cc4d904f1124e26d82788447131c111447d898a088a22ec4c90445000622e800088af115c000447380f202b616d80ac85d30b54174444380fa02da1dac2d908850cde1708336865b0ac446a42f785c60cb217ac26307690b7616e82f685e30b7417a42df85ba0bc211fc2df047d0be616e82f8847b0b7c11e424185be090222ac2e108a91136170844c88a30b84228446b81021e2a05cc2e3017102d617180b4816f0b8c05b444f85c2113a229c2e108a50bce15382f28873107c44a440383962192200c3f310610e76153879086f30b8c3c34373884e10941c587cb104a101a05dc2e301750d5643584008127008c049433787ee1f3a19ac41f0f550bf61b983d70871082e16f820b051d0bce16e82cf04b60bca175c2d50306225a173c3c7116d0a86269852084fb0edc203427b85ba21320f0c3ed081210341e687ca82cf0b543fa4143854a21fa093c2d505d5047e20b87cc823b143c1ff40538bb617ec0a18167024e014c15482ad0925014e08e8053083e049c44a83ed05c2113408f837b0366050c2fd85db114209ec08b81df0966140c28081e105a20bc412182590fca1d5a12cc40508620cbc1b4839c83c3176c2fd812700a6050c450841f112a06cc08e816704f6045c0ef84af0a3e11cc28e854e832b0b6c03780ac824f176c2fd811d0286232409388aa82cf050c029841f023a17ec2ed82e502ce22540d9811f03c20a44156825902fa06542a485510f56045c064871c84b30b5412c811703be201c17542598aa222bc31241e1883e059c44a81b31142224c44681de82cf23240b381e10c79059e46482d5022e059c0f48553096e20a43fa414380a604742fd85db02860a0414882b105560abc17e82590c6e18d40cb8333022e049c3ad4259883e0b842ed82d504b2045c17584eb09da12d428281e503d206cc0cb84550c4e0d541bd824d849a0e7a12cc63d032e078644981668287047402981e107da047c2fd85db0286096408b876084b3047430141e18bf6176c0f085fb00a6096417085db04fa045c30082d10f7e02fc2cb81b703be12b4293847d0fd609c43028333118909f62fd811d04b218f431a81270f221d9212cc5db1122))) (q (ReplayFast.packedGroup 6 0x229403282ee87bb0a5c43c43bf858e11421d4c8d310de14a446c4373825607044388372874f0e9c1788281050620d21d3c2bf057a07342ee83a3839a113a12fc2cf04bd0e4e03086fc871301c4463437380f20dca1bac3bf023d0dce0e0878286ab0ef4191c7e904d90bbe177878082df0efc0b74219862e034a0cac1c3038a16a201ac06f006a065210ac219042a0a3a190c32306420a3a19ec29305320a542c2430d84a601b603682e883b70b8c17081da85fb127429842ef89a6125212fc25f05b9088615382f083ff1a141de868682df05bc43b41e187c60d5446c419b84a60bb204ac02f01021e6a048c05f09b9023602f882a805315142fd802901820244030829904420bbc16888ef012a100c12281e10b4a16842cc83e1004e0ddc0ff826d099a13543ff8461011a064c0cd85930bb606a417e811b105210dc1d681b308220cf4222837b075107fe1db83c3092610ca0f0c831097e07fa04ac8ef05a2018406081e1048a0ff42ca85a10b32009c12f83770129078616880610182078418685a50b2a168420f8071030e1f741db889a861b018421a83b70c660f0c34f86210c16107c30b41e185a20304154851303c210d41db8899080e0d0c1d3843085df091413ec299104618141de8606848b0aa413d422185320184060859f00de088430884810fee023c013839d0c490886060859f044218fc320840307b9088621a83b709da18f4154850f116a186c0508640805300a42a2414387e2200a036c8dd09c501a623c84a6805300a41c985fb048a050c41f80690c6e018411081a90c1e00141e181930e1501a6030839304fa0edc1e9826d05de183a002c06d000a01a20a2c26d09aa125c0a242eb911623c4234427d880e0cec1a183ad113509160488602845320fc31d4225883e226a110c377086507861d185a482870edc4114029812217ec0a1854503c2181c030827d0826018416c8393044a0fc4401883f0c46029c173882308e211d430783b7008a0ad425287f7080e10243088221065e0d2c19d834304fe0a0c2ce85db039200a40b882110262090c1238305071218b2112c60100c215fc27284e70f2e12943fb826d076e101c197834b0692176c1758615049e009410841e180c214020a1c393012217ec0a1854f0aaa15442ab884d07da105c173854703c2200c13f854b043a0734299822503962192112c2d508fe011424c84e304420ba41218245100e153210ec3ed089e0dcc2294143872602442fd8061043a08940a1830d0c72191c1fc81cb089e114c15e82c7084a0e3c40d863106ea0ba412182450c520806100822886eb13943cb826b03fa0dd4118430d80c209f641f88590c6d08a61ba8228844b01841c9822507e2018441f863b0396113c21287cb04fa1f52112c3f10c6a19040e5844f08a6029c15e82c70faa11d43e083b709a21394203826b05d20c7c0fe82430f3e0c34114421d872608741124143828618f210ec83f043a1862280c63509771f0c2bf41438c6a050c31f42258c0a089430c81430c3d089603881870449050e2bf879902850896030850109ba18e20fac81f0fda11fa048c5fb10d602442a281f50182089425d8591097f0f840378880897712ec29985530552236c2a3850f076e22dc138826f110112ee030829903fe1684154850f11b60edc2c9826d05df135423d884883ff0a64030806f086a0edc287839d0c22189c25d848083eb089420180c10aae16940308299086a143432283c30c2606a41db80c1080616940378397073a07fc315828105060bbc128802706621dec04781f508ce01143fa41f583ea05d2048c5450bf621ac11280c100c20a6404882d90a2e168c1cc85a105520fc4478840d097e0cbc167839d05be16641218255004e23042cd451780de145c1f088808a2f01841128435076e143c3d686428a1f0aa4427443580de0a64030843481230a642fd80910b46169417388110b26168415487e489771fdc42240918bf601bc14c8061012213b432383f90396114c1bd839d0c5209440138331011e119c2368045113e12e4025839e833b0ad4238409180de0a6403081590976190c17380a7104611d41e287f709a2023c048819d04d512ee037829900c20aa41f88409076e10d615d84bb04d9089611284350a89124e0d48592886b03041ee83fd0b2a018442043fd8532018403783fd0a2e1854013808f0fee120430843fd80c2071c26d43dd81820f742ca85a507fa1a7c2d043fd85a2124a1eec06f0a1e0ff421a841f0c42217c1ee8466886b01bc14c806105a21a7c28b8615004e0aec1db83c3086a06a43054517854e145a34fc0610f621a7a30bc1a90869143e037829900c2143430e839d0c4e009c04787f308cd1436037829900c20aa40ff843910b606cc1db80ad0fae09b2249c2a90f4d089606084930a9214cc2aa80a10aae0e742a582250a1e154a112c2db00f20a5c1de83e306620ffc286804509ae12e40558205007608942a6450f85521f3c45a847f082e0edc3f6842c8927018406084930a1e168c42385948a1f181c276c06f028613b425dc0490a1d124e06084bb0926190c2d080a10c39124e14c82a90c2e168c2ca8413059e0e7416f859904aa166c1c182070925185e154829900c201bc28b80a10efe12041ce87f70f75145e167839d05be185412a80270a2e185a25dc0610182) (q (ReplayFast.packedGroup 6 0x180c09181190de9066630081990c0a0aa412d80710bf20fc420482d7876e167a12dc1990c0a0aa412d82bb859e0b7a12dc1990c0a096c2fe802704860aa412a85ff040e0b5c15180610576023c1db846708da135c1a983df07b223020ccc08b0442066416ec1dd005106662fd82dd05e618240cc85f9066a20443034199833221541a8c8f1095d0bce26785fa85bb17ec0cc88850b2108861a8854505e60b3c2fe82a304be180c17882dd0552090c12a80270c0a17fc19888c1097a01142928591044217ec09181190e390d461558628869f0d441a783f10c190a861de881f054213c2404c1eb03de1ca21cdc1cb07f20e6c3dc4807842e0c3c2ee478384e21e0c2384237849608da17cc2b107da01f417180bf047a0ae415e82bf051e1d5c00e80b4846702fc17c419f833e08cc097475587e205c2035c08102e1003e406846b001e01aa01bc281006d0ace15980b88dd301ac04e4635825618d446c40db8dd2036c3aa4805882e068a25ac4b503c9055e40f805b02520edc0ab4789837a1e223eec7cb084a1d5a049c05b012512a614f84b50fb905be1f1816e860b105c254430188d6203404082b107da107c45a8757065a0f2c1e885df063e0c140b9810506011fd614e850b0c59133e0cc84ce88b7116c24447f387da114a17cc2ab05f104be1d5812e8e571ca439581eb0e391fa60438721059602ea3eec17f10a91f4e15188628877030c11e41a18e56068438f400b8012002c021439988760e643e984f70ca60a7405e828d0faf016c24a47d3817a01f441a44f7817a01f41f688348733193c1d3865685670ac401bc09f0136005c007803684db0ebc09a40b180f207040584085856613dc04280ba84430e9c06086090442097c3014221852e0f8403083990c0e0b4411085fd0662107413683c30bee06a43d885f9030e070c3c746c384921b0a3e7c4e3094620ec0d147b1839207da32cc6590afd1d061f783eb060a1f1c3d8473b8e761d040778734841f0cac107416b87d205aa3e2c05f09b51c861fc84548907092411b84e305d906ee0dd80790905140e1f6876488570464443819a82df0a740b743b384ea205426040198032040406f439b8766113a036c29d07c2140c036842b0a560e6c39047c3805a0032044c08902e11efe03084da8463015411841df82ee077a1a2c81d04490cfe1a2833f106508de2658045046d1eee149826884230a8c10842bb85320aea361c253049e1b0a120c24108a50d9e11383668f031964093451f875e0f6a26ec27f0a3d0f263c084ee8207040c09241e9831207a217dc413085d09ce17d83c8846b0ed4139823480ff01fc29744b7904a13721e2c3bb078a12da3d8c343080d1e1e02287868f5b0a7445147938102141234dc793085d00f601e869a8f4f008c04e4237807a08da3c8c3f90396114a0c2c1850e4909b63c8826c8803100440d46ff85021bfa3cfc333119d1e7620f822511ce11323ccc06104d91e56037819311990fce1f9844e8f171c4c07387148f131e240f1424d8662093225ac78b09691e3e1f088de8f131e242574783808a1faa390c4ab07fd08be0ec8720845708bc1154509805a019c04c42fb85f614223c0c86703c91dfe08c81e48ef70ef440f4483890602b231dc4170c7610b238dc1dd035a1ca22b3c0610ab106360c0818d0332159a38bc3c30ca91a5e08c867089630204017879c86470f0c1de869683cf12c40f3406380c60c8a388c3bd085912a6254881e8d9b1ea404f43f582ea05b41fa81368d3f015c09b40db81b6037400f832a89e30a5c43a428385020a0c0b8442b882610aa086c1cb09e10426084863f021910ae2158502886f107c21b468d804e1a9a32cc793103d191e08d85e28c87071427d463f8032038a31dc88303c918e61de83c30d190a36140828c8b8f06dc2e346358a5221bc0d145c7836a06e42e3408d80e20232219c1a90865133616784cc816f01f405b403980720442319c2a9116918be043862e87330b641cc43a781820e9a318c2d10a2518b620e81b90959114614b82e6846b0e0c11a844087ef019425d42778346129c43787c50a5209da1f9c3f707e620cc40d84508c570b6c3c7443387a610ca191c3c706450d561498354885714a43f6842a8c530b3c178462787da085a13bc1c5087e09dc056461f82360d2c085461b852a22da30bc3f901020a3a308c07d1031183e03287b28c170f4c2eec2b11169168e1a0871a8b3f0a644114363863e0d8c182459b85520fb43df4593807a17fa0b3c1670b0b200446c455585da20540574313864a0372083c15308110346189810700220342070c10501c115360e085ca81c30c9400c80e086b30d64087454b91ae16ca298c32901b9071e0df81c70cb1145e00c850d864a037a27cc3e909f114160eb81708a03105c407438d8202006419480de85370ca424f423d85560bc210bc2b10819083614e829b0d99080e1c6820d0479015610b83110026080a01bc055006e003227bc01b056513b6404812689bb0d1c20544d5852613da05bc0bd016d133612a82de897f07042d3449d853a21e224bc7c10a0912563e181268343068438b44938f2a2122239c5bb0256170a230c461030e05ec2ac44618ab6064c32442b381c60fdc1948454846b0acc11a4445900a11ca218c3e910ad020e0518083016d0ff61e3871085df) (ReplayFast.packedGroup 6 0x8e427e81dd03a2107c0ee81ad0ee906060c0829d09d9063611c83390c920ce40c6817f0ab1063619c818d036a079c156c80b0ad5079e19c818d0952193a0c6c239083e07740d681e7031a1dc20f3c2ad04720ce420f81dd035a0c9c1cb8559073a079c199877483cf06cc32483c103ce1932199c1b50c910c9e19c82450ca10ab611c841f03ba06b42bb877084730ab411c83390ca50ab611c841f03ba06b417f83bd0eed08e6199833907c20ccc0d987f3055a0fe421382cb05860af4170862f010e02ec1fa82a905be0a3c11c832687eb077406643e1836e169a156c1dd05960b0c1588081069a09541be80bb0fe60ab400e4333883e07740d687750666077422581cf064203121e0c1190ca10c9e193801d04c20e5207fc32b01fd0c3e1f682a90c660c3c20643bf884a0fb420f85dd1042085a034c0a700d220121dcc8b1103d0e1617f877686fb166c065437181021a7c0b8434d884a203434f87b886730ce4459847b0a461fea19cc41f0c0d0cce20f871a8643109421382c305c20204158832d055a16f42d1832108110bce13282f28663098c3de41d983b2103218ec78d03a107661f883ed03b10c0e1bd839f065e1d8a103c293040d0bf6040852485830a641a6427387da201a0b7c17b02dd01b61f6806c84bf0a643cc41f58c02193c0fa81cb0c9213dc2d381b3088907d61f688070bfa189a0edc1f504e903fe0ed80e3003e13d207dc0bd03f103de030857080b3052c02c84c281d703dc075873b01da03c439e40f781fe03dc07980fb0e9503fe39a873301fe1cda075c0e701d60efa088c0a5022108d604383f484430ac405e86e6841307043e2420780c21f820fdc307067107860e680b6831f029c23d8523103d061e0e787e8823b10b43f6811c830b0ac41f8880d08de17fc427416b8f8222ca0b4c3b71179059609587048217062c13940d58c6602ce1db881e812704ac0da876680c70a640314091800207da03fc05b101901ee14a82e680eb0b0c160828e80db0aa420240018166001c0e686090392024403680010cba19e446c81670a5215843e0807d11c22062000c0010366094c20b82d505da138c27284a30ffe08d43f6880509d6110440f842f07560f9c1be830908fa1262036c001039a06cc03a80070c12105c1de806c80eb08840e68091039219c403a865c8003088404881c9039a0004338865d0cfa19ec03a8679075219440d4885d08660f4c203837102420c0c2d14075898e19f2000c001039a1822000c1c903660004003807b00ea198203dc1c900f6094c03f80930cbd01fe03f88d881270bb41e984e9113e07ea03dc1c9036601ec3248075883a0fa403a407b839206cc2fc841d0c6901d6149830c800308840e481b307c2061414b800100ea196c40488d900e2061c17e841d0a5607843c7864f0fee126c1db832f066606a40b581690bca0354094810b0126055203ac1b309f620043be4001852e06cc27d852b095608840e4800104a6094432d855f0cd61e7c03e83230bc900060d984fb0a5e20bc29584ab0a5221bc296841d07c20b6411081c905d2196c2af879f00fa1794191866b0662214424c83ff07820ee40d2835f031e09e403a807b02ca0004279845d070a0c720c7c207041211f20c2c3e10cea107414e830c81830b3c3d040918122030412f4091812202ce05981ef03da1d8402586f6812302440e481cd0366061432d8677101219cc177864f0742217433a4185839207340c781b30c0a0a7c331884b0d02217408d81850bcd0a7e20e829e831f06cc0c786630cfe0bbc32b418f883a063c32f829f895a2004260418f898e1812048c0070e5207240e681b30c4618440488545053e17e2048c629031e02442b283a90ab118a60d486068c4707340e4805b014e11c43ff85f911b21822048c16700e2195c0bc8090853f182414f8430831f19242ad829f000a017c45b86f9076e063c18a85e28c2f03cc3a642fd87d20bf446c43bf81d21d6a185c3cf077d09ce3cc834d061609ca265c03903410bf617e80710256205a0f4c11503d108d63ff84cb0706092c11a460d85462112300c2cf0875145e1728006841f13d4107438982fe0e2226ac06509a902d605387af0159002e00580b4850f0a1c14282270599041608285168bff02042ef817288df020436643fb87de0cec20643c38fa6188a181c42108dd04de18183fb026e05c2177c3c302f60bba175c17f00e20baa0f3c07102fe079c3e942ad87da0ab419f840c81ef1d3c07b87468bfb0fb43f987d9089d16f61f687dd042d164e133872c89b71e94203440f80c206dc26d440987e20ac4196840f081114961fc81748a3f0fb445344f1830221521dfc4210a310d36030826a84830efc120421f869a087a0cec2d90a3a10740ce44cf808a02b225ec0a708e21f043ff84e5087e09bc09341978982065c443446d8f4e01421ecc03b009602ec0d981e483cf1fdc0f3421f855a087a0cfc13d033d0e861de87de86a70fc4158832d08120c3c28f4323805e1e6a024c049011d07ee0d48433080e07ec1b483a0855709ec15542f384c604da155c3bd0b7909ee1e183c70bb1096e0db81b50b5109561708616833318e436083c70d15048e19186df078e1a52061c3bd0e2d02fe040807d03a1001e30081990a8a0aac15d8221018602fc155859104aa001c2c9827b0bf6)))) (q (q (ReplayFast.packedGroup 6 0x150209ac1c10f0a11fc437880502521fb43d9805b10c2207a091c13504da0ec445e411f882a0d5c21740ff87e222f2061c05103ca00ec0d984c8815f02bc38040b7800202da057c09900fa032a049c20f02e502360bb809280f706d40c0406387960bd202fc665009b16b4327860f0cb500d6026808d047600d2026c07b000a023401a804d018602bc20f855f00c60bfc03283fc809b01ec046803d00be01342af83a700c60f7429e404d809a023202fc07b000a023401e804d0abe109409a841f074e017c29c806502ca0af43d081ed0b35023601e808d074e193c41f807b0a8d023603d808d0b4e15640d987be811b023407f807b007a047c01a807b0ab22044329411f80c6031c0fc408d823e01ec04680c70b36194c2308772811b00f420f808c823f12fc32440ff883e06c401e80ff036607bc089872b007903fe07f81f7007903fe03d80ff005103562388271099d030e0f387f10ab502be1e3859e80bf0bfc13d805f0a7a0bbc29c405f80be1c1c385819308e5023e2b5884b0ad901ee09180d5011e01ec165803d03c200d408f80af02de030c2d840af823e0b2c0f08425031a02ba08fc4110fde21f4061865e81ab00d401e82cb03c2023c0fa841f024603542dd82ab023d03560fa80d50766194a091c03d00f6107c0e5879107360bf41c5800901be06c441440d590961a12047c08f00ca00f403d82bd0876030c053847509a2229433940c3884a0632057c3750b85023e047803c80f700d401e80c300f6094c03d83bf083e02ba03dc0d5057a10ec1df807b07ba1b6206ac0c3057a10ec1df80d500f61a3a06ac41f04a602ba061c425083e05ac15e843b018601ec36c83dd0d1d01ee15e843b0596078416180d50d22174c3f886ab07f202043c882e700f622cc1bd82910d8e11c411b820b0da50356228864e8187107c17684e50fda207c061823b0ca502be091811f04761a52047c2bd0876193a01ec03d0402066406a803501fe0824047823b0d3900f6100819901aa107c0d6803501fe00f40cc81b30b3500f6212821108fe04fc25384a308f2146c05380af007a056409a876a807b0af404b82b1011e00f209fc2bd012e1044429808f0b7e02b413882e6815f04fc40f403d8b7e02bc266803c842310443e0886f0fda0ee40d1408f811e0c8422587b881ab03fc06a85690332128410840d5806a03fc06a82390afa08ee14982e6847303fc06a84930cc903560cc80350472212423d852301a908e601a80ff00f60e742bd4211840203fc33284930ab90826100842502b204d420f81ad104d080607f864a8333107c0d680ff03320e120f3c3c7086906363e5862682f31a6c174416b8bba2084313408f884a107c1a98134811b06c40fb4063884a107c287830f07b5013601a841100c500d620f804d01fe00d4334841f057a10ec33a404d87ee063201ac0350402079a01ac41f011e19d40b5804d011a06340f3805f006a1fcc0f680050e1d00d63c8805f083e10440bc82a5032600d4104806f115a119c02284b900760904055823a8413107c17785c4806b107c0d980350b6505e62ec82090d6105ae0268791011a079c0c6841f057a1e84178800505fe0a041488453036605ac0c981790d6105ae02f803504f61c2a046c0ff011a06340f38493074e05aa0f3c41f0ac501360f3841f009a158a0f3c1e70c4e0c7c139883283cf06340f38211083e19d422582cb016e019420f837b0472029c14984750f82134427282e904a61eb436f838f0dad08ee36b86a906e6174211cc2490906176414e8497014d08460f3804d0896063407f841f05961af42c082110b9201f405d8239083e111c16182e105620a3c00e823b067e1aec2028249076e1352108c18d01fe107c026858103ce1af40d6844b084a02a4108823d06fa0d3211ec41f0473127436041e7809a111c225818d01fe109420f82bd03ce06b42c08097047a1724108837d06e2019411c4211826a1a8409581c10ed1079e15e841f009a10ec2b1416b883e19d2026c04d083e080433a408f81fe023620f8668809b107c0c6844b009a022c002805f01fe02342cd8238811b0e9c047841f053222cc2cf8475076e12943fb850f00da0234197833f0d4e1a34108408f883e023c1ce86d1053221e2047c2a3011e21e42ec408f80be01bc306816b08d10136100841f057a090c0f3804d011e0b7c153824b048e1b3a11cc2ff0471023e20f824b0db501360f38201083e19d4121818d00be022c07f841f057a0b7c154800505fe09fc14882a70472090c02f841f058e0e9c130823f007601342eb82510b9d013603784b909021fdc026808e84c31b5412886c483cf107c1c7866f048e079a11cc1ad03321c320f3c2430402063407f81e7064e090c20f82bd074e098428982390f2a1b420f3c425083e0b1c15e81e70d910c9e20f82bd0d6e098435e4239883e0af42ea8261048e173a100c4930319079e100881a831b107c32a40ff883e0ce407f865482bb0b5443787ed09320694216842f06b6043c1d58309090e122424584590446117c1c0836c81ff0c9c20f81dd035a0ce411c81e7057a063404b864f084a04d43b5807d05860b843248651036a06043ba865308920ac407f842b02ba1d4a193c3390472079c15e818d012e193c21281350c9206d40c086530562147c28183b70bc2045431d41e78672) (q (ReplayFast.packedGroup 6 0xd0c3e588330a3100660f7800f8082003c01a803f0cba03fc1db801900ea05940d9806d0ca100fe00c80c500e9006600c81dd0c660c3c1e6803f07220fb4158840d03ba006403a803f063e0c3c1ca836106ca17f40d980bf059e021423887870cd90216053805b04621c0203ac0190b5d00d6020800f00320fb40ee8035007a0594226807505a2074419680ff027e1f1c1b081ab086d01d608c83ed03ba00d40b28019035a074405f832d06a605cc081876080db22cc06a88b680af045c2c44035803218cc1e683ed0562103418781dd006a00fe1f684530eae0c840e84035865e0ac41f6803503660d8c227403582320dec0f284b3113e0e7c12182ba80330ac41f682e100fa0be4119809705720a3c10a84dc801f180c00c829300820ac40ee812709d2227c01a80cb007e0464129800f08721d641bd839f065e0762007c06d101a003c02b87b90366024a01fc11905620fb40ee80930366096c3dc8081101a05340a481750816040c38c403580320a4c09384e9113e0104158803f0232094c01a83030eb100d6129811900fa0a4c09384e9113e13bc23284e705620fb403a8035018100fe02080190526049c27287c109de219c0428253023201f4274889f08ca0ac41f681dd0856024c0d980af024a00fc05385e300b602ec236845505960f6201fc07d05c200fa05dc37b0a620e7c19780f1081603ac0a88748815f010400c8293024e13943e084ef10ce094c08c807d08ca029c02d87010056030a042c07d0526049c27382b107da01d60ac82d505c210ac049815b02c605840af81b304f2081403a828f04ca098c1628139010a1b8a01fc0bb02e9006600c8670803b1fb40ab401980820ac41f682e103ba007434b803f019602bc040800f08d62034180826500ae05cc19581ad00321c62057c04d007f1a5c0ee803d05620fb403e803f039e1c843dc817508720364081838d0816177c05740d983ba06b432780650e06177c3af83c70c0d00fe01f865a81af0a54352403f8d2e00fc327408b82fa05dc2f5403f836a063a00ec04101160774305801d01961a5c0b4880d00b619d401f85ac803b05a403e82b107da0b840ee81cf02ea1a5c00e80bb8176149c0c382c30656127a05dc1cf00fa0ca414d80df017600841628254803b0fb403e81cf02ea0ac406c801d0a4e109c25b8832803b0ac406b81cf0f7204c41f6807d02ea0b8400e83d50296177c1c887010962083c08086e4803b0fb40ba87b90562102c07c84ff0206052400e86e504a905a632d86970c160fb433a81b502d218ea062c60f0ca101b6149812709c6011403687850183192411d866080db169c11d85b280d316e405387830fa900fe0dd803e80830104034856103ba01b406280c080db01a43d1806d0c62090c3ac837b087206cc168841f05520fb40f284af09661f0444f825907a6029c459856680db01a43d1819f00da06cc31983b70c76158a036c7a305520fb4229844f06f60af416f824300da0cbc1cf81990a0d01b6154876280d30774030806d018a01a2036c19f00da0bac32e419f839e166a036c06d03660d443bf406d85520fb4229844f06f60af416f82430232147423b859f113e0edc036839e808301040cf855f036f012c29a419f8082077406680590abe1e8c149812709de0666433855b036a07920c7c8b31186077a020c83f0082103c2d6404183ba033402c804080d31bf4002872902a618ca020c83f05d6196a01fc1b7014e063c03484710f82011425787eb03c607940398117033d003601f80410019055e4028157014d05e60e481f2820b105c0bc40098102002207cc2b108160274082817480b318bc16587aa8013050416982b107e2064c1fd8765117a108c11387fd00b205cc0cc800901bd024e07c819a809f0d4c049404b836e13640f2804f009615520c2c32d06960ac41fd818483eb138c3ff841d037210fc1ef87ce82830b4c18583d30281044611283cf07ae107c170837705a61e741f9881b050a21a418e822706ce044416641ef87a608920f3c2e50152029c03fc0cb00fd030e011802d0185035e0e783f901ae01f405d84c9058a00b4033828b04a900d60e787b905620fe403e80350e420dec1cf832f0816130c2ef8379007611b20f0c1cb05621f940b2419985620fec3b28198805f0974017821e8333037c3d480030dd105061b7840681fb139409340f982320f22036c32f00d9039e07380ea81e7039c2ed40ed8e261c7c136882d0e62050437e40e781da03cc07080f90eba039c3a840f981d2185a076c7430e7e03f407686ef01c21ce207ac0f30e861cfc07e86ee81e703d437980f30de103d607c80f481df176c38e8715033203bc421872e83331e2c38e419385620fec3e38741117906360028392802300440688219080d06060e287be82df0fc444e817482d7070c32440dd85620edc427405985e60164166408982da0ca406e80df07f2022209bc083010e02e411a8137093d05961f68035089d04fe01a8336825b0c24246411d8fa202c602d84ba814302f403e82b30885005600a858880f3070c21840158bc6028409f85f307c6070420b807905b60a5c1de82a1103e0474182805d0a3614840968045094618ac26b84d3016206941af8015063609a418384f2827f1ed42f140a18bc604fc0b287b5014217d20b2c5dd076e076a09fc1c10f7e) (ReplayFast.packedGroup 6 0x49c27184e5008a1f0428e854904ea14ca034c3ed10660e8a00cc57f00321392032c5170cc9018e30386051096001a02fc05b06a901661de87cc80af145c303827d109a153a029c5170ce50136044879080971bf42c98730808301042a686a28083071c0e185be806305240b8402186960d24018401f86260c942868021003d009e00285fa803f007c1a74025804a009c2f8403f91b218743218594805f23640e18058803b0724050400f8cca0016003800511e600ba002c04b000e00bc274889f09ca1f0427187ff000a014c007862d007e029c02d804d0b6a16bc2d483f9008212c42d580570366114c1bd801d0499015e0298007009a024c2d7404180a601342d7800700ae01042c4404d809a001c01784e5000a138c3ff862d0fda014c0ee805f0b6a04442d9404d809a012e0258006809b014c02685a680bf1dec002405380a6001c3fa800480b300642944053800e18240298335005e13943f680050ef6181a029c03f0bf1003e007805f0009003e00781b700a5003e007851703ba033402c855680bf1fd4029400f801e014e28b855e801f001426084ef10ce003a026c3dd000901060cb8004807f01ec002403d87d6018a017c4c1000900ae37580da803b04642d7400f89e2156a005c0a7016a1f0413880fc80131ffc2754005807a001420e81b900ca029c23884a303461f0425787ff087e078c137813d116d001601e800502b2001c2bf84e50f82138c3ff84a3083a06e40d281a3014e10fc220835d021e01741f2848e800b001c01e857f09c61ffc00288d90cbd001604b8245005e00ac0028009012e002c00788d7001e06fc0ee801d00da0edc07f805e803b077402680ff076e01fc034400f83ba003c07f83b700e6003c07f83b707e2200c0ee803f00820204057801c8083163c2c5841d0372019425e403f87e20ac41a5879308160ebc34f8052801f171c007803f101606240be85b6807f16e41d485c0803b16e42e6806503120a540a2400f801e163400e858a801f07743b28315076e032c146805b0fc616e400785c102ee08ba017c097048a00140158009001600bc042800b00120014017802b03ba075c04085ad03ea15fa017c00903ba00ac04b802f008201d2017c1dd0852002400581d50b8e032c0d78726805700140048097001600bc122803f07e2077440180ff076e00ac039c29300fe1f52029c0cb101900fe12285c703ba075406581ab0e4d00be04b81dd0082025c122800b00120014017803f0cee07742bf84e50f82079a01fc5c7007e15fc22284e309ca1ad402284a30fda105c3f581a5085e01dc039845b06b100fe36e86af03ba06bc09a402f8012002c2d2402b8d26186c365400f837a06fc2e04009812e001401f82e30012002c04b8005007e003c02988a903ba048c0e9802b005e0a4c2bf84e309de1ffc43380c3018a1dcc3b68065027a1f8a017c1dd0372022c3b7402b8016025c002803f03ba074c029800f11520e5c072834b0eca0c541ef83b7018200ac2bf877909c613943ff8797087e0ed43dd841b08320c640fd402b8eca0c5401788a9076e00ac1d480d7116d00be144802e805722a4327400f85c6002402988a903ba048c0e98677005602fc32b8065013a003c04681890bdd02760da866280570a4c18a83b7116e0c541e883b705620fec454807d0d260a4c1d687d50176016c05280a3013a00ac3e140c58372031408a84b4818b23642f440c3837a19240f485e28117022c2f681890d0503060de865b0ff2192205fc1150bcd02ee3b2819305a60a1a01fc03d000e181c2bf84e509c61ffc25184130372068c0ae8440807b002c3044005812e091404b803d000a02fc2bf84e50f8200fc1e980ba807f077401f40bf800a157a007c515014d001603084bb001e00140ee81ab00c2033437d400f82820a640ee805306ee003c34181ab10f622da007c2d3071201c40bf83b7001e226c0fe859680a70774020c3d3007f0c54029403d8016025c05f82d9072e00fc149857f09c613943f680410ac61edc17d83bb0372047c01e8856808320fc01fc00b012e02fc01f80410b0d00fe2af82d9072e167c1dd81b9007e147205fc2290ac9025e30180070016025c304406b87e201aa05dc8b30ab102be0948504808314740ce81b9083a167c23884750f82128c3ff84d1095e069402081a28153019407b40978372024a042c3f1083a06e40ee827702521e4a03ac07511ae13e435640758baa1714027c5850afd01061af83ab053210fc0f183e7021500fe238847b0ffe148c27582fb023e00f61f3812c803b01940bb878880331f04437801c8017002c302400f91161f6c160400b801e002c0ee84e1007a1d5c1c3838f07da0b8400c8803042e22f4158808103260cc4027401987da077401e87570a06085c1d28343019e03ca005c00f048a003c00c808503ba0334005805900e9002e0ee803d0eae0e3c066803f031a010444e84070686100409980a3001500660ee80cd003220da042c00502ca06cc0ee80a901920e4c2ac806500da1bec1db8225035901d60ee80c9031a14ec29b823b068a14fa020c3b707da200c19e8165036620740ee81ad008201d4042823b02ee15e2042c7810add01d62b581770ae90106002870900ca0ab201fc00503ba032401f85390a6e01940bb86f8807f018437c818b02fe16da01ac4070676))) (q (ReplayFast.packedGroup 6 0x138c022827507ee07fc32c8686800706cc0e58485001615e2000c02700fe000400483f70731000603f80bd00021c94004800f00060034309817b0c410036263829f036605ac0fc81910c8d000e03f800f000200240088003017a003434c86b302561c7c0238016801b01fc007800100120044001800d05260052001c0bd0dc201f417182b10442048c00c80130006013c31f872903d603ba008c07f017a0074394400d8752197a000c00100fe01f400880bd064602e401d80210226006c011802d0052118c274800d024e066c106402980a2094c1278624801b01fc3e8805b0019006e03f80bd0035008607d807e801b01fc05e807d0172020c05387c109ca0bb400686c2803701fc03e809f01320a443eb4011800201fc05e8072801301fc05e80090121003e1fb807f017a0724008800f026e02f40e4806a802317dc03f80110035003e05e800e802302f403e81c90042019c008401b817a204c03e81c905ee02e4041800d00350046146809902ea04040904003862a0d2c08d8109062e034c008800301c6187a00ac0150d0900960048728804300240bc401f8012055200ec00903610066210803c802f04ec076401387de22ea007c7b10013001400481a90bf5002600785170cea0064004800f0d0100260028009001e152a004c009001e0a4c00a86608013003c334801300fa002405e81c91026010c15b82f701720b2400e40158a162362009c04d001f004c28b80190cee003c00a80130a2e005c2ce8637038a0e8200bc0090026005400b80bd00fa145c02983a10366070c05b80b905ee196c15f82c9006e0076034801a802f145c33988110abd005600780170012008400a80130a2e00bc30c4017802600240078517002e06042a7400f8026003a00bc5170a9e167400b861905ae23640388315080e14ac2ed83490fee060c1e140178a2e021c0e4804b07e2050c3aa803103e2052c0a38315006603d42a18061004a1bb200ac0410309004e0d780190026005405e80170b4a212c3228055004200a43104017817a105c46b801700b2018a00bc0bd008200840178594802b0b74009c00900320194009801501620a344258645030a01d43b288bd006a176a00ac417002a018c00b803f0a521fb43884017882e017c3e482af0e22005c290882f09890056158818500ea0054010834b03d6176c0ca802a802f14042cc4015830a0052009c065001200640098017003d004e14980170026007403c861c803b01f420b805f0e22026c28d8521055e1ffc41788d905da093c30a401780fa007403a801700420d2c05c81eb01e5019600c80650c12235c2c8406580ca0064304406580ca212c41f855280cb012c2bf84e30ffe2364032402b8ee600ac0748744804305440a78407113a0344380401784421f4403a801700ce008200ac51700da01d41a580d101c2039c00a4075842e101c0a9828c80db0ac437f8107013100e620b803880d7046c0fc406984ae080c24f8509012a08aa021c16d02ea0524146401b8086006c01b4057907e14d2007c517001d00de01b81748097021c0e4804a80130024003404b87e205d43aa814b009500260048606809f020c05c8139099501362bf84e50f8214742b1404b8172136c0fc404183da03fc0a5806a80130104025804d00fe03fc1db814b0f6e1e04035851b04de06cc004404b800a0134020807f009e104c46b8013007301642d040138102072405e80b9007206840a4814b0132012c00b801309bd013e026841300b2199a026c041009a013c02ac0dd0cb1013600c801e8083001402b804100aa01a4026806d11ae16a2026c04d0cba2364294852f0f2e1fb441782fb00ea1f4402d829305da09ac12181fd06d208b203ac1670aa1013608e804c80db0a4c20b83e903860c32026c04d00cb20fc2a440558032015431087b50b49015608e804f803220fc2ab404180320154020804f11ae16fa020c0410d4611142e540558032015c02a806500d3013c32e406580aa105c16a804f107e15cc149819b04a61e042718105076e1ffc15a836b117a0f7c21e838306fe088c1e240558d7e20fc2c1807d0336094c14984e509ce04143c087c1094a0da41db80a7080e016c133832f0e02008c02a8213045a086c35c406391ae168202bc41700ae016430e40578032015c32084c70c79015e00f804d91b214bc417819a803f105c02c86448033001400f81af00c6006428b84f703c217741db86070b3a076c30c4019803e018c2ee815104e6189c2fe81b30032181a005c00b024e1e042718045094601740568805025e01dc248403582a6054404c87130e4a038407487148053070400c401f80d2019402b801f005200d40e5814b009900a60328057003e00a403f80748053073410e401f80ca015c03482e1003e01fc03d8074803f072c036810d058601340a4814b02de007c1888029009501fe41f854480f701940348029039a01ce09081f880d301a41fc806500ae072c2278425084e168c036c1cb07f2101c206814b05050196032883f0ab901a628b806d00e6015c33a8069076e145c40f852109a6097c2af4069880e0d041a3806900eb145c2af85170cb6145c41e859c80e7145c332806d80da0edc0398659040e14fc3da857880e706bc02b806d076e0fb41d18073040e158a039c4110fcd01b60d78057080e0d041a380690526) (q (ReplayFast.packedGroup 3 0xfdc006865500160034149812709c6011400188d70cb209d41db800f00121774344400f8016212c46b800d0006195c0f08652801b181c0068293024e13943f684e30946011416a8659092a105c31583b700b6017408f801f0252069c08784870912115c11180770155003600085b30017002c000803880170a4c09384e500061fb400580b30bb9002e00180550526049c27187ff000216d40ca80108007003c14982e50afe004c006856f0016000c047401389ce1fdc271804500c201bc024851080231c8c2d4400f8002015a006c2e50002031c012400382ca06cc149844507ee000a005c29311ae02a424a40098afe) (ReplayFast.packedGroup 1 0x7000a17ec0008293024e138c022827511ae000c30484030bf1000600085908007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14763 : (runProg 6 (evenMask 217) (s14763,get4 s14763 0) p14763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h16 h23 h29 h30 h42 h64 h72 h78 h86 h87 h92 h93 h106 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u5 := (R u14 (R u8 (R u6 Z249 6) 8) 14)
  have u2 := (R u14 (R u8 (R u6 Z258 6) 8) 14)
  have u22 := (R u14 (R u8 (R u6 Z261 6) 8) 14)
  have u38 := (R u14 (R u8 (R u6 Z262 6) 8) 14)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4313 u22 22) u23 23) u86 86) u87 87)
  have u81 := (R (R (R (R Z4314 u22 22) u23 23) u86 86) u87 87)
  have u33 := (R (R (R (R Z4315 u22 22) u23 23) u86 86) u87 87)
  have u97 := (R (R (R (R Z4316 u22 22) u23 23) u86 86) u87 87)
  have u102 := (R (R (R (R (R Z5423 u22 22) u23 23) u38 38) u86 86) u87 87)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s14763 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u102 Z1769 102),(R Z3075 u64 64),(R (R (R (R Z5426 u22 22) u23 23) u86 86) u87 87)⟩,⟨(R u107 Z548 107),(R u107 Z2229 107),Z3463,(R (R Z5586 u23 23) u87 87)⟩,⟨Z1021,(R u113 Z2511 113),Z3829,(R Z7228 u92 92)⟩,⟨Z1420,Z2793,Z5019,Z1420⟩⟩,⟨⟨(R u65 Z130 65),Z1890,(R u109 Z3137 109),(R (R Z5453 u22 22) u86 86)⟩,⟨(R Z617 u92 92),(R u43 Z2250 43),Z3582,Z5670⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R u113 Z2603 113),Z3878,(R (R Z7354 u16 16) u92 92)⟩,⟨(R u29 Z1477 29),(R Z2866 u64 64),(R (R Z5219 u22 22) u86 86),(R u29 Z1477 29)⟩⟩,⟨⟨Z344,Z2048,(R Z3235 u64 64),(R (R Z5505 u22 22) u86 86)⟩,⟨Z813,(R u109 Z2320 109),Z3654,Z5786⟩,⟨Z1327,Z2663,(R (R Z4938 u23 23) u87 87),(R Z7448 u92 92)⟩,⟨(R u29 Z1584 29),(R u42 Z2960 42),Z5253,(R u29 Z1584 29)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z2092,Z3339,(R (R Z5530 u23 23) u87 87)⟩,⟨(R Z986 u81 81),(R u109 (R u107 Z2420 107) 109),Z3756,(R (R (R Z6290 u16 16) u64 64) u128 128)⟩,⟨Z1366,(R u113 Z2708 113),(R (R Z4975 u23 23) u87 87),(R (R (R Z7659 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1647 u30 30) u64 64),(R u43 Z3005 43),(R (R Z5327 u23 23) u87 87),(R (R Z1647 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u43 Z1792 43),(R (R Z3101 u92 92) u128 128),(R (R (R (R Z5430 u22 22) u23 23) u86 86) u87 87)⟩,⟨(R u107 Z558 107),(R u107 Z2238 107),Z3524,Z5597⟩,⟨(R Z1037 u92 92),(R u49 Z2527 49),Z3842,(R (R Z7248 u30 30) u92 92)⟩,⟨Z1424,Z2816,(R (R Z5194 u23 23) u87 87),Z1424⟩⟩,⟨⟨Z161,(R u102 Z1990 102),Z3158,(R (R Z5479 u22 22) u86 86)⟩,⟨Z724,(R u107 Z2274 107),Z3596,Z5691⟩,⟨Z1254,(R u113 Z2614 113),Z3882,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨Z1558,(R Z2888 u128 128),(R (R Z5223 u23 23) u87 87),Z1558⟩⟩,⟨⟨(R u8 (R u6 Z354 6) 8),(R u8 Z2058 8),Z3250,(R (R Z5509 u23 23) u87 87)⟩,⟨(R Z826 u78 78),(R u109 Z2326 109),Z3670,Z5809⟩,⟨Z1339,Z2671,(R (R Z4954 u22 22) u86 86),(R Z7503 u30 30)⟩,⟨Z1604,Z2968,Z5275,Z1604⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R u42 (R Z2176 u41 41) 42) u46 46),Z3433,(R (R Z5549 u23 23) u87 87)⟩,⟨Z991,(R (R Z2457 u16 16) u46 46),Z3761,(R (R Z6626 u64 64) u128 128)⟩,⟨Z1383,Z2734,Z4981,(R Z7697 u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R u43 Z3018 43),Z5340,(R (R (R Z1651 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1862,Z3105,(R (R Z5439 u22 22) u86 86)⟩,⟨(R Z588 u16 16),Z2242,Z3560,Z5644⟩,⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R u113 Z2551 113),Z3860,(R (R Z7292 u64 64) u128 128)⟩,⟨Z1428,Z2827,(R (R (R (R Z5208 u22 22) u23 23) u86 86) u87 87),Z1428⟩⟩,⟨⟨(R Z190 u72 72),(R u102 (R Z1994 u70 70) 102),(R Z3205 u128 128),(R (R Z5492 u22 22) u86 86)⟩,⟨(R Z749 u16 16),(R u107 Z2278 107),Z3616,Z5705⟩,⟨Z1284,Z2645,Z3886,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R u113 Z2934 113),(R (R Z5232 u23 23) u87 87),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R u8 Z2068 8),(R Z3261 u128 128),(R (R Z5517 u23 23) u87 87)⟩,⟨(R (R Z932 u81 81) u86 86),(R u109 Z2358 109),Z3710,Z5814⟩,⟨Z1351,Z2677,(R (R Z4962 u22 22) u86 86),(R (R (R Z7530 u64 64) u92 92) u128 128)⟩,⟨(R (R Z1619 u87 87) u93 93),Z2983,Z5296,(R (R Z1619 u87 87) u93 93)⟩⟩,⟨⟨(R u43 Z522 43),(R u43 Z2214 43),Z3451,(R (R Z5577 u23 23) u87 87)⟩,⟨Z998,(R Z2482 u128 128),Z3765,(R (R Z6828 u64 64) u128 128)⟩,⟨(R Z1409 u92 92),(R u102 Z2768 102),Z4990,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128)⟩,⟨Z1665,(R u107 Z3035 107),Z5385,Z1665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1880,(R u45 Z3117 45),(R (R Z5449 u22 22) u86 86)⟩,⟨(R Z612 u92 92),(R u43 (R u42 Z2246 42) 43),Z3574,Z5651⟩,⟨(R u8 Z1221 8),(R u49 Z2576 49),Z3868,(R (R Z7334 u16 16) u30 30)⟩,⟨Z1432,Z2841,(R (R Z5213 u22 22) u86 86),Z1432⟩⟩,⟨⟨(R u65 Z232 65),Z2029,(R Z3210 u128 128),(R (R Z5501 u22 22) u86 86)⟩,⟨Z775,(R u109 Z2314 109),Z3620,Z5760⟩,⟨(R (R Z1306 u81 81) u93 93),Z2650,Z4925,(R (R Z7410 u64 64) u128 128)⟩,⟨(R u29 Z1576 29),(R u42 Z2949 42),Z5242,(R u29 Z1576 29)⟩⟩,⟨⟨(R u65 Z449 65),Z2080,Z3322,(R (R Z5522 u23 23) u87 87)⟩,⟨Z971,(R u45 (R u43 Z2394 43) 45),Z3719,Z5863⟩,⟨Z1360,(R u49 Z2688 49),(R (R Z4966 u23 23) u87 87),(R Z7644 u92 92)⟩,⟨(R Z1623 u87 87),(R Z2995 u106 106),Z5310,(R Z1623 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R u43 (R Z2225 u41 41) 43),Z3456,(R (R Z5581 u23 23) u87 87)⟩,⟨Z1003,(R Z2486 u128 128),Z3789,(R (R Z7178 u16 16) u92 92)⟩,⟨Z1416,(R u102 Z2777 102),Z5000,(R (R Z7811 u64 64) u128 128)⟩,⟨(R (R Z1676 u92 92) u128 128),(R u107 Z3044 107),(R (R (R (R Z5419 u22 22) u23 23) u86 86) u87 87),(R (R Z1676 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1781 u97 97) u106 106),(R Z3077 u64 64),(R (R (R (R Z5427 u22 22) u23 23) u86 86) u87 87)⟩,⟨(R u107 Z551 107),(R u107 Z2230 107),Z3465,Z5593⟩,⟨Z1022,(R u113 Z2512 113),Z3830,(R Z7229 u30 30)⟩,⟨Z1421,Z2795,Z5020,Z1421⟩⟩,⟨⟨Z141,(R (R (R Z1913 u5 5) u33 33) u38 38),(R u109 Z3139 109),(R (R Z5476 u22 22) u86 86)⟩,⟨(R u109 Z657 109),(R u43 Z2251 43),Z3589,Z5671⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R u113 Z2604 113),Z3879,(R (R Z7357 u16 16) u92 92)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z2867,(R (R Z5220 u22 22) u86 86),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z2049,(R Z3236 u64 64),(R (R Z5506 u22 22) u86 86)⟩,⟨Z822,(R u109 Z2323 109),Z3656,Z5798⟩,⟨(R Z1328 u30 30),Z2665,Z4947,(R (R (R Z7452 u64 64) u92 92) u128 128)⟩,⟨(R u29 Z1585 29),(R u42 Z2962 42),Z5255,(R u29 Z1585 29)⟩⟩,⟨⟨(R u42 Z475 42),(R u109 (R u107 Z2140 107) 109),Z3395,(R (R Z5531 u23 23) u87 87)⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 (R u107 Z2421 107) 109),Z3758,Z6358⟩,⟨Z1367,(R u113 Z2718 113),(R (R Z4977 u23 23) u87 87),(R (R Z7666 u64 64) u128 128)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R u43 Z3009 43),(R (R Z5328 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z1815 107),(R Z3102 u92 92),(R (R Z5431 u22 22) u86 86)⟩,⟨Z565,(R u107 Z2239 107),Z3525,Z5614⟩,⟨(R Z1040 u92 92),(R u49 Z2530 49),Z3854,(R Z7255 u92 92)⟩,⟨Z1425,Z2818,Z5195,Z1425⟩⟩,⟨⟨Z175,(R u102 (R Z1991 u70 70) 102),(R (R Z3179 u46 46) u64 64),(R (R Z5480 u22 22) u86 86)⟩,⟨(R (R Z746 u13 13) u16 16),(R u107 Z2275 107),Z3613,Z5699⟩,⟨(R u29 Z1255 29),(R u113 Z2616 113),Z3883,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R u49 Z2902 49),(R (R Z5226 u23 23) u87 87),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),(R u8 Z2059 8),Z3252,(R (R Z5511 u23 23) u87 87)⟩,⟨(R (R Z827 u72 72) u78 78),(R u109 Z2327 109),Z3680,Z5810⟩,⟨Z1340,Z2672,(R (R Z4957 u22 22) u86 86),Z7507⟩,⟨Z1605,Z2973,Z5276,Z1605⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R u42 (R Z2177 u41 41) 42) u46 46),Z3434,(R (R Z5554 u23 23) u87 87)⟩,⟨Z993,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3762,(R (R Z6628 u64 64) u128 128)⟩,⟨Z1385,Z2736,Z4986,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩,⟨Z1653,(R u107 Z3028 107),Z5347,Z1653⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1863,(R u45 Z3108 45),(R (R Z5442 u22 22) u86 86)⟩,⟨Z589,(R u43 (R u42 Z2243 42) 43),Z3563,Z5646⟩,⟨Z1201,(R u113 Z2552 113),Z3861,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨Z1429,Z2830,(R (R Z5209 u22 22) u86 86),Z1429⟩⟩,⟨⟨(R Z192 u72 72),(R u102 (R Z1995 u70 70) 102),(R Z3206 u128 128),(R (R Z5493 u22 22) u86 86)⟩,⟨Z758,(R u45 Z2309 45),Z3617,Z5706⟩,⟨(R (R Z1301 u81 81) u93 93),Z2646,(R (R Z4922 u22 22) u86 86),Z7399⟩,⟨Z1572,(R u113 Z2937 113),(R (R Z5233 u23 23) u87 87),Z1572⟩⟩,⟨⟨(R u1 Z414 1),(R u8 Z2069 8),(R Z3262 u128 128),(R (R Z5518 u23 23) u87 87)⟩,⟨(R (R Z934 u81 81) u86 86),(R u109 (R u102 Z2363 102) 109),Z3713,Z5844⟩,⟨Z1352,Z2679,(R (R Z4963 u22 22) u86 86),(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1620 u87 87) u93 93),Z2985,Z5304,(R (R Z1620 u87 87) u93 93)⟩⟩,⟨⟨(R u43 Z525 43),(R u43 Z2222 43),Z3452,(R (R Z5578 u23 23) u87 87)⟩,⟨Z1000,Z2483,Z3767,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩,⟨(R Z1410 u92 92),Z2771,Z4992,(R (R (R Z7747 u64 64) u92 92) u128 128)⟩,⟨(R Z1672 u92 92),(R u107 Z3037 107),Z5409,(R Z1672 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1882,(R u45 Z3119 45),(R (R Z5450 u22 22) u86 86)⟩,⟨(R Z614 u92 92),(R u43 Z2247 43),Z3575,Z5665⟩,⟨Z1245,(R u49 Z2578 49),Z3873,(R Z7338 u16 16)⟩,⟨Z1433,Z2852,(R (R Z5215 u22 22) u86 86),Z1433⟩⟩,⟨⟨Z300,Z2041,Z3211,(R (R Z5502 u22 22) u86 86)⟩,⟨Z776,(R u109 Z2315 109),Z3633,Z5772⟩,⟨Z1307,Z2659,Z4932,(R Z7424 u92 92)⟩,⟨Z1578,(R u42 Z2952 42),Z5244,Z1578⟩⟩,⟨⟨Z459,(R u102 Z2086 102),Z3325,(R (R Z5527 u23 23) u87 87)⟩,⟨(R (R Z983 u81 81) u87 87),(R u45 (R u43 Z2395 43) 45),Z3722,Z5864⟩,⟨Z1361,(R u49 Z2693 49),(R (R Z4967 u23 23) u87 87),(R Z7647 u92 92)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z2997 u106 106),(R (R (R (R Z5313 u22 22) u23 23) u86 86) u87 87),(R (R Z1624 u87 87) u93 93)⟩⟩,⟨⟨(R u43 Z532 43),(R u107 Z2226 107),Z3458,(R (R Z5582 u23 23) u87 87)⟩,⟨Z1004,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3794,(R (R Z7179 u16 16) u30 30)⟩,⟨Z1417,Z2787,Z5012,(R (R Z7836 u64 64) u128 128)⟩,⟨(R (R Z1677 u92 92) u128 128),(R u107 Z3045 107),(R (R (R (R Z5421 u22 22) u23 23) u86 86) u87 87),(R (R Z1677 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1784,(R Z3099 u128 128),(R (R (R (R Z5428 u22 22) u23 23) u86 86) u87 87)⟩,⟨(R u107 Z556 107),(R u107 Z2233 107),Z3467,Z5595⟩,⟨Z1025,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3831,(R Z7239 u30 30)⟩,⟨Z1422,Z2804,Z5024,Z1422⟩⟩,⟨⟨(R u8 Z158 8),(R u109 (R u102 Z1918 102) 109),(R u109 Z3143 109),(R (R Z5477 u22 22) u86 86)⟩,⟨(R u109 Z659 109),(R u43 Z2252 43),Z3591,Z5675⟩,⟨(R (R Z1252 u72 72) u87 87),(R u113 Z2605 113),Z3880,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z2873,(R (R Z5221 u22 22) u86 86),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z2054,Z3237,(R (R Z5507 u22 22) u86 86)⟩,⟨(R (R Z824 u72 72) u78 78),(R u109 Z2324 109),Z3665,Z5800⟩,⟨(R Z1330 u30 30),Z2668,(R (R (R (R Z4952 u22 22) u23 23) u86 86) u87 87),(R (R Z7467 u64 64) u128 128)⟩,⟨(R u29 Z1588 29),(R u42 Z2963 42),Z5256,(R u29 Z1588 29)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),(R u109 (R u107 Z2141 107) 109),Z3399,(R (R Z5546 u23 23) u87 87)⟩,⟨Z989,Z2435,Z3759,(R Z6458 u30 30)⟩,⟨Z1368,(R u113 Z2719 113),(R (R Z4978 u23 23) u87 87),(R (R Z7681 u64 64) u128 128)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R u43 Z3011 43),(R (R Z5335 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u107 Z1827 107),(R (R Z3103 u92 92) u128 128),(R (R Z5433 u22 22) u86 86)⟩,⟨(R Z586 u16 16),(R u107 Z2240 107),Z3553,Z5615⟩,⟨(R Z1041 u92 92),(R u113 Z2549 113),Z3858,(R Z7263 u30 30)⟩,⟨Z1426,Z2819,Z5196,Z1426⟩⟩,⟨⟨Z181,(R u102 (R Z1992 u70 70) 102),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z5489 u22 22) u86 86)⟩,⟨(R (R Z747 u13 13) u16 16),(R u107 Z2276 107),Z3614,Z5700⟩,⟨(R u29 Z1267 29),(R u113 Z2617 113),Z3884,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1568 u78 78) u93 93),(R u49 Z2908 49),(R (R Z5230 u23 23) u87 87),(R (R Z1568 u78 78) u93 93)⟩⟩,⟨⟨(R u8 (R u6 Z366 6) 8),Z2066,(R Z3258 u128 128),(R (R Z5512 u23 23) u87 87)⟩,⟨(R (R Z829 u72 72) u78 78),(R u109 Z2328 109),Z3707,Z5811⟩,⟨Z1343,Z2674,(R (R Z4959 u22 22) u86 86),(R (R Z7511 u64 64) u128 128)⟩,⟨Z1608,Z2976,Z5280,Z1608⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R u42 (R Z2178 u41 41) 42) u46 46),Z3436,(R (R Z5568 u23 23) u87 87)⟩,⟨Z994,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3763,(R (R Z6763 u64 64) u128 128)⟩,⟨(R Z1407 u92 92),(R (R Z2757 u22 22) u38 38),Z4988,(R (R Z7711 u64 64) u128 128)⟩,⟨Z1654,(R u107 Z3031 107),Z5358,Z1654⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1869,(R u45 Z3113 45),(R (R Z5445 u22 22) u86 86)⟩,⟨(R Z590 u16 16),(R u43 (R u42 Z2244 42) 43),Z3569,Z5647⟩,⟨(R u8 Z1218 8),(R u113 Z2554 113),Z3863,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨Z1430,(R Z2836 u87 87),(R (R Z5210 u22 22) u86 86),Z1430⟩⟩,⟨⟨(R Z193 u72 72),Z2017,(R Z3207 u128 128),(R (R Z5499 u22 22) u86 86)⟩,⟨Z772,(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),Z3618,Z5707⟩,⟨(R (R Z1302 u81 81) u93 93),Z2647,(R (R Z4923 u23 23) u87 87),(R Z7401 u92 92)⟩,⟨(R u29 Z1573 29),Z2942,(R (R Z5234 u23 23) u87 87),(R u29 Z1573 29)⟩⟩,⟨⟨(R u65 Z437 65),(R u102 Z2077 102),Z3263,(R (R Z5519 u23 23) u87 87)⟩,⟨Z936,(R u45 (R u43 Z2383 43) 45),Z3715,Z5848⟩,⟨(R Z1356 u92 92),Z2680,(R (R Z4964 u22 22) u86 86),(R (R Z7545 u64 64) u128 128)⟩,⟨(R Z1621 u93 93),Z2987,Z5305,(R Z1621 u93 93)⟩⟩,⟨⟨(R u43 Z528 43),(R u43 Z2223 43),Z3454,(R (R Z5579 u23 23) u87 87)⟩,⟨Z1001,(R Z2484 u128 128),Z3769,(R (R Z7117 u64 64) u128 128)⟩,⟨(R Z1411 u92 92),(R u102 Z2772 102),Z4997,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1673 u92 92) u128 128),(R u107 Z3041 107),Z5411,(R (R Z1673 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1887,(R u45 (R u29 Z3121 29) 45),(R (R Z5451 u22 22) u86 86)⟩,⟨(R Z615 u92 92),(R u43 Z2248 43),Z3579,Z5667⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z2600,Z3874,(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨Z1435,Z2863,(R (R Z5217 u22 22) u86 86),Z1435⟩⟩,⟨⟨(R u8 Z309 8),Z2043,(R Z3232 u64 64),(R (R Z5503 u22 22) u86 86)⟩,⟨Z809,(R u109 Z2316 109),Z3652,Z5781⟩,⟨Z1311,Z2661,Z4934,Z7429⟩,⟨Z1579,(R u42 Z2958 42),Z5245,Z1579⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),(R u102 Z2087 102),Z3327,(R (R Z5528 u23 23) u87 87)⟩,⟨(R (R Z984 u81 81) u87 87),(R u109 (R u107 Z2409 107) 109),Z3733,Z5868⟩,⟨Z1362,(R u49 Z2694 49),(R (R Z4969 u23 23) u87 87),(R (R (R Z7651 u64 64) u92 92) u128 128)⟩,⟨Z1625,(R Z2998 u106 106),(R (R Z5314 u22 22) u86 86),Z1625⟩⟩,⟨⟨(R u107 Z545 107),(R u107 Z2227 107),Z3460,(R (R Z5583 u23 23) u87 87)⟩,⟨Z1006,(R u113 Z2506 113),Z3810,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨Z1418,Z2789,Z5016,Z1418⟩,⟨Z1731,Z3052,(R (R (R (R Z5422 u22 22) u23 23) u86 86) u87 87),Z1731⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z1789 43),(R (R Z3100 u92 92) u128 128),(R (R (R (R Z5429 u22 22) u23 23) u86 86) u87 87)⟩,⟨(R u107 Z557 107),(R u107 Z2236 107),Z3521,Z5596⟩,⟨Z1031,(R u49 Z2525 49),Z3832,Z7246⟩,⟨Z1423,Z2815,Z5049,Z1423⟩⟩,⟨⟨(R u8 Z159 8),(R u109 (R u102 Z1924 102) 109),(R u109 Z3145 109),(R (R Z5478 u22 22) u86 86)⟩,⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R u107 Z2273 107),Z3595,Z5678⟩,⟨(R (R Z1253 u72 72) u86 86),(R u113 Z2613 113),Z3881,(R (R Z7362 u16 16) u30 30)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z2878,(R (R Z5222 u23 23) u87 87),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R u8 Z2056 8),Z3248,(R (R Z5508 u22 22) u86 86)⟩,⟨(R (R Z825 u72 72) u78 78),(R u109 Z2325 109),Z3668,Z5808⟩,⟨Z1338,Z2669,(R (R Z4953 u22 22) u86 86),(R Z7502 u92 92)⟩,⟨Z1591,(R u42 Z2965 42),Z5257,Z1591⟩⟩,⟨⟨Z499,(R u42 Z2175 42),Z3432,(R (R Z5548 u23 23) u87 87)⟩,⟨Z990,(R (R Z2456 u46 46) u64 64),Z3760,Z6486⟩,⟨Z1382,Z2731,Z4979,(R Z7689 u92 92)⟩,⟨(R (R Z1650 u16 16) u64 64),(R u43 Z3016 43),(R (R Z5339 u23 23) u87 87),(R (R Z1650 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1833 u97 97),(R (R Z3104 u92 92) u128 128),(R (R Z5438 u22 22) u86 86)⟩,⟨(R Z587 u16 16),(R u107 Z2241 107),Z3557,Z5643⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u22 22) u23 23),(R u113 Z2550 113),Z3859,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨Z1427,Z2821,Z5203,Z1427⟩⟩,⟨⟨Z187,(R u102 (R Z1993 u70 70) 102),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z5491 u22 22) u86 86)⟩,⟨(R (R Z748 u13 13) u16 16),(R u107 Z2277 107),Z3615,Z5701⟩,⟨(R Z1278 u17 17),Z2628,Z3885,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R u113 Z2928 113),(R (R Z5231 u23 23) u87 87),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),(R u8 Z2067 8),(R Z3260 u128 128),(R (R Z5516 u23 23) u87 87)⟩,⟨(R (R Z931 u81 81) u86 86),(R u109 (R u102 Z2357 102) 109),Z3708,Z5812⟩,⟨Z1350,Z2676,(R (R Z4961 u22 22) u86 86),(R Z7526 u92 92)⟩,⟨Z1617,Z2979,Z5283,Z1617⟩⟩,⟨⟨(R u43 Z519 43),(R u43 Z2213 43),Z3439,(R (R Z5570 u23 23) u87 87)⟩,⟨Z996,Z2479,Z3764,(R (R Z6792 u64 64) u128 128)⟩,⟨(R Z1408 u92 92),Z2762,Z4989,(R (R Z7733 u30 30) u92 92)⟩,⟨Z1659,(R u107 Z3033 107),Z5362,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1879,(R u45 (R u29 Z3115 29) 45),(R (R Z5447 u22 22) u86 86)⟩,⟨(R Z591 u16 16),(R u43 (R u42 Z2245 42) 43),Z3570,Z5648⟩,⟨Z1219,(R u113 Z2557 113),Z3866,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z1431,Z2840,(R (R Z5212 u22 22) u86 86),Z1431⟩⟩,⟨⟨(R u65 Z231 65),Z2021,(R Z3208 u128 128),(R (R Z5500 u22 22) u86 86)⟩,⟨Z773,(R u109 Z2313 109),Z3619,Z5759⟩,⟨(R (R Z1305 u81 81) u93 93),Z2648,Z4924,Z7406⟩,⟨(R u29 Z1575 29),Z2946,Z5235,(R u29 Z1575 29)⟩⟩,⟨⟨(R u65 Z440 65),(R u102 Z2078 102),Z3321,(R (R Z5520 u23 23) u87 87)⟩,⟨Z970,(R u45 (R u43 Z2393 43) 45),Z3716,Z5850⟩,⟨(R Z1357 u92 92),(R u49 Z2687 49),(R (R Z4965 u22 22) u86 86),(R (R Z7643 u30 30) u92 92)⟩,⟨(R (R Z1622 u87 87) u93 93),Z2990,Z5308,(R (R Z1622 u87 87) u93 93)⟩⟩,⟨⟨(R u43 Z530 43),(R u43 Z2224 43),Z3455,(R (R Z5580 u23 23) u87 87)⟩,⟨Z1002,(R Z2485 u128 128),Z3773,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨Z1414,(R u102 Z2774 102),Z4999,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1674 u92 92) u128 128),(R u107 Z3042 107),(R (R (R (R Z5418 u22 22) u23 23) u86 86) u87 87),(R (R Z1674 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1888,(R u109 Z3134 109),(R (R Z5452 u22 22) u86 86)⟩,⟨(R Z616 u92 92),(R u43 Z2249 43),Z3581,Z5669⟩,⟨(R (R Z1249 u86 86) u87 87),(R u113 Z2602 113),Z3875,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨Z1437,(R Z2865 u64 64),(R (R Z5218 u22 22) u86 86),Z1437⟩⟩,⟨⟨Z341,Z2044,(R Z3234 u64 64),(R (R Z5504 u22 22) u86 86)⟩,⟨Z810,(R u109 Z2317 109),Z3653,Z5785⟩,⟨Z1317,Z2662,Z4935,(R (R Z7433 u64 64) u128 128)⟩,⟨Z1582,Z2959,Z5248,Z1582⟩⟩,⟨⟨(R u14 Z471 14),(R u102 Z2089 102),Z3328,(R (R Z5529 u23 23) u87 87)⟩,⟨(R (R Z985 u81 81) u87 87),(R u109 (R u107 Z2419 107) 109),Z3735,Z5869⟩,⟨Z1365,(R u49 Z2700 49),(R (R Z4974 u23 23) u87 87),(R Z7658 u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),Z2999,(R (R Z5324 u22 22) u86 86),(R (R Z1646 u16 16) u30 30)⟩⟩,⟨⟨(R u107 Z547 107),(R u107 Z2228 107),Z3462,(R (R Z5585 u23 23) u87 87)⟩,⟨Z1007,(R u113 Z2508 113),Z3817,(R Z7192 u92 92)⟩,⟨Z1419,Z2792,Z5018,Z1419⟩,⟨(R (R (R Z1754 u2 2) u33 33) u38 38),(R Z3073 u64 64),(R (R (R (R Z5424 u22 22) u23 23) u86 86) u87 87),(R (R (R Z1754 u2 2) u33 33) u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14763 ok14763)
