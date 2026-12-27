import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s19255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822194193255813709854) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 1044938479454978096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14564368537) (lf 954870333050617872)) (node (node (lf 5033517067) (lf 954857687324721196) (lf 5033517067) (lf 5033517067)) (lf 12550840499) (lf 16040927463) (lf 102259413696547)) (node (node (lf 12013707411) (lf 107761535320076) (lf 12013707411) (lf 12013707411)) (lf 12685058221) (lf 8389566579) (lf 810727102596153360)) (node (node (lf 1279072873654468620) (lf 129753781469226) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1071971074416656526) (lf 3522847) (lf 7600977376260437671960))) (node (node (node (lf 1089541) (lf 7822338308443889827870) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 1062977067757174888) (lf 59926672416805) (lf 59926672416805)) (lf 1126020867216195738) (lf 954870333587488792)) (node (node (lf 42334217805837) (lf 927840487606960180) (lf 42334217805837) (lf 42334217805837)) (lf 99517816152213) (lf 7315742763) (lf 13087244360)) (node (node (lf 99516071190661) (lf 8560081960708442816524) (lf 99516071190661) (lf 99516071190661)) (lf 125908377247941) (lf 1693418338862825560) (lf 954842294161932304)) (node (node (lf 1351843) (lf 15570763880) (lf 1351843) (lf 1351843)) (lf 5436416017) (lf 3293509) (lf 86869740339228))) (node (node (node (lf 1006706695) (lf 810740298346299432) (lf 1006706695) (lf 1006706695)) (lf 4228259883) (lf 12986944728738600517712) (lf 10939760668)) (node (node (lf 2080497675) (lf 954875276826345544) (lf 2080497675) (lf 2080497675)) (lf 12349489302) (lf 68726792233005) (lf 6862873421732043227152)) (node (node (lf 1253527) (lf 12617678868) (lf 1253527) (lf 1253527)) (lf 99740291179273090748661770) (lf 1711436585663037532) (lf 7822131139562495524888)) (node (node (lf 1368103) (lf 6494019616045590200356) (lf 1368103) (lf 1368103)) (lf 102762089264516544363790356) (lf 3318163) (lf 98960878764060))) (node (node (node (lf 79791760605869319544422404) (lf 810742497369554988) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1450033) (lf 1990851) (lf 94568939520044)) (node (node (lf 10035389090457605750796) (lf 6493884492663606050824) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11585104751532957909034) (lf 7449944145) (lf 7526983229984559317008)) (node (node (lf 7969822186296669536392) (lf 107763145932836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8707854109071898132676) (lf 3391763) (lf 774702707113295896)) (node (node (lf 97318121824421) (lf 828759099599880230) (lf 97318121824421) (lf 97318121824421)) (lf 1777863) (lf 3424633) (lf 113256140750876)))) (node (node (node (node (lf 1204357) (lf 810734799177547806) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204834) (lf 1071953475719905328) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 761883) (lf 774708756306296856)) (node (node (lf 13624254603) (lf 7600896326860307644468) (lf 13624254603) (lf 13624254603)) (lf 16308986035) (lf 15503777959) (lf 954865386523361338)) (node (node (lf 15944596496403) (lf 6272631652368769122316) (lf 15944596496403) (lf 15944596496403)) (lf 1548473) (lf 8389566517) (lf 810727106085814288)) (node (node (lf 10551960982613777399830) (lf 11811668016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5436465229) (lf 3359023) (lf 927825092565123096))) (node (node (node (lf 4630618117) (lf 86869740879902) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 134153036005438) (lf 95119232770189) (lf 95119232770189)) (lf 8389402717) (lf 94568939094044)) (node (node (lf 95117487743109) (lf 918836583665827898) (lf 95117487743109) (lf 95117487743109)) (lf 103916265447573) (lf 15906726059) (lf 112163273277516)) (node (node (lf 810731505810817156) (lf 1044938477039058956) (lf 810731505810817156) (lf 810731505810817156)) (lf 5302198343) (lf 206715971502168) (lf 774702701744455704)) (node (node (lf 1351717) (lf 13960183888) (lf 1351717) (lf 1351717)) (lf 14027440272) (lf 3244363) (lf 92363808899100))) (node (node (node (lf 11208351879) (lf 837761897989619752) (lf 11208351879) (lf 11208351879)) (lf 3288653839) (lf 1585320401457315920) (lf 774711505823563816)) (node (node (lf 113809185431691) (lf 8322285640) (lf 113809185431691) (lf 113809185431691)) (lf 1515701) (lf 130307833233580) (lf 711647907975233552)) (node (node (lf 1302679) (lf 828759098391920660) (lf 1302679) (lf 1302679)) (lf 1679437) (lf 3227907) (lf 6641584554839210524696)) (node (node (lf 15503515783) (lf 846773497975144484) (lf 15503515783) (lf 15503515783)) (lf 8117540287063797563540) (lf 3473761) (lf 102259413696540))) (node (node (node (lf 92919001325703) (lf 7822257251347178405932) (lf 92919001325703) (lf 92919001325703)) (lf 401425) (lf 7047258181) (lf 837768490630152227)) (node (node (lf 97316511015053) (lf 91268592222216) (lf 97316511015053) (lf 97316511015053)) (lf 103916399648939) (lf 7315529777) (lf 6641584550441164013584)) (node (node (lf 2080612379) (lf 93469628776486) (lf 2080612379) (lf 2080612379)) (lf 8707854107422429315212) (lf 3408153) (lf 7600869289869380583448)) (node (node (lf 97318121824393) (lf 9002803834970951778346) (lf 97318121824393) (lf 97318121824393)) (lf 118761350283414) (lf 3375485) (lf 6346436652957855711262)))) (node (node (node (node (lf 1204359) (lf 810734802667208734) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 12617973822) (lf 1417261) (lf 1417261)) (lf 104576584825608356753915930) (lf 810731500307120152)) (node (node (lf 11476885643) (lf 918833285130944564) (lf 11476885643) (lf 11476885643)) (lf 29140480991253) (lf 860233) (lf 102262903357475)) (node (node (lf 46731190542357) (lf 6494001588452941152268) (lf 46731190542357) (lf 46731190542357)) (lf 565315) (lf 134706416615636) (lf 837748701971038224)) (node (node (lf 87421510402190) (lf 129754184122416) (lf 87421510402190) (lf 87421510402190)) (lf 53331750395977) (lf 3359035) (lf 83571205996568))) (node (node (node (lf 11074084997) (lf 7527046293573482151976) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1062977068025610344) (lf 130303739076749) (lf 130303739076749)) (lf 8389369933) (lf 102265520603164)) (node (node (lf 774698310208405636) (lf 7822338323837052616762) (lf 774698310208405636) (lf 774698310208405636)) (lf 134702322458773) (lf 16846250155) (lf 116559172075604)) (node (node (lf 954862087250813060) (lf 96766553096206) (lf 954862087250813060) (lf 954862087250813060)) (lf 1035941177349128326) (lf 2056427) (lf 954846689523630104)) (node (node (lf 125905692598437) (lf 15570108478) (lf 125905692598437) (lf 125905692598437)) (lf 679955) (lf 3457359) (lf 810742494416699420))) (node (node (node (lf 1122313) (lf 92367298822184) (lf 1122313) (lf 1122313)) (lf 4228210727) (lf 1990885) (lf 927848736896958504)) (node (node (lf 711647915559436422) (lf 954876377143345230) (lf 711647915559436422) (lf 711647915559436422)) (lf 1515673) (lf 909415) (lf 837748699420655632)) (node (node (lf 10330573011789929414664) (lf 1098981673104474132) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100344237589254090412032012) (lf 3326211) (lf 756688308603781144)) (node (node (lf 57727649128487) (lf 846774597486788644) (lf 57727649128487) (lf 57727649128487)) (lf 729159) (lf 3228003) (lf 102262903357468))) (node (node (node (lf 92919001391241) (lf 94564443029548) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 15638241445) (lf 954862082686615587)) (node (node (lf 114910844559501) (lf 12617580552) (lf 114910844559501) (lf 114910844559501)) (lf 846779546229620890) (lf 1657385143260282928) (lf 6641602564839673528336)) (node (node (lf 10671579275) (lf 127554489745446) (lf 10671579275) (lf 10671579275)) (lf 100949364644900102929465358) (lf 3391773) (lf 837753098406936600)) (node (node (lf 97318121808009) (lf 103366442483760) (lf 97318121808009) (lf 97318121808009)) (lf 729173) (lf 3473789) (lf 7527028273677414498334)))) (node (node (node (node (lf 1597579) (lf 837756398552432670) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 127555697705022) (lf 24741897609229) (lf 24741897609229)) (lf 1728667) (lf 918817891968114712)) (node (node (lf 15944059559947) (lf 7600977391653600460852) (lf 15944059559947) (lf 15944059559947)) (lf 1387172460461588500) (lf 15638249700) (lf 112163272884296)) (node (node (lf 83418980840614172431630340) (lf 846770197829599244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1663171) (lf 134705476960436) (lf 79173159288848)) (node (node (lf 87421510402190) (lf 1540280) (lf 87421510402190) (lf 87421510402190)) (lf 53331750395921) (lf 3350935) (lf 837756396002066460))) (node (node (node (lf 13221601413) (lf 774711503206318120) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 14832795852) (lf 116559171977244)) (node (node (lf 918828891648401540) (lf 927843786141843514) (lf 918828891648401540) (lf 918828891648401540)) (lf 9002857884217955877012) (lf 8389501029) (lf 684626310076760080)) (node (node (lf 2080563219) (lf 134149948997646) (lf 2080563219) (lf 2080563219)) (lf 99135754527527676485877768) (lf 14020088513050675347548) (lf 6346391613663047041048)) (node (node (lf 8412526040113757855906) (lf 129757942218856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1728659) (lf 3539285) (lf 954857684640038940))) (node (node (node (lf 40133852274697) (lf 6862999537914772619308) (lf 40133852274697) (lf 40133852274697)) (lf 4228177935) (lf 1892547) (lf 878304193461829676)) (node (node (lf 927828394254614662) (lf 1098975073886953520) (lf 927828394254614662) (lf 927828394254614662)) (lf 101716973658265) (lf 131407344877774) (lf 79173158928400)) (node (node (lf 1261056275853246472) (lf 96768029491236) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 114912724033677) (lf 3244301) (lf 7527046284777389129752)) (node (node (lf 57727112224777) (lf 1044938478649671716) (lf 57727112224777) (lf 57727112224777)) (lf 974919) (lf 3457393) (lf 8322088988))) (node (node (node (lf 756688309946753158) (lf 918828890305691692) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318323159184) (lf 16443547845) (lf 107214464090164)) (node (node (lf 936845489248239752) (lf 93467883945996) (lf 936845489248239752) (lf 936845489248239752)) (lf 1126002723126591642) (lf 16443662515) (lf 7822194185559232315408)) (node (node (lf 837756402512576650) (lf 12617859114) (lf 837756402512576650) (lf 837756402512576650)) (lf 131405532717199) (lf 3522845) (lf 837753100017549336)) (node (node (lf 8560118009301034123428) (lf 1062950678941237296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6510288921) (lf 878285499884830736) (lf 6641602572536254922782))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774706003769131038) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 1062952877964492848) (lf 102815948431499) (lf 102815948431499)) (lf 14564360344) (lf 107212048400400)) (node (node (lf 9597722763) (lf 94566322274348) (lf 9597722763) (lf 9597722763)) (lf 12148170899) (lf 15638257831) (lf 102259413770298)) (node (node (lf 12013756563) (lf 114358605185036) (lf 12013756563) (lf 12013756563)) (lf 103916332548268) (lf 7852679253) (lf 7527082309176361648144)) (node (node (lf 10478164980977407000588) (lf 134151828045866) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1071970524325265550) (lf 3162407) (lf 7822338305145354944536))) (node (node (node (lf 872488965) (lf 918821193724297246) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 1099005864776204392) (lf 59926672416781) (lf 59926672416781)) (lf 1810525) (lf 107212585041944)) (node (node (lf 81000834017446539126980612) (lf 954862083492184116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 134702322573477) (lf 16040960235) (lf 927853686511222860)) (node (node (lf 117108257235077) (lf 8707655913298387664908) (lf 117108257235077) (lf 117108257235077)) (lf 117111747289221) (lf 206716105818216) (lf 79173159485456)) (node (node (lf 1368227) (lf 15839199340) (lf 1368227) (lf 1368227)) (lf 6510223377) (lf 3342661) (lf 774711497837576220))) (node (node (node (lf 2617319431) (lf 810740300225347624) (lf 2617319431) (lf 2617319431)) (lf 3288686607) (lf 12986944728738600517712) (lf 13087244316)) (node (node (lf 2080497671) (lf 954876376337989704) (lf 2080497671) (lf 2080497671)) (lf 101167016493206) (lf 130307900154029) (lf 7822104113566684741648)) (node (node (lf 10671546515) (lf 127553281785876) (lf 10671546515) (lf 10671546515)) (lf 13893214411) (lf 2056431) (lf 711652310450946072)) (node (node (lf 10847144904496058220550) (lf 846770199440212004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 102762974726248130400632852) (lf 3375457) (lf 954862082686615580))) (node (node (node (lf 79791760605869320014209030) (lf 810742499248603180) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 3288703017) (lf 1990819) (lf 107213927219244)) (node (node (lf 10035389090457605750792) (lf 8559919828922833928200) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11585104751532957909018) (lf 7449944113) (lf 7822131135164449013776)) (node (node (lf 972878684850667656) (lf 127554355527716) (lf 972878684850667656) (lf 972878684850667656)) (lf 8117504253868195217548) (lf 3178773) (lf 6862999526919656341528)) (node (node (lf 101716168335525) (lf 828759099868315690) (lf 101716168335525) (lf 101716168335525)) (lf 1777815) (lf 3449251) (lf 116554675683356)))) (node (node (node (node (lf 1335429) (lf 7527082316872943042590) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 8560226095687728234544) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1007691) (lf 878296495538143256)) (node (node (lf 10403045515) (lf 7822257255745224917044) (lf 10403045515) (lf 10403045515)) (lf 16308920467) (lf 1908841) (lf 954865381221621818)) (node (node (lf 46731190509587) (lf 6493992581253686394892) (lf 46731190509587) (lf 46731190509587)) (lf 1548465) (lf 7852433461) (lf 837748700360425488)) (node (node (lf 10551960982613777399822) (lf 107763951239216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 53331750412361) (lf 3162419) (lf 927825094444171288))) (node (node (node (lf 4630683653) (lf 6641602578033813061672) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1044949475376562256) (lf 130303739125925) (lf 130303739125925)) (lf 6510321693) (lf 107213926793244)) (node (node (lf 112709673787525) (lf 927843783054786618) (lf 112709673787525) (lf 112709673787525)) (lf 101716973625493) (lf 16846282987) (lf 954876383787122766)) (node (node (lf 954846693886673028) (lf 1062952875548573708) (lf 954846693886673028) (lf 954846693886673028)) (lf 6912811079) (lf 2056315) (lf 810731499300290584)) (node (node (lf 29140078370853) (lf 15570796648) (lf 29140078370853) (lf 29140078370853)) (lf 14027423888) (lf 3391821) (lf 954855485616750620))) (node (node (node (lf 13355835527) (lf 918826688061177896) (lf 13355835527) (lf 13355835527)) (lf 4228259855) (lf 106994141370981130044981282) (lf 878296496611885096)) (node (node (lf 87420906365063) (lf 954875277631717452) (lf 87420906365063) (lf 87420906365063)) (lf 12416622761) (lf 130307833036972) (lf 756683904920027152)) (node (node (lf 1237127) (lf 846774596413046804) (lf 1237127) (lf 1237127)) (lf 59928551710733) (lf 3252619) (lf 756688305114120216)) (node (node (lf 1035920284480454790) (lf 8560081973902582349860) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9003002018649834406036) (lf 3490145) (lf 918836583665713180))) (node (node (node (lf 84122371432581) (lf 837764095133827116) (lf 84122371432581) (lf 84122371432581)) (lf 26941055115281) (lf 15906709733) (lf 878304193998700596)) (node (node (lf 114908697059465) (lf 93467615510536) (lf 114908697059465) (lf 114908697059465)) (lf 103916399648923) (lf 7047094321) (lf 6862945479326081286160)) (node (node (lf 3959660571) (lf 96768163708966) (lf 3959660571) (lf 3959660571)) (lf 8707854109071898083468) (lf 3424537) (lf 7822230218754297856024)) (node (node (lf 128104984289447) (lf 1044938479052324906) (lf 128104984289447) (lf 128104984289447)) (lf 1777753) (lf 3391869) (lf 6641584558137745408030)))) (node (node (node (node (lf 1597575) (lf 837756396941819934) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 127555966795880) (lf 26941055131685) (lf 26941055131685)) (lf 1810635) (lf 837759151089598488)) (node (node (lf 13624500363) (lf 954862082686779444) (lf 13624500363) (lf 13624500363)) (lf 64324987412517) (lf 860201) (lf 102265521143866)) (node (node (lf 46732801155093) (lf 8560036924712169029644) (lf 46732801155093) (lf 46732801155093)) (lf 614467) (lf 134706416615604) (lf 837748703850086416)) (node (node (lf 10671571094) (lf 130853695766576) (lf 10671571094) (lf 10671571094)) (lf 5436448841) (lf 3391803) (lf 756691601501437980))) (node (node (node (lf 13221568645) (lf 7600833269868454576168) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884109) (lf 1071984267280367720) (lf 130304812884109) (lf 130304812884109)) (lf 6241755165) (lf 107214866432028)) (node (node (lf 918813498284261508) (lf 918836585008037946) (lf 918813498284261508) (lf 918813498284261508)) (lf 6936804533563976614036) (lf 15772246187) (lf 116561319559252)) (node (node (lf 1237015) (lf 12349194254) (lf 1237015) (lf 1237015)) (lf 57729259970569) (lf 2056379) (lf 83569326391320)) (node (node (lf 99517145063557) (lf 15838576702) (lf 99517145063557) (lf 99517145063557)) (lf 1745107) (lf 3391829) (lf 837764092583575580))) (node (node (node (lf 13745036271623) (lf 954855486422417448) (lf 13745036271623) (lf 13745036271623)) (lf 2886000655) (lf 1876163) (lf 954870334661230632)) (node (node (lf 927820697673220230) (lf 116556554829908) (lf 927820697673220230) (lf 927820697673220230)) (lf 12416524441) (lf 909391) (lf 79169669267472)) (node (node (lf 1261056275853262868) (lf 1098959680723992596) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 100344827939109294114947084) (lf 3350935) (lf 6641602569237720039448)) (node (node (lf 57727112241161) (lf 103366442385444) (lf 57727112241161) (lf 57727112241161)) (lf 974937) (lf 3309923) (lf 113254932742172))) (node (node (node (lf 6198790635083801870468) (lf 94566322077740) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686313) (lf 16443613413) (lf 954862087988478004)) (node (node (lf 792713258540826760) (lf 114358336749576) (lf 792713258540826760) (lf 792713258540826760)) (lf 1126003273486450858) (lf 1657385142991847472) (lf 6862963493724590800912)) (node (node (lf 12550660251) (lf 96768432144426) (lf 12550660251) (lf 12550660251)) (lf 100949364644900102929432590) (lf 3440925) (lf 7527109335172172431384)) (node (node (lf 128104984289445) (lf 101166881423408) (lf 128104984289445) (lf 128104984289445)) (lf 5973385241) (lf 3506557) (lf 7822176178857304195102)))) (node (node (node (node (lf 1335443) (lf 837756400431480862) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 129754720993342) (lf 59926403964965) (lf 59926403964965)) (lf 2056395) (lf 918841536568459288)) (node (node (lf 15944059559941) (lf 7822338320538517733428) (lf 15944059559941) (lf 15944059559941)) (lf 103915996995749) (lf 128108541542568) (lf 113262784528456)) (node (node (lf 99516071190675) (lf 8707628891700623392780) (lf 99516071190675) (lf 99516071190675)) (lf 1613893) (lf 974963) (lf 918813495263854608)) (node (node (lf 319523) (lf 1507390) (lf 319523) (lf 319523)) (lf 5436448785) (lf 3547567) (lf 86866250678300))) (node (node (node (lf 11074183301) (lf 6862999535715749363752) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 794719) (lf 116561319460892)) (node (node (lf 1171471) (lf 954865382027067450) (lf 1171471) (lf 1171471)) (lf 9002857885867424645268) (lf 8389501005) (lf 5829855753602429288464)) (node (node (lf 2080563207) (lf 828759097989267470) (lf 2080563207) (lf 2080563207)) (lf 99135754527527676485861384) (lf 1711436586065756268) (lf 6641539518842936737816)) (node (node (lf 8412490009117514285188) (lf 130857453863016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1744981) (lf 3359067) (lf 94564442800156))) (node (node (node (lf 40134926016521) (lf 810742495758942252) (lf 40134926016521) (lf 40134926016521)) (lf 7449600039) (lf 1990891) (lf 918841537910636588)) (node (node (lf 1187857) (lf 1098975073887051824) (lf 1187857) (lf 1187857)) (lf 12416524441) (lf 7449976937) (lf 6641539514444890226704)) (node (node (lf 828746454143238280) (lf 12349374500) (lf 828746454143238280) (lf 828746454143238280)) (lf 130306155323533) (lf 3375377) (lf 7600833261072361553944)) (node (node (lf 57727649128457) (lf 1062952877159186468) (lf 57727649128457) (lf 57727649128457)) (lf 581655) (lf 3482023) (lf 954875276826345500))) (node (node (node (lf 756688309946753156) (lf 927836087681400876) (lf 756688309946753156) (lf 756688309946753156)) (lf 1466419) (lf 16443547813) (lf 98964368424995)) (node (node (lf 3422724115) (lf 96766418878476) (lf 3422724115) (lf 3422724115)) (lf 12685107381) (lf 16846315699) (lf 774698307187736592)) (node (node (lf 1279038238836817932) (lf 11409014826) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 131405532684431) (lf 3359007) (lf 837753101896597528)) (node (node (lf 8560118009301034107016) (lf 1071957878195994672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 729161) (lf 107212047613968) (lf 6862963501421172195358))))) (node (node (node (node (node (lf 1106053) (lf 774706005648179230) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 1044931877553029168) (lf 129205167038635) (lf 129205167038635)) (lf 761931) (lf 107212584484888)) (node (node (lf 10403029131) (lf 837768491569725492) (lf 10403029131) (lf 10403029131)) (lf 16308936883) (lf 16040911047) (lf 927848738104918074)) (node (node (lf 7748434236364146507923) (lf 127552744914956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341791) (lf 8389566565) (lf 7822230214356251344912)) (node (node (lf 1279072873654419468) (lf 12349472816) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1712209) (lf 3424553) (lf 918817893310365720))) (node (node (node (lf 4630585349) (lf 954849988864278558) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 1099008063799459948) (lf 59926403915789) (lf 59926403915789)) (lf 6510321749) (lf 107212585271320)) (node (node (lf 95117487743115) (lf 954862085371232308) (lf 95117487743115) (lf 95117487743115)) (lf 134702322573461) (lf 16846266603) (lf 954875284275494988)) (node (node (lf 117110136316053) (lf 103366442188812) (lf 117110136316053) (lf 117110136316053)) (lf 1026932878448541828) (lf 206716105818200) (lf 711652306021744664)) (node (node (lf 1400995) (lf 1540158) (lf 1400995) (lf 1400995)) (lf 114912858316945) (lf 3424585) (lf 810740295393411100))) (node (node (node (lf 9597689991) (lf 7822257249148155150376) (lf 9597689991) (lf 9597689991)) (lf 7449485355) (lf 1585320401457348696) (lf 810737553727979550)) (node (node (lf 5301854223) (lf 116554675683400) (lf 5301854223) (lf 5301854223)) (lf 12349390998) (lf 130307497500845) (lf 684626314640162832)) (node (node (lf 1237139) (lf 134150351650836) (lf 1237139) (lf 1237139)) (lf 13758980235) (lf 2048238) (lf 711652312329994264)) (node (node (lf 11342766215) (lf 8707628904894762926116) (lf 11342766215) (lf 11342766215)) (lf 134704470204565) (lf 3408225) (lf 98962489376796))) (node (node (node (lf 79791760605869320014209028) (lf 837764093523214380) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 401453) (lf 8929278100447367282850) (lf 94568939749420)) (node (node (lf 10035389090457605734408) (lf 78074452492296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11585104751532957843482) (lf 7315726417) (lf 711647914283483152)) (node (node (lf 972878684850651272) (lf 129753378816036) (lf 972878684850651272) (lf 972878684850651272)) (lf 8707800064226900869260) (lf 3293461) (lf 810731500642664472)) (node (node (lf 92919941079177) (lf 846773498377797674) (lf 92919941079177) (lf 92919941079177)) (lf 1728663) (lf 3506553) (lf 116556554731548)))) (node (node (node (node (lf 1597573) (lf 7822230222052832739358) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 9003074054247129382960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 614427) (lf 810731499300347928)) (node (node (lf 11476787339) (lf 837768493180338228) (lf 11476787339) (lf 11476787339)) (lf 8929061900174174208146) (lf 860263) (lf 954870335869190202)) (node (node (lf 15944596496389) (lf 846766899294666764) (lf 15944596496389) (lf 15944596496389)) (lf 1515697) (lf 68727329169461) (lf 7527109330774125920272)) (node (node (lf 10551960982613777367054) (lf 114361021104176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 5436465225) (lf 3309875) (lf 954846690329395224))) (node (node (node (lf 9463472261) (lf 6862963506918730334248) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 1062963873886077008) (lf 130303739125901) (lf 130303739125901)) (lf 8389369941) (lf 107214463729692)) (node (node (lf 112711552868493) (lf 954865381221662778) (lf 112711552868493) (lf 112711552868493)) (lf 103915996881045) (lf 16040943819) (lf 113262784675918)) (node (node (lf 954862087250813074) (lf 90169483231246) (lf 954862087250813074) (lf 954862087250813074)) (lf 15503843527) (lf 8389615675) (lf 837753097467166744)) (node (node (lf 99517413531813) (lf 15839232108) (lf 99517413531813) (lf 99517413531813)) (lf 696403) (lf 3457357) (lf 92365419511836))) (node (node (node (lf 13356032135) (lf 954855485617012776) (lf 13356032135) (lf 13356032135)) (lf 7449600049) (lf 1892581) (lf 107213658587176)) (node (node (lf 113809185431687) (lf 954875279510765644) (lf 113809185431687) (lf 113809185431687)) (lf 12416622745) (lf 130307430383788) (lf 774698303697944592)) (node (node (lf 1253401) (lf 103366442254356) (lf 1253401) (lf 1253401)) (lf 59928551661581) (lf 3293443) (lf 7822176175558769311768)) (node (node (lf 1384489) (lf 8707655926492527198244) (lf 1384489) (lf 1384489)) (lf 9002984002601856041108) (lf 3514795) (lf 954865381221548060))) (node (node (node (lf 92918464454789) (lf 837764097012875308) (lf 92918464454789) (lf 92918464454789)) (lf 3288703017) (lf 16443580645) (lf 918841538447507508)) (node (node (lf 97316510998665) (lf 96766150443016) (lf 97316510998665) (lf 97316510998665)) (lf 103916399583387) (lf 1657385143260479568) (lf 7822176171160722800656)) (node (node (lf 3959676955) (lf 12349390886) (lf 3959676955) (lf 3959676955)) (lf 100949364644900102929465414) (lf 3490073) (lf 810731502253277208)) (node (node (lf 128104447402121) (lf 1062952877561839658) (lf 128104447402121) (lf 128104447402121)) (lf 6510288981) (lf 3416479) (lf 6862945487022662680606)))) (node (node (node (node (lf 1204363) (lf 7527109338470707314718) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 129754990051436) (lf 26941055131661) (lf 26941055131661)) (lf 2056413) (lf 878304192119652376)) (node (node (lf 7453250302387237781643) (lf 98962489540660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 64324987412501) (lf 7047028777) (lf 102262903431226)) (node (node (lf 46731190509573) (lf 6494019602851450667020) (lf 46731190509573) (lf 46731190509573)) (lf 1614019) (lf 134706416484532) (lf 918813493921644560)) (node (node (lf 10671571086) (lf 134152230699056) (lf 10671571086) (lf 10671571086)) (lf 44535388905489) (lf 3506491) (lf 774706000279355420))) (node (node (node (lf 10000375941) (lf 7822194198753371848744) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1071986466303623276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8389369885) (lf 13086818332)) (node (node (lf 918828891648401546) (lf 918836586887086138) (lf 918828891648401546) (lf 918828891648401546)) (lf 9002857885867424759972) (lf 1941613) (lf 116561319788628)) (node (node (lf 2080579607) (lf 9529966606) (lf 2080579607) (lf 2080579607)) (lf 99135754527527676485877828) (lf 16846315707) (lf 83571205439512)) (node (node (lf 125906229469349) (lf 15972810814) (lf 125906229469349) (lf 125906229469349)) (lf 1728707) (lf 3424597) (lf 94562832187420))) (node (node (node (lf 13745036271621) (lf 954855488301465640) (lf 13745036271621) (lf 13745036271621)) (lf 4228210703) (lf 1925351) (lf 107213659013160)) (node (node (lf 927828394321764490) (lf 13154017348) (lf 927828394321764490) (lf 927828394321764490)) (lf 12416622761) (lf 16040943823) (lf 954842291477118992)) (node (node (lf 10330573011789929414664) (lf 91270471270436) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100344827939109294114897932) (lf 3178761) (lf 6862963498122637312024)) (node (node (lf 26940786647049) (lf 1044936279626416164) (lf 26940786647049) (lf 26940786647049)) (lf 729111) (lf 3342691) (lf 116553870278684))) (node (node (node (lf 684626317392527492) (lf 7822338316140471222316) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686289) (lf 15906676933) (lf 954862082686738484)) (node (node (lf 936845489248256140) (lf 127552476479496) (lf 936845489248256140) (lf 936845489248256140)) (lf 1126003273486450842) (lf 1657384043480219696) (lf 774698305577123856)) (node (node (lf 12550627475) (lf 97867943788586) (lf 12550627475) (lf 12550627475)) (lf 131405666967695) (lf 3473693) (lf 7600896311467144855576)) (node (node (lf 128105521160357) (lf 936849889374634032) (lf 128105521160357) (lf 128105521160357)) (lf 6510288969) (lf 3539325) (lf 756691605259616286)))) (node (node (node (node (lf 1597587) (lf 927828389891997726) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 130854232637502) (lf 59926403964941) (lf 59926403964941)) (lf 1663131) (lf 927848735823216664)) (node (node (lf 24740957921293) (lf 918833288352202804) (lf 24740957921293) (lf 24740957921293)) (lf 103915996995733) (lf 15638249640) (lf 116561319460936)) (node (node (lf 117108257235091) (lf 828759097855049740) (lf 117108257235091) (lf 117108257235091)) (lf 46734412161093) (lf 974951) (lf 918813497142902800)) (node (node (lf 352291) (lf 13154844740) (lf 352291) (lf 352291)) (lf 6510223433) (lf 3178821) (lf 954849988058529820))) (node (node (node (lf 13221666949) (lf 810740296735686696) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 778319) (lf 10939531292)) (node (node (lf 2080514063) (lf 954865383906115642) (lf 2080514063) (lf 2080514063)) (lf 12416606375) (lf 8389500973) (lf 6346364587667236257808)) (node (node (lf 10268893331) (lf 9002803819577788989454) (lf 10268893331) (lf 10268893331)) (lf 1663051) (lf 1711436586065756252) (lf 6862900447727854010392)) (node (node (lf 8412526037914533249156) (lf 134155988795496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 64327135043605) (lf 3391835) (lf 94566321848348))) (node (node (node (lf 40134926082057) (lf 7527082324569524437036) (lf 40134926082057) (lf 40134926082057)) (lf 7449600015) (lf 1925315) (lf 927848737165393964)) (node (node (lf 9346855575561) (lf 76974940848136) (lf 9346855575561) (lf 9346855575561)) (lf 1531963) (lf 7449976913) (lf 6862900443329807499280)) (node (node (lf 972861642219094152) (lf 12617809956) (lf 972861642219094152) (lf 972861642219094152)) (lf 130305886822541) (lf 3440913) (lf 7822194189957278826520)) (node (node (lf 10920940892388331929636) (lf 1098981674178215972) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 974871) (lf 3252619) (lf 112156629106716))) (node (node (node (lf 1006739467) (lf 927836089560449068) (lf 1006739467) (lf 1006739467)) (lf 11289920815357093109794) (lf 15369543845) (lf 98964368547892)) (node (node (lf 82814444134824463330082835) (lf 12349177868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685107373) (lf 1126034063570387122) (lf 774698309066784784)) (node (node (lf 10478164980977407000588) (lf 107763548586026) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1071971074416656582) (lf 3408159) (lf 83569326751768)) (node (node (lf 1400875) (lf 1098979475960266800) (lf 1400875) (lf 1400875)) (lf 5973286937) (lf 878304191582781456) (lf 774706002158518302))))) (node (node (node (node (node (lf 1138821) (lf 6862999530218191224862) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 1062946276330946608) (lf 837764100167843978) (lf 837764100167843978)) (lf 1007709) (lf 774702701744513048)) (node (node (lf 11476770955) (lf 7527109350565335220276) (lf 11476770955) (lf 11476770955)) (lf 12550824083) (lf 16040911015) (lf 954865381221548067)) (node (node (lf 1220629) (lf 129751768203276) (lf 1220629) (lf 1220629)) (lf 12685090993) (lf 8389566549) (lf 810727104206766096)) (node (node (lf 10551960965571011592206) (lf 12617908272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750412365) (lf 3244331) (lf 918817895189413912))) (node (node (node (lf 1409392645) (lf 954849990743326750) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 127555966140478) (lf 97318390292645) (lf 97318390292645)) (lf 6510321741) (lf 107213658325020)) (node (node (lf 112709673787531) (lf 98964368785460) (lf 112709673787531) (lf 112709673787531)) (lf 103916265447589) (lf 15906726091) (lf 112163273048140)) (node (node (lf 117110136283269) (lf 1062950676525318156) (lf 117110136283269) (lf 117110136283269)) (lf 1026937276495052932) (lf 206716105719896) (lf 756688302966538264)) (node (node (lf 1466531) (lf 13154877508) (lf 1466531) (lf 1466531)) (lf 114912791199888) (lf 3490121) (lf 837761893560287260))) (node (node (node (lf 11208302727) (lf 837761896110571560) (lf 11208302727) (lf 11208302727)) (lf 4228259879) (lf 1585320401457348688) (lf 878304192522305566)) (node (node (lf 87420906365067) (lf 116556554731592) (lf 87420906365067) (lf 87420906365067)) (lf 11946737814) (lf 130307833233612) (lf 684626316519211024)) (node (node (lf 10671546503) (lf 846766899831537684) (lf 10671546503) (lf 10671546503)) (lf 8634004080183119200394) (lf 3162371) (lf 6346436649659320827928)) (node (node (lf 15503532199) (lf 9002776810074652622884) (lf 15503532199) (lf 15503532199)) (lf 9003002018649834406084) (lf 3440993) (lf 98964368424988))) (node (node (node (lf 92918464454791) (lf 7527109346167288709164) (lf 92918464454791) (lf 92918464454791)) (lf 401449) (lf 7315726437) (lf 107213927448620)) (node (node (lf 79724190736521) (lf 90169080578056) (lf 79724190736521) (lf 79724190736521)) (lf 11585104749883086422042) (lf 7315726385) (lf 6346436645261274316816)) (node (node (lf 1269787) (lf 134151425392676) (lf 1269787) (lf 1269787)) (lf 8707854109071898132620) (lf 3375385) (lf 7527082313574408159256)) (node (node (lf 128104447402149) (lf 8707655929791062081578) (lf 128104447402149) (lf 128104447402149)) (lf 1630359) (lf 3187075) (lf 8322285596)))) (node (node (node (node (lf 1138823) (lf 810734800788160542) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 1098981675117740082) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1007643) (lf 810737553325326360)) (node (node (lf 13624270987) (lf 837768495059386420) (lf 13624270987) (lf 13624270987)) (lf 1482805) (lf 860261) (lf 107214866743354)) (node (node (lf 29139004497941) (lf 8707601870102859120652) (lf 29139004497941) (lf 29139004497941)) (lf 12617973936) (lf 134705544077493) (lf 7822257235954015617040)) (node (node (lf 86441664369572064459407374) (lf 127555160834096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 6510223439) (lf 3424565) (lf 954846692208443416))) (node (node (node (lf 10000343173) (lf 774711499716657192) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 1071971073140834384) (lf 103915460010125) (lf 103915460010125)) (lf 6241820701) (lf 102258473984028)) (node (node (lf 112711552835717) (lf 102262903472186) (lf 112711552835717) (lf 112711552835717)) (lf 134702859460773) (lf 16040943787) (lf 113262784905294)) (node (node (lf 954862087049461892) (lf 93468018163726) (lf 954862087049461892) (lf 954862087049461892)) (lf 13893165191) (lf 2056435) (lf 83567715778584)) (node (node (lf 95119098552453) (lf 16376103028) (lf 95119098552453) (lf 95119098552453)) (lf 680003) (lf 3359055) (lf 92367298560028))) (node (node (node (lf 7305658333200028598407) (lf 92365419773992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485327) (lf 1925349) (lf 918841537642201128)) (node (node (lf 113810124972175) (lf 112158508318796) (lf 113810124972175) (lf 113810124972175)) (lf 1515689) (lf 1957999) (lf 810727101253779472)) (node (node (lf 1261021641035644936) (lf 1098979474081218580) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 100344827939109294114947140) (lf 3318163) (lf 756688306724732952)) (node (node (lf 26940786663433) (lf 9002803831672416895012) (lf 26940786663433) (lf 26940786663433)) (lf 9003002017000365523092) (lf 3539297) (lf 102261024309276))) (node (node (node (lf 92919001325701) (lf 918828887084433452) (lf 92919001325701) (lf 92919001325701)) (lf 3288702993) (lf 15638241477) (lf 927848737702264884)) (node (node (lf 114908697043081) (lf 12349145096) (lf 114908697043081) (lf 114908697043081)) (lf 138001394393259) (lf 1657385143260479536) (lf 756683910557270032)) (node (node (lf 10671579283) (lf 12617826342) (lf 10671579283) (lf 10671579283)) (lf 100948774286038799349235726) (lf 3375389) (lf 810731504132325400)) (node (node (lf 101716705222821) (lf 9003074050948594499626) (lf 101716705222821) (lf 101716705222821)) (lf 5973385289) (lf 3441021) (lf 756691603649003550)))) (node (node (node (node (lf 1335435) (lf 7822257243650597011486) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 134153036562548) (lf 59926672416811) (lf 59926672416811)) (lf 1810587) (lf 918817891967852568)) (node (node (lf 1155085) (lf 98964368588852) (lf 1155085) (lf 1155085)) (lf 64324987297813) (lf 7047028777) (lf 107214866972730)) (node (node (lf 46732801187861) (lf 828755799320117260) (lf 46732801187861) (lf 46732801187861)) (lf 1630403) (lf 1103514964915290292) (lf 79171280240656)) (node (node (lf 10671538318) (lf 12617924658) (lf 10671538318) (lf 10671538318)) (lf 6510223437) (lf 3522875) (lf 810734797835190300))) (node (node (node (lf 11074117765) (lf 774711501327269928) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1099005860212703294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832804045) (lf 113262784528412)) (node (node (lf 918828891447050372) (lf 7822347331036307374138) (lf 918828891447050372) (lf 918828891447050372)) (lf 9002857885867424759956) (lf 8389501035) (lf 13087244384)) (node (node (lf 1677910023) (lf 127552879132686) (lf 1677910023) (lf 1677910023)) (lf 99135164195684672269221896) (lf 16846250171) (lf 6198817661073102192664)) (node (node (lf 6641602578041397330052) (lf 127557308317776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1990867) (lf 3490133) (lf 918828887084204060))) (node (node (node (lf 22541666230281) (lf 92367299018792) (lf 22541666230281) (lf 22541666230281)) (lf 7449600043) (lf 1990887) (lf 837764099630121004)) (node (node (lf 927828394321764486) (lf 15838576723) (lf 927828394321764486) (lf 927828394321764486)) (lf 12416622745) (lf 16040911055) (lf 79171279880208)) (node (node (lf 1261056275853262856) (lf 93469494558756) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 130305886871693) (lf 3326217) (lf 774702703623634968)) (node (node (lf 57727649128485) (lf 1098979475154960420) (lf 57727649128485) (lf 57727649128485)) (lf 680007) (lf 3441009) (lf 6443040796))) (node (node (node (lf 756683911430455428) (lf 918828888426643500) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879653521) (lf 15906676901) (lf 954870335466537012)) (node (node (lf 936845489248256136) (lf 90169349013516) (lf 936845489248256136) (lf 936845489248256136)) (lf 1126003273486385306) (lf 7852679219) (lf 7527046280379342618640)) (node (node (lf 12550627467) (lf 12349423658) (lf 12550627467) (lf 12550627467)) (lf 131405532717255) (lf 3490077) (lf 7822257240352062128152)) (node (node (lf 6789194545579406164104) (lf 1044936280431722544) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 794713) (lf 3383707) (lf 756691607138664478)))) (node (node (node (node (lf 7158066364012550996100) (lf 86869740683294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 134152767569982) (lf 26941055082509) (lf 26941055082509)) (lf 2056347) (lf 954852741401444376)) (node (node (lf 42333143965709) (lf 7822347327737772490804) (lf 42333143965709) (lf 42333143965709)) (lf 134702859460787) (lf 15638233256) (lf 13087014984)) (node (node (lf 117110136283283) (lf 846773496364531724) (lf 117110136283283) (lf 117110136283283)) (lf 97926681079912863791333380) (lf 7986913385) (lf 954842292282884112)) (node (node (lf 417827) (lf 13960151120) (lf 417827) (lf 417827)) (lf 53331750363153) (lf 3227973) (lf 86867861291036))) (node (node (node (lf 13221798021) (lf 7822230227550390878248) (lf 13221798021) (lf 13221798021)) (lf 3288686631) (lf 778271) (lf 13087014940)) (node (node (lf 43432789811215) (lf 102262903668794) (lf 43432789811215) (lf 43432789811215)) (lf 12349489318) (lf 7315497005) (lf 6641512492847125954576)) (node (node (lf 10671562903) (lf 93468420816916) (lf 10671562903) (lf 10671562903)) (lf 5302231115) (lf 1711436586065690716) (lf 7526983234382605828120)) (node (node (lf 8412526040113556504708) (lf 130857722298476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 102762974726248130400632900) (lf 3490139) (lf 837768490630152220))) (node (node (node (lf 79791760605864921497911300) (lf 7822230229749414133804) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11142328842870677880846) (lf 1925283) (lf 954870334929666092)) (node (node (lf 26939175837705) (lf 6124949611188743929864) (lf 26939175837705) (lf 26939175837705)) (lf 11584834533905444192282) (lf 7449976881) (lf 711647910793822224)) (node (node (lf 972878684850667668) (lf 11006361636) (lf 972878684850667668) (lf 972878684850667668)) (lf 130306960629901) (lf 3522833) (lf 774702705234247704)) (node (node (lf 10920940892388331929608) (lf 9003074047650059616292) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1777875) (lf 3408249) (lf 954876376337989660))) (node (node (node (lf 2885787659) (lf 954857685445673004) (lf 2885787659) (lf 2885787659)) (lf 11289920812058490978322) (lf 7047274535) (lf 107214464319540)) (node (node (lf 10403094675) (lf 12617613324) (lf 10403094675) (lf 10403094675)) (lf 103916399665325) (lf 2007157) (lf 6862999522521609830416)) (node (node (lf 1279072873654468628) (lf 127554758180906) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 936862535504150670) (lf 3473695) (lf 83571205799960)) (node (node (lf 3959791659) (lf 103365904678960) (lf 3959791659) (lf 3959791659)) (lf 729113) (lf 954852740864573456) (lf 7527046288075924013086))))))
set_option maxRecDepth 524288 in
private def p19255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c2e385cd0bc617942b5805c959310ec5644ae195c214a2063c0c70196007a574c3ff086a2ba202ec3ff00ba125c5894b23886a15ca222c43b08892c862968a8a963f0b34092864a963b10fc09a818896370e2c5824b19873a13ca567c1a1159d2c5e0838ab6962b0e941b045a58bc616922bcc59b0af12c4e583815696232a142934b0f813e240a55ac4ed06da12d455a4b0d866a0f642934b0b892e016c18e833a961302ac00f43c1875a0f02583c3dd0a4d2c161948338906710cc4194573822e15ca581c29502fd17062c6854d800617042a64b01885605a42c0c43f0b012bfe0bb84cd834a133257ec13502a52bee0bb834508412be602b815695ef0eb408383c295eb05041f445b78b9a16da2afc59b0abd16be2fb85ae95e7015c02d875694c700b40584159834a298a0a7c15907aa053a578c40f080e05fa577c3ad07e2045c285842f078517662ed85d890570a044154adb87e62b6a576c11102fd20ae1668a8287970ecc1e545eb905617aa2b4c435021e2b442b4815295d30eb40888ae8955f049c08f801e907305240b98198906f1424545483582d62b42419c09f02f920c61a1842085730aec15e82b8905f17ac2f68adc905b045c217850b0ae520ae2f685de8fd309e418747a38aee17342f94747885e044409a8a8c8b6714b42bdc5090a7915c6569852086971e8c41b83f7087610ac22285c30b8a17dc2f6857b0ae217ac2d9882d02d60d2c3f488390a5a14f40bf85090a0e041c41588350592192c3a38135155d1b9e24e89aa8c970504324c40102bd0d2e0b583f7087610ac22285c50bda17ac2b885c30bee16ec2d786490c960524551819715be106405d88390a5a14fc29e817f030213fc2848507020e20ac41a82c9079e0b144178049159a0c8c418809f07220d2c3738411019e0f5c1b788328b6720dc1fb843b085611142e285ed0b6615c432484e10fd205a441c8aed0e8e2b4441582c9050214cc2a282c1057e121c0a581ca95db13843f4816902820b44572815f08020b0441a8281075a141c415811707852bae1d68ae98a0e0f0a573c37501a92b96083817e95c7027c0c04ae194a2177a56fc149082e064a545c43b07ee10a454545938bda164a56ec5df0a4916c62ed85b095b704440a94ad987ee10ac22243cb824a0f2a56bc3fb0922149a220c3f5073a110256ac3b708412b4e1ec833895a3043c0bf4acf88e206e2566caa314fa05bc00f4acb87ea0e7c2214ac988562a722c0ca9d026a173c0c4859b0b012b1e21583f9153a054c562c5c71587178c2b54aa5887605b422185c30bee04d41828aa4954f2a9c2bd4ac186ea136255fc5310a5e119255ec0350252005405b4abb8a66151255cc3b3086e0f2a55bc3b307952ad619e8368878f0ecc1e34ab38b9a172a558c16b02fd2a060bf8569950e15a2179c169026a2a040c4407b85e6054a03cc079000a01ea557c30503112ab60888573875a15ca555c28105e12aa6296853c954f17dc2e14aa58af60622551c14903252a860b880c703212a361f983ad15192a7e14082c09523045c54844e18292138254ec3f908892a6e2f685ea953317bc2da83c2952f17145204a958b6e17342f9853c9527262c52045b58bc616d2548c42f151f0eb41f683c314a62902546c3c302a616cc2f685688ae70f0c2da85e30ae605fa545c53d088a262e4c585ea9513292c0bf4a878bda15c2542c5cb0b9a1792541c14105812a060bf856f8af617dc2b74a7f827e138253ec171032529ee04384cc891312241f44a7183460fa42448a7088bf116c22f8103051929e622f8455008e072a2b6c5cd0ad90f1623c83c50a3103a6235849a817303a405840b5816a001c05c4a73834e29ca53bc4790a2529d624181eb0b0529ce08082a514b929c602681ca94df023410545a18b8216821abc35706be1082536c4a3099129ae0bb8175003d151e2a3800294d305d417a4a6788ee13222c5c5e70b15175602683e8845f068401b822f036d160e02481ca8aa7179c2c144a7834200fc23e81bc890b112c2a985d480970c5c025837b090a0cc2252c4a5094e10820e4c465003e072400f8a6582960b12209c1e1034229940dd844d089e104a532c005000e072c22a820a94c712a41054a61862a00fc23e83248acb0c5401f847d064d153e08c854f0ac9297e21b83608827072c007820a86d70f8c162436586d6104c1b2459f8bba167a52ec4f9051917460d0803f08fa06ea2a5c54b0ba2112a266c4af0415132e265844f0999296e2fb857a81af11bc24c40d581aa003c06b451789f20a8c28b4a598126108252bc4f908da14423f7c08d0952083a24fc49109261fba24ec49f089a12724fcc4af09b127de4fb84eb09d228824fbc9f709ca27e229ac5370a6a119252aca45033212b60b8801e895712b4255842094a71714528c5ed0b65293e0be85b50bc615ca526c42b02fa110c525c571131717b42e2496192c207bc4c54a4991ee07bc47d44fb8a6613ec1464a47895e083a2b3c45708b613ec26c854485e715ec2fb856682cb05ac171415b82ca0f8c0ad42f185e6107c1784a45828605bc0cc4a4389aa034a518c46d093113860b9819289bb138426e8a30948310ec1f6842508890d46213839906a128fe21d83a307f2112251ec3f9088102260428089084128ee22f844f007606fa51cc0350165) (ReplayFast.packedGroup 6 0x65c0ca814709592f960368067003d2f8e1fc8444974f04d45d3437f865e03341bf4997932e2504148895c97c32c9c171414382de050c0c94bdf8a1a16b2585c42516152b2e0b78aca97bb04d45d140038136000a5edc38717b30cfc1b84bd7817a09a407047ef8fde08d22e5c4b50b952f5625d853e97a712ec296853e968b2d140c749538a1a254a5e8c5091641104620885f2952b10b42838a9507852f3e2988544979b130429f4bcb846a1fbc11e482f8a1220ba5e4c5090a0e228a5e1cbc317962f244f24bcb8426087c48c4bc98432247a5e1c9c91786270a5e3c213044227b25e2c21b14052f0e10a890c978311ec0df4bbf87ee2efa03dc13500f62c725dfc3f107fe1e325dec42507852eee28587088a4b1494542844297730ffc2d18ac30a4e0f740a9422d800e082a0acc22d02b12ede139823c976b08142324bb38a1614243c7482f905e16ca5d8c16b086a06025d7c3a3088d2eb61fb85bc96ef0fdc5bb4a97885611245258b6a94a7294c5774131950e2a5a096c131001204b25d5c05103f52ea61cc809f0b792e9e088843e974b2d741b94ba3821e10fa001c09f01320c7c2b08002974300dc0584485811a007a1a0c54b0681014e242805300052e7e25b854c8a6f0bec29b4a8d82222a325ceca410b8a29445744aff850214cc5ab82f115fe1512533c4a914cd2e6e5898b9994962b225a2cb4506e521be1cc839f10dd13561a184d506f92e5e18c8420972b16bc5684b93818a061a5c8c5cf0abe038a5c7c42508852e3613480bd01c52e2e2868aa89713122c27944b3892609c402b81de812712cc049820a970f0c140c545a1806e06fa225c44b0b420c7a5abc2810a660bd205fc0bf16ae0dc25c2c16d060a2c7226ac4d709aa11925c1c16903110cc619883e89703143408b895086df0dbc0c34b7f877a0cea5bec46d14622dee22b85128b2f0b8c2cb85f496f32dac5bbca4b08892dd604180b096e7124c2944b718b8a2b6e5438a9b15b52a9621b8ab9079213fc18d8aa496df102c1a94b6d8b4616945524b6b82d205fa5b4c33f0aa12c1e21283ed07220c745834b67819a007a585cb0b078515c602d84970ae12d96553844296c701c40ad4b61896a0da25afc07102c505861f083e702c12cd62d285a316691466194851894af0acc52b82ba96bb16c42e4436f87b60dba5adc3870bed2b8657083c296b305040b14b57881a061a0fcc04703f12d5618d84ff078d0c9601c832496a72a6429c4b518bc207ea58bc5a506710ff621681130a1a0f0a19bc3fd09fe0f3c18d8b17066d2d3e0198074969b025c1b44b4b86a62d262d48574968f01d40088128968b16c42bf4af789fe2bda5a1c26909e52d060a98b3f87ba149259ec035016114de0b9828110720bd4178853714dd2cee00a81289673115c2884b37811a133258bc3db02ad0de627f8b16868f12ac1bc8346966b141c599c4910ae12cc613480e2965f11cc26445db8296176a596c13502d2061a595ca5b0b861112594c4250a0e290452983be961b10ac22281690b86296c0c34b0b94a217142224acd884a142c5664b078782294456ec5c508852b6656c854495b72bc429e4ad9899e0dca2e9c4d30ba52b4619483728a33134c1b945158a32114428a4a8d87e6141c21683c3151a29441ee8adc959b110c52983c29597050c082454d8a9a112a563cac30b460ffc5838ada956b10d45544a65838a2992552caa50a4129362d18a4d151e0c6c27f83ce955b00fc23e81be954b0f6419a4a8f892214a2526c5a50b46124458645f7867e0db22f6ca870b55179e14082be8bc7041c55c45e1805e00cc1e445dd80760f322edc145003d174e21e8ab48ae710bc2b945cd82922b3221fc43b158d0bce21f82f28b7f10bc55645bd887629321cac3ef072916ee1fc8aa48b5b109454745ab886a2b422cdc43b1595112621d8ad8831710fc0c5427f887611220cfc19f04fd09f60cf827c84030674100431f86220c7a1b7c43d06dd0f0e1d683c2877f0eb41df44478876111a0c7c43f031d061e21f8186831b10fc0c64373887a0dca1b6c43d06d90dc621e83708b2f166c2cb44118b9a10422bbc5cd0aed169e2e685a6838717740e145a98bb616b22c2c5e30b09168e2f185e08b1f178c2c745498bda152207ec5ed01f916662f685aa8aa317dc2a845918bee16422c4c5f70b1115862cc85a28a8f179c2a3444b8ba6112a208c5bf082115462dd84108a9316f420843418b520d0207ec56101f9000e2a8800283871524001419b8336070a220c43b0881062621f8188888710ec2214a7b827e064a537c1a514dd160e0d1858294eb069453d47ef834a1fba28bc47b0a2d29760d38a5c89f7069c27d4a47834a291a0dfc1a1037d06f60d081bc864f0c5419344fd876e13f2082c3b9020906e60d081b8837706840dd41b7834206da103c1a5040d072e0d181ca879f0ecc1e743c987660f221e6c3b307990d1e18c83469473021451c4325862a0c92198c3170661083e0d2820e84130694104420d834a0832105c1a504150a360d3828c8827068c53a4227844e104a1cac395161528f61fc843b02ae2b1451e49d3852e274a593c5930af92c960a482c08ad714342b54b2384e213ca589c43515612a762868b228ad70eb421a856a953316dc2f945cb899e13b22b5c53d022e2a6202ec43b153a)) (q (ReplayFast.packedGroup 6 0x179666485e4999717cc664cab3196514a625e852908812d1618284d31689245e25a8917043a088c4f14cc78be62acc220458188521602662c2c9061d330e26589a2998309d418745e18852178265fc06f0242056a65ec433014206022a7c0fb0a9d32ee287832186420f3a1b3c343074a0d9a5dcc107177114a629485c48b1b12f44dc454f8a9e163265cc09d030132de25e853a81a301240684cb5892626aa5b7c4bb086a027c1cd81810aeb15d42bc85a90bea2dba659c3f7195d322e2168c8a9963125c1e9484b892612444254a97820e2a5a657c4290889149621483f70a492cfe1ea8b3e94ef0f2453b8ab6995b10c429f840b069d2b5e3d181808ad305a409a83ff0ad107e624883fb0b4607e41ec8ad68487090c1724cab95362f4a5a5c507135d2a0604f8b4b15c5054e5408152909b12444264c9385b2324a654c1ad0479328e6518bc9114d329e028815a994b0b4c5b14bcd88622f32651c28f1792142c4694ca189260f4a5aac4cf157514a654d853a865f296c5c241f98b4616942948b55066907162358498819b10c40fc40678a0e14f2027c01f0bb6071403380cd065e013a2fbc33f0b5e15441eb85f6993f03e41ba80f296f711345bd4c9d8b2e2aa264dc45308c2144a01cc039079d32662308510992f114c22c8498992b011406847ef835a1fbc6474b6780762d9a649c1ad057528c6080828c944b12744d04483944a27f42738a228393069c14381c883ef07ec0fb848314613246138849309e9323e0d68bb6907b124c41e4c8d82020bd2645c3f115d506f623b81bc99130f8c1604c87889e116c2894c85889e116c2884c83857e0b140a2828c985f13e46174c8188e611d41e74c7f88a2116c2634c7d84d2261263dc50918e92d9e23b81be819303245b34c7984060bda03ac07503f531de4c58aa883f314b45e6407583f201d263ac3f7088a171c2d18ac3168131ce2c881ff05cd30be23d8512979f11cc6178bcf098d29662998a5905ed31c6239892698df125c19d4c6d83420aca635c50b078531a60ff82e498cf06d415d45e195fa2b145f1415d8bc205722f5c5eb07a531962698bd898c7001400380d096df14fc203c40716dd318614682c693df14244f4c4bb0a75271e05280a9003d04f64e3813d0442084c4f7413d941a086c4f44105827a04121efc3df07ca057a161c1a703460b0a4f5c045005a01da291c6390c76007a032c49113d5018e0928c5c8003018c000806487a7148c1e9852898bf050403882d302c50b861f882e098bb0b645b1474b892612443a54bd388622f4a571c43315c52be61ff8af8989f0ffc5b94acd87ee2b32547c3f5151d2f1616a8c4e96d7084c5e24b2987da2ca21d8c42b16d503f61d880fc9843021c6104c0b8062302a62dc08d040d0ff61f983fc988f09ec17381fd04760a6c11c4b5387e2316a210c441073a17242ec84f486db0a040da81b316a50d1e1c5832906d9023e210808f068d247662382ba86ab0e641aa891d171d316e54e840f0ad52cc602c8b3098b310941f68b7898ab315433384bf0d51315e62b86770a0e19fa62bc50b0a121ad254ac3ed1529315625d84bd0cb5314e16b830e937f0c54230845308020f241e381250a250b8628382e0924f26fc11b491d8b52172248bc91d124e085c48b4c5182920b12627c1ad04e607ea5a9c2bf038a071c535853505e916fe17f81ad05690b862168b5307850b7e170840f05bd15061f985be8a7714ec2038540989b12f42784c4b888e2a9c0c54c49880e103c2c04c47856613e42884c4580a203920acc08702b101ce0238072983300dc60c4c43810e081a0ddc471006e06ea620c1d7043e0d2a58ec16d163930fe0178076987b011c0e54c3b85aa0c3a61cc1e9008e30de24381ca986b010c0cd44c389861192619c08d148d30c61fb827e971f0fb45c74ac1890e160a4ebc9d71446075c4fe4953822e254a2b0c4a3090e2b022abc5610aad02ce01680e7016530be25184c6985b0fd41c58442811703fc045801e97e30fd45f84c2b87ea09fa614c3d107b6110c5538188984f05240cb4c2587f612445b64c23923e27241128a02937f082410780870479213e2498491109d264e4df899309ce26ea610c229006e02da60fc4910c6928061fb8a0104fd2fd62ec85c894032fd42e4484d892621324f5c4930f5120f6248883c93b327ac4ec8213140124a64ec8929043e280260ec4930695304660e8c111232086c4864c11843a304260ec92b13b608644f64c1b89221a7a60cc4770375305e34f838d0d5930562af85ce982711ec0dc4c11844a270a56ec037036d02260448b3c9513292c0c049df950e2b724e7ca890889271e4e389df042e273a607c4af041130360378069003d2c461fb8493162211125cccb991069302e0f881b69813005409741478112051c0584c0787e220b2602c0cf09b1102623b81b8830b00d4097417b82f610240c244058a121dea1b8c371080a110a601c427088530062138397088502ce04180b297ff0c245fec30d130d2fee01d83ce97f300ec01f83c897ef2c442214bf58bb213c25f9cbf3097a12ec42e4bf3913a12fc4314bf18852110a0a9c3ff02a52fbe239851297d30f1c5f48ab697db10dc1e74beb956e0f1c0808be9807a04a25f3c415082e0bda256c4550931051e01a80390791031e0a180c70286) (ReplayFast.packedGroup 6 0x1c7c408494d8a12142c4134721940a282426d8a068e3f141c40646ed8dda2562382c21d13811be62268ccc8ddb25cc10c88fa8dc7321459746d58296141c5dd44dd8daa137451584db14591b565178a3309ca28d2361c6c3178e2dac4f246c39392276c10b89c28c03033c61345ff8a0e2ad454c8c8a8bc325344e98a168b2707cc567437b803e29ac63c40d586f60352209c4351a21052e0a587050bfe1b0c2c985ff0d86104c27086e30bc21c822ffc14b0e0a1c8436a871f086a104c53f86e302d2142416886010bfe0fdc22285c50b8e2a1c54d85a31506060429d8287012e12d425e8b730df21bb417e8273047a06bc11d8a650406007a0a5c41305920a04541841305f60a0416486c302960adc39081070bc21b8c387c1491a8917861ff85e10e3d052e20982c90bce052c2438aba8297104c14082c90582052c17d82f10bce32145ab817703960c3c139820a8b27043c36a4581860a10d4296816b163a15f4543859315362ec4172821d0a7d104e38f870f0e4210a420986f91996344a209cb69060216043718a11061a09cc376849302920b140cb8413142528466628b688b030fdc390870f02da16043618305142232bc37c85c30b2227722c0c70f02da16043904d49860a0b8a066c3f507220334601c98b1805351e0b685809737043c5cd4c9d8a120c144a54b698e3e1c3c3828bd10e4128465b48c9d05ae284264ec7210e0a14542848a2896d31c8438783010daa1c1421a816b0a12252c13d8a0f85a22a0a4eec52d18d127462968164929714b464e4947870e300c5b485c289ef151456082c68897337c29982f714ca29aa192c31108950a5e64083cf06ba0c92100c4a104010216058808503210a4e007800700ed0a46148894713ba0a544e842918522252c149895085230a5c1488a0e833f13dc0cf41998292151420f81989a8b0b2454f4d418022005406945738a1a15ca292c5090a4932ae1fb842b13be0ec2625c3f716192fde1fb8bf6982b05a46254aeb85fa0c3a2abcd3709133054070431f8912256a000c469066600042ab831e950b292c589489d87ee12442208a850a41022e2f98ab3171d01160b1815f008a00bc045488787720ecc097415d954605bc53f813f05a205c40cb82c50092068c0ae8d3f003e3504017816307d6041c5758a7f154604fc168817102de065c16280490346057469f801f1a8200bc0b183eb007a00d4083841f083a105c6a18887113a224c4428d45112d22761c88c03160e17144528cab1115221e44d889d110e35162968a949a870d8c1b485610a892bae44687c5114610bc6518aeb114d3506551817102de04fc0cb8a7f05a20b1402481a31a7e007c0ad82c100de0a3422b85829a7f1184611c28d0581057609f819715460b4416280490346105c0ae89bf0b990576200812302b9017e218809f13be2ec2011c0410046037402f420f811a083a190cc2306410f6e1ea83db06710f2e20083ca9a7b133400781ca9a7701f40514c239a76308c10f892a9a770894110891e8643276c1908c22891326140eb89a08663122419844b18962082269cc10f05e534de2138399088d2da621e842716d103fe07f812896630e8459840e3873e038a233c02308ce0d3469ac333063d34ce4c28d31861626622b9c16b0ae534be2838b208b63058c187804703d2072a2bfc42b08890f460a582c086e315fc1b885b107a20dca696c429088d34ae2148d1298cb0e246324bbd87da2ef2082c17502090efe1f683be93d7039c4f54aa587f62a92526c3fb14990db60d0836c828f0ecc0a3457187f615c259ac3ef16692d061ff8b4096db0fec5b64cd799ae0d8a63bc42918ee32ba615c4291a29034604680d0921b0e7c61541bd847606f411a4321844624320dfcbc1064206fa694c319062a0da20e4c2890391319e16a8c6698d70fdc6354d2794b62e1a57ec3f715f9349616581fa96572cac5c34d23885216ca690c38f113d2e5e1da8b969a3f0e8c13f4c45812e311268ec49109d9346e1b4836506860ea2082c287020931b60d38c6c9a33093c0c64d1786860e02635c42518d534564c5853e877f10941df4d138a5a344625e853e86df16bc52d840f08160dba687c32307912ee61fb849119ce0e742e38bb9149934360288bc49667016459940bf817a134c05f83db06e5342e25e826f09e9342628385208b030c142c04b8782da2e1a071c05901c52b56232853515a90dc62bf8a5b0b62170c1b84b87817a2e1a26ac3a509a9341e1ce8acc9a0b2a146584d038a162e3c5428a8e997f124421042d985b232fa529ca531481340624b852695c30fdc212850b15c12de62158b7899ff2a146504cfd820e0ec267dc4cf0a8933e61828b0099ef002c00d812899eb0e7419d4cf394c20f3a678c323079d31d621281130a1631d2677c3a5136d33b610d897899d7014419c4ce9844a2642673c39d04fd33962678b1989222c62671c10715612d6e1948c2b0b8616bc5ad45bd820e16f2670c1a703460b1a5facbf509e5337e0d381a505e12b862498ae095d72bac54c8ab499bb2a6c4f74cdb88ea11cc1e3407b82d20ffc182807a968b0e3419480c5168933660e2846b1999335e23a84c89693335465e8b49080d335621a84c1197a334e3d1853e99a313fc1e64ccf865e170a666c455099133261ce838f1155230e1ce838f1185))) (q (q (ReplayFast.packedGroup 6 0x1a43b087bd1592173c2af81970176038c439406d859601a43b087bd159217242ec86670cca180413b80c707b621f40d9806d099e0e3c5c481fa88d30e540a487bd085601a43b08ac90b8a2a1c41a886305960b140e386670cca09842348601018e0f6c0d9806d09b207ec227849888d309a437e43958f7a10ac034876115921714543883510c60e460a482c905a70b1414acc2715820f6a0efc0570926077a034c2d3100a04fc4418069084a0a5437e86670cca0b44551819715be1ef4439841d083e166c2e285c7058a29442d2804915de1734431812105b2056c1a589eb00660e546a1887887170a241604339896a2d32169c06911060a5437e8a410b86296c1c887bd00d2220c4158a5310c501a6440806910e507ce0f98d3682c7027c69b8a4b02f501a614a86fd110624341c5834b05a60ce4402813f0802058c037806902be201409f86670cca047453e801e82c70b4c09f840102c50e2e44182950dfa171c2d285a3073e0fd402d838a88cf04941e6433986721ef21c8cb8710d90e2e24b8ad31a010ce619c82d10c950ce644185c5150e33f214ac88310e60fd414a84ff067222042008c5f0f7a0d2c682857e86730a5427f82d1110621cc1fa838b0b8a171c52885a30b4a2ef4083815b16c601441a584970a420f641ce833887172904441429591060e2c4408a41071622041c8829510c60b4443985c50b8e29442d18467020e2d8c1a5850b1961119e1c5888107220a544318c6b11050e2e168888310e60fd41c588050c961ef40838b7887230b44441887307ea0e2c402886d02da0e44440864b0f7a041c21589ce87230b44441887307ea119c43c8391063a2c1c5c781070b8e056c5b185a500a231bc1a5446790da0b44441887307ea1ef42bf85c70b4a2a0c5298491073a218c233805100e22c1424e8cef10f9119e439849105a20e2c402815b053a331413b849d060a2862208c2d116b10e2e439813f032e033c43e88830f7a10ac05d8a7b083e0e2c1948c2d0b8616bc56c4333900a220c199886306b30bec57f43338ec204d45d187bc8663027c5eb430788222f4a153c5e917a50a5616482fb13a50a4e28a89bc84a72d4403a425197f22f02124c5d5066107d643786f707221bd20c4c169076215bc0c441f394962b8a0f8c457184507be0178b4683c7009423441bb800a001c07c80f306ea03620bcc3ef078503c618284351a7103b600c801d02f22e5a073c1691539010e57988f480430084073895a8043039c010899d01ce010c10b898504220874078899f01da23f2078c2110ba207cc27289a081db03c407640e78042010c10e8217187e0844073895d134e261c0f785d081cf039c0dd8901149217420ddc2a70b4208bc23e896081db0d6405a40218086087410b8c3f042207d401080ed01ce0a9c0dd88fb0526263a0ddc2a703de164c117890481db256c01089a10086087410b88fd042206ec0f9898481cf0c1c4ac40b988020f1a010c1f50086087410b8c3f00420a544ac88fb164608ba010c043043a30fc10881e3004200940738251017223dc47380ed16ea094c49640b981ce094410e821703e2094c05c40e7843a085c4ac88ed03ca039c129896a83c7010c10b8c3f049211fc0f142498086085c61f824903c7078c14ac30b03e9078e4ac896b03c62612128c25111d20784473425183d207c44aa40e78422256447d89310062039a124c1cd0086087410b8c3f04a6094412480b9131207c44af40b98422239c47688dd11ca00dc05c4249897e11a42ce8553186907d60218217130e066e1868998808730fc4ab81f5177607d461f8957096a0844021897f0b2606ec63d4043987e255c1088043007606dc1558976808709244758c3f12ae08442e8897d066612d449f847116e623e41a684670b3a154c6458c791826260c1de8977125e0a544ba82bd12d2010c23f81d3033524be4498891086e00fa238c037036e31e44bc41f5987e255c25a8211151228d401b8979191630fc4ab897303ea25da149c4710b4107d60fa84e712fd092661f8957096a08440188293151225cc51a8979199a07944b48249125e039e0738b74999b08440188c8b98f206da149cc3f12ae084401884b5181607c41498c7b96e631e61538976852703b414980b0987f06a44ad8221043625cc25a830717f502e604180b892b7256c10d897696e72dcc47f4bfb99da26b25e6c2eb08bd2f1e4bc821912b92eee0f7897696e726b410e897896d71b3c28486d896d32da447c821311ed2da610f821512ad2d5e10a8978963b2c74593c21109952c8e1538984963b084454480b514692a661578bc095132a24111821d12e52a264c08215132128d647d8907042e23e2519c2d9003d159e2e883cc8abb1e8c5894055885605ac04e8a89088d014e02a8052807f00fc5fd455b8ace0a321edcaa3083e15120c6c3a1171a02f42ad855d14b616941ed818c945f0b441624a2d84ee01c40794a2b82220f02020c041026e0542509c5071615284665e840f1799282621a810f18f50cde217811102f9053e19b8107029d281e2448446940b2c9c4ee41a3834e068c15f446988d234d24edc1730a660bda4e9c2810bce0bc415a8227844e0c3a4e4c4931645037606e81509387124436f471f929a1c7a1dbc3b705190d3e1a784db066927060a082c502c6057c0238c3e8e3f) (ReplayFast.packedGroup 6 0x153c44746358c6a225c3e385330a5e1054453839d07ee124421584410b8e16940a082d1058228c43138ca502b6229428a849d00a226f45bf89428c6b1c2444b8533111e229c2ea85568b77002403b454f914e0e7421585ba831b016c0c640fb81f6009c2a7819e8af714242bd85f30bde15b42d18b408c5b142429d4627880229da312c509142d0de621a852b082a2a1c54d817f06f214f2311c2351786038a30dccd709950ee620f8aa2876f0ee41db460589462cba2fcc035110d17de501891f043a27922f6c5ed043e088c10a89c48bdb17b44878213123517b610b8221121117565538b8684ff30ac13f40bf96d21bb2012c26f017d0006012800080bf0e6402f431d87da0c722e9c141145d0fce1f98a2a845708ac5334231846230622d4c58308aa29ba2d3c3fb1665000e18880028b370e745264355884e0d520dfc437037d16360bb8a588abb10b45c5455787ea339a156c2ad007604a2272c42b0ba9138e0b68b8709bf0c1450244dd8732155a1a9c43306a610342058cd315c50d4e219809f06a62a042d4840f0be214fa263c1691971126e0d781fa88bb00b45ba42ab80760aac0db4103853e0bac0818a5c88b32f34255443d8442088c47b43b5886e343a0cacc5b03290ea64c983a909be138c4dc43a99322136c4c74195832a05c4103436f885630520bec42f013604540be431985a205042008b5e83870a042df820a81c306b452b40cd8212070a009c59b002502fe04e80e08027004c06683190c661a3c1c783f70d2e10a422185c51536170c05f85fd075203141b743a98d2e1a3c41b84130cd619641d3c30104ea331205fc38f07ee10a422185c30b5e296c05f43198c920c62158c3c705620f221c4c2a105460f3a1a7cc9b069b04a41e74339862a003400e812919360f3218ec11116150c66009859b0c8d0c1e0b4818a854f00844c8420d8bda1712034c13502d22e4a009c0cd001a118400e801908a6004c1538069071e190c10683170a4614442838c97183e26f2106c6050c860fdc21484430b8a2a6c691862d1a2618ac180820d063a189a106c05d0c6901b62158aec80d301a4153842b019a0fdc1c784430b8a2a6c543845908a601b4106852d1a26348c55a85070a7e197c33b84b506022ec404b8c8f093632d418c420d885605ac3128aed0d6901b606682a700d210ac1fb838f0886171454d845d08b2114c18384c700da344c6918bd30cb619b430d8301041a09d413984d9074e126c26e406d860e10ac1fb838f08861714543816b0c4a1aa441a867f197a0ce4036431d859209cc1874307871e0c1c18e862486730fdc1c784430b8e169464b86a1092201742728d0d0ca90c7621b8bb90d410c1e21b842b07ee110c2e28a9b02d614b468983070aba14fc30585f9096a02b469443198caa34bc3294069819a0a9c1c7806906320c741da8c97075226dc24886a11a5e1a7218ec46108a60ed42888c97063a0d3c4de8c5705ae268218ec2db04ee0c3a18cc0cd06320a9a034c2a7019a01a418cc31708560fdc1c784430b8a0c5418e834d06310c7635486b5063a1a82034c3b5192e1184229851108560fdc1c784430b8e16942e28a9b150e05ac0bf83391a262ad4034830118ad0ce635086b50652124419a83bd13790c6669786a4860f2b2419c85c4854f0334269863f0d6e10d4296830702d6033421e83190d660ed435383890bee0a9a18cc63f0d6e14b418380cd07e2141c2ff856b156a041c33c85f305ae169c60d8c170d3e329c5824307819a0c1c311863f062a0c6435b852d0c6e1acc21b858d0ba617cc2bb8bb1012e0ea41b145d38c7e0ea4328458d8d6e0c5418c845d08a616341b08363015a13222c6c435070a325c60d869f0ba602b41ad858d0cc5174e194831506320da425a853f0bd217c42d785d90ba50ce621a831506322a1c54d8181067214fa183c63f02d6117422986a708661adc26384bb11ae0c1a106c42b0b8a2a1c41a8a9b05ba117400c86a90cda14b45d8853f012e12d434c805d0c9e0b3c326820d122e196a326c30119510d3654d8a87085605ac2968bb1128e14fc1a688d48abb10ac1fb84430b8a2a6c5438315063214b402f8bb10c3614fc04b843716c101a60348d2f0cbd0d3e24884930c990cfe2ae8ab4863b0e3c5c785c70b4a17142cc842507ea0ca419f831d069e2d6a183c52d087a0cfc1834651886a14b418a8319156a14fc28384b514be1aca1dac437137d0c5e1da831708022bd2324c45d08b213641ed4637822217fa30ec16d168917565b28b82819b03342cdc45d08b2136455d446787ee284a066c6af0d5a119c30e86370856166c3378685062a14b46598b211a5e171427f86ab150e2a6c5898bb10a7e041c04b84b5079e10dc34d86a300ba0334328865d0b3b0c0464744678d5e1ab42cd866f0d0a0c546978b210d5613fc20084668b371a143568bd10d5d15be5fd895c8aa709dc0e544e587ea2c6a24bc5070e8d11fe244844288fb0bf4265447188562c441ee843e88d32b240878b70868331fc493408b8852022c5c5405587460152195c32906560d021f7c3ef092234221cac1250c910cce5598ac8836709dc61d40e3910601b603487610f7a01b44028b0101c60c1443640e380d20ccc036c06d09c221b2036c3950f7a10ac034876115921714543883510c611a403686fd0292)) (q (ReplayFast.packedGroup 6 0x10f44b2821f120d08664ac8ce911f50216016845d010906462f68218812302440c8421b84a20f1a10cc21904360894382421b9216086c48a4009802a0024058466796ee06022d0c007181111ee23d85a08ccb0f94160465d806206da32ac2cf03f5194e2268b388ca30c2c4c8464f934a0c244cd418b87460c140c5464d87462e4451f44898746122451f464982822a7a1e8c3d1057d16562f38abb05020f4624383d085a7052416945838fee1fd469787f28a830f6c56081968a5f09644994497892221421e8c3d10395062e05e816d03162a9c618441b828605240cb8c5103e2160a035c06b02b50ee608b83c285270c3c2d8827708021274149437186862c5216dc2db181a056a199c3bd0a71054e21a8152843317b44e689e70432248a148ca891469083e104858d0415069e1ec8ad8834310d456d408d811a034a0b2c98d11e6037c481415f886e20c2078c16b16dd01ee0b58541156a228c19985f2801b057c0b2807b0a5e107c20a800d034e068467b8ce103462a8c1f18a770a2a125c1848290801b0dc40af800d025a083c20d816500f60ee4078878d060a14544a943b982be107c1dc8aa30e850ee60b2820f001a01ec20d816b083e16545518824801b057c1dc864906e21d0c1b88649041e066c0af816500f6106c0b584350a5e14cc2958415001a0c1428485b30bd217bc4a58a5b0b22168c13d8b8718d20b9465086c50ebe07f43a782cf14ca320c16081c707c6051455f89c719b606c411c437186e2083a324c07b02ca106c107846f886a11bc41a45438eda18dc451420f8772083a298cbb90e01083e0cd815f083614c429986490e76150c10746498336059403d841b0a6214cc20a8543041e203c31b880d048b2ee4404420f860a26244da8245049e25ec107893483370c2c0cd464582d610d456b8ab48c1f10244ae434f97361fd400ec50909260b8a006c01d001a0c541a745958a1a150224bc60f0c8a125c33943798eda34bc3b542e38bd62ad20afc07b02ca106c171837902be107c53d852b08020fac1f1816b086a0b44160827b0ad63274412437186e201ea1bcc07b08362f44171c07b02ca106c32482e3060a107c53d816b0b2a20241ce83788beb0e5c6018bd28b2b10d420088090e3e17d2171c16b0a560504168815f05820fac13d82e30b2a2acc2bf4649883e29ec407841b060a01ec0b2841b02d610d40a082d102be0b04200827b1792252a2faccc715690de6295880f18622a2c2e283790e3d15761f68a9c8a9f071c1624513826201b227dc007167511be2bc85f50b65106e03d8165086a14cc295846f111a0fdc20d857f0b8a2a6c27d8067111513ee299888507ee15fc20085c7082a07e61ce81f8883714cc237841b0772201a20dc53308de059403d888d0ec62b242e28a5115d2222c2e38ac30a5e10542a1841b14ee041c57e441b826a312c05d8ac90b86296c299841b07c20e0c034888888df01ec0b284350a5e14cc20f852b082a0dc42378a7b103214240b4853d0be615dc2db8aef11762b94313446f86e210d4299852b0a1214f42f985ef0ada168c3bc810f16810dc6295883682cb11bc29983710f7e01ec0b2872d0a5e10541688a831462189c28a87c90a121244511446f8a660dc40b2872d0a5e0b442e98a831462056c0f6849c86e305941b8846e86fb0b3c393437186e201ec297853308360504168815f0a860b041f083eb080228c40ad805109f61f8c3eb855d0bde2cd41c2838d06fa1f8227dc42909f6142e22185c51536348a27dc385073a0e3c1be87d286e31f041b887c500f610a422085c30b220b3c20f81650e5629ec3cb816d0a562a0c13d8d4886e3107c0b2872b14f61e5c18283710f81057e297853302820b445418a3102bd0dc63d2826709261f1403d81650e5610a41ce8441084212742e484b5097a17643d884f3099e1c84185837089b71754659446f80f61cac5e8873282cb05943e283b902ca14bc299879f0f9e11bc289846d08e60c142a184db14320c2451344db89261eb41678a1b09b62872237c1650f3e01ec29987cf0a120c1450f83091451059603d853302ca1efc1dc8d470f2d059603d85090a662f44089ccb30b8e168c54787c880f7153c03d81650e6a1f643f38113082a2ee2089c12d0a2a1f94089850b12891096089850b129d0dc6297853305a22a0c18784fb146209cc13a8011001201dc0ad416580f61f9c1fb85330a9e14bc20a82d1150628c431387e5084a142c0ad80510fb212441ce889d08820f6458b85c680f701ec0b2813f083e064a0b2c07b02ca153c41481690a5e14cc20a814105a20b045188627180e234a0b2c54f02ca0dc403d443f88de11b41e3437187ee14cc40d816b0a5e10540a082d1058228c4313882d104d059603d854f0a5e14cc20a814105a20b0413d8a310c4e0fdc2bf85c514a2059457788bc82cb0fdc2bf85c30b2214ac0b2407b80f60ee41b8854f0a6610ac0878ac9087e171409a8a87106a206a03dc3b90a9e0dc40878533117e01ec4144647821e01ea1b8c54f0a860dc41dc874486e314bc20d84150f220dc43c58a5307ee11243c785c50b8e2a1c2d183b1020e1dfc53b849107c2149c1c183dd0176312a1b8c5330ef605ac26980c5060a062c1c7837082cb0c140b2463588562e622a7c41f0a9e2a8c408454f8f8e225c31a876f0a66) (ReplayFast.packedGroup 6 0x170c2e28a5b150e03845c3880083bf026c0a5802500a60b44541827b02d610ac22485c30b8a172452d8591150e2a6c2ec8181012e077c2968bd113a214fc17384b5047616741d1830504ae27242c1423b970e20320efc0250136052c22485c314b62e1c413409b804a014c1688a8304f605ac215823b03be11242e185c50b222a1c54d818102fe041c652849d04be14b404d853e84bf2154426826d13560c2c4c741df9002038c0ef84488477014c01282d102820b140b5842b04ea0c3c180800d0a8a121c22485c5150e05fc0838ca503db30f40ad41df8b8616440d3c30513a104de652849c82132ac4293810707b233ac0ad40e58baa1122070c16b1971026e10e82e680a70094342816b0856026c31a8ac90b8617142e48a5b0b222a1c54d85d9170a07b40a4805305920b14160827b01c214b429e853f13a20b9c25a824104ae006c0a583a309e6147c27340e182920b241608285058a07046708ac90b9e157c2e3858502d61ad400d814b00aa0e8c13480e30602077c42a81ad04e6071c03d80970b3a188c25484c508c901ee1808bad01ca041c02880e11789014e215809b0c6a2b242e28a871536170c52d8b8503da17242ec85af02d6003433a8671114a01ec2a2817f030214b429f85050a02133c0868109096e069c0a583a304d20264279848d0a9a014c09b8a3c834f05243008c270036348444f80bb058a069c30f41ed901a209c164852d176214fc6898097096a20042ce87f304ce34ca04dcbbf02d61e3c296809b0ed60b240f68149058a0b0400d827b029632cc02a83a30b8617142e4875d04fe164454385d9096a27441738bb104ae025c4e4859d0e9907b63a081eb8892046618280fb8b8617142c88a87153603ea04dcbd10f1d0096012809b0f9a29fc3ce83f70232052c13483a3017a347c2e185cf0b9216242af85d917ae2aec2e980970fca133c0e08c4d09e2272412f87b9096a1eac0fe82fd04e608ea08cc2d102821f541ce84910fca20ac5f887c30b8a171c2848a9b0b46328465b87ab0f720b140e382fd0525026e324802501361a1207bc13f14fa28ca04dc09b102e10ac1fb80f70886170c2e485af0bb222b424883db05ea133c5a1814a81ef0e74456409b8d161a1c215814d02820b4445e8a83058a32cc2e185af01ee052c05e82690746312c50383dd027204ec04d80990a8e158c2928119195503de3468689115a12441ce80c5116e0e944db849d03da07ac65280f701f2040405580c8818b031428c4649890600920e4c2fd0391120e168864905a2120c4498449157612441ce85c9099e1764279826104ca0c3c17e885e89071454168842b03920bf42418a830c9e0c2c1748509132a09044c14483918e038c541849104ca0ba4010842083930b444cc4025804a1f3427087e50e620fe43ce8caf026a17142e38a9b0b462b0c55d81c902af1f9431d85150f86142465b8c4f07a6055c3dc87ab0916014417e82cf04e607ec24181af0456112a17ac14907b6065c26780bb019e22dc4568cc915a1009617a86990d521ab40a486af058a006c012814a89132be41ee8b10804b2b242e7855f04d20e8c61380bb0c9a12240128057012e21a4422830104e61fba00dc1490c022a8c20c801a8d5f1a6434e46ad8d320bd440b8ac90b92176409a83f9161a2c0412e824b163222b2355c5c50afd1aa6164869c8d33138434c46a784d2097a34cc6990d3f0b2434f46998d320bd2066c10d01991a6656485c314b611a44068b2d160217242ec8abb099e092c58c889288d32b242158469021e171c5618afc88d3209c4a684688c43059c551461f859e2c4441f42f58eee06c4270877683631e3c215874102d214cc55d8bbf0afe17142e38a871536168c0d8876b03930a0416482fb0d320d620d8c6210c3e14240c08cb70a76328404b875d096a1d3417e8273047608f41678a65095e080c0d781b114d6072417a40a7814e2c22352c4b9173d1a8665c840f08251a7645e87cd0eee28244454699998a09cc1e846858d0a208434e8783119a1a6444d85690fb51a6634c88b10d421a8e16485948d430b5434c88b10d3f0bec4cc469d8d3222c434e882b11351a7634c88b1119a232c65985c515360a3c2848515196e21d417e89ae8d3705b41828be117091a6646688cb0d0a208465985c314b61a645c287828d331a1441088cd119632cc2e185c515362a1c2c8814d0fb60c1407d468f89220e745fb46859196233421484e111621a1444d85b30be62acc22088c08d0b052416482c509c222c446687db0a5a232c2148cb30b8a2a1c54d8bb11a2614fc04b8875096a16742a0467f84de027449140fb82d6274421a8ab516262ec458180fa8cf305ac2968cd48cef13044254673893a30744d045f798860c8227ec301124d118e53082b08837138420d44118802104205bc005001e02da109c9790426261a095c9f1124a088c50a401b88060922005c00b003604ac63641cf88c607440e788e288c7237c0ed8912842f238448881d3124108562fb821708c60854495446393da085e111821712310a2e231801f051613f2337c45718c119b611781b7006203ca335c011000a04ba274c117085e293c57744e79a66268c27384e917ed17b61378d3288bb00844d1443d8346180400980c684a300841e3825113210f1e010898084a3084c4b242198432)))) (q (q (q (ReplayFast.packedGroup 6 0x6840a985df167d0e1e09383b4820b0474082423f847e25ba1b7c1a917550db627f85e286a7048c1da41898762062454383d50d550d466a08a4482c734dc0b181f306a21714083840f06362a6c668853c86a3027c69b81f30b8a10342cc8350865f117c2554321870e2f6c5ae844685ff2ab42ee427f8a5a09fa15ac4a50991033e06782b485870ba416042b385fe06b42df80cf95ee0aca012c141059a0b0c62881970a82033c009802485bf131426140c5871a0312165c59105bd097e67082cb0582097c0fd424f9282269c1de89ae83a725ac4c781d311d902465238c33012108ee53a832084071e8c29d414b822e2f7a06ccc9f01b104be21a810f0af5009616c80c680370f74625824b09c9002e00582d1004a1f94097820300361a140a584bb00361a141cd802515761f8c2678269140108161858922840704bc01282030fca006c34284bb061e09dc13a87ab093a132c2498a20840700943f2801b0d0a12ec17d82fd08fa1f0c28a87b90a120c2c1328a0c825f00943e680250fca006c34281570fc5042665f824f1a390096012800b09060422090c4bf01c50426012812f001501ae1fb805e804b006c342806b004a002c45d8397027e10cc0cb83f7017630042e185af0212052c04f8269140d042605d80cf18ca22da035c01b0d0a01ac0a5800b004a05ac0f9839b013e05ac21988d30d621acc53d84bb17a605bc0b885750be2060c2ec810705b63244429406b8016009409f82d10c0210f40a1806b024208ea012c025102e22f445d801b0d0a12ec2198397088e17242ec88ad1a3a32fc126824f06dd0096012800b00361a14084882502ae209a084c43305a2283c101827b040a111c2e285c7150e2a6c2d185a517a60fdc463849102110816469852d060a165c5e94203872e0e4c4624157872e34b44c58bd2804b05a40b5881680170094270800b0e621e7409a87e300361a141fc8c01087200942e38ac30b46171454d86390c76006c1978156811f027c26e400b8036009421c800b02e620e40c983e50a66023c55d41b189760e6c1a9400b80160db40d8802483872a6c5438a1080170db400d8439004a11a456485c90bb20fe400d8685001622944068b01026a01ec586400b85f60b2455583590016080c1028595065e070c2298c9886db1e34412801b0872009446986b30d6215a4451832f85920a0433282fb15562aec1ac8a9f0b1a12bc1e885db03860db45e782b3037700d45db407b872e12ec17a4025804a22f40dd802500f61f943c78635114901ee01287e5004a1e3c0dd802500f5097e1418be480f7006c3428ac90b8a2a1c0e485cf0abe171c2c2816b0592038c1cb8cf9104e05241d382c50296070404f84b304d201ec42a41c982d632f20ddc8d3004b009412f87cc804b00945df801b0d0a072412f801b0d0a00943bb8ac90b8a2a1c5df81bb197a21a418084bb072e171c2c28a9b0b3210c4164832f102e052416281c1074e052c04f8ba90966101c08388450a7206b419ec4ff05710cbe00d86850eee2b2425d83970b9217642e18a5b16022cb417ac24b04ba13c212fc02500361a145df85f4839317d434e41bb881e0e5c25d827e804b22ec3f1816b00361a145e985e90be616bc2bb8ae3029606ec01288248377006c342878d17a60cbc2f440258c02309c46880bb18c9006e1a48025003622ec12f812f9056328c469812f039221fa097c2d10fc610d453f8825196e17cc2f785770b46131c650814b10a62aec5418ca504ee01c4143812f030a06ea12fc01b0692009445d84e1069200943f1882504be228c3c6856911a5097e00d8349004a1a7c45d401b869200943f182f509a621fc46984350602228c00d8515194616cc2f485ef0b46328442982730b220d2401287e311a610d4296830102820b440b586b30d620b74541800d14ca09ec2a289d105ce0954120830511b624f446c88250aa22b7c0a18a7d0b9a0cf411d82db015e097a269c01b05a20d2401287e302d6134a209c4351a25006e1a4802505ea139c43f878d0fc60b7446983030a5a10d420982c90be615dc070814b0b0220940a4801b0589139e3c68301025a1f8c18088a3021e0c2428a8ca3129d134e0a082c111a609ec296841318e617a223cc52d086a104c3d18cb885eb0bd41a480250fc6266416782d710a6124c4698ca305c50bd61a4802507b20b2417a43d99a620c3a17ac7e30f1a04b428a8ca31146043c4a84293896a167211dc55b05810096342802500a61f94214823b02961f541ce8bf10b8a2a6c6898d230f720e9c3e1423b84761e7426d87e484771f9411d8c270c0202ec3ef88c30faa134c1948ba517e108ee0a486390c76052c11d873105a229ec2e983db15be15040a1819714fa107453282db0a46034c07b818504bf00f41ba836284770e8c0a487e5085228fc2e285c70b9e172454d85850abe176468987b91a461f0c1648301058a070425987ab04e609a43ea89ff04d21244598825d09e5077e2158bae81370b342b282bb08f22472029c053004a05ac21582dd013604fc53d814314fa065c20c82d115060b141ed81a30a82071c0258af507d608ec0a584450b8a2a1c070829303be197c12f8b1285270b440d18273061e0c040bf8d3f04bf041c16d423b85a204fc0cb843d180a0b6422f41df80aa038a04dc0250856026c0a581df0892) (ReplayFast.packedGroup 6 0x81c38684bd01e214ea103c4490b8a2a6c209420380d60bec05587110362080c45980f18796141c21b800a815701ac507829f05362c7c005830b0a0e19144ca821f12cd01ae180806b0156038c39483010f7610a41fc82fb0f6618ac31485f50f6e03c43ca82070d9a031c12a8aa904bf17cc55984410f69095627f8507081a002a103c3010f760bec3d983f90bea1edc2968a3f1516171c283800b032b10dc02c87b481e30c0417d87b31a8e1eea055c06b015603c43d082fb0fa20c0423c40f180d60bec07887330e5a10a469585f31566110439740f1815601ac17d80f10f320bec25e87cf085218cc3188cb30b8a2a6c29d84ff0a0e002c0c386d1018e049c164830b04bd061e17d87cf04de32fc3e440f18a5a02ac03581210f3e18fc31e830105f603c436b80c7000e081c21940f1897a0c0413786510996061c18580f0830f10dc3eb8491074201642eb8d0a81e3002c3718468815701ac17d80ab0e661cd4396816d1966170c2c880f0824310a41c940f1860a2772055c06b01560bec3e88ccf0fce155c3ec40ab80d602ac17d87cf1966170c52d8429026a0c0425e832b081e14ac62481870a8a0c2c607826504aa25ca075c6f901d102ae0b684df170901ae180806b01e2038c05583010ebe0fdc305860905f61d542fa875901d61ce40638d2f164210bc00540eb86021d7c1fb82fb0eaa0e642bf40ab81e201ac26081210602038c21a82fb151a002c1d984c70cb2195c3fd80c7032a049c18583090aa210dc13f80ab070e0c8c43283e3056a0f3c02e819701d60abc0fb834a8aa3038c265886709761542263c30101c62a340058ac90b8a2a1c21a852d16422c4c5d8832b09fe041c04b84c70612068c25a8575086e34a41e78323018d15d6184830b0602315412fcb2502920b4c56f829b0a9e0f3c06b825e824301ac078830101c6130417d866110d6198c4018637018e0654005812706020c2c1848121086e0c8c1e7829f1649048626581210aa326cc4c882411301131e25d87ff086e2ee43fe44c1860203c4071806b060213041fc8135161a2b242e485d916020bec182825d04962c6443244c1826a05a421a830105f621ac546852d170a002c2be8a87153606045e9853f012e21dc25a843710e20d9c30e887a88f30654219c1ff04ca0c2c18489e287af34bc00543999a5e04621c9c4bd06573454659420584962c320e4c4371772204a078c265098d01b6251854480d70c0417d806d0392038c078875f0eaa01ac35e40f181e22b242e28a9b03622f4c37940f18df603c443541c9840a01b421982fb06561e44363877b07ee0e644ef81c886570cac33c8778865732cc0e185c4840b08141ff806d05f60cac39187131802292c0e44205860201b41a484cb016a0812195c30100da0d2426580a1016a1304483427f886e32ea036c3010aea01b4071843506020bec1c9875f0eaa1af4303843b074611241fb816b0a5a34bc590827f0b8617142e3800b0a0a140425a84b7150e169421b8bb10eae025c04c84911a360c6c19a83d7065615421c9c30105f60e4c37d86f31a5e002c21b8bb90de90e4e18482691a6501661d080590b461694561839280db15d417d806d08f215ec363447985f611e42c0879088f310d423c858383be17145438a9b0d4111e617d84790ef101b617d858300da10d425e85a70b0601b418583010e2e124425e82650ca233644c7406d85f61c8c3898ac902d61714543806d001610dc5dc87188b4f2b242e28a9b1a2614ec283800b086e165e5dc870a8b0709bc263414f99662c841cf80590b8e1694561814e8727053c1c9458180aa1dea2bdc6c50aee1b022bac30105f602d42658575061615ec37b887707460eac134898c8af712f433f870d0e3615de6658d2a8aeb038c467871d00aa22d22b2cd270bd10d8e296816b0aa10c9e19382b486c314244fe423386c208cc1b1456387422cd42f7447982d611e228fc51f0a7112b622784ac83b323b44c781d912b1139e1d984e6884b1f1c21287348a9b2cdc41c4541860a266a154c2a9053a0b0229ec599153632b229cc42d00cd149e09a83f91619149655e83cc839732042644077978e23fa023c4871a7900c6018804700ed06fe108820a801300dc0048129037d001600281ca887f10dc21f402d805a07ea039c03100e5148e4ae8221135908a61148a74811b0124046444d8746148a0e5c44d0395148e1cb839d0e29147e28385ea8243147c09088ce8a3f12f425d887688b7114422d84c88a3304a407f8c8c89f300844d64075843e2572016c02d00e90d9666d84c8856b0d941b1841d0569139e66d82b4807719740db803b02b5139660982ff036d13760f08c1084d706ac1358958840b12fc04e826f0409134e038827701f10816102892a898f0c2469944c3815a10dc1b344b3820e192a255c2d104ea2baa175c2eb05810f9629a83e4894b0a245924483880205043138ab709f20b02022c401137e01121e5c4ff0a0e0f2c00544698a0e265208dc11b05062b2a0a3c0b5086e051a223c4b505e910f621a85b288632ae4530425f82922a8412f442f89fe1036093843719e10fce1d08b34840712f4101838c87cb2ed417b43d5854630ba1cdc42f07e50d4e200835286570c4c19543938742169a1c6c435098d0d16249849682a705dc1a28ad4825f1424097810f081e)) (q (ReplayFast.packedGroup 6 0x4c09087630d7e031c005800d0ede2c8465983f709fe17142e385c901f6017c54385a50bb2041c3b38bb1086e0f3c3b2854506360e7c2678b190922037c19d40c782421d8c697876e80270484063800d15462b7c1ed84e1184e18040b384cf002602ec56485c5150e0b7c31a85ab11720a2c45a42df9592170c2d783f905be0e3c19042df85be2282190c28b06e60ca444842df911217d444c40cb8d1e1dfa063c32102420034215814915462b7c1ed84e1184e180420c8013018e032c05d84cf0856012c1f483eb0886170c2e285af15362f643ba8bd30f15032e3b982df0f0d031e1cb838f0f01004e3008013029233840638c270196107420c84e10286029c02583e908060c8c1b48d43094619bc602432182420fdc21583db184e180426780bb0ed20e3c22185c3172a1d92189c42b00162efc17d83b885bf0fdc28542db861e09dc20d4297812e16f414b42bb8962303c2a24285850a0b0214ec5d107110a4e02a826913e105ee0d682d5085605ec04b859d096a14fc29d832115e105ee215818102f6103c08382bb1515081e5d8852d0a7e025c14941218242081c02a826917f9081e0908269033601544f841a980aa2662090c1a9040e2b242e28a5106060e4414e8120857713fc15d4121835a0b54139805502921c3c0d182c114ca153c2fe871305060a1457481ff0016143c16d8127155e048452a808304690a761fc816b05ba06b416a827300aa05240d18c510582299414e854f05060a1430181ff089e249c23582df08e607ec38e82db072e041c0178bad0242025c31141ff88ca077655f8545095e128c11b41a9840e01540d482d503660774189842b0de61c4c13284bd197e1c2a0eec16b159217242ec85c30b22052462882c104f6077407181ff04ca0b9c295854519ca1c620eec16b1592170c2c883f900aa14b414e89d105ce078412089f08353081c1818359059231440e081dd03521baa0eecac90b8a2a6c0d486ef08260d2a0d4cac90b8e16142d184710926313c08384ff057606a413381dc864313fc08382ba840f081c38782c9074e314436386c107ee0e440d6829c86272aec2a689da840f0d6418182070d810c0e1648c5103660a52103c6c7040e1af2180c42906550bee1dd8bb285cb015422c42e180aa324a15cc055057106ce02a81b285b70154633407383ca01ca166c05515550ade02a82b68577015415d42cb80aa0c0a117c0550bf1054e02a822e802f005c0a9409b80aa026a15ac0551989033e02a80ce855f015433642a9876e0cba145c4270641085e230828a839f073c10b429f886a32e214ec05501f631dc083833c84130e8c104429b861a263a104c2690411095613486c6841313cc278848b096a07ec622823c805700ac192420387460e7438541a5873a12441f6842b170630a41ee8335077a22720cfc343074a0d9c1bf80a68323141c3bb4063860a018a0c4c30b017d021609f8085167a056a0c3c0d300920b1209ec3ed022203ea08dc3231a3503ee5428cae81031b74033881a80c705ac296843b031215fc63b85c30b8a03ec52d859100c604540858b8305ca2744040819f02761702029c4bd023614ec5498052824306942428a54823712f40508397169103de5f281fa81630b3408d8a6501ed01ae18983af06c5018e1d6842d0a91015617d830100d6015407180630f761ecc29683f70bea1edc0788a8a80c7018c16b8301141e05041548b1f053e0a6c62e830b00160d2c24e850713ad018e18082d705f6050415480630892171c05886f3163e056c005805107e62192058cd2f163e002a031c14105520b5c18082fb0df621ac2968b1f02b621fc02885390ac621c202ac05500c6190c320806b05ae283c0a082a905360a0c07787a101621b6462e849d02421eba077c14114fa0b6c16940b18fce0fdc17d87d10baa347a02ac06b00aa02c41fb842b00c60b5c0128a0f02820aa414d8c5d02b60c2c0778169027903be24e881f093e1fdc1ce826d141632fc4e580ef044a248209ec49d085615fc18f85c5092e2a1c4c78963043e060202ac0b100c601ac16b830105f6283c2e9814105520a6c09e805514f629f41ed8adf032e10740ad8a630616303c02480d30322290c1ba861a80ab1b9402a881a827b01ac507827b0162018c17d813d0892170c0ff8305059504f60b4842b0e260274333412186160c7a058c06300d602c4031806b02820aa44648c5d0616124442b849d04da263a058c72304de0b5c69940ab820e04941d881310015019e21a858280c702ac03582fb00ce1f3c21484bd02421b4409e800b00c61e9c05887c8827b10a4283853b0be62acc22087c8824312f417d87cf0852061a033c06b015614b403381210279070e0838125152a002a09ec52d027a2c7c3f1413d897a04f462e884f0a3d019e29681210a5a02ac03582d70dae12f409e84e30f3e04fc0ad839500a2002c21680670bde0fcc3eb413d820e0494170800a816309b465f40ab80d6080c0e1806b05ae0bec055820914f6105c1e58a7b083a105c09f819714fa0b5c18082fb141e174c1ed82d3053e0a6c62d804906160b6409e8a430162158430d42098bda1b720e1c1c300d6080e16b830105f6283c2e98b1f053e0a7414d800b061631740ad8507187a29e437c82090279070e0b4843500d60bec10184490b8a2a1c54d81c31972) (ReplayFast.packedGroup 6 0x14545a5408580a6006c00583ed1482019c014876f06f21d8a040c2c907b1019e2e38ac30b8a2a1c2e18a5b02d2044409a8b2d01ba0cda029c0530026002c019873b0e3e0c72029c00b002600a4408873b027a201a014c19b0569008e06d801308560384040401b8046021400586d51522002c01480850046014c3848cb30b8e168c55d84cf0b9217641f6870107de0e7400d8b1880a7004c36d814b0dc9008e0058a410b8e1694042802305a2019c08b805280cf002c62c808e80a714541f68107194a056c0288053077a141c44b834519e9014e24e883d1379008e005808f148217145288023174e0c4a011c00b011e29042e385c514a2021401482dd07da10ac02985ad07820c44283876f0cf6008a029c08500521454005808f148217242ec85c70b460fb408a810b022218443b7860d0a0e014c3a9827500ce026c167874881372cfc4fe8205143d023e04782d1005212ac042800b07da004c21585150e3e026c08b83c30b7229442bc85c508860e14057856b081e2aec2e9848701622e04187866b0aa502c60c1830b012e03d407c8071158102be220881e8137004c21588110ff214a4404408f810a04b4014800b0026145438f831d0e761d141898b810b6a0bf42f78cb70e71019e24980670a41012602a82810592179c02482cc810b00cc014405382d2014a033c3dd0a3a146c55d8b0d099e099c06180c10d4a13ba024c227019d00ce005842b05921654164828107da11142e28a5105660d62014c00b006600a4024804102d21454033855d0dfe1574442850708ce124408381371379012602081690092019e529888e809315745ce87628083004c403814b103500a6005803300520b5c0208a410b8e019c3898467020e056c028870b04062cd2020c0130dba004c215881b056a204c1308275197e12f43fd40298082002c0198a410b8a2944147802900922ba436040299482171c34886950ef6008e0148022809305a4164800b00aa144c3bd819100a633043aa4041801600cc009873d0222119c40d4033801601040248085018e29042e285c30b8e169454385910a2a00cc1f68a0f05a209ec0d3889709220e741d88107194a056c24e805116fe26f2042c049008205ac00580130e3e02143728811022e2b842748acd0fee025c1c284d2810b0fb4009842b0ae62ad42f98ab308822022024c0410016031c02483790edd017e00987450c6a2042020c04100be019c0058a410b8616442e28a87141e09ec0d385c70b4a296c0b583b10e320c140d240678ba606cc16b8055001602ac0ad809b187a194c127405f8016004c02f8d2f0dc9017e00981b3093e127402a89aa8083010402a805e8083002c0098d2f00921d12011ca410b8e2b0c2e28a51150e170c52d816907da044418e8135165a0cdc1cd8471004500a62488ac68047140c0a8804100fa008c01485550b16151c13e80fc80bf0c144d2404982d6144a022c42b02c500f6220839d092a2fd2009c013027e0b4455181a315be065c022800b007a294c0ae403d807a004c09f81971546107c2a282d105a629f4507854f004a061c1ba85d30092290c53f8a4703462b7c02280bb0832015415a82d90162098414b81e108a6023c2648085064e304432d403d8026283c551841f0a8a0b4409f82d30a9e00940d18adf032e011400585d30092107453e814314fe017c1468a5d0daa05742308217022e03bc5de8185007a29446a185c5089a2e3a02fc013141e2a8c20f854505a204fc169854f004a174c0d18a7f056a02c40f486030bfa056c29681c2804b04fc0cb8aa314fe009422f8c0480671bfc697870880271384090805f00262b242e28a870066043c31a8067015e282445a8621106502be63a800b1592171c31a84371412016445740679412057a019c121001a017c009828b0a8a0bec0338297037a10ac56485c5150e00cc0578aa302ce105c0b880ff14e628e4523803f0469059e14b8aa302de297420b816f08be33cc1a0828c815f0484009805f05160e8c0068545099e0bec0338297037a10ac56485c5150e00cc2e485d90b8e2b0c1fc843702ce041c5398101146204a42288457007e02bc0178499047a195425a82df09e213b407d8271092d059e090801300be0a2c1d182fb00ce10ac56485c5150e00cc0908437001a15140de82a9052e0524670805f002608dc26c813102ce05bc0b88a5d148e05fa14bc30d04e60b4a11bc45709ae0d4414641bd82922c9416382cf052905fe21b83cf062a0c8c00f817f059e29920bfc3f9037a129c14b8236806700340a4830906162b7c55182d3028629f45928a6502ce153c146810302fe114410b8107035e12641e780330ca9019e56485c515362a1c03380e310b22f4c42e84371592171454385c700ce016442d40678856019c070888e85170a2c38442fb95921714543842b001604b4088831d173a1b5444780e108e2038c42182cf04e609a44a442df891220ea145cac90b8a2a6c37f8bd3027a1c0c00584370a61057e38986350e1104c61d9815e81bf170c2c486a680bf1384009805f01be10ac09886c10ef6101441b81b108920e8c20787730b8a171c21b8a871536060429d8097096a346c3b8825586363092098c121001a15142678013026211242e485d90efe095458c413197a2017a06fc00b022e0bec2d640c7822e10ac0988ab080bf))) (q (q (ReplayFast.packedGroup 6 0x17e66f837a80bb024c266838280830a8421883cc804f0a842b34023808205ac013802300060ecc009805d104600a402f840103e600cc372405d80060104215805d05a211242e28a8709662ac202ec041004e10ac22485c314b601741828b8307ba032a02ec449199e010600180270026206c020888f17ba1dec20084490b9e157c01188b5072e0174198871280bb0b4462f8345144901060348013004e206c3bd81351896010405e87128083004c013881b089217242ec8b01004622d41cb8135189610ac457805d109209dc02080e3097e0bd2020c0550d261a5c0d68085088e249a013c02700f614b4031802300262f4418084bb1015009e0018b1f00f6018c011802702ae14b41808cb30b8a2a1c5d8816b0b86164459084ff07ee03ec083806704f60b9c10e82c9012e171c5618a9b096a004c21587ff0082081c13a87f109121b8203dc0630046004c40a80290026023c403406380c601fc03d406380f6018c0118cb317a2170c52d8099170a1d9a04cc15700f5023e6598cdd0b8901ee03d8cb30b8a2a1c168800309660ec203fc14d00060eec0f5406380d201ec0ab802300f633e414786190c2e0fdc031407b80fe10ac22485c30b92296c2ec807b072e12ec047842b060e1dc468e824d197d023e084877080f711242e485d900fe170c52d8b0100f62cb2042c44f08aa077203fc023196617242ec877307f204d45868b0104ba092c58c88a88083311c15b40278026055c39f40238052003403f8041004e000c21b854500460b4454b84828047133c0b481df0b9217641348b19004501fe04280418052000c21b80130082206c4038449141214242e2873d01320682020c029002601040138003086e10ac02f8401089217145438ab1020e0f2455c831b09fe01fa020c08f0082000a047c029004e000c21b801317a220240a7873a810b0394013407f903e02bc1d1849116da171a035c2730569009e001843707ee009c200807f0afe171c03581f9115d01ae1fb80850afe171c2e28a8700fe009c001843700d6023c1d88099820e0b44241408f880210dc078812507921c2c1018254810b01fc01380131036004c0018813080210ac2208491073a17142e385a30b4a2a940838125100e14240d0407f8006009c1fb842b0afe1714543843705a22c7c671848280d7000c20083b3006501a658f8002808310041fb804080cf0b2415b4027804e019c3bd8003086e2ee4457406780ce01ac0138003086e165c0348b010892170c52d8b2d0b92176412e807d84962c62034c4490b86296c2e28a87000610dc21583b102d20604596807d012e0434341868101760d2403480c3115603341a183a506ce345c2ac84a30c36084469d406b80ce05a401384490b8a2a6c54385c30b5e000c21b842b0d8201ac0068763080a20dc0c0853b0816025c25a854506ce133c01183470ee901ae3b882c90c26185422485c90bb2171c2d285a30b8616bc001843709220e740358127023e01fc062877480ff0d0c1d2819f0192172c1c0406b8922184c30a827f154a0f841f18285018a13543ba40678026009c39e80130392000a013c3f7004e15fc2e18a5b170a019c1fb857f0b8e17145438003086e10ac55881070b361dfa033c02707ee15fc2e18a5b00060eec5c28118804f004c0138745000610dc00980031772207a013c003086e004c035802717a2019a035c43700261aec5dc86de804f0154296816b07ee000c21b8349002610ac2248b2101f60c042e284ff020e12d45438181012e0d9c013827b056e0b5424e849f1355009e1fb80fb02d610ac22485c5150e060401385c90bb210ec2e1806b0b222c8428085050a5a0c0400989d105ce067403f821d0942028c2ac82570482152c58c848d103a0e3c00d4067848a1cea030c05518a5010607d836d18ed00ce0a085d318be29c2011c8850ee222bc1068ac8802300442dd401b97ea1112001c00b14a6006c00583ed0856000c03384450b8a2a1c0098023102205a40be83a30cf619f42e485d90b9e157c019814d017a2e341348bd7161a026409d81391576151c267855513922c6403040238082000c00d800b07da10ac22285c5150e05a41c685c90bb2173c2af85c30b1200cc1d18023017a2e345eb809904d20e8c16e8abb0ba6133c0e086a709e213cc10085870b3e078c594404180160fb4215801b0006019c222801304d201044044067800620ac019405184d201062e485d916aa2c62011c3a307da10ac22285c50b32027c25d840707da10ac22285c51536027c25d835506662ea2001c01b00160fb4009842b088a170c52d80230006223c5c388108007014402080230cd2002c1f6842b003611142e7855f0b8e168c05e80031619014600583ed0856006c22285c314b62e1c020c02300160fb421584450b8a2a6c00980410e3e2ad2011c02300160fb4215801b088a00cc16b85cf0abe0e8c5c680510156056a001c3dd027604e41d1850716520fbc2908bd7091e000a029cc850a22145c638402380660b5c009800b07da10ac00d844500aa008c40d85c5150e0384071829304e61fdc24986e68047002c00d801307da10ac22285c5150e008c1eb87fb00360e8c00583ed085611142e485d90b8a2a6c543801302f614e43f6852b19f62722019c00b07da006c0298a4100ce0214019876f0b8a2a1c1c6875305fa) (ReplayFast.packedGroup 6 0xf740aa836f0531013e02a82fd013e00342a284cf087a14242f485f30bde17c452d85910b5e16dc2d185d90efa0fec248852107ba1d0c296816b009e0c142778243031d014e02b82fd00aa003c3cf87330f9e1f1409a85090fae12441e985df153627bc554853b0fba108c25a80ad06ce18743f0402d80ae015401282fd004601a417e8066803b015c02a802505fa023c029802d013e007442084931449007600e8569069d007600e874e805b023c17e800f04ea1e7c3d6802d0f9d014e02b8055004a0bf4011806300d1013e25a800f0e861df406284bb00a61e243c284c30015009602b8055001a0bf4007808f141e174c0d18545076e121c01980250802020c05480ad014a10e407682e5090e003c02a808f09b202146528101009d02162438c37187a0332041c05700aa003c17e8a0f076e00cc200800d0a8a174c243802500e3003c02a8275011e020c652807114ca28b42d080d88107121c5608c3d01e501be21b80b8805b0c14016406b826a2e143e48491005e10841268d1880d31f1c3cb87c50e56351c3df406797a21424089406397a2024a017c39d1a3900b613389f2802327cc4fa893b00222b9c4fd401184ae093412e825b13c624ec06889e0801f003c0088273011e00b463e8722805b0044033800f04e6023c0118c7d0db100ae3e38003114d003e008806b001e019c008808f14ca00342a28273061e00ac0a48143164a01a45518adf0a9e065c53e828d14ba107404880d306ea085c0d78451093200b40fd8239169e08cc63f402b804600ac4078707111a09a418289888057008c01580c3005e10d409785b30aca1d0a015c00d0a8a2a0c1db8b53001610043258af5020e29cc06a8509067e00ac49c406187660c5c200801f15ea01bc091816080a710d408b850d02f100be03086c4801f0044139808f001e2c940298063010618fc01782690f8a0d844f881031545020e008800f00c6014c139808f0852020c02a81ad00b6173c2e4855f0bb20fdc046402f811e052414281ad00aa153c62881a314ca09cc04281ff09fa1314239846b057234940178a5501662f2a046c3a3041209a4267819901762f2c04b847e810700342a28011001e014c0478a6504d20e8c047801104e605240cb8a7d01a60dd44fa4069811e05242a78b2514ca09cc53d82b5061e050c53e841f02060a342288217093201bc24d406380a6023c0078c51038200440a4854f034609cc17e8173094a20e43878abb13b602ec04684cf06ea07f4031863f0f8a0f94134850913fa27d42368bef13ed018e06f805a80a70044047800f0292153c5928c510346299413985fb0dae014c368806300aa06b41428283010a07fc493847308d60ae4692802f003e29540418bca80c71b5c5e886ce80a71c3c5b58cb30b8e168c54786d2801f0044139808f18fa0044139808f0d92003c35c8aeb00c5003e36b8429002209cc0478141150609ec00786d102da0c140348055163e0a14005805308ce041c170406996d6252a007c011011e05042a78a830bf6068c532827305fa2a7c0078289050e1b3c00f806f035e07ec0ff806908d606ec2f04067802209cc06540618e0e04bc391405b874634b200dc6d707ee016a008c08f0036066c575801100ae015403080230e9e030442b406180ae0154047801b03362bac0574031817a24ca00dc08f0036019c01180310e4606a404d4057811e266200dc01b011e0b4c008806100c6015c03c88ee80c71b4436486d91a8e1b5a030c6b90e5a1cd439984db0e49006e04782d300222bac0078abb0d46099c267864f00360ffc02d805711de325461c806280b71b6436b8caf16d633fa00dc6b90e6a006c399403184e234ca015c711017a2062008c0110336019c0478061015e008c420884710ae142419f8b53020e00aa008c08f05a60042015c64b00150046033805b0056023c2e98023138210040058011020e17fc06487231192124c182818c802305040ad8c3d0062004432982b903e1016e015805b0f421f9c0c586d880b700ac047849d1382019420089b1001610b4182879f0d921e6c02d844107e6171a015c0670056008c2e9849310321c4424e80bd136224dc0688ac112fe095c4dd402b8f9e1b443e88cb30b9217642e385a50b46171452883f70c5e124c1d1827109ea13cc25c84b70976133c3e58545001a2c7c078800b0b5a14841df857109a2146c01540cd8cd6056a033c08f00cd003e17e8533001d032e0478aea819320a400187a0818f13ac4d540c1825e2102055c55b09ed024e3d385090bca3282047c093011e02c416480ab059e0302061c09f117d03060118841108e11bc42b40b18592023c04982cf015f1e943d387af17a21eb2055c0ab05a2008c167874e81570b441be40a387e2039a04fc779025e223204dc711003a1c1a04cca3f158a122200dc42907ee124c1d1801a81270c241338bfc80bf076404988e703b6258a00cc83d0126258a00ac02f0a31003e00c800f000e005402f409383b2075c0ea88f4811f138416782c905a21274049808f0f261fdc3f5873714121fd2049c2cf093a023c55d82d10592193c04c80930536092c1238937158225c204cc8410e9e1eb40978856812712443d4883d17ba1d2a047c49304ce0a6a03fcbeb14d22fa203dc4010766050453885d280d30f540fb406785fa2662031c52f12d9)) (q (ReplayFast.packedGroup 6 0x1160e284a300ee132427d8b6708a603da016c017005a018c2bb87be805b005c0008429001e01141f5836b195e171454d8abb099e2b04023802d1a62014c0078057042a2b743614057801e0abc1284053896a18b2022cd311576003c2728044802f0004025800f0046014c16781a300b611242e185c50b9216bc5438a9b0bb2005c6448a65050e2aec267807900ba043c284860b0e721d5c29d89e9018a12d402b875b086e029c1b340798ea61fe442d8b0100fa149a03bc4a30395005e007804b00b6000402982cf002e008a02ec3b115e220dc3fc40178346017400b8057089217145438a9b00ee041c4f484ff079a0c6c2848bf3072e14f203bc42915e22f5200bc339034610dc00e8b7b190e01dc53b83b508a20e2c00b85da80ef10dc55d8b7b190e0f141b884d8807f00fc1a64071990e0f5454c822d05f1016e000805304ee0b3c011830f001a2aec03883e31912153c16182eb00b6003c265864f078e090415340718046014c000804b009f003c16781a300ba09dc55d830f009e2ab4035843700e201ce23d852480e30a441748b37057e0794079406b955a086a027c2cf1576003c0278a7504a1014e035800f00a60c2424e8c1d135501ae00780530ce5018611d86c280bb132c21b833908b61be45f78cdb17d62fa4232853502ea12a417c40538096008c214800f00a62ffc184800d00ba0fac657849d0b8a26ac543849f02d206041118c410c1e26b202ec4e512ba087c11088ff135a132c22d835f17de01fa029c023000210a40078abb00a60fac1b58caf008e2b042e28021150e2a6c29f840f0302025c02e865d081203cc18584f880bb062403b4053801e13940118d31008b003c187804f0032094423e835f09460d9200cc2e9008e0afa000c04b001e000400c80438d3e008c3d987950063351c39440198002003c006854500860b3c00c87950d9a0e8c4cf8ae70061006602182cf0002012c007802300a6006418781e106d6018200cc053001e012c00080190046010c167800d0a8a0c2c02283e319120dac2a782eb00e6016c05a81f507560592022c00f00a6012c00080190046010c167800d0a8a011402e80570a9e0b04034c2eb00b5014e02182cf00a62662030c00d028e0ce400c8061001a051c2a283b3086e163403f84cd0c0a046c2254053801e012c00080190046010c167800d0a8a0c2c02983e31912153c175805b016a01860fa83ab161e015a02dc3b3086e20c417284d880a700640a3804500ae10dc029825280af1ffc42e85690eb1014e24080d709322df421f83cd03ea0eac0f78164808700040258429001e0d2c02b801900a619745678c1d0085015e36680990e51014e000800f0696012c00c805304e22ffa029c00f0fd2003c1a5830b093a0c7a00cc6bd14121bc2000c04b0852000434f8023004a00162e185c50b92296c54d85d9097a34ac396806b0f310006025800f000200141678019155a014c1f18c8906d60f540f0830f05960b0c143807080a7003c55682cf00a60c3c0f082c5057e05141ea82ff02520f32029c00f00d20b2a00cc005059e00342a283b300320f8c4cc801b801e016c1654019801a001c007814700ee015c6074007801e015c1654005801a15140078005061a00640db81b90812001c01b844f04160a4200cc4cf0852014c016826b003500160078005093a014c698831e8003012c007802300320b3c0308aad00020f8c644836b050e0f540f0830f058601c61568bed163900060078aad059e0734011864f001a051c034830f134e23fc0f085931816027405082c512de26ac478800102660fe44e18259161901a600782cf001a1514185806900bb2ab41f38145055a0f341e48b7b190e2a641ea841709b2001c631805d05f101a61d982c504920b0c17581311639018600c82cf004600342a283b300ae0f8c4cc805b86160b0c1758251163a0d5c05f40578766003c0a3804f0616257403b88ff095e089410789ad086e132a00cc00d0a8a003c00c8bff0612015c4ae8aad055610246098acf079e26b44d584370ced015e1d9821f044223fc4d680b506ba0d7c3028089079d00660078019000b13940db81b9000a0daa00cc04b00f21274011800d0a8a10a4007805707d60dac65780470b8a00845438a9b0a7614fc2078181053e14245e386e90616006202bc00f028e09e4027c00f061e086405f847d05da10dc273404b88020ecc019840102820b441d9800f15ea174c124832d00960b2c2d8404b8ba60ecc2008af5009a05041248b1f001a151461b83770096003c0a3832d05a2068c082804e80a710a436587a9097a09bc65f404f80c205dc04a82c30b6100f61fc83f50e5d00962148024805b1ec43d287c104da00f2012c05b17c61ae200ecbe917d60514160400f80ae0bf402a800f011e009402b8055003a0bf401688290fce229c45f804f0c8e1e42027c7e7105205a402a82fd114e00342a2800f141e174c1db80330802002c274809700e100b602b801d05fa023c01187a10a821f4200ec05705fa0154007808f003a009659281430c02156a00ec05700aa00342a2808f004a0bf400e802d00a610d404f852d009e203c3b68543112a1244182869b05e626c413d810709022df464480d70799013e02a82fd013e003c13a808f009e043c21a843d0a120ffc2f985ef05c620bc2b6858f0916) (ReplayFast.packedGroup 6 0x33600140008159010e001c25784ad07510006002819b0002000c27c800906b6261c109895d12f208c400189a9047e000c0f380c6800b066c0008003000a23fc5ab8986800b000c000819b001608ac002400b935a261c11188fe80132c9c0004007837e0002002c98700ea23fa001c309000500060078000800734cc0078265000300a400180e3000a000443080070146002a003c001000a038c001802910c215a43af85090cc2198c00683b308020b442e9803315ea1bec02681b110ee0d4c21b8483020e047419f801f15f621aa002c0010052218440180e3000200a400184e10a1221ac1658ab50bde168c650834b059e050c3128a5d1649000e3dd80018002000c16482d1059e004c5ff800f04c6038a001c003001e0b2c4cc40038002003c0038359157614cc071800305a20b3c186830900260024002802b025a0062004c65d036e1024567803700110016184830d001e005c26586f901d210dc02f801500ed000e55d800f0002038c2998359000e001413b80030632004402783e3191201142658061155a0094114812a800700140078359000e0004001800b0056006c65287d9020e341a008c007000a003c00080e30a662aec1ac8319009e0f8c644854f058601a40108cc2800b2664007800101c60d64002807b000600ac3d781ab00760042002c30b001e00040718abb06b200140094019932e0af424e81ab12b2258c0e889548023127403289d48013085407985a903a6073c11189ac800f0004007835901c6004400c82cf003634c416785331576003c1ac830f000e002400e829108ee29b200dc003001604b428a8424800f0b3c1d9800707c6006a00cc0110002003c0718359002600b400780e315760d6413c8005801e0c3c00c802308120012011c25101d60c7a009c0130f5d0046000800f01c62aec1ac82d10ba6008c0138011061630e40f0815b16b215bc20085a1099900460008abb09c2009c00780e30046174c168814100ae079401786d90f420e8c13780bd002100be2088002804f133c00780e3096a132c30284a3099211d403780030db20e8c1378a0080470b44007835900f609e401340138026210c3fb8bdd0ea1000601780230002000c007803d05961ecc01f87b100721e54018800f00721e54164800b141e174c0d9849d006a30742838305146d00fe01780010006003c01e87b30016022c1ce87b4807b003c1ac802f001e0004001800b0f62003c3da839d1a0500e618181490326107c0a184e1184e180416d82cf015500d632982a503d9008e000800b0006003c011802f0d9a138416587b30746022c04087b08047000400583ed000610a4007802f0d9a1e5452085c30b8a296c52880230e520ff43d88049170e1eca011c0010006003c01786cd05a22a0c00580350f620a04011403594822f443d980510f6900be000800b0a0e29042e28a9b196d009e28a8abb001a003c54185d3050e011c243802705ee05dc017840917420852017c6c3178603a40c289d90bc220f2013c141001e00ec00d80bf045e0f7a011c429001e008c3d987950d9a0fdc5954009801202d2012c2f117ce0a1c029401d955a0bb417782e900e232241e684fb1476082a00bc52317fd00160a98290800310a4007800100260014164801707ee0b4c0d986cd0746110c2e38b1f0e5209a40ca87b7097632fc3da4017801e00040028537059201540a4801703660b1415d801d099602d426e8214803b00140008b1f002e06cc0078537002610dc01285c70b8a2a6c695872d0da201643e4401780020e44002c001002610a400780170f6200143d9825f0b65005e0008149001e005c1678005059600341628b2514ca0aec1878149001e07840a18adf14fa0a3452e845b042e304401a8038802f00040a4800f000a0b2c169830d052a050c163828d08a2116c0dc8062800b1384000c00f0096005c021801705920154000804b001e007413b869f0046001401384cb00c6001401e8463195e10542e285c90a8a2a6c2ec84cf1a5612f401787c8800b10a41f58005195d009e21b8a65034601540138063036a0ac418a8041057e0b040e38145157e029c0cf854513f20852013c4e719b6107c03684c8803b005c34f802305920154007802707d632241b58caf0b8a019454d803f003a132c031829d082a15146078c37016e085200ec0170d3e009c011806507d632bc2e28a9b007e0b24644800f086e0a7400e403f804610a402d4027802e0154164869f001e017426582bb00ce00fc20a8545004e0f42033cc11188615ba013c2a3004d0106151804080c717dc361405d8096005c34f80230852003c21b803d195e019401f85c51536007402dc261097a34ac21087c8803b005c34f802300aa003c00e403f8ba20ac200ec49d00ca24a462189d8802f003c00b801d0f6232cc28485c70b462a3c3da402d84da2ffa00ec017016200040168277002e012c01f801d07d632bc2e28a9b1a56019c3df401d801a151400782cb003a10dc2658061155a303c0398214803b01ac00e860500c100fe000802d04ee012c007804f07c63224143800d157601142658057155a0f5401f805b17ce3084095405b8586117202bc00f00c20b0c1284045850e153c0d18277001e10dc022806900c22ab4029c3d5007d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19255 : (runProg 6 (evenMask 217) (s19255,get4 s19255 0) p19255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h91 h96 h100 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u95 := (R u127 (R u96 (R u91 Z1605 91) 96) 127)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u107 (R u91 Z3044 91) 107) 127)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s19255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5216,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1067,(R Z7655 u30 30),Z1067,Z1067⟩,(R u107 Z2272 107),Z4028⟩,⟨⟨(R u1 Z213 1),(R Z5497 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u91 Z1281 91),(R u113 Z2602 113),(R Z4517 u100 100)⟩,⟨⟨(R u65 Z440 65),(R (R Z6925 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1556 96),(R u60 Z2947 60),(R Z4829 u100 100)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z7328 u16 16) u80 80),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R Z2046 u111 111),Z3467,Z5029⟩⟩,⟨⟨⟨Z35,Z5286,Z35,Z35⟩,⟨Z1108,(R Z7759 u28 28),Z1108,Z1108⟩,(R (R u109 Z2328 109) u111 111),Z4100⟩,⟨⟨Z267,(R Z5636 u126 126),Z267,Z267⟩,Z1341,(R u49 Z2688 49),(R (R Z4616 u100 100) u126 126)⟩,⟨⟨Z499,Z6977,Z499,Z499⟩,Z1774,(R (R u60 Z3073 60) u64 64),(R Z4892 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u56 Z2068 56),Z3639,(R (R Z5071 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5347 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1150 23),(R Z2456 u64 64),(R (R Z4182 u78 78) u126 126)⟩,⟨⟨(R u23 Z314 23),(R Z5790 u100 100),(R u23 Z314 23),(R u23 Z314 23)⟩,(R (R (R u91 Z1409 91) u95 95) u123 123),Z2754,Z4740⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1913,(R (R Z3184 u30 30) u64 64),Z4931⟩,⟨⟨Z936,Z7411,Z936,Z936⟩,Z2177,Z3756,(R (R Z5118 u78 78) u100 100)⟩⟩,⟨⟨⟨Z165,(R Z5438 u112 112),Z165,Z165⟩,Z1201,(R u113 Z2518 113),(R Z4350 u112 112)⟩,⟨⟨(R Z377 u16 16),Z6719,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1488 u30 30),(R u56 Z2846 56),Z4776⟩,⟨⟨Z615,(R (R Z7300 u16 16) u80 80),Z615,Z615⟩,Z1990,Z3403,(R Z4964 u126 126)⟩,⟨⟨Z1016,(R Z7502 u28 28),Z1016,Z1016⟩,(R u107 Z2228 107),Z3860,(R (R Z5173 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5238 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1090 u87 87),(R Z7664 u95 95),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u45 Z2301 45),Z4062⟩,⟨⟨(R u65 Z227 65),Z5601,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u91 Z1293 91),(R u113 Z2617 113),Z4530⟩,⟨⟨Z460,Z6933,Z460,Z460⟩,(R u128 (R u96 Z1664 96) 128),(R u60 Z2959 60),(R Z4836 u126 126)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7335 u16 16) u80 80) u95 95),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u56 Z2052 56),Z3536,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5305 u112 112) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R (R Z7774 u30 30) u95 95),Z1127,Z1127⟩,(R u45 Z2332 45),(R Z4130 u78 78)⟩,⟨⟨Z285,(R Z5717 u100 100),Z285,Z285⟩,Z1345,(R u113 Z2714 113),(R Z4644 u126 126)⟩,⟨⟨(R Z506 u78 78),(R Z7004 u30 30),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u43 Z1789 43),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4906 u78 78)⟩,⟨⟨Z883,(R (R (R Z7364 u16 16) u30 30) u80 80),Z883,Z883⟩,(R (R (R Z2100 u100 100) u112 112) u120 120),Z3665,(R (R Z5079 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5371 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1154 23),(R (R Z2460 u16 16) u64 64),Z4254⟩,⟨⟨Z330,(R (R (R Z5809 u100 100) u112 112) u126 126),Z330,Z330⟩,(R u96 (R u91 Z1440 91) 96),(R (R Z2782 u120 120) u126 126),(R Z4751 u78 78)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z7228 u28 28),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1943,Z3321,Z4939⟩,⟨⟨(R u91 Z982 91),(R Z7425 u30 30),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2203,Z3761,(R (R Z5139 u78 78) u100 100)⟩⟩,⟨⟨⟨Z175,Z5458,Z175,Z175⟩,(R u56 (R u23 Z1211 23) 56),(R u49 Z2525 49),Z4425⟩,⟨⟨Z382,(R (R Z6765 u16 16) u80 80),Z382,Z382⟩,Z1497,(R u56 Z2856 56),Z4786⟩,⟨⟨(R u45 Z622 45),(R (R Z7307 u16 16) u80 80),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1994,Z3433,Z4984⟩,⟨⟨Z1021,Z7576,Z1021,Z1021⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3873,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5245 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R (R Z7733 u28 28) u30 30) u95 95),Z1095,Z1095⟩,(R u45 Z2312 45),Z4071⟩,⟨⟨(R u65 Z237 65),(R Z5617 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1315,(R u60 (R u56 Z2645 56) 60),(R Z4545 u126 126)⟩,⟨⟨Z472,Z6947,Z472,Z472⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2993 u124 124) u126 126),(R Z4854 u112 112)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z7339 u16 16) u80 80),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z2060,Z3589,(R (R Z5049 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R Z7787 u30 30),Z1140,Z1140⟩,(R u45 Z2337 45),(R Z4146 u78 78)⟩,⟨⟨(R Z294 u78 78),Z5726,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1353,(R u113 Z2725 113),(R Z4674 u112 112)⟩,⟨⟨(R Z511 u78 78),(R (R Z7056 u16 16) u80 80),(R Z511 u78 78),(R Z511 u78 78)⟩,(R Z1833 u100 100),(R u127 (R u109 Z3145 109) 127),(R Z4915 u78 78)⟩,⟨⟨Z922,(R (R (R Z7372 u16 16) u80 80) u95 95),Z922,Z922⟩,(R u45 (R u43 Z2115 43) 45),Z3684,(R Z5089 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5388 u100 100) u126 126),Z141,Z141⟩,(R u23 Z1159 23),(R u113 Z2508 113),Z4288⟩,⟨⟨(R Z347 u87 87),(R Z5838 u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u96 (R u91 Z1445 91) 96),(R u56 (R u23 Z2794 23) 56),(R Z4757 u78 78)⟩,⟨⟨(R Z587 u16 16),(R Z7263 u30 30),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1965,Z3327,(R Z4950 u126 126)⟩,⟨⟨Z996,(R Z7435 u30 30),Z996,Z996⟩,(R u43 Z2212 43),Z3769,(R (R Z5146 u78 78) u126 126)⟩⟩,⟨⟨⟨Z184,(R (R Z5476 u100 100) u112 112),Z184,Z184⟩,(R u56 Z1220 56),(R u113 Z2552 113),Z4445⟩,⟨⟨Z395,(R (R (R Z6770 u16 16) u30 30) u80 80),Z395,Z395⟩,(R Z1513 u95 95),(R (R u56 Z2864 56) u64 64),Z4800⟩,⟨⟨(R u109 Z659 109),(R (R Z7315 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2020,Z3452,(R Z5003 u100 100)⟩,⟨⟨Z1027,(R (R Z7643 u28 28) u30 30),Z1027,Z1027⟩,(R u60 (R u43 Z2245 43) 60),Z3877,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5263 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z7743 u28 28) u95 95),Z1101,Z1101⟩,(R u109 Z2324 109),Z4091⟩,⟨⟨Z249,Z5625,Z249,Z249⟩,(R (R Z1333 u28 28) u30 30),(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4592 u100 100)⟩,⟨⟨Z483,(R Z6962 u30 30),Z483,Z483⟩,(R u113 (R u65 Z1723 65) 113),(R (R Z2998 u124 124) u126 126),(R (R Z4874 u100 100) u126 126)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z2064,Z3613,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5325 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1144,(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z4166 u78 78)⟩,⟨⟨(R Z299 u78 78),(R Z5736 u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1358,(R u56 Z2745 56),(R Z4733 u78 78)⟩,⟨⟨(R u43 Z525 43),(R (R Z7066 u16 16) u80 80),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1862,(R Z3179 u64 64),Z4922⟩,⟨⟨Z931,(R (R Z7388 u16 16) u80 80),Z931,Z931⟩,(R u109 (R u107 Z2141 107) 109),Z3715,(R Z5096 u78 78)⟩⟩,⟨⟨⟨Z159,Z5432,Z159,Z159⟩,(R u23 Z1165 23),(R u113 Z2513 113),Z4328⟩,⟨⟨(R Z352 u87 87),Z6485,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1453,(R (R Z2836 u87 87) u120 120),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z7295 u16 16) u80 80),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z1982,Z3375,Z4958⟩,⟨⟨Z1005,(R Z7456 u30 30),Z1005,Z1005⟩,(R u43 Z2222 43),Z3829,(R (R (R Z5163 u78 78) u100 100) u126 126)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z5486 u126 126),(R Z192 u100 100),(R Z192 u100 100)⟩,(R (R Z1250 u87 87) u120 120),(R u113 Z2556 113),(R Z4452 u112 112)⟩,⟨⟨(R Z405 u80 80),(R (R Z6919 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1518 u95 95),(R u113 Z2928 113),Z4807⟩,⟨⟨(R Z665 u78 78),(R (R (R Z7323 u16 16) u30 30) u80 80),(R Z665 u78 78),(R Z665 u78 78)⟩,Z2038,Z3458,(R Z5007 u112 112)⟩,⟨⟨Z1037,(R Z7648 u28 28),Z1037,Z1037⟩,(R u43 Z2249 43),Z3976,Z5209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5217 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z7656 u30 30),Z1076,Z1076⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z4044 u126 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z5501 u112 112) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u91 Z1283 91),(R u113 Z2605 113),(R Z4519 u100 100)⟩,⟨⟨(R u65 Z449 65),(R (R Z6926 u16 16) u80 80),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1570 u78 78) u126 126),(R u60 Z2949 60),Z4830⟩,⟨⟨(R Z696 u30 30),(R (R Z7330 u16 16) u80 80),(R Z696 u30 30),(R Z696 u30 30)⟩,(R Z2048 u111 111),Z3498,Z5030⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5290 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R Z7761 u28 28),Z1111,Z1111⟩,Z2329,(R Z4104 u112 112)⟩,⟨⟨Z270,(R Z5638 u112 112),Z270,Z270⟩,Z1342,(R u113 Z2708 113),Z4624⟩,⟨⟨Z500,Z6978,Z500,Z500⟩,Z1775,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z4896 u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u56 Z2069 56),Z3641,(R Z5073 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5350 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z1151 23),(R Z2457 u16 16),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R u23 Z317 23),(R Z5796 u100 100),(R u23 Z317 23),(R u23 Z317 23)⟩,(R (R u91 Z1410 91) u123 123),Z2770,Z4745⟩,⟨⟨(R u107 Z551 107),(R (R Z7183 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u109 Z1918 109),(R u128 (R u127 Z3239 127) 128),(R Z4932 u112 112)⟩,⟨⟨(R Z960 u27 27),(R Z7414 u30 30),(R Z960 u27 27),(R Z960 u27 27)⟩,Z2178,Z3758,(R Z5121 u78 78)⟩⟩,⟨⟨⟨Z166,(R Z5441 u126 126),Z166,Z166⟩,(R u23 Z1202 23),(R u113 Z2519 113),(R Z4352 u112 112)⟩,⟨⟨(R Z378 u16 16),Z6726,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1489 u30 30),(R u56 Z2847 56),Z4778⟩,⟨⟨(R Z616 u80 80),(R (R Z7302 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1991,Z3412,Z4980⟩,⟨⟨Z1017,(R Z7568 u28 28),Z1017,Z1017⟩,(R u107 Z2230 107),Z3861,(R (R Z5178 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5239,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),Z7673,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u45 Z2309 45),Z4064⟩,⟨⟨(R u65 Z231 65),Z5602,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u91 Z1296 91),Z2628,Z4531⟩,⟨⟨Z466,Z6934,Z466,Z466⟩,(R u128 (R u96 Z1666 96) 128),(R u60 Z2962 60),(R Z4850 u100 100)⟩,⟨⟨(R Z748 u16 16),(R (R Z7336 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2054,Z3553,(R Z5040 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z7782 u30 30),Z1128,Z1128⟩,(R u45 Z2333 45),(R Z4132 u78 78)⟩,⟨⟨Z286,(R Z5718 u100 100),Z286,Z286⟩,Z1347,(R u113 Z2718 113),Z4652⟩,⟨⟨(R Z507 u78 78),(R Z7005 u30 30),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u43 Z1792 43),Z3105,(R Z4908 u78 78)⟩,⟨⟨Z894,(R (R (R Z7365 u16 16) u30 30) u80 80),Z894,Z894⟩,(R (R (R Z2101 u100 100) u112 112) u120 120),Z3672,(R Z5082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5382 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1156 23),(R u49 Z2505 49),Z4256⟩,⟨⟨Z331,(R Z5823 u112 112),Z331,Z331⟩,(R u91 Z1441 91),(R (R Z2784 u120 120) u126 126),(R Z4752 u78 78)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z7239 u30 30),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1953,Z3322,(R Z4943 u100 100)⟩,⟨⟨(R Z985 u87 87),Z7429,(R Z985 u87 87),(R Z985 u87 87)⟩,Z2204,Z3762,(R Z5140 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z5459 u112 112),Z178,Z178⟩,Z1213,(R u113 Z2549 113),Z4428⟩,⟨⟨Z386,(R (R Z6766 u16 16) u80 80),Z386,Z386⟩,Z1498,(R u56 Z2859 56),Z4788⟩,⟨⟨(R u45 Z628 45),(R (R Z7308 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1995,Z3434,Z4985⟩,⟨⟨Z1022,(R Z7600 u30 30),Z1022,Z1022⟩,Z2242,Z3874,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5259 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R (R Z7736 u28 28) u30 30),Z1096,Z1096⟩,(R u109 Z2315 109),Z4078⟩,⟨⟨(R u65 Z239 65),(R Z5619 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1316,(R u60 (R u56 Z2646 56) 60),(R Z4546 u126 126)⟩,⟨⟨Z475,Z6954,Z475,Z475⟩,(R u49 (R u1 Z1697 1) 49),(R (R Z2994 u124 124) u126 126),(R Z4857 u126 126)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z7340 u16 16) u80 80),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R u56 Z2061 56),Z3591,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5320,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1141,(R Z7788 u30 30),Z1141,Z1141⟩,(R u45 Z2338 45),(R Z4148 u78 78)⟩,⟨⟨(R Z295 u78 78),(R Z5727 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1354,(R u113 Z2726 113),(R Z4676 u112 112)⟩,⟨⟨Z512,(R (R (R Z7058 u16 16) u28 28) u80 80),Z512,Z512⟩,Z1853,(R u127 (R u109 Z3147 109) 127),(R (R Z4916 u78 78) u112 112)⟩,⟨⟨Z923,(R (R (R Z7373 u16 16) u80 80) u95 95),Z923,Z923⟩,(R u109 (R u107 Z2129 107) 109),Z3708,(R Z5091 u78 78)⟩⟩,⟨⟨⟨Z146,(R Z5403 u112 112),Z146,Z146⟩,(R u23 Z1160 23),(R u113 Z2509 113),Z4292⟩,⟨⟨(R Z349 u87 87),(R (R Z5855 u112 112) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u91 Z1447 91),(R u56 (R u23 Z2797 23) 56),(R (R Z4759 u78 78) u100 100)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z7270 u95 95),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1967,Z3328,Z4953⟩,⟨⟨Z999,(R (R Z7444 u28 28) u30 30),Z999,Z999⟩,(R u43 Z2213 43),Z3773,(R (R Z5158 u78 78) u100 100)⟩⟩,⟨⟨⟨Z188,(R (R Z5479 u100 100) u126 126),Z188,Z188⟩,(R u96 Z1238 96),(R u113 Z2553 113),Z4446⟩,⟨⟨(R Z400 u80 80),(R (R Z6773 u16 16) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1514 u95 95),(R (R u56 Z2865 56) u64 64),Z4802⟩,⟨⟨(R u109 Z660 109),(R (R Z7320 u16 16) u80 80),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2021,Z3454,Z5004⟩,⟨⟨Z1028,(R (R Z7644 u28 28) u95 95),Z1028,Z1028⟩,(R u43 Z2246 43),Z3878,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5266 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z7744 u28 28) u95 95),Z1102,Z1102⟩,(R u109 Z2325 109),Z4092⟩,⟨⟨Z258,Z5626,Z258,Z258⟩,Z1338,(R (R Z2676 u120 120) u124 124),(R Z4596 u100 100)⟩,⟨⟨Z488,Z6967,Z488,Z488⟩,Z1731,(R u60 (R u43 Z3002 43) 60),(R Z4878 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z7354 u16 16) u28 28) u80 80) u95 95),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u56 Z2065 56),Z3620,(R (R Z5064 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5341,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1145,(R u45 (R u43 Z2383 43) 45),(R Z4168 u78 78)⟩,⟨⟨Z300,(R Z5738 u112 112),Z300,Z300⟩,Z1359,(R u56 Z2748 56),Z4734⟩,⟨⟨(R u43 Z530 43),(R Z7108 u28 28),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1863,(R (R Z3180 u30 30) u64 64),Z4924⟩,⟨⟨Z932,(R (R Z7389 u16 16) u80 80),Z932,Z932⟩,Z2155,Z3733,(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨Z160,(R Z5434 u100 100),Z160,Z160⟩,(R u23 Z1166 23),(R u113 Z2515 113),Z4340⟩,⟨⟨Z353,Z6487,Z353,Z353⟩,(R u96 Z1456 96),(R u56 Z2841 56),Z4771⟩,⟨⟨(R Z612 u80 80),(R (R (R Z7297 u16 16) u28 28) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1985,Z3392,Z4959⟩,⟨⟨Z1008,(R Z7457 u30 30),Z1008,Z1008⟩,(R u43 Z2223 43),Z3830,(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z5489 u112 112),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1254,(R u113 Z2557 113),(R Z4461 u126 126)⟩,⟨⟨(R u1 Z414 1),(R (R Z6920 u16 16) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1546 96),(R u113 Z2937 113),(R Z4808 u112 112)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z7324 u16 16) u80 80) u95 95),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z2041,Z3460,(R Z5010 u126 126)⟩,⟨⟨Z1041,(R Z7649 u28 28),Z1041,Z1041⟩,(R u60 (R u43 Z2250 43) 60),(R Z3980 u78 78),Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5220 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R Z7662 u95 95),Z1077,Z1077⟩,(R u45 Z2299 45),(R Z4052 u78 78)⟩,⟨⟨(R u65 Z225 65),(R Z5599 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u91 Z1284 91),(R u113 Z2613 113),Z4528⟩,⟨⟨Z455,(R (R Z6927 u16 16) u80 80),Z455,Z455⟩,(R u23 Z1586 23),(R u60 Z2957 60),Z4832⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z2049,Z3510,(R Z5031 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5298 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z7764 u28 28),Z1114,Z1114⟩,(R u45 Z2330 45),(R Z4116 u126 126)⟩,⟨⟨Z276,(R Z5641 u126 126),Z276,Z276⟩,Z1343,(R u113 Z2712 113),Z4628⟩,⟨⟨Z501,(R (R Z6992 u28 28) u30 30),Z501,Z501⟩,(R Z1780 u100 100),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z4904 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u95 95),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2079,Z3654,(R Z5075 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5367,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1152 23),(R (R Z2458 u16 16) u64 64),Z4202⟩,⟨⟨(R u23 Z320 23),(R (R Z5802 u100 100) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R (R u91 Z1411 91) u95 95) u123 123),Z2779,(R Z4746 u112 112)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z7186 u16 16) u80 80),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R u109 Z1925 109),(R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127),(R Z4935 u126 126)⟩,⟨⟨(R u91 Z970 91),Z7419,(R u91 Z970 91),(R u91 Z970 91)⟩,Z2201,Z3759,(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨Z167,(R Z5455 u100 100),Z167,Z167⟩,(R u56 (R u23 Z1205 23) 56),(R u113 Z2521 113),(R Z4362 u126 126)⟩,⟨⟨(R Z379 u16 16),(R (R Z6732 u16 16) u80 80),(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1490 u30 30),(R u56 Z2852 56),(R Z4782 u126 126)⟩,⟨⟨(R Z617 u80 80),(R (R Z7303 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1992,Z3418,(R Z4982 u100 100)⟩,⟨⟨Z1018,(R Z7569 u30 30),Z1018,Z1018⟩,(R u107 Z2234 107),Z3863,(R (R Z5181 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5241,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,Z7683,Z1093,Z1093⟩,(R u45 Z2310 45),Z4069⟩,⟨⟨(R u65 Z232 65),(R Z5603 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1305,(R u60 (R u56 Z2633 56) 60),Z4532⟩,⟨⟨Z470,(R Z6937 u30 30),Z470,Z470⟩,(R u128 (R u96 Z1669 96) 128),Z2965,Z4851⟩,⟨⟨(R Z749 u16 16),(R (R Z7337 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u56 Z2055 56),Z3560,(R Z5042 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,(R Z7783 u30 30),Z1131,Z1131⟩,(R u45 Z2335 45),(R Z4140 u78 78)⟩,⟨⟨Z289,(R Z5719 u100 100),Z289,Z289⟩,Z1350,(R u113 Z2719 113),(R Z4656 u112 112)⟩,⟨⟨(R Z508 u78 78),(R (R Z7053 u16 16) u80 80),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u107 Z1827 107),(R u45 Z3115 45),(R Z4910 u78 78)⟩,⟨⟨Z920,(R (R (R Z7366 u16 16) u30 30) u80 80),Z920,Z920⟩,(R u45 (R u43 Z2103 43) 45),Z3675,(R (R Z5083 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5384 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1157 23),(R u113 Z2506 113),(R Z4280 u100 100)⟩,⟨⟨Z333,(R Z5826 u126 126),Z333,Z333⟩,(R u91 Z1442 91),(R (R Z2786 u120 120) u126 126),(R Z4753 u78 78)⟩,⟨⟨Z565,(R (R Z7248 u28 28) u30 30),Z565,Z565⟩,Z1962,Z3325,Z4946⟩,⟨⟨Z989,Z7430,Z989,Z989⟩,Z2205,Z3763,(R Z5142 u78 78)⟩⟩,⟨⟨⟨Z179,(R Z5462 u126 126),Z179,Z179⟩,(R u56 Z1214 56),(R u113 Z2550 113),Z4440⟩,⟨⟨Z391,(R (R Z6767 u16 16) u80 80),Z391,Z391⟩,Z1500,(R (R u56 Z2861 56) u64 64),Z4793⟩,⟨⟨(R u45 Z634 45),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2017,Z3437,(R Z4986 u112 112)⟩,⟨⟨Z1025,(R Z7601 u30 30),Z1025,Z1025⟩,(R u43 Z2243 43),Z3875,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R (R Z7737 u28 28) u30 30),Z1098,Z1098⟩,(R u109 Z2316 109),Z4080⟩,⟨⟨Z244,(R (R Z5620 u100 100) u112 112),Z244,Z244⟩,Z1317,(R u56 Z2647 56),(R Z4547 u126 126)⟩,⟨⟨Z477,Z6959,Z477,Z477⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z2995 u124 124) u126 126),(R Z4868 u100 100)⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z7341 u16 16) u80 80),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,Z2062,Z3595,(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,(R Z7791 u30 30),Z1142,Z1142⟩,(R u45 Z2339 45),(R (R Z4156 u78 78) u100 100)⟩,⟨⟨(R Z297 u78 78),(R Z5730 u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1355,Z2734,(R Z4688 u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z7060 u16 16) u80 80) u95 95),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1858,(R u109 Z3150 109),(R (R Z4919 u78 78) u126 126)⟩,⟨⟨Z924,(R (R (R Z7374 u16 16) u80 80) u95 95),Z924,Z924⟩,(R u109 (R u107 Z2139 107) 109),Z3710,(R (R Z5093 u78 78) u100 100)⟩⟩,⟨⟨⟨Z152,(R Z5406 u126 126),Z152,Z152⟩,(R u23 Z1162 23),(R u113 Z2511 113),(R Z4308 u126 126)⟩,⟨⟨(R Z350 u87 87),(R (R Z6265 u16 16) u80 80),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u96 Z1450 96),(R u127 Z2827 127),(R Z4762 u78 78)⟩,⟨⟨(R Z589 u28 28),(R (R Z7293 u16 16) u80 80),(R Z589 u28 28),(R Z589 u28 28)⟩,Z1969,Z3351,Z4955⟩,⟨⟨Z1001,(R Z7448 u28 28),Z1001,Z1001⟩,(R u43 Z2214 43),Z3774,(R (R Z5159 u78 78) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5482,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u96 Z1241 96),(R u113 Z2554 113),Z4447⟩,⟨⟨(R Z403 u80 80),(R (R Z6774 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1515 u95 95),(R (R u56 Z2866 56) u64 64),(R Z4804 u100 100)⟩,⟨⟨(R u109 Z663 109),(R (R Z7321 u16 16) u80 80),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2032,Z3455,Z5005⟩,⟨⟨Z1030,(R Z7646 u28 28),Z1030,Z1030⟩,(R u43 Z2247 43),Z3879,(R Z5203 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5278 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z7745 u28 28) u95 95),Z1105,Z1105⟩,(R u109 Z2326 109),Z4096⟩,⟨⟨Z261,(R Z5630 u126 126),Z261,Z261⟩,Z1339,(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4600 u100 100)⟩,⟨⟨Z489,(R Z6972 u28 28),Z489,Z489⟩,Z1742,(R u60 (R u43 Z3007 43) 60),(R Z4881 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u56 Z2066 56),Z3632,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5343 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1147,(R u45 (R u43 Z2393 43) 45),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R u23 Z308 23),(R Z5741 u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u91 Z1388 91),(R u56 Z2749 56),Z4736⟩,⟨⟨(R u107 Z542 107),Z7116,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1890,(R (R Z3181 u30 30) u64 64),Z4926⟩,⟨⟨Z933,(R (R Z7390 u16 16) u80 80),Z933,Z933⟩,Z2175,Z3735,(R (R Z5100 u78 78) u126 126)⟩⟩,⟨⟨⟨Z161,Z5435,Z161,Z161⟩,(R u23 Z1168 23),(R u113 Z2516 113),Z4344⟩,⟨⟨Z354,(R (R Z6715 u16 16) u80 80),Z354,Z354⟩,Z1466,(R u56 Z2843 56),Z4773⟩,⟨⟨(R Z613 u80 80),(R (R (R Z7298 u16 16) u30 30) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1988,Z3394,Z4960⟩,⟨⟨(R Z1011 u28 28),(R Z7459 u30 30),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u43 Z2224 43),Z3854,(R (R Z5167 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5492 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1276 u27 27),(R u113 Z2558 113),(R Z4463 u126 126)⟩,⟨⟨Z429,(R (R (R Z6922 u16 16) u28 28) u80 80),Z429,Z429⟩,(R u96 Z1547 96),(R Z2942 u123 123),(R Z4811 u126 126)⟩,⟨⟨(R Z693 u16 16),(R (R Z7325 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z2043 u111 111),Z3462,(R (R Z5024 u100 100) u112 112)⟩,⟨⟨Z1042,(R Z7650 u28 28),Z1042,Z1042⟩,(R u43 Z2251 43),Z4008,(R Z5213 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1089 u87 87),(R Z7663 u95 95),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u45 Z2300 45),Z4061⟩,⟨⟨(R u65 Z226 65),Z5600,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1292 91),(R u113 Z2614 113),Z4529⟩,⟨⟨Z459,(R (R Z6928 u16 16) u80 80),Z459,Z459⟩,(R u96 Z1662 96),(R u60 Z2958 60),(R Z4833 u112 112)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7334 u16 16) u30 30) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2051,Z3521,(R Z5034 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5301 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1122,(R (R Z7771 u30 30) u95 95),Z1122,Z1122⟩,(R u45 Z2331 45),(R Z4128 u78 78)⟩,⟨⟨Z277,(R (R Z5645 u112 112) u126 126),Z277,Z277⟩,Z1344,(R u113 Z2713 113),(R Z4632 u112 112)⟩,⟨⟨Z505,(R Z6997 u28 28),Z505,Z505⟩,(R Z1781 u100 100),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z4905 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2099 u112 112) u120 120),Z3658,(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5368 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z1153 23),(R (R Z2459 u16 16) u64 64),Z4212⟩,⟨⟨Z328,(R (R Z5805 u100 100) u126 126),Z328,Z328⟩,(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R Z2781 u120 120) u126 126),(R Z4749 u126 126)⟩,⟨⟨(R u107 Z556 107),(R Z7193 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1939,Z3317,Z4937⟩,⟨⟨(R u91 Z971 91),Z7421,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2202,Z3760,(R (R Z5125 u78 78) u126 126)⟩⟩,⟨⟨⟨Z173,Z5456,Z173,Z173⟩,(R u56 (R u23 Z1208 23) 56),(R u49 Z2523 49),(R Z4364 u126 126)⟩,⟨⟨Z380,(R (R Z6764 u16 16) u80 80),Z380,Z380⟩,(R Z1491 u30 30),(R u56 Z2853 56),Z4784⟩,⟨⟨Z618,(R (R Z7305 u16 16) u80 80),Z618,Z618⟩,Z1993,Z3432,Z4983⟩,⟨⟨Z1019,Z7574,Z1019,Z1019⟩,(R u107 Z2239 107),Z3866,(R (R (R Z5185 u78 78) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5242 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1094 u87 87),(R Z7703 u30 30),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u45 Z2311 45),Z4070⟩,⟨⟨(R u65 Z233 65),(R Z5606 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1307,(R u60 (R u56 Z2639 56) 60),(R Z4536 u112 112)⟩,⟨⟨Z471,Z6942,Z471,Z471⟩,(R u96 (R (R Z1672 u80 80) u95 95) 96),Z2992,Z4853⟩,⟨⟨Z750,(R (R Z7338 u16 16) u80 80),Z750,Z750⟩,(R u56 Z2057 56),Z3566,(R Z5045 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5318 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R Z7784 u30 30),Z1138,Z1138⟩,(R u45 Z2336 45),(R Z4145 u78 78)⟩,⟨⟨Z292,(R (R Z5723 u100 100) u126 126),Z292,Z292⟩,Z1351,(R u113 Z2720 113),(R Z4668 u126 126)⟩,⟨⟨(R Z510 u78 78),(R (R Z7055 u16 16) u80 80),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u107 Z1828 107),(R u127 (R u109 Z3143 109) 127),(R (R Z4912 u78 78) u100 100)⟩,⟨⟨Z921,(R (R (R Z7368 u16 16) u30 30) u80 80),Z921,Z921⟩,(R u45 (R u43 Z2113 43) 45),Z3680,(R (R Z5086 u78 78) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z5385 u100 100) u112 112),Z139,Z139⟩,(R u23 Z1158 23),(R u113 Z2507 113),Z4284⟩,⟨⟨Z335,(R (R Z5830 u112 112) u126 126),Z335,Z335⟩,(R u96 (R u91 Z1444 91) 96),Z2787,(R Z4755 u78 78)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z7255 u28 28),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1964,Z3326,(R Z4947 u112 112)⟩,⟨⟨Z995,Z7432,Z995,Z995⟩,Z2206,Z3764,(R (R Z5143 u78 78) u112 112)⟩⟩,⟨⟨⟨Z181,(R Z5473 u100 100),Z181,Z181⟩,(R u56 Z1217 56),(R u113 Z2551 113),Z4444⟩,⟨⟨Z392,(R (R (R Z6769 u16 16) u28 28) u80 80),Z392,Z392⟩,Z1501,(R (R u56 Z2862 56) u64 64),(R Z4797 u126 126)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2018,Z3451,(R Z4989 u126 126)⟩,⟨⟨Z1026,Z7628,Z1026,Z1026⟩,(R u43 Z2244 43),Z3876,(R Z5199 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5262,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,(R (R Z7739 u28 28) u30 30),Z1099,Z1099⟩,(R u109 Z2317 109),Z4089⟩,⟨⟨Z247,(R (R Z5623 u100 100) u126 126),Z247,Z247⟩,Z1327,(R u60 Z2648 60),(R Z4548 u126 126)⟩,⟨⟨Z478,(R Z6961 u28 28),Z478,Z478⟩,(R u113 (R u65 Z1720 65) 113),(R Z2996 u124 124),(R (R Z4871 u100 100) u112 112)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,(R u56 Z2063 56),Z3596,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5322 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,(R Z7810 u95 95),Z1143,Z1143⟩,(R u109 Z2360 109),(R Z4164 u78 78)⟩,⟨⟨(R Z298 u78 78),Z5732,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1356,(R u56 Z2736 56),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R u43 Z521 43),(R (R Z7063 u16 16) u80 80),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1859,(R u109 Z3151 109),Z4921⟩,⟨⟨Z930,(R (R Z7383 u16 16) u80 80),Z930,Z930⟩,(R u109 (R u107 Z2140 107) 109),Z3713,(R Z5094 u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5410 u112 112) u126 126),Z158,Z158⟩,(R u23 Z1163 23),(R u113 Z2512 113),Z4326⟩,⟨⟨(R Z351 u87 87),(R (R Z6277 u16 16) u80 80),(R Z351 u87 87),(R Z351 u87 87)⟩,(R u96 Z1451 96),(R u127 Z2830 127),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z7294 u16 16) u80 80),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1979,Z3359,(R Z4957 u100 100)⟩,⟨⟨Z1002,(R Z7451 u28 28),Z1002,Z1002⟩,(R u43 Z2216 43),Z3828,(R (R (R Z5160 u78 78) u100 100) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5483 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u96 Z1244 96),(R u113 Z2555 113),Z4448⟩,⟨⟨(R Z404 u80 80),(R (R Z6917 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1516 u95 95),(R u49 Z2902 49),Z4805⟩,⟨⟨(R u109 Z664 109),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2034,Z3456,Z5006⟩,⟨⟨Z1036,(R Z7647 u28 28),Z1036,Z1036⟩,(R u60 (R u43 Z2248 43) 60),Z3881,(R Z5206 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5283 u100 100) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z7746 u28 28) u95 95),Z1107,Z1107⟩,(R u109 Z2327 109),Z4098⟩,⟨⟨Z262,Z5632,Z262,Z262⟩,Z1340,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z4604 u100 100) u112 112)⟩,⟨⟨Z495,(R Z6973 u30 30),Z495,Z495⟩,Z1754,(R u60 Z3054 60),(R Z4889 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2067,Z3635,(R (R Z5068 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5346,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u23 Z1149 23),(R u45 (R u43 Z2395 43) 45),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z309,(R (R Z5745 u112 112) u126 126),Z309,Z309⟩,(R (R (R u91 Z1408 91) u95 95) u123 123),(R u56 Z2750 56),Z4738⟩,⟨⟨(R u107 Z545 107),(R (R Z7175 u16 16) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u45 Z1892 45),(R (R Z3182 u30 30) u64 64),Z4929⟩,⟨⟨Z934,(R (R Z7392 u16 16) u80 80),Z934,Z934⟩,Z2176,Z3739,(R Z5116 u78 78)⟩⟩,⟨⟨⟨Z164,Z5437,Z164,Z164⟩,(R u23 Z1171 23),(R u113 Z2517 113),Z4348⟩,⟨⟨Z365,Z6717,Z365,Z365⟩,(R Z1487 u30 30),(R u56 Z2844 56),(R Z4775 u100 100)⟩,⟨⟨(R Z614 u80 80),(R (R (R Z7299 u16 16) u80 80) u95 95),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1989,Z3399,(R Z4961 u112 112)⟩,⟨⟨(R Z1014 u28 28),Z7484,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u107 Z2226 107),Z3859,(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5494 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1278 u27 27),(R u49 Z2579 49),(R Z4464 u126 126)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1550,Z2946,Z4827⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7327 u16 16) u80 80),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R Z2044 u111 111),Z3464,(R (R Z5027 u100 100) u126 126)⟩,⟨⟨(R u23 Z1044 23),(R (R Z7652 u30 30) u95 95),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u60 (R u43 Z2252 43) 60),Z4026,Z5214⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19255 ok19255)
