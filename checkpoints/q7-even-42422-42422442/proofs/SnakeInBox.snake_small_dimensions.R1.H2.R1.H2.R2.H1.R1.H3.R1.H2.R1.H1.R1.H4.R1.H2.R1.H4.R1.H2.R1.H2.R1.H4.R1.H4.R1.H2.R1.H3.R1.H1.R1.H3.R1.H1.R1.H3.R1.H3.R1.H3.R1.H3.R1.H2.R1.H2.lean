import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s14104 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 130857453863016) (lf 1106053) (lf 1106053)) (lf 35737416605713) (lf 17114783975) (lf 1144019866924613660)) (node (node (lf 774698310208405636) (lf 1153025969620500522) (lf 774698310208405636) (lf 774698310208405636)) (lf 141300197744817) (lf 3440961) (lf 900825484228100160)) (node (lf 972861642219094152) (lf 114912858284177) (lf 139651063988252) (lf 6272631652368769122316)) (node (lf 128104447385737) (lf 15906676933) (lf 711652306021744664) (lf 140750106034196))) (node (node (node (lf 2483101701) (lf 828759099465662500) (lf 2483101701) (lf 2483101701)) (lf 1466419) (lf 1720444884832075870) (lf 756691603917439006)) (node (node (lf 26939175854093) (lf 1071960077219250224) (lf 26939175854093) (lf 26939175854093)) (lf 1026930679425286276) (lf 3375457) (lf 846753704886501384)) (node (lf 10671538318) (lf 1630359) (lf 927848738507571264) (lf 103366442188812)) (node (lf 24741897609229) (lf 860263) (lf 83568521281560) (lf 129753513033766))) (node (node (node (lf 2617368583) (lf 1044938478649671716) (lf 2617368583) (lf 2617368583)) (lf 12886417560) (lf 3408153) (lf 86867861733406)) (node (node (lf 114910844559501) (lf 1062952878098710578) (lf 114910844559501) (lf 114910844559501)) (lf 8560226109437932765320) (lf 3449251) (lf 846766899026231304)) (node (lf 95119098552453) (lf 778319) (lf 711647907975233552) (lf 12349194254)) (node (lf 103915728511141) (lf 1941613) (lf 900806791724777500) (lf 114361021104176))) (node (node (node (lf 7379454313395251101828) (lf 828759099868315690) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8523341855) (lf 3162407) (lf 864785692898099244)) (node (node (lf 10201768068) (lf 1044942878306795588) (lf 10201768068) (lf 10201768068)) (lf 130855844044942) (lf 107212048171024) (lf 7010402336126691033100)) (node (lf 57727112241161) (lf 1990891) (lf 864770297587728400) (lf 17181081620)) (node (lf 16040468647) (lf 7449944145) (lf 927836086473162780) (lf 16376070260)))) (node (node (node (node (lf 1597573) (lf 17181818990) (lf 1597573) (lf 1597573)) (lf 3288670225) (lf 25233784920) (lf 113254932774940)) (node (node (lf 1171471) (lf 828760199782613040) (lf 1171471) (lf 1171471)) (lf 141300197695665) (lf 3178821) (lf 105559559340096)) (node (lf 2080612379) (lf 14027391120) (lf 107212987596830) (lf 8707601870102859120652)) (node (lf 6789194545579406164104) (lf 15369543845) (lf 864774695634042904) (lf 12349374500))) (node (node (node (lf 9463472261) (lf 9002803831672416895012) (lf 9463472261) (lf 9463472261)) (lf 16241811618) (lf 140754603131070) (lf 864777994169122846)) (node (node (lf 44533509398543) (lf 8781505959779352690736) (lf 44533509398543) (lf 44533509398543)) (lf 15503794375) (lf 3490145) (lf 7010402333927667777544)) (node (lf 104464276177038) (lf 729173) (lf 107215269396544) (lf 882808890453426188)) (node (lf 59926672416805) (lf 7047028777) (lf 7600923333064909127704) (lf 97867943788586))) (node (node (node (lf 13356032135) (lf 9003074047650059616292) (lf 13356032135) (lf 13356032135)) (lf 1414197357364789274) (lf 3375389) (lf 774711501327269928)) (node (node (lf 936845489248256136) (lf 107764757495876) (lf 936845489248256136) (lf 936845489248256136)) (lf 5302231115) (lf 3187075) (lf 8560036922513145774088)) (node (lf 8412490009117514285188) (lf 193520556818520) (lf 864770297587531792) (lf 846766899428884494)) (node (lf 6936768500368374268044) (lf 15906726061) (lf 1144001175226662940) (lf 17181311024))) (node (node (node (lf 11476770955) (lf 1153018273038991402) (lf 11476770955) (lf 11476770955)) (lf 140200686117023) (lf 3195179) (lf 927847081589604404)) (node (node (lf 253975) (lf 140751448539216) (lf 253975) (lf 253975)) (lf 5436465229) (lf 107212987154460) (lf 90169349013516)) (node (lf 57727649128457) (lf 1597603) (lf 7379562399781945344016) (lf 846766899831537684)) (node (lf 16040419495) (lf 7315529777) (lf 105557411659804) (lf 13960183888)))) (node (node (node (node (lf 1204363) (lf 846768000416923684) (lf 1204363) (lf 1204363)) (lf 11879686289) (lf 2105581) (lf 113256140750876)) (node (node (lf 10671497359) (lf 1044936280431722544) (lf 10671497359) (lf 10671497359)) (lf 565315) (lf 3359055) (lf 1144019866924777536)) (node (lf 156132597514260) (lf 12544308436063486623764) (lf 1144021519279570988) (lf 846770197829599244)) (node (lf 1400875) (lf 6912794663) (lf 83569326391320) (lf 127554355527716))) (node (node (node (lf 11074117765) (lf 1153019372147982372) (lf 11074117765) (lf 11074117765)) (lf 64324987412517) (lf 17249059008) (lf 7379562407478526738462)) (node (node (lf 44533509398537) (lf 1153051258790969392) (lf 44533509398537) (lf 44533509398537)) (lf 57729259970569) (lf 3408241) (lf 96766150443016)) (node (lf 1351843) (lf 729161) (lf 113262784675918) (lf 1071960074803331084)) (node (lf 103915728511147) (lf 1049465172316979368) (lf 1143997876692156440) (lf 127554758180906))) (node (node (node (lf 79791760605864921497911300) (lf 828759099599880230) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1564735) (lf 3359007) (lf 1144006672784982056)) (node (node (lf 1220629) (lf 1062953978012991550) (lf 1220629) (lf 1220629)) (lf 12248998395249496195084) (lf 3383707) (lf 1153018270757289992)) (node (lf 10847144904496058220550) (lf 1925349) (lf 79171279880208) (lf 7010555459613533536270)) (node (lf 8707709974640019669132) (lf 8523735119) (lf 900812289282998300) (lf 17181327410))) (node (node (node (lf 42333143965709) (lf 1062950678538584106) (lf 42333143965709) (lf 42333143965709)) (lf 175926223028272) (lf 3359031) (lf 109957605818420)) (node (node (lf 10671546515) (lf 8707908142365311565886) (lf 10671546515) (lf 10671546515)) (lf 5436448841) (lf 13086851100) (lf 12349177868)) (node (lf 101716705222823) (lf 7315693637) (lf 9371810759746200797200) (lf 846770198366470164)) (node (lf 12819161231) (lf 16443662515) (lf 5637570588) (lf 16376103028)))) (node (node (node (node (lf 1597587) (lf 846770199440212004) (lf 1597587) (lf 1597587)) (lf 97318390276241) (lf 2007229) (lf 139646433230876)) (node (node (lf 10671480967) (lf 855787295105073200) (lf 10671480967) (lf 10671480967)) (lf 46734412161093) (lf 3539285) (lf 139646433132620)) (node (lf 1302559) (lf 1777863) (lf 13087014964) (lf 7010555458514021908492)) (node (lf 1417261) (lf 15638257831) (lf 711652310450946072) (lf 93469628776486))) (node (node (node (lf 13221798021) (lf 1098979475154960420) (lf 13221798021) (lf 13221798021)) (lf 170428463464470) (lf 3293449) (lf 9371810767442782191646)) (node (node (lf 97316511015049) (lf 1062950679075455026) (lf 97316511015049) (lf 97316511015049)) (lf 114912455598217) (lf 3252619) (lf 127552476479496)) (node (lf 1351717) (lf 614427) (lf 139651063988320) (lf 1153035863212032012)) (node (lf 130303739125925) (lf 7449960491) (lf 756691601501437980) (lf 12349472816))) (node (node (node (lf 92919001391241) (lf 1044936279760633894) (lf 92919001391241) (lf 92919001391241)) (lf 4362592287) (lf 3522847) (lf 92365419872296)) (node (node (lf 46732801187861) (lf 1062953978281427006) (lf 46732801187861) (lf 46732801187861)) (lf 100949364644900102929465414) (lf 3506559) (lf 1044938476770623496)) (node (lf 22542605918217) (lf 1925351) (lf 7084261372214724771856) (lf 1044938477173276686)) (node (lf 11879669903) (lf 1144045712696983758) (lf 1144006672784883740) (lf 13960151120))) (node (node (node (lf 95117487743115) (lf 1044938479052324906) (lf 95117487743115) (lf 95117487743115)) (lf 106115691421873) (lf 3522871) (lf 6443139124)) (node (node (lf 101715094462613) (lf 1153051259730493502) (lf 101715094462613) (lf 101715094462613)) (lf 5436448785) (lf 6442737692) (lf 127552744914956)) (node (lf 97318121808009) (lf 15906709733) (lf 927820694518611984) (lf 828760197903564820)) (node (lf 1071961176731369638) (lf 7852433461) (lf 105558217064476) (lf 17181474884))))) (node (node (node (node (node (lf 1138821) (lf 17181769832) (lf 1138821) (lf 1138821)) (lf 4362477613) (lf 139654554599654) (lf 109956263641116)) (node (node (lf 94567664820362) (lf 9003074050948594499626) (lf 94567664820362) (lf 94567664820362)) (lf 106115557171377) (lf 3506497) (lf 900825485033406528)) (node (lf 972878684850667668) (lf 14027440328) (lf 89620801290270) (lf 6493992581253686394892)) (node (lf 101716705222793) (lf 15906676901) (lf 756688302966538264) (lf 91270471270436))) (node (node (node (lf 4630585349) (lf 846773497975144484) (lf 4630585349) (lf 4630585349)) (lf 434227) (lf 1720444884831944766) (lf 756691604454309918)) (node (node (lf 44531361898509) (lf 140750106263600) (lf 44531361898509) (lf 44531361898509)) (lf 125357547602052) (lf 3408225) (lf 7010393326728413020168)) (node (lf 12751986838) (lf 2023575) (lf 105564055699520) (lf 1098979473544347660)) (node (lf 59926403964965) (lf 860261) (lf 83569326587928) (lf 130853024677926))) (node (node (node (lf 4765048839) (lf 1062952877159186468) (lf 4765048839) (lf 4765048839)) (lf 12416516248) (lf 3424537) (lf 1144001175227105310)) (node (node (lf 114910844559497) (lf 140750106279986) (lf 114910844559497) (lf 114910844559497)) (lf 8560262138234951729288) (lf 3473785) (lf 8560027915313891016712)) (node (lf 125905692598437) (lf 1040479) (lf 756683904920027152) (lf 12617629710)) (node (lf 103915728511117) (lf 7315742797) (lf 86866519113756) (lf 127555160834096))) (node (node (node (lf 2885787659) (lf 846773498377797674) (lf 2885787659) (lf 2885787659)) (lf 8523341855) (lf 3211559) (lf 1144008871808598060)) (node (node (lf 1237015) (lf 1044949475376562256) (lf 1237015) (lf 1237015)) (lf 130855776862350) (lf 1144021517400522768) (lf 1152999579327774732)) (node (lf 26940786647049) (lf 1925315) (lf 79170474770448) (lf 6272631656766815633428)) (node (lf 12819243151) (lf 7449944113) (lf 94563637493788) (lf 2097336)))) (node (node (node (node (lf 1138823) (lf 17181868148) (lf 1138823) (lf 1138823)) (lf 4362477585) (lf 1040507) (lf 5637767196)) (node (node (lf 9961376916589078724614) (lf 1153019372953288752) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 869299194305118384) (lf 3195205) (lf 927847081992372288)) (node (lf 237595) (lf 696403) (lf 107212987695134) (lf 1153011673955860492)) (node (lf 8560118009301034123428) (lf 7449944167) (lf 83567984214040) (lf 12617809956))) (node (node (node (lf 11074084997) (lf 1153018272636338212) (lf 11074084997) (lf 11074084997)) (lf 133052920774802) (lf 140754603065534) (lf 86867056164894)) (node (node (lf 26939175837705) (lf 1153025970023153712) (lf 26939175837705) (lf 26939175837705)) (lf 1646665) (lf 3514795) (lf 1152999579059339272)) (node (lf 303139) (lf 5973385241) (lf 1144021520621748288) (lf 936852085981970444)) (node (lf 59926672416781) (lf 128108608430249) (lf 864774696976515096) (lf 12349423658))) (node (node (node (lf 1122313) (lf 1153051257985663012) (lf 1122313) (lf 1122313)) (lf 1414197357364723738) (lf 3391773) (lf 9371720700947792756776)) (node (node (lf 936845489248239752) (lf 127555966795880) (lf 936845489248239752) (lf 936845489248239752)) (lf 59928820162573) (lf 3219847) (lf 846770197561163784)) (node (lf 1026913085091496068) (lf 193520556818512) (lf 900799095143366672) (lf 846767998940528654)) (node (lf 8707709976289488486564) (lf 15906676909) (lf 774711497837576220) (lf 12349489202))) (node (node (node (lf 11476787339) (lf 846774597889441834) (lf 11476787339) (lf 11476787339)) (lf 17114325151) (lf 3244331) (lf 105558753935412)) (node (node (lf 10268893331) (lf 1062977068025610344) (lf 10268893331) (lf 10268893331)) (lf 44535523155985) (lf 10939170844) (lf 91268860657676)) (node (lf 97318121824421) (lf 8929278100447367282850) (lf 864770298393133072) (lf 8707601874500905631764)) (node (lf 12819193999) (lf 1657385143260479568) (lf 109955995041820) (lf 15570796648)))) (node (node (node (node (lf 1335435) (lf 8560036937906308562980) (lf 1335435) (lf 1335435)) (lf 12953460905) (lf 17248919741) (lf 1144027563506122780)) (node (node (lf 113810124972175) (lf 1062950678941237296) (lf 113810124972175) (lf 113810124972175)) (lf 1614019) (lf 3457359) (lf 1144019866924875840)) (node (lf 156132597514252) (lf 729159) (lf 105564055535668) (lf 8707628891700623392780)) (node (lf 10994736873683535806474) (lf 16040927463) (lf 711652307498156056) (lf 129753378816036))) (node (node (node (lf 13221601413) (lf 103366442385444) (lf 13221601413) (lf 13221601413)) (lf 64324987412501) (lf 3252619) (lf 864777994974527518)) (node (node (lf 79724190736521) (lf 1153052358302613552) (lf 79724190736521) (lf 79724190736521)) (lf 57729796874249) (lf 3457393) (lf 12349145096)) (node (lf 1368227) (lf 729113) (lf 1144027568137027662) (lf 1098981672567603212)) (node (lf 130304007577771) (lf 128108541313192) (lf 83569326850072) (lf 129753781469226))) (node (node (node (lf 84122371432583) (lf 846773498109362214) (lf 84122371432583) (lf 84122371432583)) (lf 532543) (lf 3408159) (lf 7379562412976084877352)) (node (node (lf 29139004497941) (lf 140753327554668) (lf 29139004497941) (lf 29139004497941)) (lf 12249124497688531386380) (lf 3408255) (lf 140749837500424)) (node (lf 1035920284480454790) (lf 1990885) (lf 1143993478645252112) (lf 1153018271159943182)) (node (lf 8707709976289488437388) (lf 17114718443) (lf 927833887449874460) (lf 1540280))) (node (node (node (lf 42334217707533) (lf 140749837778986) (lf 42334217707533) (lf 42334217707533)) (lf 175926223028272) (lf 3408183) (lf 6443073588)) (node (node (lf 1253401) (lf 8781695118660283990078) (lf 1253401) (lf 1253401)) (lf 44535388905489) (lf 113262784528412) (lf 12617613324)) (node (lf 128105521160359) (lf 7315693605) (lf 927820693310636048) (lf 8707628896098669903892)) (node (lf 16040583335) (lf 16577880243) (lf 6442876956) (lf 2097340)))) (node (node (node (node (lf 7158066364012550996100) (lf 8707628904894762926116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 106114751766673) (lf 1941693) (lf 6346436652957855711262)) (node (node (lf 13892837519) (lf 936852088397889584) (lf 13892837519) (lf 13892837519)) (lf 97926681079912863791333380) (lf 3359063) (lf 139646433230924)) (node (lf 10551960965571011592206) (lf 2023641) (lf 139648916504628) (lf 8707655913298387664908)) (node (lf 26941055131685) (lf 16577781927) (lf 774702704428941336) (lf 96768163708966))) (node (node (node (lf 7231862348606289805445) (lf 140749837729828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 170428463366166) (lf 3178765) (lf 927828389892030494)) (node (node (lf 114910844559503) (lf 1098979476094484530) (lf 114910844559503) (lf 114910844559503)) (lf 128107132035209) (lf 3375481) (lf 17180983304)) (node (lf 29140078370853) (lf 1007643) (lf 684626310076760080) (lf 1153051256375050252)) (node (lf 103915460059277) (lf 16040960235) (lf 774706000279355420) (lf 12617908272))) (node (node (node (lf 110511187435657) (lf 882808892198256678) (lf 110511187435657) (lf 110511187435657)) (lf 8523358271) (lf 3178789) (lf 864785690750517292)) (node (node (lf 83572884127876) (lf 1071961177536184382) (lf 83572884127876) (lf 83572884127876)) (lf 131405666967695) (lf 3539327) (lf 1153025967338799112)) (node (lf 57727112241189) (lf 1990887) (lf 711647911599128592) (lf 93468420816916)) (node (lf 16040468651) (lf 7449976937) (lf 94561490010140) (lf 15570763880))) (node (node (node (lf 95117487743109) (lf 1062952877561839658) (lf 95117487743109) (lf 95117487743109)) (lf 141300197744829) (lf 3391803) (lf 139646433132596)) (node (node (lf 101715094446217) (lf 1153051262549065832) (lf 101715094446217) (lf 101715094446217)) (lf 6510223433) (lf 10939531292) (lf 129751768203276)) (node (lf 128104984289445) (lf 16443580645) (lf 79171280338960) (lf 103366442254356)) (node (lf 1071961176731336846) (lf 13724904574675183108148) (lf 927847081589604380) (lf 127557308317776))))) (node (node (node (node (node (lf 1204357) (lf 130857722298476) (lf 1204357) (lf 1204357)) (lf 3288702993) (lf 25233883240) (lf 109957605818396)) (node (node (lf 94567463469188) (lf 1153051258388316202) (lf 94567463469188) (lf 94567463469188)) (lf 141300197728441) (lf 3522881) (lf 927847081589702720)) (node (lf 972878684850667656) (lf 14027440272) (lf 878307491057238046) (lf 828752500785184780)) (node (lf 128105521225897) (lf 16443547845) (lf 774702701744455704) (lf 93469494558756))) (node (node (node (lf 2483200005) (lf 8560081973902582349860) (lf 2483200005) (lf 2483200005)) (lf 942131) (lf 1720444884026638398) (lf 756691605259616286)) (node (node (lf 26939175854089) (lf 8560145030894435418160) (lf 26939175854089) (lf 26939175854089)) (lf 6912860231) (lf 3440993) (lf 1152998479547695112)) (node (lf 12751986830) (lf 135254427353238) (lf 107215269298240) (lf 140749837533196)) (node (lf 59926403964941) (lf 860233) (lf 1143997876691959832) (lf 17181229094))) (node (node (node (lf 11208302727) (lf 140750106165284) (lf 11208302727) (lf 11208302727)) (lf 105565532782744) (lf 3490073) (lf 1144001175227203614)) (node (node (lf 792713258540826760) (lf 1153051258925187122) (lf 792713258540826760) (lf 792713258540826760)) (lf 8560262142083443769480) (lf 3506553) (lf 6494001586253917896712)) (node (lf 774711505958748292) (lf 778271) (lf 774698303697944592) (lf 114358739402766)) (node (lf 103915460010125) (lf 7315693645) (lf 86867055984668) (lf 129754184122416))) (node (node (node (lf 2885804043) (lf 8707655929791062081578) (lf 2885804043) (lf 2885804043)) (lf 12953575583) (lf 3227943) (lf 900825483422728244)) (node (node (lf 2080579607) (lf 1062963873886077008) (lf 2080579607) (lf 2080579607)) (lf 1712209) (lf 878307490654584856) (lf 81373255860236)) (node (lf 57727649128485) (lf 1925283) (lf 79171280076816) (lf 6493992585651732906004)) (node (lf 12819194023) (lf 7315726417) (lf 94564442800156) (lf 12752224318)))) (node (node (node (node (lf 1204359) (lf 6494001601647080685604) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 17248985325) (lf 6443073564)) (node (node (lf 87420906365067) (lf 103366442483760) (lf 87420906365067) (lf 87420906365067)) (lf 1153027620231151792) (lf 3227973) (lf 927847082797678656)) (node (lf 253979) (lf 64327135043605) (lf 1144021518340046878) (lf 846767998806310924)) (node (lf 8560081976655523119240) (lf 7047274535) (lf 927825091356753944) (lf 107763145932836))) (node (node (node (lf 13221568645) (lf 828760198977306660) (lf 13221568645) (lf 13221568645)) (lf 133052920774802) (lf 140204243271870) (lf 86867861471262)) (node (node (lf 44531361882121) (lf 1153049059767681072) (lf 44531361882121) (lf 44531361882121)) (lf 57729796874309) (lf 3539297) (lf 90169080578056)) (node (lf 319523) (lf 794713) (lf 1144024269602144328) (lf 1044938477039058956)) (node (lf 59926403915789) (lf 128108541542600) (lf 864774697781821464) (lf 12617859114))) (node (node (node (lf 22541666230281) (lf 1153055656032239652) (lf 22541666230281) (lf 22541666230281)) (lf 12953559213) (lf 3440925) (lf 92364077432872)) (node (node (lf 12013707411) (lf 134153036562548) (lf 12013707411) (lf 12013707411)) (lf 59928551661581) (lf 3416479) (lf 7010555456314998652936)) (node (lf 1026915284114751620) (lf 106994141370981130044981282) (lf 79169937702928) (lf 846770197963816974)) (node (lf 8707655931444491223180) (lf 130307833233580) (lf 92362466721820) (lf 12617924658))) (node (node (node (lf 1155085) (lf 1153019372550635562) (lf 1155085) (lf 1155085)) (lf 1581121) (lf 3309867) (lf 105559559241780)) (node (node (lf 10671562903) (lf 1071984267280367720) (lf 10671562903) (lf 10671562903)) (lf 6510223439) (lf 105564055535644) (lf 93467883945996)) (node (lf 101716168335525) (lf 7047258181) (lf 864770298930003984) (lf 1153011674492731412)) (node (lf 16040583339) (lf 1657385143260282928) (lf 5100699676) (lf 15839232108)))) (node (node (node (node (lf 1597579) (lf 6494019616045590200356) (lf 1597579) (lf 1597579)) (lf 11879653521) (lf 2105533) (lf 6443139100)) (node (node (lf 13892722831) (lf 1098979475960266800) (lf 13892722831) (lf 13892722831)) (lf 1630403) (lf 3391829) (lf 113256140750924)) (node (lf 1279038238836817932) (lf 729111) (lf 113262784528436) (lf 1153014972490792972)) (node (lf 15772000427) (lf 16577798375) (lf 7084261376612771282968) (lf 130852890460196))) (node (node (node (lf 11074183301) (lf 1044936279626416164) (lf 11074183301) (lf 11074183301)) (lf 64324987297813) (lf 3547567) (lf 864777995511398430)) (node (node (lf 97316511015053) (lf 1153055656837546032) (lf 97316511015053) (lf 97316511015053)) (lf 128107132035271) (lf 3482023) (lf 12617580552)) (node (lf 1400995) (lf 14564270233) (lf 13087014996) (lf 140750105968652)) (node (lf 103915460059301) (lf 128108407095464) (lf 1143997876692221976) (lf 134151828045866))) (node (node (node (lf 110511187370119) (lf 8560081975002093977638) (lf 110511187370119) (lf 110511187370119)) (lf 4362592287) (lf 3440927) (lf 864783493874843688)) (node (node (lf 46731190542357) (lf 140753864425588) (lf 46731190542357) (lf 46731190542357)) (lf 12249124497688531337228) (lf 3441023) (lf 882808890184990728)) (node (lf 1384489) (lf 1876163) (lf 6198817656675055681552) (lf 140749837549582)) (node (lf 11879669927) (lf 17114718439) (lf 92364614205468) (lf 12752191550))) (node (node (node (lf 42334217805837) (lf 882808892466692138) (lf 42334217805837) (lf 42334217805837)) (lf 21475369008) (lf 3424567) (lf 139646433067060)) (node (node (lf 1261056275853262868) (lf 1153049060707205182) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 6510223437) (lf 10939432988) (lf 107761535320076)) (node (lf 128104447402121) (lf 7852564549) (lf 79171280273424) (lf 846773496901402644)) (node (lf 16040386703) (lf 135256306770098) (lf 139646432870428) (lf 129755123646526)))) (node (node (node (node (lf 1089541) (lf 9002776810074652622884) (lf 1089541) (lf 1089541)) (lf 106114751733905) (lf 140753864851644) (lf 756691602306826270)) (node (node (lf 1187857) (lf 1044938479454978096) (lf 1187857) (lf 1187857)) (lf 97926681115941660810297348) (lf 3391835) (lf 139646433230932)) (node (lf 10551960982613777399830) (lf 1777815) (lf 900827140743299136) (lf 1153018271025725452)) (node (lf 26941055131661) (lf 15503777959) (lf 864774695634239512) (lf 12349390886))) (node (node (node (lf 1006706695) (lf 882808892064038948) (lf 1006706695) (lf 1006706695)) (lf 106115288604825) (lf 3293455) (lf 86867056361502)) (node (node (lf 97316510998665) (lf 140749837844530) (lf 97316510998665) (lf 97316510998665)) (lf 8560262142083443769540) (lf 3408249) (lf 6125057697579801018376)) (node (lf 88255274378863047984037892) (lf 12765696389844098957338) (lf 684626311687372816) (lf 90169483231246)) (node (lf 130304812884139) (lf 15906726059) (lf 86864908501020) (lf 104465416306736))) (node (node (node (lf 110512261177481) (lf 1044938478783889446) (lf 110512261177481) (lf 110512261177481)) (lf 516127) (lf 3195173) (lf 94564442865708)) (node (node (lf 10201768082) (lf 140750240579646) (lf 10201768082) (lf 10201768082)) (lf 130855844044998) (lf 107212047613968) (lf 78074720927756)) (node (lf 26940786663433) (lf 1892547) (lf 756683905725431824) (lf 12349243412)) (node (lf 12819243175) (lf 7449976913) (lf 864785690750451740) (lf 15839199340))) (node (node (node (lf 774698310208405636) (lf 1098981674580869162) (lf 774698310208405636) (lf 774698310208405636)) (lf 106115691389105) (lf 3375425) (lf 139646433230900)) (node (node (lf 119309428007061) (lf 1153052362060709992) (lf 119309428007061) (lf 119309428007061)) (lf 53331750363153) (lf 6442999836) (lf 134149814779916)) (node (lf 101716168319113) (lf 15638241477) (lf 1143993478645710864) (lf 1098979474081218580)) (node (lf 1450033) (lf 16443654372) (lf 105558753935388) (lf 17181573200))))) (node (node (node (node (node (lf 1335429) (lf 17181802604) (lf 1335429) (lf 1335429)) (lf 4362477609) (lf 25233883224) (lf 1144024264971190300)) (node (node (lf 94567664820356) (lf 1153055656434892842) (lf 94567664820356) (lf 94567664820356)) (lf 141300197728433) (lf 3547567) (lf 105558754033728)) (node (lf 972878684850651272) (lf 114912791167120) (lf 927848736225869854) (lf 846766899294666764)) (node (lf 128105521160329) (lf 16443547813) (lf 83566373601304) (lf 96768029491236))) (node (node (node (lf 4630683653) (lf 8707655926492527198244) (lf 4630683653) (lf 4630683653)) (lf 12013813906) (lf 140754603131118) (lf 9371702681051725103134)) (node (node (lf 44531361898505) (lf 8707718983484380266544) (lf 44531361898505) (lf 44531361898505)) (lf 13893181639) (lf 3473761) (lf 78074452492296)) (node (lf 104464276177038) (lf 6510288981) (lf 105564055797824) (lf 855787292689154060)) (node (lf 26941055082509) (lf 860201) (lf 864774696439644184) (lf 96768432144426))) (node (node (node (lf 11208417415) (lf 1153025969217847332) (lf 11208417415) (lf 11208417415)) (lf 4228276267) (lf 3522841) (lf 7084324435803647606824)) (node (node (lf 936845489248256140) (lf 104466222612542) (lf 936845489248256140) (lf 936845489248256140)) (lf 8560262142083443753096) (lf 3539321) (lf 846767998537875464)) (node (lf 1026915284316102818) (lf 1585320401457315920) (lf 79168327090192) (lf 17181032462)) (node (lf 130303739076749) (lf 7315497005) (lf 86867861291036) (lf 130853695766576))) (node (node (node (lf 9597722763) (lf 9002803834970951778346) (lf 9597722763) (lf 9597722763)) (lf 17114341567) (lf 3162411) (lf 105558217064500)) (node (node (lf 204823) (lf 1071971073140834384) (lf 204823) (lf 204823)) (lf 53331750412365) (lf 1144021517937393688) (lf 846758103201513484)) (node (lf 57727112224777) (lf 1990851) (lf 1143993478645448720) (lf 828752501322055700)) (node (lf 11476983951) (lf 7315726385) (lf 1144008871808172060) (lf 13154877508)))) (node (node (node (node (lf 1597575) (lf 828753601907441700) (lf 1597575) (lf 1597575)) (lf 12953460909) (lf 2105589) (lf 139646433067036)) (node (node (lf 87420906365063) (lf 855785096081817648) (lf 87420906365063) (lf 87420906365063)) (lf 1153027620231119024) (lf 3391821) (lf 105559559405632)) (node (lf 1279038238836817932) (lf 12544182333624451366932) (lf 878307491728326696) (lf 6494019602851450667020)) (node (lf 8560118009301034123400) (lf 7449927719) (lf 83568521084952) (lf 114360215797796))) (node (node (node (lf 10000375941) (lf 846774597486788644) (lf 10000375941) (lf 10000375941)) (lf 29140480991253) (lf 17249067201) (lf 1144001175226843166)) (node (node (lf 44533509398541) (lf 9003074054247129382960) (lf 44533509398541) (lf 44533509398541)) (lf 44535120437257) (lf 3195235) (lf 93467615510536)) (node (lf 352291) (lf 6510288921) (lf 13087014988) (lf 1062952875548573708)) (node (lf 11068532859376786243596) (lf 128108541542568) (lf 9371810764144247308312) (lf 107763548586026))) (node (node (node (lf 40134926016521) (lf 846770199574429734) (lf 40134926016521) (lf 40134926016521)) (lf 12886450348) (lf 3522845) (lf 92365419610152)) (node (node (lf 12013723795) (lf 17181409464) (lf 12013723795) (lf 12013723795)) (lf 12249124497688531386436) (lf 3359103) (lf 8560081958509419560968)) (node (lf 1368103) (lf 1892581) (lf 79170474573840) (lf 846773496498749454)) (node (lf 8707709976289488486540) (lf 1957999) (lf 864783491727163420) (lf 129754318340146))) (node (node (node (lf 24740957921293) (lf 103366442434602) (lf 24740957921293) (lf 24740957921293)) (lf 21475369022) (lf 3391789) (lf 1144019866924613684)) (node (node (lf 10268893319) (lf 1071986466303623276) (lf 10268893319) (lf 10268893319)) (lf 5436465169) (lf 107215269134364) (lf 96766418878476)) (node (lf 128104447402149) (lf 7047258149) (lf 864770299735310352) (lf 6494019607249497178132)) (node (lf 16040419471) (lf 1657385142991847472) (lf 113254932578332) (lf 15973449838)))) (node (node (node (node (lf 1335443) (lf 828755800930730020) (lf 1335443) (lf 1335443)) (lf 12953460881) (lf 16443613373) (lf 139646433132572)) (node (node (lf 10671480971) (lf 140749837828144) (lf 10671480971) (lf 10671480971)) (lf 1613893) (lf 3424597) (lf 6443139148)) (node (lf 156132597465100) (lf 12617996333166321254422) (lf 10939531316) (lf 846773496364531724)) (node (lf 1053936882281627786) (lf 15638257863) (lf 711652309645639704) (lf 17181212708))) (node (node (node (lf 13221666949) (lf 1062950678135930916) (lf 13221666949) (lf 13221666949)) (lf 4228276263) (lf 3178761) (lf 864777996316704798)) (node (node (lf 114908697059469) (lf 103366442500146) (lf 114908697059469) (lf 114908697059469)) (lf 128107132035269) (lf 3178869) (lf 114358336749576)) (node (lf 1466531) (lf 1007699) (lf 139651063988308) (lf 1153025967607234572)) (node (lf 95119232770189) (lf 7315742763) (lf 1143997876692320280) (lf 17181261866))) (node (node (node (lf 84122371432581) (lf 103366442401830) (lf 84122371432581) (lf 84122371432581)) (lf 8523358271) (lf 3490079) (lf 900812290893873192)) (node (node (lf 46732801155093) (lf 936853188714823742) (lf 46732801155093) (lf 46732801155093)) (lf 61028197523471) (lf 3473791) (lf 936852085713534984)) (node (lf 26940786663461) (lf 1876131) (lf 711647909451644944) (lf 882808890587643918)) (node (lf 12819243179) (lf 17114718415) (lf 92365419511836) (lf 13154844740))) (node (node (node (lf 81000834017446539126980612) (lf 936852087995236394) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115691421881) (lf 3506487) (lf 113256140750900)) (node (node (lf 1261056275853262856) (lf 8781713133058793504830) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 53331750395921) (lf 13086916636) (lf 114358605185036)) (node (lf 101716705222821) (lf 7852564517) (lf 1143993478645645328) (lf 8707655917696434176020)) (node (lf 855780697633505422) (lf 2007157) (lf 900825483422728220) (lf 17181425726)))) (node (node (node (node (lf 872488965) (lf 1153014974101405732) (lf 872488965) (lf 872488965)) (lf 864788446778294416) (lf 2089087) (lf 7084306415907579953182)) (node (node (lf 9346855575561) (lf 1062952877964492848) (lf 9346855575561) (lf 9346855575561)) (lf 125357748953282) (lf 3318163) (lf 76974940848136)) (node (lf 86441664369572064459407374) (lf 2023623) (lf 107215269232704) (lf 846774595876175884)) (node (lf 59926672416811) (lf 1908841) (lf 83567984410648) (lf 12617826342))) (node (node (node (lf 2617319431) (lf 936852087592583204) (lf 2617319431) (lf 2617319431)) (lf 12886417576) (lf 3375385) (lf 1144001175227039774)) (node (node (lf 114908697043081) (lf 855787295239290930) (lf 114908697043081) (lf 114908697043081)) (lf 7969930299079227113608) (lf 3424633) (lf 6493992579054663139336)) (node (lf 88255274414891845003001860) (lf 794719) (lf 684626313834856464) (lf 96766553096206)) (node (lf 130303739125901) (lf 16040943787) (lf 864777994168942620) (lf 107763951239216))) (node (node (node (lf 110512261243017) (lf 1153025969352065062) (lf 110512261243017) (lf 110512261243017)) (lf 1040447) (lf 3309861) (lf 864785692092792876)) (node (node (lf 10000416900) (lf 936856487249707076) (lf 10000416900) (lf 10000416900)) (lf 114363102445710) (lf 89619861766160) (lf 846754804666581004)) (node (lf 57727649128487) (lf 1892515) (lf 756683908678221840) (lf 12617678868)) (node (lf 11879637135) (lf 7449976881) (lf 94563100622876) (lf 15973417070))) (node (node (node (lf 79174300680324) (lf 140750106214442) (lf 79174300680324) (lf 79174300680324)) (lf 141300197744825) (lf 3408193) (lf 900825483691229248)) (node (node (lf 828746454143238280) (lf 1153052362329145452) (lf 828746454143238280) (lf 828746454143238280)) (lf 6510223377) (lf 13087014940) (lf 17181016076)) (node (lf 128105521160357) (lf 15638241445) (lf 1143993478645809168) (lf 140749837598740)) (node (lf 3288703017) (lf 17114783987) (lf 105559559241756) (lf 129757942218856))))))
set_option maxRecDepth 524288 in
private def p14104 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f24d4c30105bb0a9c16e493992720d1a4d3c95f0695026618d83230201025e04b8099003519864a683468cbf016407f465b87120a8a082c0ed02091776330865f064e17741a484a3122a12d432d497984ba043408e4969854e0c121ddc3bb0799259e4b389a6925b039c195490387a20b6219dc6c312860cec48140d787f2035c4964963854e0b7a07bc0e701ed254e04a80c892470d2408484a10d86046a264c4c90235132e1fc84ca9227254c18844cd88862562265c347122e0c4224ac0d506560a6424a42a186fa0a82260c039097f0e240a644af926e0d1a24fc2c9027d125624a830e867f0cfc4b44423867e258a210c33f12250ed619f8978858f04b4491429b82ba0b1a0c9c161076905460968150825f04bc0c9429185220a6a188c30b06210d2e19f834a86830d0c211411f868a047a08dc34502350b661a18420827f0d0416c412b825604fa1a6c4cb0699122e265848a88bb132c22e449d898212fa19ec4cd0679123e266848e88df1334237443d893e10f221cc49f08710d36257834c867b127419e4971881604344b8411d81d20d1408e49a7865e0d1e19f8346934b03b40914425868610924b7c33512dd256e09b895a829b04c40a6414b8262052a14fc293053d051e0988146829304c40a44145826205120a9c13302a50a8614982a0832f04d40cb422b826e08aa113c137044d08a609b822893470ffc1fa4087826a021a4d0c2a706020b124cfc35b075d2676073823a927b11ec229411182120442047c33f12790236046808f00350d2619f834893370ccc2044957868a039408e494981aa255a243c1311291113e243844e92df03b402d810092db10244b284ba92970cfc205834912da1282485c33f12ee24f2268c40b021609844a583151215041e205825f020d133e1a1840b081212ec26884cf12dd12ae196840b04c2252a254c4ab09510c3e185830e933309444cbc091024d191e1a28646932b24ec23f499381b204424b5c109068a25aa4c8c0e501e9240e1a282631205112e25184cd0896044a4c7c32102010fbe20483d107de130a248c4d1092112d6185832901b20fe418843ef87de12ce25a84b2931b01c408b4649867e2632255c4ab098a1022195c32b0c9126361968979131712a425584c513130e9c204498781aa04424bec95501e925c6130890b8686242a496c3331259254e02b8406927f042c4b84935865a24141fc8938925b03d44968406889b03641fc844c9217242c08e4933885e10a2323c953023909c64998270897b016c48c4057922a12f2029c05700a6006a24dc3f9080d11ee266847a810300a4040447189a211c21e9c3d306d50c5e268849b062d0dae1ff840106d5095612c893504a90cee19d893e890b121c2424493896a124a30dc20b04e9172e32385cb0c35192606a80f48b9719242e5845182120d14196834909421344228825d120525e619683488c970cfc4bc46478c8e25f4325898584d210bc21483230245191e324864713070cfc1968349130312a4255848312ff094c137497d8c9225ee1a1832d12f30d244bbc4a109a2133c4bac25f0686102c2114973874a10224b8c0d3022125be12f842292930dfc0a34461822211844a4496d89a2133c4a0496b927a0394256811d08b3121c22c4475898211d24b4c32f127a03d44b3c4a508871304221496589a2252224bc40b092d258e24184ab09520d2224bc25b092e2502499c933099d25364a6845084ab03a412a496180da03124afc4ab095125761dd892892b70334113495981ce03d24abc10b0221255649d8440921b243407a495388a2134423e827092a3088c46143d587a60f541b5444d8616113245fc223117d253e19f890509421344228890292970d0c4a5494d89a212824a4c3431291252e1a484a109a225262678422928f023409041078446041a23cc48708f12516482826f095212ac241494389a2133a4a0c34304b6108a49fc34304c6108a49ec32f0691125e26784d108fa09ba12ac34504aa043408e4495892a1334220444d8622125c260844d0221115e2558456927713342254939880e24de25484ab09890f2e12c83cb126b09bc228893389a211f2264c45108c31344224439d80a21184264843687370e741cd8324809304cc1ce8048926300bc042492f832a0daa496c4c5088b12ac222492b8732111a494c3790799249e09a80690376065a492c0b500f9021e1de8069037e065a041c0830006021a491c065032508b609b822c92430d4c1b083cc853b0a44186829c920304dc480444786f20eba024c04902a510ce2358433123510d621a844685470a4c151491f826200c40e28144897313242304465826200e41c4814a886710cc232446988c6132c234443b8876119e2648466891b12e4246422d87e208b248ec13100720e240a4491b825e01040a846c389a211421dac03f071a05421d9c3b5069e0eca163c15f02ae1b0a160c2c706320b0248cc3350209245e2518915899a1252489c10f068e244622584cd09450b4616482d08f1b1e340bb87be921f1ba40bb86ee921b1144268843e9217108c22b84ab09b1041e085824881ff041c18e80fe91d703c409443cb868a042447543c987920f2c1b54909844608e2483c333080d23ae12c890287c30f841ee88ea920b0cfc1938348920703a408e4901819a08aa09ec12b0279) (q (ReplayFast.packedGroup 6 0xea4507c40b04c225b24f4c35106b20eba4e2c03502950d961ab83650799111e1cb8446931f0ef40cb44c7920e131c4bc42a1856e0a824b4c3830295258e1c1814c92830e1c0a548c1871226d2457c19b0f2d220e128853e90f70b0c4b482c0878b0e044f042e185c20b8c153830887870bdc1a3434d81ae063a138c3c507860d3212bc25704e22502433c8d910f6091c4604079832e0d440a6401b80f201ec00d481d888e0de45004579903a15e40d4819b110515e645781a310cd0c6618c898e89ef016c36489e886fb0b1415f837d0545040e19a81010206017c11f449b8652126a23dc2f905ea0ba42bc424989a611ec12444f589ea13dc00d45d1874a174202ac0ef00aa04021a1c095066f0c044b143178686250c18b833706810f661af8133026a0d941ec81f892cb039c4b244cb865a132a0d9c3bd0365124e0ce849281e303c409049578336255a07bc33301ed0e4e1c984468d7f01a435f49678056259a4a0c40b1281204e06c89c48d9f099c29f46c986ba0d541d746bd80be27a214dc6bd0d9e0a6c40981630d9127a61498295066a0b0a449c9e910ed21c642a88710352218242ac19b0346224a412c293052a016c19a82be8d9f1af4367882502b22152506c44b09ad06ce0d983cc899f0ccc2674a0b806614ae1c082a2832714ac4bd8528825b04b40c94a09826a065c1b1801a939b00c44e64a0786fe00c40a44a0586fe06044f9c02b029105d60ba89f29407014421c845e94030d641e649ff84be185a4fcc399075d18e612f825d0c7127ce1cc8045808a054a4f8c2ab06050e3e01f838e913f0194097480d877204ba03fc09d00fd0106020838f871e0542087c109021d135e1938346827b112c1a54021804204f2249c063025d0c4e13289fc85b3085c145413f85b2135c26c849312be04fc1898346900b1c5c41181ad113d20061de838303720f3232bc3a7074a195a3e3c8050d8b1f1c1f388008d7f06dc01880848027001c009807c870b0e041c2841c8ba30e9c2e846bd8d7e05940af81690d791afe35f816702b61b1239ac73511451afe40686be8e6b21140d3873490d7085c041471f905e21ac0d0871e93d320fc0d0872a92e727a44b9871103461c1a4b9c1a512e527a63978843034221ea4f2c1a511c9277e19682f51271276600a8009010927361c181488a1325e428449bd848e21fa4c6c387028d25ce0d688189093091c393482981ae090a330c6610235207640e8849033e20a247cc2470f6d221e40f82310352221c20b888491032204455819b033e067442388f907561cda257c4af081120360b0880c92cf05e40a24933911620c40d488c49177004406f4779806a0402338c8bb0ef208d4416462b8706051a201c02f01bd0e561ca84028b3f0bd41a34495826604c40c64435865a0bec214c4af12e50f4e19980f4811b048c0468124875700c44ef430f92ce0caa134c42907a610aa0b9c3530451044617a859e81af035c11e81110b4616840b989bd0b2505ce11e80d70222168c11e897b130a1692088c0d704d217cc06b82690cf20354073823d07fa044414b830f093210d4195411184d2035c33c80d501ce08f41fe8673125a12542208671127604443168173131a15920b9c21d00ba09944fa809106460c84064893302e60eac18081fb03ee0efc1ec4321863a0c84161426981ae09a43158985139918ae06b82690c5609a406b85f112d709744b549cd92f619ea134c0e701ae2734134897b01ce27342fa42698a7e09a44de85bc8a7f10bc499842b07fe08a43fb87d1046e091c3d281e90f6d035e06b89350a7e09dc4ec459781d2275229fc23d0a7e163c07385970c2e27564ba89d713a9165e49983ff085e08a411187d0824703c4091411f84ba03a44f3810d08ee115c08f40d78a7e08f42c8853f01ae185223cc4b508f2279a29fc9eb13d214fc14289ff085e08f44f2453f847a14fc4f9859713cb27dc4fc459784d227dc2cb453f8fe608f44f4828313ee14fc4f889f88b37039c4e4453f9266093419189f10b2e166c4fa89e50a7d25f64be893e85b70b6c182444d865211324f5c9e713d625e24ffc0d30ebd27f6048812493f7042407249f98b6a041e083847b09a625d24fbc0d91395244e194891293eb09944cb49f393d227c6069876093df099409349ed80e2044a4f3c0e913cd27ae22b847693d308f406e49e784ba24224f2c2050f91243648689e713ca218a4f3c19b034e1c424f2c1a10e2d2436411890d1031278e0cd81a910f5255e0d1889e921b067438343fd865a0ff2072c0e5121a255a4f0c03705450ff619483330b650e5e1cb839506490c461c383fc80af015c1884917922e0d1a4efc38313bd11e623c849893bf071c0a649dd81ce24224edc7e513b309fc3f949cb8652272a4ebc47909b5275612f890893a71b7435380ab0e7d274617f834a88470964211826e92cb034c07a491792ca1282070c91709690376070800501b9273e17b80710841273606a833e938b271448249cb87f2244a4e4c0d3067d271e035801a822324ec06a8110938b128c49d811093870cec250443f88e210fa4e0c9bb069126fe3618978937b24144ddc25d021a047625086c3023926e6086825d12ad26de1c189b58062053206bc0e701ad26ce0748970936303a408d44c788b2131a4d7c111135b24441a449ab80ce) (ReplayFast.packedGroup 6 0x3e412e80cf9226211c1fb8277083a0eac2234057847a13dc13f808d0c5a23d42178a0f0cf9015600380ef047a13dc01d801b01a2005c03d805700b60cd406780d88037016c19a8055020203ac00d40d9849a254202bc23d09ee09fc046853f00ae272c2cb869c819708f432c85d701b2193a01dc0ef047a005c10d805b018a022449f80ff00b6086c00b80ef018a02240658301047a093449f8141066a047c01d828d081a074c4a0831108ca0e1c01a835b1342040201dc05b043603bc11e80c5002e02240658301049a24fc0a0844f0076045a0a0c62d0cee19cc33c8345100a0b24185810d08a60cf420586cf0cf9033e113895b019e040208fc0ef127e016c10d80c50112005c0a0803b01a2047c02bc9cb0c8100ee126821b00b60314077823d066a015401d805703ce11940e4403b80b60cd408080eb01c60c6402a821b01de08f40628189000e13dc126893f0196005c0e782b703ea072401d89c683eb0314044880103f2099c08f89d50c89073e16184650535062619a839303ea0a6c232896906421de20a0c24d054610740e7827f03de0624322825f0281062612e814191b222641ef88da81ff03fc312410f82a6284c02b40ff823e193a077c00700b6086c48c80ff01d603bc08784f7003603140a0824d089d050612682d8821f043c02d80ff123203ac0c4401780b6005c06b891901fe03ac0a0818980f6037a0a0c017021f086c02d80c501ae246407580ff049a0a2c06b821b03e206240a080de802f0cb402d821b000e13dc00b80ef01d6006c06582e5018a022407680e3068e128425184a50d86245424e810f0552198425a89890c390aa619682a9131216e2154c0891009043e196810f124626242ea410f9312188a00bc05b04360cd4080801700f600d4087824d03a5043e02d8017043601ec06582e50992093402d83350202005c01b82c305520c7c01a821b00f6031400284f7000e0f2410d81c903d6089c146840d07e9015e024815307320b0a00bc357021e005c1a7805b066a0df408080d101be00344fa81530436015c18b82d705690c5e17a835e85af098c074832d083e0d1c25784a1074e250c18b85d312d60b5c21240578d9e015a1abc9f5002e0d3c02d83350202037c0068153021e086c068832d135e0ad615a829b08ca0b0417283a7095d0ad631189cb0c39043e25e805b066a040400b835304360df4068839f06f20dec06f8357056a0324065808900da093420e82a304fe048c08784ae80af176430b80570be9043e1ca810f100a116426d897505da184a1cac2ed05ea18ea1afc2ed0c110d5e19a8325072a0a8e126842f0839005e02d83350202278400b82a9072e0b0a00bc24d00b60cd408080df019a052c10d89e109ee001c15181cb07920ebc16082c305ca0c7c00b42a380b60cd408080df019a016c19a810113c213dc00383af05820b0c172831f125e005e1fa83f71271001e02d821b066a0d5c1af8007002e264415189a101be04024d0c05b075e0c824c8c131026608f40c4498b875e0a6a264c39f095f0cb4257410f81d20424264810e8cc30424196866092470cb4491496b865a03a425589230bb1111e223829a91eb0ca4196867890bf19444bd864e908f22ac42f815f02ba055c47a86db108e2586015837f0295253607689ee87e30fc4114493f81da27d2402c10d1361126601e801f013e01421b6c36d025a0a442458462889f113c0f581c8889f00d44b4811783d6073a06cc4b501b2126422781168d0320143404835904220d40af880e8ecf1d9c1198838900b24fc40281a70e5d24fe0d681a90e2d1a064218681100924f617b834a926f09b40814829800a0004115835b02a51c1e3f187b9050e1f4a345c8290481015619a80548d0306ac3834653929a0d2a2d6c443094a023a220c95f011d10164d384d887f3096413942d185fe0d1a14bc2fb05fe15a212ac81f10960694385411b935a043a081c10304aa046a070c0e11209040e21a82550206046e33685ff13ee1a3a081c44104aa040c02c805b0b59040e12a81030cce24d43434057865a0fe402b840482070cb412a86530d0224f408483490942128c361893b0206034449b4103865a0d24252849d0946123c25086c308820cd412a810301c6046c0448409073e0c844d0829705ea24fc24d82d10d1524fe33482d1842a2584168493d865a0bd41a384a5093a09542f4849b0bf91a06332868107f2277a49bc10f00da01d42ee821913160312329c441047e03fc068832d04aa26bc196893c8b5b0cb433286530d0219fc1fc8347126e1012220c44104aa16b419689c08883289412a844112d619b2220c33301a62644220893b127d289612a85890bfe26ec047467f85f60bd433f4a2383461eb2510c4b902a1287e0d687c4943b10c43f941e383c610b24c5c089136124f617a85cf13160d1a125c93d0495286e03a81129433081c2ea4a1780de044a4cac17d123d24e619689388ea71f2435d81630f2d09d6038820b0226265413a43ad84b203a41d64423865a108a368c71d0da2027c3a9437d854e0c041be4405874e1012175c2eb05a128561e382d28c8f066c42243ad8416191a1cec12d007e0e7207ac33308fa1204238849d088608e4483823301e90e6e1cd815286bb0d541ae83ac94270d3c4f04a11874e200a32dc0390cb5283e1d38a0e8753))) (q (q (ReplayFast.packedGroup 6 0xa5415e82bf00be1b2200bc371061e109419682ed068e12844a1844706060cd402d801709ee276411e831700b20414071808912461b3c286430386060c3c1b88425065a0bb41a384a11286111c412835d083a02741c5842f0ff9111e2058902884b13fc18786cf0a72041c28c441d874a1fea187c30f1306107429a440581da101220ec4ff13ee1462202c26b132d0fd6425873b034222121dbc19d0dfd0c3e294830f0c92143a187c371061e139429482ed076d0c3e1b8852905da1494073830f09dd0ede257839f074a1af428e4389871219c41188766872b25e42744291852223321c9c40512e90e3613289a48717138c412852c86e314c41b889830a410dc628a89eb0a0e26141b88532871319c43be822f107106060c0896086e3041c279433f876e124a195c2ff02790c4e050869e82e7039c19f414b82e6052a12dc5e702db05b418985dc82db096c072858502da176a192c25f02db05b44ba429d92ea13644af82e7069505b64eb89dc816702cc49e40e581da024409040b3922227b2033c0e712922554195403b90b205944284039821a0392015c253117d002e005802b07e9002e015800b0fae00ac01c819f0f7206640d280670fb200ec3784067833224740bd83e50fb500ee06080828057002c01c81a5033e0e540cc802b0f161f9c3dd8177123900ae015803b0dea243c48e403b936a247c1c4878c805700ac3c386e9010603041f2878e805700ec03387bf11821bba005c039034a067c1ca8199053a002c015803b00ce1bbc22787c280cf05dc13c891f0df100ee20e878680570fd400587db007206940cf86f10332281c0bd87b880170a7401c81a5033e0e540cc803b05560ac415680b30016019c48f814500561a7a033c17702fa1ac2005c7870dd21ab403381830052002a059c3f500760ac41558039034a067c0cc86b30f721bc40bc802b0849019e05e80c10d6d00ee14e8039034a067c1ca803b00ce1e1c48f86ee80cf00ec14e8067123e00e414e803b00ce0dc40d283c103320c940a28249028e1bf400080350d3e0d3c3728027091212e409681530dd5019e1ca80670f0607841ed879480cf0e5403382cd0d59019e1ca8039034a1ba40cc80bd010500ee01c83950076008c03380b30d5a060c1fa40b380ce05dc0bc86b280cf067c3c386b102fa1ee201dc039033e0e5401d838d02da00ec1c680b3072a00ec1c6838b072500ee01c819f072a00ec033816d0076019c05983950076019c39e81df0f0500ee0aa803b0072067c1ca891b07b6111c0b6c7870f3605b43dc444781660e4e3c181e10f2902ce0bb816b0f3900ee1b8803b08c5019e1668039034a067c1ca819900ce02cc0bc86e90e7a00a405e89aa816706643c386ef0e7e00ac059406783321ab4358869f0d4e00c4033429d8072067c1ca878b0f760a740bc817b02d61ad43f5879f059b0ac401183c706d90a761e083950f160e4c0188199028900e63d687ab00721ebc1ca878507820664192829d02ee111c3d3429d8f6a051448f81470002001401a802b0dda0d3c1a9837f0eb61abc16687b108b219340b081530f31009e013829c80730e543c28039033212fa22cc23304561ea2227c37f1369111e0bf83e70f6102ce05989aa886706640158144884b02f4005c00b00f90e5e0968798872b068c0d487a707820e5c0cc8395083b0a0c127406780ce24921fac789072b068c3d54325833226341c389b5064a0d6c0bb8394864b0c941f7c1770de100ee245803a87270e4c37943e1861a1fe21cbca230fd90dde1cb83e103420dda1f0c3970f0a06943c984130f2d0dde0d683770f650e5e3d681a10f150e563ee81a50f550e4e3f681a50f590df61be86ed03361ba21bec1a7033a1e121bdc6f3033a1eb21bbc4130f6d0d7e0cc808286b70d6c0d581a50f4d0d6e3d9819d0f890c9637786fb033e1bb2190c60f06420c9219ec33312b10c86129833d0b62183c199832104de133424040f581ce03d219ec33d0aee1a6c1abc3b5068b12b4242861a867b1a6c1da84ad090a03b44cc826e864b0f2c31f432181a619d209ec10b00de04f202cc21d00b2031218ec10b13d90c66135842c862f017c48c431185de0fba0a0c38d076e0502185c0ed02410b66377809f0d610b5e45288a907b6229a15ac2b50f0d0b1e0d28814856b1e9c0d086ee85530aa41f088e307b62392154c8e711da0f9447742a38546278c4ab88628547208c421819f10310a464198231116d09e60bd8486849307044b341f98ac609242ad854f021607e42b689850afa086e205825f043509264f585628437088c124897481b30364142827b050e223a0fcc9830af507d64c08348839f0cb44a5418981a625f20a0c433058d047e1db889e808f0c7402341178fca091c3d6410f9052052a024c37f13f1011e0248153008e0c92030c2850f91002e005800300c103fe3c587bb02ae1e7a077c0a30ddd00961bb8235004a04aa075c7f301b31fdc13c87c8819f1d744ad87ca81971fdc47c87d0811b09dc12040578ec208bc3e8405590f60c2201dc3c70521006e1f183e711fd001e077823d09ee005c003805b04360cd401d806d00f6032c00d80d101f2037c006810f00aa015c33c80d90c5a023412880ce81b303bc02a80170436016c003803b00f601b4065823d09ee006c06880570cf20cd406f800d021e) (ReplayFast.packedGroup 6 0x16da1b8c9f703110b9e09a837080bf0b9c02f406185060182201c0bb05b50ff60dd844e87f70e4c2fe431380660a8216cc9d305b2029418942e381421aaa14ac29505c5096612c82bc87ab268c13a43d3820e168a03ac0750ae90e8e0d686f28647041c2b2431d8216264a045c43d01150416135810501360c8c09340278fce1d7c01387f084eb0f5c00b83d483130c740c4839507a609d44c18641080a0e8a1e9c3cb06390e8e24b869c863b0e4c22983930d1e0e54196859f094624ec0c483a3080a0c740fc43a3872610fc34741898726062420185b284eb09d40fc418987460ff40fa80e7031219e213ac10b04e90e8e1c985ab01ce1a3c4e4866a874311f42408471093a110c11d82391312101c4cd80f7007e08941d083a307f6288425b439387260f4c2e28395130a185430b832d05ea102c4ff891687a70e4c30a84ab08c10e4e1c9839507a607e4225897b0915112e4c2807102161a7422589d087a70e4c49f83d2872712f41ca84bf0c820bd41c98640897f26cc25ec6cf0d3a0e5417a865312f2190a244c2e10609121e03a8a1487a7121c1e985f1097a122430b44bd930a27ac2e244878c2a16cc06e867901a6121c217853f0f0209dc3bf449384be1ef2245c1070cf11226192858e890f16cc192869c89070cb4234c9bb05a1119619d84a105a20c544b844618d9e185a229c691020e19aa21fc4510c691076268869088270bfc1c943d38d9e0f4a201c9830b550f4e1e9867b0b3616d21e9c90b020e1682171c2e3002d0e561ca869912f61a5a1cac3d30c7a0e54367868687a7261434b89830d0d0ebe06980e704a6242421f83d2872b0f2c305438f8022100a149c29311790d6e11e865e86571e5c3e883f112b60c3e40582350ec10a4e41d823111a90986158837484971e2c3d6819b0f75081643f8647114505fe0bf8a06805301a401441bd906621bc0cd888c802300440028084823b11943b24113903e120c41540eb88d20a4a065c0cb023a06f4089824b0196044c20a862d0aca098410280ea837b047408581bd0226032c187832b042e114c49d835b143619ca195c2170196044c08e81bd061e0d6c065832a86b7047408581130816032c20a84d10f9207fc30e80d70cbe0a3c068825108c10cae4bc862c861f164c26885a2823b044c065841c82271b3c08940df801a000406f411381961054317811d0bea19f408980d70c921942089c28f0cfa18bc08683b5094624ec10b811300de159a16ac889105a06a445c42b580161f7214cc09702490a4e1d7882084971344195855684270bc414c82d4837b10540de41458016051c0a287c4837b03cc34587e2805300a4042414780161eca0a2c19b0f2504fe205824a822304440de8793034e1bea088c787143e1bba065c265071a261406585a50b46102c196825f0222245a065c0cb071a261409f85f50d160a3c12f84cf0826223c1f388d0827f0e344c2813f0cfa1a2c12f87d4827f042c065808f094624ec0898145061e04fa0a2c24d00da0d6c15a8413052618aa065c283071e084c4c2824d10be032c0a38145032e27a41ca40cb8246089c14380ca871f0a1c09181d5071d0c3e0f38124858f0c3c16344838336067c42544598336069c38a438b88b220aa163c38b090606b416344838e06068c387446990e2205c0cf883688cb0e740cf876a84970984125445990d2068438e4003800622ea227c0691261111e385882b033a207a21dc1ab106d109646a877f046a20ea125c10d049625e220ec9b30b790e1e1c389b48773225c439819b033e067441d88d307561c921d8c1a30eed0ebe42a8860873b1dcc3b781a90ec50e563ce87db02b61e221c7c22701950e2e187882710ca068438d40cf819e1e2411887e08163225441082311111029e05380a901621a9a053c6b1014e1cfa1bec34f14010dd60b08374825f018c0ac81a1025d0dd600f839c86e7002c37d87b303421e4a1b8c24710e5045e08b87cc86db23744de88c2867f0cfc36341f5865e07d21aec2530fc90cfe42e816710210c662f382630b7501de19f843b00ed0c5e15583b0860f0ac4183430f861e069c0d5819d10350c3e187870903361c4a187c19f03521c02097c3b9071e11a409742b586fa0ad2023c323008d0c1e011836c823f067c08f402786ea009a181c1c713990afe01a80da857b082c139848312be274208ec5f50cfa0944085832d023a0d22117c17f128106f60d481ab0dd1055e1178233109900ee01d8157106900ee01d880e82af055c0ad8890828f01ac0924145828e05141a88003032d04fe13281bd03b204fc20a829381ae0a3a010c373004104fe09f81bd00d6065c1de835906a207640f783af050b1f1c11bc23707be0f8c3ff42378f8a0f6c3e1413f827e07bc0dec265024904fe0d881bd027e0994091823700c21ee211bc23710120a143ef423787be089c3fa82370f9d04fe3d1879b07be1e8209ec353133d04161eb831881c703b4135809b0251017e164813e802f0c3c1b88425002e0bb402f84a10695017e3618943088e14044c28394802f0dc41878425065a042c17683470942128c36189431276111c00b80e3130e017a071c6cf09cd017e29b89850a11005e18786cf002e0dc41878425065a0bb41a384a11286111c271813d0a22093402f835d060e14b41d288e280bf005c18283350526)) (q (ReplayFast.packedGroup 6 0x2272003c0d7000d02ce1e08236800f02cc3678059000d02ce05986cf000e0a2c32483b509421b0c4a1897912ea189a003c6cf01e6186412f82430d9e186420580b3000e181432b833112d903ce36780b301e617642e6840b04be088c1a0832509aa160c23a800704720c542e8896c81e702cc079893f048503ce12180b30d9e001c196898901e612ec238894313ce25d42e44005800a052a079c5f50b7a0ea42f540b381ae02cc07982428167035c107821b041e08f4059824d8d9e0162059c071065a02cc234861c8167042c4f580b30c4108f62af855d00e227ac2aa421b8436035c2eb82ff065a11a42dc89850bb2097c2058916843708f42a1420f841e1b3c10d824d051b01c402c424d849a25ec02c424d851a0c841268644864327ac126867c851b19242bf421b82aa086c121424d865a0e9c25482d084371b3c1268321051a099410d432184fe2694190834913d617ca190c5c90642124a1a4c48308ad086e324821b0b8d0c861048540852f0f2c14b86ad02d21e42175c8ab0db602ac39b42af87e62402006c00d04550a5e1e5816502c61ae2071c64f13ee175a00bc017012a038a13dc1ab1135097612e8393064e0d242518915096a01c4367864b0c5d097612e839281c70d54157408f84f6233a038c297065a042c1ae808f00ce062420989d101c20c8425184a5091e12743338071139e101c071830d05d619a2209c06713ee158214bc189052e023c4b780d101da024c196835d00ce104c1768347099612844a184428827019c4fb8668852f104c224832d00ce0d7414b842888930cb4033835d052e0d1c25189150cca12d40c444138312023c1ae832d00ce104c1a384a10946250c48a84b5088725d4202866e88270d74033867e8643192c3374121820e15c2049c09302410186030832086bb09944d2808e851724fc047c28b0b36023c145806708b10a2e1ae808f8516023c2528443125a0e4a145c28b01c20e4a145c985051614f420985a4851711242cd828b00ce112422cc9f70b551126145835d80ce167404784a5088624b4335428b930a0d74197828b011e1294221890b00ce2594337435d86ba0a2e13282170d160a3c20a828a874307a4216432187421eea13dc27b0641026e1c98448812f026c00b8096888f13fc033852887170e2c22c8446896f1c540d6881e895718dc03385c68917108c2dc425d821209744a744818016201a11ec23d0a7511fe20b88b088c309ac1eb842a85c70b8c35243e18ec20f84405445793d6151a227c2530c71112631a80670b8910fe2ac80670a8110ee31880670b810f4e2b480670a950f2e35887c302ce1e1a14cc09f0e81013e02786b88247048c14c43b184d627f21d7c0670406082c2a243a383120fea156c2ad07450eb63a681a10e910e761ce86a086b70d6c27d426987ae005c09a82688747238c36b82b111bd0e7636581a10d810e4643c81a110810d6e0338526800b0014113408180d2020219fc8410e5a068443c42b385661ad219dc54d00ce15aa15fc2bf0f750c8e43b89e50e550c26155830885671bcc04f8742855f0d9c13a8294855b0ab447082b30da90ab615682af0db1056e19f832302b60584360432390821b640ac885c8623239441f81ad0e5509a60f68268857f1d0c05286b482a30bfc2a640438722010c0a8426384a6098a10fc199043d098e12f8600843726cc30c41ff821a0eb20fcc6e50dea0c3437e411d823a0e740cd83b081ab085c102405980b200bc3f94059805e0164079821b00ce0ebc336867901ba03540fc877503fe193c06b877a83f30a243bd41a7878e1cba08ac00b0fd9034e0fe82890e0d02363908833034221ba041c7ed07461e2a017c21b005e032c127402f8436016404180d301e60ccc044808d005e0f2c12e89fa805f10540798123005d022620a87e2805f1d8403082bf01b61e5c01781a70dfd020e127821a80eb069c21d405984360f4c1d780cb021601d42d1831112ea134c26c893b08ae24fc31688050112020c327835b00b2034403681148107098c0ff8083042e226413f88a28107233c0fc88c680eb01d4188821b06760c8a03ac311089e086c03a819901060f4c18883af0196097c1328726875f041c188433b82120cec2248a16849f0664127431180ce1a4c1d783928437086c21f831108a6097412689da86470c8c2bf4453849a1f4a21fc0670cda0c44084843e846708cc11c431186220f4c229862d0cfa197412680f30d16097c13288c688a70c441e9821b049a034c07980dd0d161dea1d0c2890fe50c461d083d306221914227c1070c590c461c9821b075e0ca4126820f04ca24fc4a6809b05160c8c11e89f70c9e0c4433b421b8436198a21fc44d0d1d0f4e033866d020e1a4a188c3a704120c4210dc10b04350f2e0838644875f27dc33e43a187a616da1aec0670b3a041c2d7432184fe07e6140888c80cf07e419983af01ce019c4bf8253074107e64c183cb03f218b44fb864083f3125c0fc421b843619720fcc983064210fc202835d0aca27dc0fc435d84d609b4227824f06b9113e30d826b09021274227820d04a6082c3de444f82160624194844d1312193a190c43f064203942bf4321821625fc23f893b13da0c82225c199033606743c589b70de501d60378074887f125c4c1843d04da094c1e5859904d609043ea443d9306) (ReplayFast.packedGroup 6 0x3ec0c64199833200420e4c007047d071e02b801083330c3c3cb40f18f821bdc0508744819f0bd417c856e81970bd4176823d05ea0bb4342405381a2033a00bc9eb0023014c008801680a7004402980cb08a217a2029c0cb00a601c42f440cb80ce094c4a285f080a7014c065800700a718a403385bc809703c40294007800e012a014c199005102060cc8080838b06644f941c3833225720bfc19902fd07060cc837c837f06644c741bd833224a20ddc199077506e60cc8278836f06644b141b5833220720d8c199140906b60cc8a06835306644d541a783322472058c0b10095068e0e3804a829b06640a641978382012a0cac1c50095064e0db804a82db06ec02541578386012a0a4c1bf009505160dc804a828706d4025413b832a012a09bc1b1009504ae0cc8148810b066404241238332065a08ec1d30095044e0e6804a8223050c02540fd8392012a07cc219009501ee03d804a81ef032c075c2230655038e472883f0352226a06fca03025503663f6878b03521eea004c0090245014e004805281af00241b540b180120f22047c3f504aa068c25b407980b2076c34040358c66019c2e1400f8eba1f8411a87888017086c3e44003811e001c025800f0162000c01a8079001502c6003800f098202c407b83928163003c0478007070e1054003804b0fc60a0c3e481ab0dfd023e06c8415100d01d60f380c4801f003c008c0070196012a007c007009602c4047800f00ea03640088415045a0e3c06b811d046a15e2058c08f001e01d406c800700221054116838f0162035e14184248163001c089804a811f003c03a8007124e0d84008822a801f0364007407581b2001c025807506e6036403a8007011e21ac00380eb0095023e003804b0506051203ac41902220ff406c800700961054001819706a20d6404780d704ee02c416a80750e4608c4382408f800e04440018197077e0a0c0ec821705c2122404787d881af037406f828f01c603f407c80fb01ae0e6c4c54111800e012c20a80d907120a0c088813b0eda055c49941118712038e06b8393126a038a07bc41507c1036600389210452001c02580cb044610543e8408f88f6023c17682ef0ae9023e23d857305fe1a52009c08f002601bc28984ed01c2148a06ac7b70f2e068437f4097868a0b42047c98300dd01f6106804a80df004c1ad401983960a8c025401380261054009801904ee0a0c003804b019604d4098888100de01f441588690462068c23f88b480fb04d40988247110d01be09a8131026e20c4436819b1115006600980070096032c09a8131026e0a4c20b801903fa0364173883110da068c4624019800e012c09a83b880270064009807d050201ba03ec007009604d409882a3040a04c409b827f012d01be003804b026a04c4422887f040a066c13e808e8033004c003804b026a04c409b801900de01f441781a310ce0db41448097881a0a4203ec06f048e231c14488dc80df04d409b886f05120db200cc007009604d409883650545004e09a81330026006429f821707b202540fb4019800e012c09a813100320a0413f81bc8033004c003804b026a04c406a401389be0064281801304ce146c23285168027137c003804b026a04c409b80128033137c003804b026a04c409b8265002713ac009801900de212438f401989be001c025813509d6004c0378710802f19b403385f2802b17cc033824d0cd9003e003804b02220a1c0d64009801e019c00b8193001e002400b820f04ba26cc285400f802e14044bd84fe8013005c0048015012e001c1c9820f001e01f400c8071005e1384003804b00de01c41b183550a5e0f340d3401989fe137400c897709ad006617b84f0801f001c0048363003200541aa800f13b20f3410b8a0902d9025e223801700e2140403881cf09dd005e00b836706d20d5413a800900320da404b8294802f084427f8019001e002400a84f50d9e13bc1b484e9120a12b4242801701ee0fe2108c6cf00ce147c03385250652111c17a8071068e26ec28241d18422012a088c0070222012a0b6c007009600241aa814d058d03de277820b09b903a600587ed0f5a112c3dd405983a225cc025405780ae1e5a025c04b00ce1774367804b00b2012c033825d0bb9012e07485dd04a6012a074c0f70bce09b4074816d0b7503de441804a81d3012c12881190a7e0c62025c5e5009616ec07b85e701d227542ed40f784b6099c29f825a8097012c2c2825b127e09b2025c25b04da0cbc22085ad098a11dc07b89891336267402585cb073e053c10e834c84b7179412d82f50bbd096e12d832f068e12b4242826f0bb9096e2ee825b0bce161417184230b750b8e202826c84b7096c19382e284b7107c136825b068e270c2dd426d84da0c842f38315066211842dd43318a8a120c2f243218bca0cb42a2897509b2257c1e185de84db179419685450bbe0bdc1a384a1128609b44ba85e684db09b421785dc84db177c18a826d08620c8408285ba86430ebc2f2854505ee0cb41a384ad090a0fe218ac3150bba0c8436785e6864317842f283d10816017c2ef43158bca094c15e854485c70e4c2ee80670bc50a2e1e382438d12019c306423d80ce182211bc61f00ce16e210dc3b70f6d06b63cb8807035a1bfa107c50104ba14e2003c00708a5052e36882e3014a02ac37140f387ca)))) (q (q (ReplayFast.packedGroup 6 0x88e001831081ff000c07f421d80060e4210dc003057d086600182b2804f000c013402b800600aa08bc003022d084600182a881df000c077420d80060e120ffc003112503c600180f083db000c38641eb800620420e9c0030e59072e00187288393000c3ab41c7800623220e2c00310e906b600187e6833b000c470419b8006216a0ccc00311cd065e00188a0832b000c398419180061fba0c5c003107901660018058830f000c3c54019800600620c1c0030dcd05f600188d682df000c44e416d8006232a0adc00310a5055e001889a8297000c379414380061d2a09fc0030f3d04de0018856825f000c3dd411f80061ad208ec0030e2d04660018758822b000c36f4113800621da085c0030e9903f6001884e81f7000c43e40f7800621ba075c00310c50396001874281c3000c46340dd80061d3a06cc057000609ec39540af8d0601c42fb405f8006017a044c2750111024e001815a811f000c3f4408b8126001a044c0d70859020e00187d28103000c50e4077817e0202031c1ad03250186033860280af000c3f6405380061cd2025c003055900ee00188e8805f000c3f54021800608343f5401f8006045200bc003049500460018082801f000c06c40078fe6000e00b81190436106c0088003001e105400388d30da621cc0e88091112e1d54032808a800f001c0728240802f007c00b821b000e16fc4c181ec803f086c00380e0802705dc3f14011801e10543db80210dfe0044003819d00c1004601084150dfe003c3db806300061aec008824f0836201c0098747013e007c3e4819701d5007e045811902dd004e00184150d76008437f8013032e1f24055802f003e10ac135816e803f000c20a86bb032e1f24055841b100e007c00787b700760b2c029403b80c601da009c4150836201c00186bb001e1edc01086ff00261e5c01d88090006105435d80210dfe100c3fe80ad05960cea01dc12f03be1e92010c003001e105401d804b049e055c20d87b70d761e5c3e48753100e008422d8467023e1d1c1ef83e91012014e16d87fc8097093c0ca403b800e003c20a8481075603da001c0030111006e3db879703361f22001c0030076265400d841500220fc402b403b8006265400d817c8007000c10c4013801e1054009401b81f609040078415000e074c3db88af00c1004e1c5803a8007003c03680030836004c089808903060722001c41500da004c007838b0036023c00181830022105c0e340038006087a00dc41b082a006c403403b8836044a00dc013001e01b41e0811d082a023c0e840138492106c0c08415038a201a007c2110076003c10d816d026e001c009841500a603f400d8089030e012c16c81eb05d5006e007805301da02bc00d405380a6037401d821b000e042c008844d03fd037601d821b000e064409f405380a600ee00780dd029600ea057c1ef015d00ee11581cb0436050c09b80070316087411f803a831708ac11183530396086c0078143026e06340c5822901f60662115c1e901b9088e06e841504d1087610d8007002e08da0e5c1cb0423086c0e480888397072c10d808901ba07bc0b68137000e061c10841cb801e03740a5c1ef01da02ba06ec415043610ac0b68137000e022411f80dd030e09ac0f5814b018a05ba06ec4150436001c044842707fe08a42158143026e00440f281cb00ad006e10d841b026e105400d400f81ba087410d8143000e0fc4007421d8436050c0cc401b803623f447d83df1159086e001824e8433105437f41c78526256c212401b803622c41ed83e71165071640183e70f91066620a81c682fb10540cc414d889e03f6131806700e2097c34940f382fa0712069c0d307d203ca069c8e307ce226a049c2190126021c20a80070432024c03480d301b200c407e83510299086600380d3082a10440d5421786f61eea0d5c7ed0f7606ac379410d85ae04341f383df11e5043608688f08423031416c816e83db07b400840e180ce0382029c01700ce125c2e4400f80220904029800e841f260c2a8404b805e03b40488947009603120ffc3fb0d1e0a340ff407583aa01d2086c3e311ed042e085810d0b7d0836018837f029904fe300813f0b7d0816157809882df005c21f404982de01220ffc011021607fc31a89051222264a0ffc011102610720f6c9eb095503860f680e0801f003c00841f7892e17620f6c01108f20622070c0110c6e16fc070809a82a3195403385d6824321f40d0873281471d1c05186fe820f07dc32a402f805e15c40338552805f00bc008841f02a2041c03883250a760e3424b812082a3165c0084107820e1502017c41f005e1542045c11f014a00f4045846c8253062450c83fa82471dc40d0876881d30bd40a8409381a61054074800680bf0eb436f40158bd2019c00a85bd00be07fc2a3405f80ce005449b85bc802b019c00a85870be60cbc02f8981068d017e17a85ec802b019c09185f512ea13644af80150bde017c2a389d10be5017e0768092802b019c09185f5002a0f44033840b00be17b2091c067080a151c1ab85f280c30184383411d858e044a07ec123000d03c648680fc81df1a0408e40af83da04a2054c0f101521b74057873e815302a407740a7814e1f043a280a50d6d0486090854883ef01c42e741d382fa10ca0e7c0670916175a0e6c56f00e215220e5c23f0482) (q (ReplayFast.packedGroup 6 0x6c40ed82108017002c1af801f00160d7c2088001017a02fc024401f800202fc01d4013882200ea005c00b0026087c37f86f70822004432d817902f60082009c00b03fa004c00f83fb048a091c26b83c70946129c24784b305a6084c1f682c9015e0f3c4d48254803f002c0fe803f04ca0f1c1ca800b03fa0c9c083803d0822103c06881f90cb60042005c00b0026007c02b403d80e2135c08d8421094600d419c848f090d007e13283c7044e00d4122839502122832005c411016e002a009c01f039a0d7c100811d003e0d7c10f803d08221ce418280410026035201ec01f06be00f4111805900970c14020c1d903b60b8201ec01f043e05e40004021860a015411e83d705c20c6c0f1401f8296007c060808e803f052c101803d003e038c00c80770041007e35f801e807f1bec01ec411020d009619a80ae8047019c2c0401d83ca0e82001c68b031d0006000835f000201ac00140018002025c059801d004a052c08f82990399007601f80250296047c00e80030046073410f8089013e01cc0c2817102860c1c08c4023807a0006011803f077a000400181d5037a024a01fc14b00020dda012c14b023e0074000800303b2077c01f80bb039a087c039804b0342009402081c4809701cc0c581eb00830c1c10e8185011900fe0008023000607640a5811f003a012c0ff80ad039a08540da40238022000600e8003004600040dc804a8047000c06583ef043d0006172800303fa04e402f83c1019606bc23784b1023e00040f6803f003a072c011809d0176045404381d3056205840288437097201041f640cb8006047c00080cb03720074001804b01ba087c0bb813702da07340398307038d037604e80bb0392046413081428197047c00080cb01ba04fc04f8375005d037600e81988197017c043c00302f606d202fc11f0002007402f800300ae007c0cc80870396066c0ce8089013a0dd2043c087013a032c0178261027d032e0e982cd03d9021e0ed8087032a0f6c0e9408783b20734043809f059a050a044c1cd013e07640e4403d807a000a043c1cd013e076408c405f803e000c0bd81d706fe04c4003813d047a27a404440018006075400f800302d60e0c09580010382054a00ec08702960074043800300be07340ec8218803b007402b81a5028d021e1af805f800601ac001805f003a0042035c21502b1017e10a81a6803b0e0400e829e807b085404b402581fa06840f6401d94160e0403582b70a560f1432d801d030e000c0d9822904560aac1b781670196060c012809d0176001c02f840d007a048411a80de804b000c0d9822b0452059c04381df03da04b423180d508ba10340128120819708ac11482ab0006048c0d080cb01f6103406a40cb8342059c012845b08be12e421c8499021602ec07b821f02e20e5a059c2150005021e10c81cc80d7282c1c08003037606cc32d81ff05ba021200bc2c3015d000e001806b0756000c0358087002d0216065824305d200c612680670c21000e042806b001e00c400181a8810b000c10d81cc8007015c0108003032e02140f780c8810b03ac035404980ae055c071819f0d7e044a010c08500ae02cc035804902aa00840f4801e810b01ac06e808500d203ae00c817f056903760358031001d01ae0d5806b042d02de400805280d7031403581be8043030405b8049031a03740758031036e040c01040eb818204ba06ec1930346015c0d6816f02b603ac0a080dc835b0f9c01740b381661b120ccc11f005e0ac40d640c78d9a1c6404f87508153031c05481cc818b03140cc407580ea079c0ccc2d90399034e0698016832f06641f481968333055c1ef8198832f0f740cb4049812e056409780490606059449580fe8093056409780570092047c05f83e9011d01260ac812f012e058c0b4815d030e00bc024813e82b302f408f809702b2015c060808f07ba06440ed801f03a10566181818702ce0564017892b027d05960c38165005d083e15380ae839b083c12e81cd076a1284361897904c5083e033820e839b0734033855113060732067c0cf04be0bfc12d414d8b16019c125408b811605320e6c08b039900560458014806b022c01a4267811612aa067c08b019d032e04580ca8487022c121426581160a2a131c08b087d087e045821e84bf022c344425d811615ba12dc08b0ad5095604585fa849f022c2d4424d81161a32125c08b0b4d092604585ae848f022c2ff4245811617e2120c08b0b1108fe045866c847b022c2184237811618da118c08b0c5107de0458594839f022c12241518536063404b405b80b602ba025c04b058202ba083c7c90ffa030437f410387ce015a070c07d012d02be0578253011602bc08183d3057a0382081c08b020e040c21d4107815e041c03383b10c0d041e24b80af811603842fb80af08a210ea070c08b0d06019c3024097820e019c0fb81cf011609ac04b8107048a094c07040978116041c0338151065a073c20280970a85073e0e781078116041c0a883b509421b0c4bc861e815f022c057400d801a054a113c08b0bf201c41214061811619fc17a82fb00c100ae0458015044e00aa040c08b0101034e181801e8007000c06942178006085a0d5c0030355048e0018122811b000c046422d80060c8a090c003024108ae001833e8453000c1ce40e38006038a03cc00300f1) (ReplayFast.packedGroup 5 0x1540c6802f141600ac00c402f80ea03c2016c3a5005a0a84017402d805a00cc024805c806700b401980c500d601644f840238cb6008a024c3a500fa025c024804e804703bc00c8033004500ae0f48284801b0034015405f801a185200ac00d0029016e006859080a700341234051801a0912023c00d048101160068618804f003427e402589f20036033800d06e208fa006c189120a128c49d831d09421b0c038806712f208c2002c005023e003409f815d025d0016002800d01fd008e034807e800b0604002400d800a05d400481550046079c0068026804700240028155018a018c0068024801304bc0028009003205544954009800a0e640aa81e700120314054805b00450026104800502660004029820703ca00240aa81e707320e7c022804705ca04a41948409095e12ec4df8236808f029c02f4005825e05940418155000a011c0328303070601e402881e701e6031203cc155028a0092032c047000a0a140f981e9022d011e023812e801b0034087400582aa0012006c353069e0032023c13f02be00ba013c1f1022d009608b81f101ca045c0f98051025e011c08f80c5014a05a40b1805300be009c3d88785004a1eaa013c065010600bc0c88187101a0e64189837f138a08bc2358317091a009a023c175005e07cc1f18190804b0e641bf89c5008e073c18b802480b703bc1bc8316803b035c00e4025804a016c080407781da09ac02b812680e7000402e406d841e0b7a035c09d0611018604e830480bf03240e6403b80760732014c0290399016e02d81cc80bb07440e64059812a073202bc0910399015607c81cc80a701ec0e6405181a6085a025c0010161012615583b280830b14057403f856e02ba01ec2b9015d00ee18080ae805301740574023857602ba010c02303ed007e12780670b19006e21e82488027031c00980a501561b82009c6a301421aa2007c1e702a1002e007800a802310b411e400f8022021419b809501090006000800f010a0d0c005400f8026003c00081cd003602bc1af82e50cb606ac10f817902f60b0200dc2fd05e6090a009c00f00020e0c17281bb010a0b740054011839a033c17c806701d2090a007c011001e004400082e50822014c00d835f0052254c042401180020b9400884110026021400582dd066e06ec0e180b9041a0b02009c1cd06be03540ec80a280230004009835f0021004e172808500160b7419b80b500f1002e057806105e2090a000c00b00da007c0088013004200040618179043d0086005801f00da06aa00fc013001601b42088001003e0e0c07987e2803f014c06a80c30095004e009800b00da036411682230002))) (q (q (ReplayFast.packedGroup 4 0x22015c007047a00f4015834b094a127401f849b013500fe0118076807b008c03b8266803b07d400e400d801a0072007c49f001d00de138800e806b0b240074033840e0072017c253003900b6167800e80570bd4007401984e60072004c01d0012003c00c805900d9008e004801d801e014c17a834b094a127401183a280330bc40474017853a003a002c041000a005a007c051001e006402b8019003a0c2c0a640238936005200ec1f50485006601a801393d60052004c35704160024129861b04ae11f402286c312f2099c082826b00c205f2007c3570485002617c82ff04850016016803f007a196c00c802b001e196c015801902760024016803f007a00140c68013003a0e04011401d826a0072009c019005a00f401f865b005600140c681e50012008c04581490025006632d800500fa0062002c005012d006600c8a0b01e100ae0708005805a00fc01e865b012600bc0ef81dd024a00bc32d802d007a00fc00481dd03c200140158047006600dc35c40478d5a00de026802100b60964023403382ce047a015c099005500be32d802d007a00fc14b4005805a196c002803d007e00dc04981e103aa077408b80cd01b60814015c01114210026004802d007a00fc32d802b0126025a004c05d0056025c32d8008805700b401e865b007e) (ReplayFast.packedGroup 3 0xcc0058333004a009c01880e7005e102425d84c308e2124425982390476003c1f582a50086118c11280368003003401580130066025c0148073073e039c0178001120e12ec238823b029e000a000c00d0002005c0178009006200d407380130066025c0398029073e12541f383f70032006c23b8239047608840a783d50222054200dc00d088a0cf200cc02f0016005402f8473061a123c0164017803a0032002c00106360c7c0024013805e004a00ac00d01ce08cc00a4013801a006407a8014801b00ac011803b0012007c02d80130042015c00b801b04d623ac006403b805610d402d402b802600ac00a40098076)) (q (ReplayFast.packedGroup 2 0x1294238849d02e600542034001802600cc04b800b000e00040088003095e10d41cf80290009000e0068007000200441ff840100e601bc02580e7005e04341cf899b09761b0c238823b029e07ec4dc805704cd000600583cf00020e9400483d7000500261d284ae80030f3c0058009000212bc001c00d0026) (ReplayFast.packedGroup 1 0x204011800d06660004128800304d6099c26389b90072115423a80148007003412883b50942)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14104 : (runProg 6 (evenMask 217) (s14104,get4 s14104 0) p14104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h29 h30 h56 h60 h64 h78 h80 h87 h90 h91 h93 h110 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s14104 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7389 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,(R u107 Z3042 107),(R Z5156 u78 78)⟩,⟨⟨(R Z296 u102 102),(R Z7611 u64 64),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1660,Z3616,(R Z5755 u106 106)⟩,⟨(R Z613 u80 80),Z2082,(R Z4188 u78 78),Z6933⟩,⟨Z1031,(R u113 Z2554 113),(R Z4904 u78 78),(R (R Z7264 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7424 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1254,(R (R Z3232 u59 59) u64 64),(R Z5200 u102 102)⟩,⟨⟨Z356,(R Z7657 u30 30),Z356,Z356⟩,(R Z1780 u102 102),Z3758,(R Z6722 u30 30)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R u107 Z2239 107),Z4564,(R (R Z6992 u28 28) u30 30)⟩,⟨Z1101,(R u60 (R u56 Z2633 56) 60),(R (R Z4985 u90 90) u106 106),(R (R Z7316 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7456 u30 30),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1462 u90 90) u91 91) u124 124),Z3433,(R (R Z5298 u106 106) u112 112)⟩,⟨⟨Z395,(R Z7701 u30 30),Z395,Z395⟩,Z1886,Z3861,(R Z6784 u30 30)⟩,⟨Z921,(R u45 (R u43 Z2393 43) 45),(R Z4751 u78 78),(R (R (R Z7058 u16 16) u28 28) u80 80)⟩,⟨Z1132,Z2734,(R Z5064 u78 78),(R (R Z7337 u16 16) u80 80)⟩⟩,⟨⟨⟨Z190,(R Z7568 u28 28),Z190,Z190⟩,(R u29 Z1588 29),Z3498,(R Z5468 u112 112)⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R Z7777 u30 30),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,(R (R Z2046 u101 101) u111 111),(R Z4032 u112 112),Z6893⟩,⟨Z999,(R u113 Z2515 113),(R Z4828 u90 90),(R (R (R Z7187 u16 16) u64 64) u80 80)⟩,⟨(R u87 Z1181 87),(R u56 Z2846 56),(R Z5095 u78 78),(R (R (R Z7360 u16 16) u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1220 56),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R Z5165 u78 78) u102 102)⟩,⟨⟨Z300,(R Z7633 u28 28),Z300,Z300⟩,Z1669,Z3632,(R (R Z5763 u102 102) u112 112)⟩,⟨(R u45 Z622 45),(R (R (R Z2101 u102 102) u112 112) u120 120),(R Z4232 u106 106),Z6942⟩,⟨Z1036,(R u113 Z2558 113),(R Z4911 u78 78),(R (R (R Z7297 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7432,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R Z3260 u111 111) u125 125),(R Z5237 u90 90)⟩,⟨⟨Z363,Z7664,Z363,Z363⟩,(R u107 Z1818 107),Z3762,Z6740⟩,⟨(R (R Z776 u77 77) u111 111),(R u60 (R u43 Z2245 43) 60),(R Z4572 u112 112),(R Z7002 u30 30)⟩,⟨Z1108,(R u60 Z2648 60),Z5014,(R (R Z7321 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7484,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u29 Z1489 29) u30 30),Z3451,(R Z5322 u112 112)⟩,⟨⟨(R Z404 u80 80),(R (R Z7734 u28 28) u30 30),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u45 Z1892 45),Z3866,Z6801⟩,⟨Z932,(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z4758 u78 78),(R Z7073 u30 30)⟩,⟨Z1142,(R u126 Z2769 126),(R Z5072 u78 78),(R (R (R Z7342 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7577 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1608,Z3519,(R Z5610 u90 90)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z7786 u30 30) u64 64),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R u56 Z2052 56),(R Z4124 u78 78),(R (R Z6917 u16 16) u80 80)⟩,⟨Z1008,(R u113 Z2520 113),Z4859,(R Z7193 u30 30)⟩,⟨(R u87 Z1187 87),(R u56 Z2856 56),(R (R Z5117 u78 78) u90 90),(R (R (R Z7364 u16 16) u30 30) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7402 u30 30),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1230 87),(R u126 (R u110 Z3198 110) 126),(R (R Z5173 u78 78) u112 112)⟩,⟨⟨(R u87 Z334 87),(R Z7647 u28 28),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u49 (R u1 Z1688 1) 49),Z3680,(R Z5778 u106 106)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z2178 u46 46),Z4368,(R Z6962 u30 30)⟩,⟨Z1042,(R u49 Z2591 49),(R (R Z4916 u78 78) u112 112),(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7443 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1316,(R (R (R Z3315 u112 112) u120 120) u124 124),Z5268⟩,⟨⟨Z372,(R Z7684 u64 64),Z372,Z372⟩,Z1853,Z3827,(R (R Z6767 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u60 (R u43 Z2250 43) 60),(R Z4656 u112 112),(R Z7006 u30 30)⟩,⟨Z1123,(R Z2677 u120 120),(R Z5035 u102 102),(R (R Z7327 u16 16) u80 80)⟩⟩,⟨⟨⟨Z164,(R Z7502 u28 28),Z164,Z164⟩,Z1572,Z3460,(R Z5351 u90 90)⟩,⟨⟨Z459,(R Z7744 u28 28),Z459,Z459⟩,(R Z1965 u46 46),Z3881,(R Z6828 u64 64)⟩,⟨(R Z959 u23 23),(R u113 Z2507 113),(R (R Z4763 u78 78) u112 112),Z7110⟩,⟨Z1146,(R u56 Z2795 56),(R Z5079 u78 78),(R (R (R Z7352 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z262,(R Z7593 u28 28),Z262,Z262⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z3572,(R (R Z5620 u90 90) u112 112)⟩,⟨⟨(R u107 Z551 107),Z7808,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u56 Z2061 56),(R (R Z4160 u78 78) u102 102),(R (R (R Z6922 u16 16) u28 28) u80 80)⟩,⟨Z1020,(R u49 Z2528 49),Z4867,(R Z7218 u30 30)⟩,⟨(R u87 Z1191 87),(R u113 Z2928 113),(R (R (R Z5121 u78 78) u90 90) u106 106),(R (R (R Z7368 u16 16) u30 30) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7414 u30 30),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1239,(R u126 (R u110 Z3203 110) 126),(R (R Z5186 u78 78) u112 112)⟩,⟨⟨(R u87 Z343 87),(R Z7652 u30 30),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1742,Z3715,(R (R Z5827 u102 102) u106 106)⟩,⟨Z724,(R u107 Z2228 107),(R (R Z4452 u90 90) u112 112),Z6974⟩,⟨Z1095,(R u113 Z2605 113),(R Z4932 u112 112),(R (R Z7307 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7451 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u27 Z1383 27) u28 28) u59 59),Z3357,Z5276⟩,⟨⟨Z385,(R Z7693 u28 28),Z385,Z385⟩,Z1876,Z3854,(R (R Z6774 u16 16) u80 80)⟩,⟨Z883,(R u45 Z2310 45),(R Z4708 u112 112),(R Z7026 u64 64)⟩,⟨Z1128,(R u49 Z2694 49),(R Z5057 u78 78),(R (R (R Z7333 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨Z184,(R Z7526 u28 28),Z184,Z184⟩,(R u27 Z1578 27),Z3467,(R (R Z5403 u106 106) u112 112)⟩,⟨⟨Z478,(R Z7772 u30 30),Z478,Z478⟩,Z2017,Z3885,(R Z6851 u30 30)⟩,⟨Z992,(R u113 Z2511 113),Z4774,(R Z7140 u30 30)⟩,⟨(R u87 Z1177 87),(R Z2834 u120 120),(R Z5087 u78 78),(R (R (R Z7356 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨Z276,(R Z7600 u30 30),Z276,Z276⟩,Z1653,Z3579,(R (R (R Z5638 u90 90) u106 106) u112 112)⟩,⟨⟨Z594,(R Z7814 u64 64),Z594,Z594⟩,(R u56 Z2065 56),(R (R Z4169 u78 78) u112 112),(R (R Z6927 u16 16) u80 80)⟩,⟨Z1027,(R u113 Z2549 113),(R Z4884 u112 112),(R Z7238 u28 28)⟩,⟨(R u87 Z1196 87),(R u60 Z2962 60),(R (R Z5149 u78 78) u102 102),(R (R (R Z7382 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u56 Z1216 56),(R (R Z3047 u91 91) u124 124),(R (R Z5157 u78 78) u102 102)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z7628,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,Z1662,Z3618,(R Z5756 u112 112)⟩,⟨(R Z614 u80 80),(R (R (R Z2096 u102 102) u112 112) u120 120),(R Z4202 u90 90),Z6934⟩,⟨Z1032,(R u113 Z2555 113),(R Z4905 u78 78),(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7425 u30 30),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 (R u27 Z1255 27) 29),(R (R Z3234 u59 59) u64 64),(R Z5202 u106 106)⟩,⟨⟨Z357,(R (R Z7659 u30 30) u64 64),Z357,Z357⟩,(R (R Z1782 u102 102) u106 106),Z3759,Z6723⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R u107 Z2240 107),(R Z4566 u106 106),(R Z6999 u28 28)⟩,⟨Z1102,(R u60 (R u56 Z2639 56) 60),(R (R Z4986 u90 90) u112 112),(R (R Z7317 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7457 u30 30),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1463 u90 90) u91 91) u124 124),Z3434,(R Z5302 u106 106)⟩,⟨⟨Z398,(R (R Z7704 u30 30) u64 64),Z398,Z398⟩,Z1887,Z3862,Z6788⟩,⟨Z922,(R u45 (R u43 Z2394 43) 45),(R Z4752 u78 78),(R (R (R Z7059 u16 16) u30 30) u80 80)⟩,⟨Z1135,(R u56 Z2737 56),(R (R Z5065 u78 78) u102 102),(R (R Z7338 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7569 u30 30),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u27 Z1591 27),Z3500,(R Z5502 u112 112)⟩,⟨⟨Z512,(R Z7782 u30 30),Z512,Z512⟩,(R (R Z2048 u101 101) u111 111),Z4048,(R Z6900 u64 64)⟩,⟨Z1001,(R u113 Z2516 113),(R (R Z4832 u90 90) u106 106),Z7189⟩,⟨(R u87 Z1182 87),(R u56 Z2847 56),(R (R Z5096 u78 78) u106 106),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u56 Z1221 56),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5166 u78 78) u102 102) u106 106)⟩,⟨⟨(R Z321 u23 23),(R Z7642 u64 64),(R Z321 u23 23),(R Z321 u23 23)⟩,(R Z1672 u80 80),Z3633,(R Z5768 u106 106)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u45 (R u43 Z2103 43) 45),(R Z4236 u112 112),(R Z6945 u64 64)⟩,⟨Z1037,(R u49 Z2576 49),(R (R Z4913 u78 78) u102 102),(R (R (R Z7298 u16 16) u30 30) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7433 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1304 u90 90) u91 91),(R (R Z3261 u111 111) u125 125),(R (R Z5241 u90 90) u106 106)⟩,⟨⟨Z365,(R Z7666 u64 64),Z365,Z365⟩,Z1837,Z3763,(R Z6747 u64 64)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2246 43),Z4588,(R Z7003 u30 30)⟩,⟨Z1111,Z2664,(R Z5015 u106 106),(R (R (R Z7322 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨Z141,(R Z7485 u64 64),Z141,Z141⟩,(R (R u29 Z1490 29) u30 30),Z3452,Z5326⟩,⟨⟨(R Z405 u80 80),(R (R Z7736 u28 28) u30 30),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1959,Z3868,(R Z6809 u30 30)⟩,⟨(R Z933 u90 90),(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z4759 u78 78),(R Z7086 u30 30)⟩,⟨Z1143,(R u126 Z2778 126),(R Z5073 u78 78),(R (R (R Z7343 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7579 u30 30),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u87 Z1618 87),Z3521,(R (R Z5611 u90 90) u106 106)⟩,⟨⟨(R u107 Z542 107),(R Z7787 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,Z2053,(R (R Z4138 u78 78) u90 90),(R (R Z6918 u16 16) u80 80)⟩,⟨Z1016,(R u113 Z2521 113),(R Z4860 u102 102),Z7198⟩,⟨(R u87 Z1188 87),(R (R u56 Z2861 56) u64 64),(R (R Z5118 u78 78) u90 90),(R (R (R Z7365 u16 16) u30 30) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7406,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u87 Z1232 87),(R u126 Z3199 126),(R Z5177 u78 78)⟩,⟨⟨Z335,(R Z7648 u28 28),Z335,Z335⟩,(R u113 (R u65 Z1714 65) 113),Z3684,(R Z5782 u112 112)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R u43 Z2212 43),(R Z4430 u90 90),Z6967⟩,⟨(R Z1065 u23 23),(R u113 Z2602 113),(R Z4924 u90 90),(R (R Z7303 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7444 u28 28) u30 30),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1317,Z3322,(R Z5269 u102 102)⟩,⟨⟨Z380,(R Z7686 u64 64),Z380,Z380⟩,Z1856,Z3829,(R (R (R Z6769 u16 16) u28 28) u80 80)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u60 (R u43 Z2252 43) 60),Z4672,(R Z7007 u30 30)⟩,⟨Z1125,(R (R Z2679 u120 120) u124 124),(R (R Z5042 u106 106) u112 112),(R (R Z7328 u16 16) u80 80)⟩⟩,⟨⟨⟨Z172,(R Z7503 u30 30),Z172,Z172⟩,(R u29 (R u27 Z1573 27) 29),Z3462,Z5373⟩,⟨⟨Z471,(R (R Z7765 u28 28) u64 64),Z471,Z471⟩,(R Z1967 u46 46),Z3882,(R (R Z6847 u28 28) u64 64)⟩,⟨(R Z986 u91 91),(R u113 Z2508 113),(R Z4767 u78 78),(R Z7117 u64 64)⟩,⟨Z1147,(R u87 Z2828 87),(R Z5081 u78 78),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80)⟩⟩,⟨⟨⟨Z263,(R (R Z7596 u28 28) u64 64),Z263,Z263⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),Z3574,(R (R (R Z5627 u90 90) u102 102) u112 112)⟩,⟨⟨Z565,Z7809,Z565,Z565⟩,Z2062,(R Z4164 u78 78),(R (R (R Z6923 u16 16) u30 30) u80 80)⟩,⟨Z1024,(R u49 Z2529 49),(R Z4876 u102 102),Z7223⟩,⟨(R u87 Z1192 87),(R u113 Z2934 113),(R (R (R Z5122 u78 78) u90 90) u112 112),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7419,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1241,(R u126 (R u110 Z3204 110) 126),Z5193⟩,⟨⟨(R u87 Z346 87),(R Z7654 u30 30),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1754,Z3716,(R (R Z5831 u102 102) u112 112)⟩,⟨(R Z746 u16 16),(R u107 Z2229 107),(R Z4466 u90 90),Z6978⟩,⟨Z1096,(R u113 Z2616 113),(R Z4960 u106 106),(R (R Z7308 u16 16) u80 80)⟩⟩,⟨⟨⟨Z87,(R (R Z7452 u28 28) u64 64),Z87,Z87⟩,(R (R (R u27 Z1385 27) u28 28) u59 59),Z3372,(R Z5285 u102 102)⟩,⟨⟨Z389,(R Z7695 u28 28),Z389,Z389⟩,Z1882,Z3858,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩,⟨Z894,(R u45 Z2311 45),(R Z4733 u78 78),(R Z7033 u64 64)⟩,⟨Z1129,(R u113 Z2708 113),(R Z5058 u78 78),(R (R (R Z7334 u16 16) u30 30) u80 80)⟩⟩,⟨⟨⟨Z185,(R Z7532 u30 30),Z185,Z185⟩,(R u27 Z1579 27),Z3488,(R Z5433 u90 90)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z7773 u30 30),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z2032,Z3886,(R Z6862 u64 64)⟩,⟨Z993,(R u113 Z2512 113),(R Z4778 u106 106),(R (R Z7175 u16 16) u80 80)⟩,⟨(R u87 Z1178 87),(R u56 Z2841 56),(R (R Z5089 u78 78) u90 90),(R (R (R Z7357 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨Z285,(R Z7601 u30 30),Z285,Z285⟩,Z1655,Z3591,(R (R Z5642 u90 90) u106 106)⟩,⟨⟨Z605,(R Z7845 u64 64),Z605,Z605⟩,(R u56 Z2066 56),(R (R Z4170 u78 78) u112 112),(R (R Z6928 u16 16) u80 80)⟩,⟨Z1028,(R u113 Z2550 113),(R (R Z4889 u106 106) u112 112),(R (R Z7248 u28 28) u30 30)⟩,⟨(R u87 Z1199 87),(R Z2971 u62 62),(R Z5150 u78 78),(R (R Z7383 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7392 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 Z1217 56),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z5160 u78 78) u112 112)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z7629 u64 64),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1664,Z3619,(R Z5761 u102 102)⟩,⟨(R Z616 u80 80),(R (R (R Z2099 u102 102) u112 112) u120 120),Z4216,(R Z6936 u28 28)⟩,⟨Z1033,(R u113 Z2556 113),(R Z4906 u78 78),(R (R Z7294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7429,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 (R u27 Z1267 27) 29),(R (R Z3236 u59 59) u64 64),(R Z5203 u112 112)⟩,⟨⟨Z359,Z7662,Z359,Z359⟩,(R u43 Z1801 43),Z3760,(R Z6730 u64 64)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z4568 u106 106),(R (R Z7000 u28 28) u64 64)⟩,⟨Z1105,(R u60 (R u56 Z2645 56) 60),(R Z4990 u90 90),(R (R (R Z7319 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7460 u30 30) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1464 u91 91) u124 124),Z3437,(R Z5306 u112 112)⟩,⟨⟨(R Z400 u80 80),(R Z7729 u64 64),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1888,Z3863,Z6794⟩,⟨(R Z930 u90 90),(R u45 (R u43 Z2395 43) 45),(R Z4753 u78 78),(R (R Z7062 u16 16) u80 80)⟩,⟨Z1138,(R u56 Z2746 56),(R (R Z5067 u78 78) u106 106),(R (R Z7339 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7574,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z1606 87),Z3501,(R Z5608 u90 90)⟩,⟨⟨(R u43 Z519 43),(R Z7783 u30 30),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2049,Z4084,(R (R Z6901 u16 16) u80 80)⟩,⟨Z1002,(R u113 Z2517 113),(R (R Z4833 u90 90) u112 112),Z7190⟩,⟨(R u87 Z1185 87),(R u56 Z2852 56),(R (R Z5097 u78 78) u112 112),(R (R (R Z7362 u16 16) u30 30) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7399,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1228 87),(R u126 Z3195 126),(R (R (R Z5167 u78 78) u102 102) u112 112)⟩,⟨⟨Z328,(R (R Z7643 u28 28) u30 30),Z328,Z328⟩,(R Z1675 u80 80),Z3635,(R Z5769 u112 112)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2175,Z4252,(R Z6950 u30 30)⟩,⟨Z1038,(R u49 Z2579 49),(R Z4914 u78 78),(R (R Z7300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7434 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1305 u90 90) u93 93),(R (R Z3263 u111 111) u125 125),(R (R Z5242 u90 90) u112 112)⟩,⟨⟨Z366,(R Z7681 u64 64),Z366,Z366⟩,Z1849,Z3764,(R (R Z6764 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u60 (R u43 Z2248 43) 60),Z4620,(R Z7004 u30 30)⟩,⟨Z1114,(R (R Z2675 u120 120) u124 124),(R Z5016 u112 112),(R (R (R Z7323 u16 16) u30 30) u80 80)⟩⟩,⟨⟨⟨Z158,(R Z7488 u64 64),Z158,Z158⟩,(R u126 Z1560 126),Z3454,(R (R Z5344 u90 90) u102 102)⟩,⟨⟨(R u65 Z440 65),(R (R Z7739 u28 28) u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1962,Z3875,Z6821⟩,⟨(R Z934 u90 90),(R u49 Z2505 49),(R (R Z4760 u78 78) u102 102),(R Z7098 u30 30)⟩,⟨Z1144,(R (R Z2783 u102 102) u120 120),(R (R Z5075 u78 78) u90 90),(R (R (R Z7344 u16 16) u30 30) u80 80)⟩⟩,⟨⟨⟨Z247,(R Z7587 u64 64),Z247,Z247⟩,Z1625,Z3524,(R (R Z5612 u90 90) u112 112)⟩,⟨⟨(R u107 Z545 107),(R Z7788 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u56 Z2057 56),(R Z4150 u78 78),(R (R Z6919 u16 16) u80 80)⟩,⟨Z1017,(R u49 Z2525 49),(R Z4862 u106 106),(R Z7201 u64 64)⟩,⟨(R u87 Z1189 87),(R (R u56 Z2864 56) u64 64),(R (R (R Z5119 u78 78) u90 90) u102 102),(R (R (R Z7366 u16 16) u30 30) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7411,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1233 87),(R u126 (R u110 Z3200 110) 126),(R (R (R Z5178 u78 78) u106 106) u112 112)⟩,⟨⟨(R u87 Z336 87),(R Z7650 u28 28),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u113 (R u65 Z1720 65) 113),Z3708,(R (R Z5818 u102 102) u112 112)⟩,⟨(R (R Z696 u30 30) u46 46),(R u43 Z2214 43),(R Z4444 u90 90),(R Z6970 u64 64)⟩,⟨(R u87 Z1072 87),(R u113 Z2603 113),Z4927,(R (R Z7304 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7448 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1327,Z3339,(R Z5271 u106 106)⟩,⟨⟨Z382,(R Z7687 u64 64),Z382,Z382⟩,Z1869,Z3830,(R (R (R Z6770 u16 16) u30 30) u80 80)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2277 107),(R (R Z4676 u106 106) u112 112),(R (R Z7008 u30 30) u64 64)⟩,⟨Z1126,(R (R Z2680 u120 120) u124 124),(R Z5046 u106 106),(R (R Z7330 u16 16) u80 80)⟩⟩,⟨⟨⟨Z176,Z7507,Z176,Z176⟩,(R u29 Z1575 29),Z3463,(R Z5377 u112 112)⟩,⟨⟨Z472,(R (R Z7768 u28 28) u64 64),Z472,Z472⟩,(R Z1969 u46 46),Z3883,(R Z6849 u30 30)⟩,⟨Z989,(R u113 Z2509 113),Z4768,(R (R Z7136 u28 28) u64 64)⟩,⟨(R u87 Z1175 87),(R u87 Z2831 87),(R (R Z5082 u78 78) u106 106),(R (R (R Z7354 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨Z267,(R Z7598 u30 30),Z267,Z267⟩,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z3575,(R (R Z5631 u90 90) u102 102)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z7811 u64 64),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u56 Z2063 56),(R (R Z4166 u78 78) u106 106),(R (R Z6925 u16 16) u80 80)⟩,⟨Z1025,(R u49 Z2530 49),(R (R Z4878 u102 102) u112 112),(R Z7229 u30 30)⟩,⟨(R u87 Z1193 87),(R (R Z2942 u105 105) u125 125),(R (R Z5126 u78 78) u90 90),(R (R Z7373 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7421,Z35,Z35⟩,Z1244,(R u126 (R Z3206 u125 125) 126),(R Z5195 u90 90)⟩,⟨⟨Z353,(R Z7655 u30 30),Z353,Z353⟩,Z1755,Z3735,(R (R Z5856 u106 106) u112 112)⟩,⟨(R Z747 u16 16),(R u107 Z2230 107),Z4556,(R Z6981 u64 64)⟩,⟨Z1098,(R u113 Z2617 113),(R Z4981 u90 90),(R (R (R Z7310 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7454 u30 30),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1456,Z3388,(R (R Z5286 u102 102) u106 106)⟩,⟨⟨Z391,(R (R Z7696 u28 28) u64 64),Z391,Z391⟩,Z1884,Z3859,Z6779⟩,⟨Z906,(R (R u45 Z2312 45) u46 46),(R Z4738 u90 90),(R (R Z7053 u16 16) u80 80)⟩,⟨Z1130,(R u113 Z2714 113),(R (R Z5060 u78 78) u90 90),(R (R Z7335 u16 16) u80 80)⟩⟩,⟨⟨⟨Z186,(R Z7534 u30 30),Z186,Z186⟩,(R u29 (R u27 Z1584 27) 29),Z3489,(R (R Z5438 u90 90) u112 112)⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R (R Z7775 u30 30) u64 64),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,(R (R Z2043 u101 101) u111 111),(R Z3980 u78 78),(R (R Z6885 u16 16) u80 80)⟩,⟨Z995,(R u113 Z2513 113),(R Z4786 u90 90),(R (R (R Z7178 u16 16) u28 28) u80 80)⟩,⟨(R u87 Z1179 87),(R u56 Z2843 56),(R Z5092 u78 78),(R (R (R Z7358 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z7603 u30 30),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1656,Z3614,(R (R Z5646 u90 90) u112 112)⟩,⟨⟨Z607,(R Z7847 u64 64),Z607,Z607⟩,Z2067,(R (R Z4171 u78 78) u112 112),(R (R Z6930 u16 16) u80 80)⟩,⟨Z1029,(R u113 Z2551 113),(R Z4893 u106 106),(R Z7255 u28 28)⟩,⟨Z1201,(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R Z5151 u78 78) u106 106),(R (R (R Z7387 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 Z1219 56),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z5164 u78 78)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z7632 u64 64),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,Z1666,Z3620,(R (R Z5762 u102 102) u106 106)⟩,⟨(R Z617 u80 80),(R (R Z2100 u112 112) u120 120),Z4228,(R Z6937 u30 30)⟩,⟨Z1035,(R u113 Z2557 113),(R (R Z4908 u78 78) u90 90),(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7430,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R Z3258 u111 111) u125 125),Z5207⟩,⟨⟨Z360,Z7663,Z360,Z360⟩,(R u107 Z1815 107),Z3761,(R (R Z6732 u16 16) u80 80)⟩,⟨(R (R Z775 u80 80) u111 111),(R u43 Z2243 43),(R Z4570 u112 112),(R Z7001 u30 30)⟩,⟨Z1107,(R u60 (R u56 Z2646 56) 60),(R Z5013 u102 102),(R (R Z7320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7467 u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1477 29),Z3439,Z5317⟩,⟨⟨(R Z403 u80 80),(R (R Z7733 u28 28) u30 30),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1889,Z3864,(R Z6797 u30 30)⟩,⟨(R Z931 u90 90),(R (R Z2457 u16 16) u46 46),(R (R Z4755 u78 78) u90 90),(R (R (R Z7067 u16 16) u64 64) u80 80)⟩,⟨Z1140,(R u56 Z2750 56),(R (R Z5068 u78 78) u112 112),(R (R Z7340 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7576,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u87 Z1607 87),Z3517,(R (R Z5609 u90 90) u102 102)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z7784 u30 30),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,Z2051,Z4120,(R Z6908 u30 30)⟩,⟨Z1005,(R u113 Z2518 113),(R Z4837 u90 90),(R Z7192 u28 28)⟩,⟨(R u87 Z1186 87),(R u56 Z2853 56),(R Z5101 u78 78),(R (R (R Z7363 u16 16) u30 30) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7401 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 Z1229 87),(R u126 (R u110 Z3196 110) 126),(R (R Z5171 u78 78) u102 102)⟩,⟨⟨Z331,(R Z7644 u28 28),Z331,Z331⟩,(R Z1676 u80 80),Z3672,(R (R Z5774 u106 106) u112 112)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z2177 u46 46),Z4276,Z6959⟩,⟨Z1040,(R u49 Z2588 49),(R (R Z4915 u78 78) u106 106),(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7435 u30 30),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1315,(R u126 Z3294 126),(R Z5246 u90 90)⟩,⟨⟨Z369,Z7683,Z369,Z369⟩,Z1850,Z3767,(R (R Z6766 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2249 43),(R (R Z4632 u102 102) u112 112),(R Z7005 u30 30)⟩,⟨(R Z1121 u30 30),(R (R Z2676 u120 120) u124 124),Z5020,(R (R Z7325 u16 16) u80 80)⟩⟩,⟨⟨⟨Z160,(R Z7492 u30 30),Z160,Z160⟩,(R (R (R Z1566 u78 78) u90 90) u93 93),Z3458,(R (R Z5347 u90 90) u112 112)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7740 u28 28) u30 30) u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1964 u46 46),Z3880,Z6824⟩,⟨Z936,(R u113 Z2506 113),(R (R Z4762 u78 78) u106 106),(R Z7109 u30 30)⟩,⟨Z1145,Z2787,(R Z5078 u78 78),(R (R Z7349 u16 16) u80 80)⟩⟩,⟨⟨⟨Z261,(R (R Z7588 u28 28) u30 30),Z261,Z261⟩,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z3528,(R Z5616 u90 90)⟩,⟨⟨(R u107 Z547 107),(R Z7791 u30 30),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u56 Z2059 56),(R Z4152 u78 78),(R (R Z6920 u16 16) u80 80)⟩,⟨Z1019,(R u49 Z2526 49),(R Z4863 u112 112),Z7215⟩,⟨(R u87 Z1190 87),(R (R u56 Z2865 56) u64 64),(R (R Z5120 u78 78) u90 90),(R (R (R Z7367 u16 16) u30 30) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7413 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z1235 87),(R u126 Z3202 126),(R (R Z5182 u78 78) u106 106)⟩,⟨⟨(R u87 Z340 87),(R (R Z7651 u28 28) u64 64),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1731,Z3710,(R (R (R Z5823 u102 102) u106 106) u112 112)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R u43 Z2225 43) u59 59),(R (R Z4450 u90 90) u112 112),(R Z6973 u30 30)⟩,⟨(R Z1093 u93 93),(R u113 Z2604 113),(R Z4931 u106 106),(R (R (R Z7306 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7449 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z1371 27),Z3351,(R Z5272 u112 112)⟩,⟨⟨Z383,(R (R Z7688 u28 28) u30 30),Z383,Z383⟩,Z1875,Z3842,(R (R Z6773 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2307 45),(R Z4692 u106 106),(R Z7015 u64 64)⟩,⟨Z1127,(R u49 Z2688 49),(R Z5050 u112 112),(R (R (R Z7331 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z178,(R (R Z7522 u28 28) u30 30),Z178,Z178⟩,(R u29 Z1576 29),Z3465,(R Z5385 u112 112)⟩,⟨⟨Z475,(R Z7770 u30 30),Z475,Z475⟩,Z2015,Z3884,(R Z6850 u30 30)⟩,⟨Z990,(R u113 Z2510 113),(R Z4771 u90 90),(R Z7138 u30 30)⟩,⟨(R u87 Z1176 87),(R u87 Z2833 87),(R (R Z5083 u78 78) u112 112),(R (R (R Z7355 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨Z270,(R Z7599 u30 30),Z270,Z270⟩,Z1652,Z3578,(R (R Z5633 u90 90) u112 112)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z7812,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2064,(R (R Z4168 u78 78) u106 106),(R (R Z6926 u16 16) u80 80)⟩,⟨Z1026,(R u49 Z2531 49),(R Z4882 u102 102),Z7234⟩,⟨(R u87 Z1195 87),Z2946,(R Z5148 u78 78),(R (R (R Z7376 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7422 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1253 u120 120),Z3211,Z5198⟩,⟨⟨Z354,(R Z7656 u30 30),Z354,Z354⟩,(R (R Z1778 u102 102) u106 106),Z3756,(R (R Z6715 u16 16) u80 80)⟩,⟨Z750,(R u107 Z2238 107),(R Z4560 u102 102),(R Z6983 u30 30)⟩,⟨Z1099,Z2628,(R (R Z4983 u90 90) u102 102),(R (R (R Z7311 u16 16) u30 30) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7455 u30 30),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1461 u90 90) u91 91) u124 124),Z3432,(R Z5291 u102 102)⟩,⟨⟨Z392,(R Z7697 u30 30),Z392,Z392⟩,Z1885,Z3860,Z6781⟩,⟨Z907,(R u45 (R u43 Z2383 43) 45),(R Z4745 u106 106),(R (R Z7056 u16 16) u80 80)⟩,⟨Z1131,(R u113 Z2720 113),(R Z5063 u78 78),(R (R Z7336 u16 16) u80 80)⟩⟩,⟨⟨⟨Z187,(R Z7545 u64 64),Z187,Z187⟩,(R u29 (R u27 Z1585 27) 29),Z3495,(R Z5467 u106 106)⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z7776 u30 30),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,(R (R Z2044 u101 101) u111 111),(R Z3998 u90 90),(R Z6892 u30 30)⟩,⟨Z996,(R u113 Z2514 113),(R Z4794 u112 112),(R (R (R Z7179 u16 16) u30 30) u80 80)⟩,⟨(R u87 Z1180 87),(R u56 Z2844 56),(R (R Z5094 u78 78) u102 102),(R (R (R Z7359 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z7604 u30 30) u64 64),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1658,Z3615,(R Z5753 u102 102)⟩,⟨⟨(R Z612 u80 80),(R Z7850 u64 64),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u56 Z2069 56),(R (R Z4172 u78 78) u112 112),(R (R (R Z6931 u16 16) u64 64) u80 80)⟩,⟨Z1030,(R u113 Z2552 113),(R Z4897 u112 112),(R (R Z7256 u28 28) u64 64)⟩,⟨(R u56 Z1214 56),(R u107 Z3037 107),(R (R Z5152 u78 78) u112 112),(R (R Z7388 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14104 ok14104)
