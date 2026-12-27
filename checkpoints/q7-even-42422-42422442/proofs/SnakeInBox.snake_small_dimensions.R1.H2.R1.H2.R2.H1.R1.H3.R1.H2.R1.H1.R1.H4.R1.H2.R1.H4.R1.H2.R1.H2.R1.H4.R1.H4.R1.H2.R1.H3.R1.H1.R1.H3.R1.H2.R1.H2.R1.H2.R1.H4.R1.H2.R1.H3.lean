import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s38749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 8560226106682844512324) (lf 57349)) (node (lf 161635054706722) (lf 9371783742546483036184) (lf 161635054706722) (lf 161635054706722)) (node (lf 8560262142083443753096) (lf 116009215361044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 6789140490831622602772) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 878296495538143256) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468623) (lf 1008916274136809500) (lf 16040468623) (lf 16040468623)) (node (lf 5436465229) (lf 1062965522482430002) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 882798996190953514) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10134659219) (lf 878304193461829676) (lf 10134659219) (lf 10134659219)) (node (lf 1515673) (lf 7527109346167288709164) (lf 1515673) (lf 1515673)) (node (lf 2023635) (lf 9002947931467330224136) (lf 2023635) (lf 2023635)) (node (lf 2105595) (lf 7674638258362913259556) (lf 2105595) (lf 2105595))) (node (node (lf 7969822186296669536392) (lf 918844288233209928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9445602264933327044768) (lf 9371864826031473524794) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 778319) (lf 1153019370537369612) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 8560090987698906873904) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 127555161325704) (lf 7822347312344609701912) (lf 127555161325704) (lf 127555161325704)) (node (lf 59928820162629) (lf 122607895838776) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 9002803822876323872788) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 107212987154460) (lf 11476885643) (lf 11476885643)) (node (lf 1450157) (lf 7527046288075924013086) (lf 1450157) (lf 1450157)) (node (lf 663625) (lf 140753327874156) (lf 663625) (lf 663625)) (node (lf 16577896691) (lf 828760198708920370) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 102258474123299) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581243) (lf 7822338316140471222316) (lf 1581243) (lf 1581243)) (node (lf 729161) (lf 1153002877862707212) (lf 729161) (lf 729161)) (node (lf 115457101795695841518534718) (lf 8707718976887310499876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1008922871206674499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853765) (lf 7822347334334842257472) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 8781587004781436207116) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326245) (lf 8707746005082144538672) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 837764092583575580) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 950373881590972452) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 9002947938064399990804) (lf 16846282987) (lf 16846282987))) (node (node (lf 112159649513604) (lf 116561319460892) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638579221) (lf 7822257243650597011486) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 765699906710355976) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 1098982773421408318) (lf 1040503) (lf 1040503))) (node (node (lf 10268893331) (lf 123156241842228) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 900825483422728244) (lf 12953575583) (lf 12953575583)) (node (lf 679963) (lf 6493992581253686394892) (lf 679963) (lf 679963)) (node (lf 3219847) (lf 140749299908646) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627843104918) (lf 1143997876691763224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 8265069198701746569292) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 828750301896310798) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 1153022671622438962) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 11611234445) (lf 864793387331960860) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929432590) (lf 1062965521945559082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 1044925284241702948) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819308695) (lf 9371864810638310735902) (lf 12819308695) (lf 12819308695)) (node (lf 729159) (lf 6567833598545164107784) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 140753327358060) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 1008913531397734458) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356228145) (lf 1008922871206674484) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 7231889365801174908940) (lf 2056347) (lf 2056347)) (node (lf 3244301) (lf 8560118005998136262698) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 7822194189957278826520) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 140751649439752) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 1153051256509267982) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 9002947957855609290808) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548869) (lf 3490125) (lf 8781695128555888640080) (lf 548869)) (node (lf 12416589989) (lf 7822284261949826400280) (lf 12416589989) (lf 12416589989)) (node (lf 5167996939) (lf 950360686377500692) (lf 5167996939) (lf 5167996939)) (node (lf 9003074085041038983332) (lf 1153011674492731412) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 864780748853870616) (lf 1138699) (lf 1138699)) (node (lf 16040583311) (lf 1008918473160097820) (lf 16040583311) (lf 16040583311)) (node (lf 5436465225) (lf 140752455090226) (lf 5436465225) (lf 5436465225)) (node (lf 7449944145) (lf 1098971778305130538) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013756563) (lf 900814488306475052) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 9371783753541599313964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023623) (lf 720654015100207116) (lf 2023623) (lf 2023623)) (node (lf 2105589) (lf 6789203550022498926628) (lf 2105589) (lf 2105589))) (node (node (lf 2080612379) (lf 1144024267454660680) (lf 2080612379) (lf 2080612379)) (node (lf 1630403) (lf 8265096210403906191418) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 8560117989505461846028) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 7010591507102250238000) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9371954879332323426328) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 130852622024787) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 8707664924895688933396) (lf 15638257865) (lf 15638257865))) (node (node (lf 1946263563) (lf 13086654492) (lf 1946263563) (lf 1946263563)) (node (lf 32439150206995) (lf 9371720695450234617886) (lf 32439150206995) (lf 32439150206995)) (node (lf 123709085573321) (lf 6493884492663606050824) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056519836713138) (lf 140749435043890) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83572884127876) (lf 105557411659811) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 8265069181109560524844) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 792721504743063564) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106334) (lf 1153035864822644772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279072873654419468) (lf 1144037461594194016) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670172896167502018) (lf 9371900858127027437632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8302034753247350751392) (lf 1153049057351761932) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260711) (lf 8781587024572645507120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 927836086473162780) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1098994318561935396) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 9003074038853966594068) (lf 15772246187) (lf 15772246187))) (node (node (lf 112161729912964) (lf 139648916504604) (lf 112161729912964) (lf 112161729912964)) (node (lf 64324987412501) (lf 7527136360068471586846) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 1044923083607834632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 1062957274937262148) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546515) (lf 139648916504628) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 1008911876090232884) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 7674584201973245181964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326211) (lf 6789194546121779052586) (lf 3326211) (lf 3326211))) (node (node (lf 106113677910169) (lf 7084261376612771282968) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893165191) (lf 9371954907919625748556) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 1071944681774759950) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 1153035865762168882) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 11879686285) (lf 954865381221548060) (lf 11879686285) (lf 11879686285)) (node (lf 131405666967695) (lf 140751649718314) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735143) (lf 140748495519780) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435940873) (lf 954849988058570782) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974287270038) (lf 9371900839435329765406) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 679959) (lf 1153018270757289992) (lf 679959) (lf 679959)) (node (lf 8255332411) (lf 6494019616045590200356) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462613) (lf 918839888039215168) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047669808) (lf 7527136375461634375738) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 1153014972490792972) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 8560145027595900534826) (lf 3440913) (lf 3440913))) (node (node (lf 1466531) (lf 864774695634239512) (lf 1466531) (lf 1466531)) (node (lf 119311039013061) (lf 950349690724188172) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 801728704534691860) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 1153051259327840312) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 1153055658985029712) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 7600959361861928157208) (lf 15637880997) (lf 15637880997)) (node (lf 15772262603) (lf 140752454844436) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 8707628896098669903892) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 927848735823216664) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176731369614) (lf 1144027563506122780) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750395977) (lf 140751649882174) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726385) (lf 855780696961564720) (lf 7315726385) (lf 7315726385))) (node (node (lf 46731190509587) (lf 918828887084392492) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819325099) (lf 7822284272944942678060) (lf 12819325099) (lf 12819325099)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 8707664933691781955620) (lf 2007261) (lf 2007261))) (node (node (lf 3959676955) (lf 1008918479804039244) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943860034904130) (lf 7600959383852160712768) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517712) (lf 8707718963693170966540) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 9002839867066505691184) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 10994736881380184383522) (lf 864777994168942620) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114897932) (lf 17181597856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 8707691946493453205524) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020136461) (lf 105564055535644) (lf 3020136461) (lf 3020136461)) (node (lf 11289920812058490978322) (lf 918821190502875166) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123159329751244) (lf 1152998479547695112) (lf 123159329751244) (lf 123159329751244)) (node (lf 7852564565) (lf 1044936279357980728) (lf 7852564565) (lf 7852564565))) (node (node (lf 116558232961156) (lf 109962102112308) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705567) (lf 9371954890327439704108) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564270233) (lf 882793497290637324) (lf 14564270233) (lf 14564270233)) (node (lf 9408965512754617893054) (lf 1153055656032239652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 83566373601304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 1153052355886694412) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 1153049059767681072) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 102258474123292) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 116009885581350) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 90170691207204) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5301854223) (lf 86864908541982) (lf 5301854223) (lf 5301854223)) (node (lf 64324987297813) (lf 9371810767442782191646) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 6567779555349635563528) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815033) (lf 1098992669026058320) (lf 7986815033) (lf 7986815033))) (node (node (lf 1237127) (lf 900822190994817082) (lf 1237127) (lf 1237127)) (node (lf 12819325087) (lf 954873077803057204) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 765688905285812236) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 8707655929791062081578) (lf 3514795) (lf 3514795))) (node (node (lf 105563922088088) (lf 8264852997332330070040) (lf 105563922088088) (lf 105563922088088)) (node (lf 40136939708425) (lf 9371954912317672259668) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1153011674090078222) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 1153055656971763762) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677795335) (lf 3408255) (lf 1677795335) (lf 1677795335)) (node (lf 130303739076749) (lf 918839882200645660) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1004403883784994864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 127554087092262) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219401) (lf 1008913529518686238) (lf 5436219401) (lf 5436219401)) (node (lf 1515577) (lf 900814488306352172) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 8707691939896383438856) (lf 974871) (lf 974871)) (node (lf 2056427) (lf 7231889378995314442276) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 954868685058244672) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248559295) (lf 9371810782835944980538) (lf 17248559295) (lf 17248559295)) (node (lf 6241755165) (lf 7674638245168773726220) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 8707908131370195288106) (lf 3178773) (lf 3178773))) (node (node (lf 10773348923200854310916) (lf 954846689523826712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595131529) (lf 1004403881369075724) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 1044923084413141012) (lf 7852564517) (lf 7852564517)) (node (lf 3227975) (lf 8707800055974254477374) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1153055660864077932) (lf 1335429)) (node (lf 15637815433) (lf 7600977376260437671960) (lf 15637815433) (lf 15637815433)) (node (lf 15772246155) (lf 122606956314666) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 7231916391796985692180) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 1008895936929988632) (lf 13624254603) (lf 13624254603)) (node (lf 4362477613) (lf 774706000816341022) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 1071984262045827155) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260282928) (lf 1062946279820984368) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46731190542357) (lf 954870334929666092) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550758555) (lf 7600959372857044434988) (lf 12550758555) (lf 12550758555)) (node (lf 5973385241) (lf 7674512144379207122956) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902529118) (lf 7674674287159932289060) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 954876383787122766) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 7600977398250670227520) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 8707745985290935238668) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 8707718983484380266544) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 954849988058529820) (lf 12550774955) (lf 12550774955)) (node (lf 130305886871749) (lf 950356289404665892) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1153025968144105492) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136196747268) (lf 112161125400604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16308986035) (lf 1144001175226843166) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 7674512142180183867400) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 140749837697080) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080579607) (lf 113260637044788) (lf 2080579607) (lf 2080579607)) (node (lf 1432213954964701214) (lf 927843783054671924) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1007709) (lf 1071944681640542220) (lf 1007709) (lf 1007709)) (node (lf 17248821441) (lf 801737494051029030) (lf 17248821441) (lf 17248821441))) (node (node (lf 105014166282383) (lf 918817891967795224) (lf 105014166282383) (lf 105014166282383)) (node (lf 4899528711) (lf 8265096218100487585864) (lf 4899528711) (lf 4899528711)) (node (lf 843843) (lf 738678309348737038) (lf 843843) (lf 843843)) (node (lf 3162419) (lf 1153055656837546032) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879686315) (lf 113254932578332) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 950360687853895722) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 828752502127525924) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671480967) (lf 878304192522305566) (lf 10671480967) (lf 10671480967)) (node (lf 11363716797751741415444) (lf 8265042151815214858270) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8117540287063797563540) (lf 6494019600652427411464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862694456) (lf 1099005863165591656) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759285257) (lf 927848738104918074) (lf 31337759285257) (lf 31337759285257)) (node (lf 2089151) (lf 1144026463994478644) (lf 2089151) (lf 2089151)) (node (lf 2056403) (lf 140746883907596) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 8707664936990316838954) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079192) (lf 7084324427007554584600) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874249) (lf 936823494854443016) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 1153019370671587342) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 8707746009480191049784) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (node (lf 11879669903) (lf 1144019866924613660) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092016033906830) (lf 1099000916437008432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 17181179942) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023082331226120) (lf 94562496708652) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362543129) (lf 1008900880973856812) (lf 4362543129) (lf 4362543129)) (node (lf 1777863) (lf 7674728314962298044424) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 6567833613938326896676) (lf 17114816699) (lf 17114816699))) (node (node (lf 119309428072601) (lf 1008911876090257472) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953460897) (lf 8265042167208377647162) (lf 12953460897) (lf 12953460897)) (node (lf 14832804045) (lf 1153018271025725452) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 1153055656434892842) (lf 3473689) (lf 3473689))) (node (node (lf 15369347237) (lf 7379535382582227583000) (lf 15369347237) (lf 15369347237)) (node (lf 7969930299079227113608) (lf 1071933684510777356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 140748226986004) (lf 15638241477) (lf 15638241477)) (node (lf 3457353) (lf 9003074061943710777406) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 1153035866970128452) (lf 90117)) (node (lf 1324114368157466630) (lf 7379562404179991855128) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663051) (lf 122606285127700) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 7674584206371291693076) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 89620398637080) (lf 13490004101) (lf 13490004101)) (node (lf 12819193999) (lf 1144024264971190300) (lf 12819193999) (lf 12819193999)) (node (lf 5436465229) (lf 1098994319501459506) (lf 5436465229) (lf 5436465229)) (node (lf 7449976937) (lf 936842191719497770) (lf 7449976937) (lf 7449976937))) (node (node (lf 10403094675) (lf 864785697394393132) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 7600896322462261133356) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1153035862943596552) (lf 1728663) (lf 1728663)) (node (lf 2056437) (lf 8707655926492527198244) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576584) (lf 927851487487967304) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 565315) (lf 7822347331036307374138) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 7010591487311040937996) (lf 1040479) (lf 1040479)) (node (lf 3440925) (lf 8707664940288851722288) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 127555698196616) (lf 8265069170114444247064) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928820162573) (lf 116011631378500) (lf 59928820162573) (lf 59928820162573)) (node (lf 860263) (lf 1153018271562596372) (lf 860263) (lf 860263))) (node (node (lf 13624500363) (lf 94568939094044) (lf 13624500363) (lf 13624500363)) (node (lf 12953460909) (lf 7600833264370896437278) (lf 12953460909) (lf 12953460909)) (node (lf 794705) (lf 140753461993582) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 1044932980823097394) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 102265520603188) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1532077) (lf 8265060173910305767468) (lf 1532077) (lf 1532077)) (node (lf 5973286937) (lf 738678309214519308) (lf 5973286937) (lf 5973286937)) (node (lf 141304358985967) (lf 1153025969217847332) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1279072873654468628) (lf 1008922877850550356) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377247941) (lf 8265069192104676802624) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441441) (lf 9002947933666353479692) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162407) (lf 9002893910262034235440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 864785690750451740) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1004417077119418404) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 1153035863748902932) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 123156241842204) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864371) (lf 8264979101420431556638) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 792721504474628104) (lf 51132995510293) (lf 51132995510293)) (node (lf 974951) (lf 140750240350270) (lf 974951) (lf 974951))) (node (node (lf 10671562903) (lf 123151745310772) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 918839882200645684) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 6567779557548658819084) (lf 1007691) (lf 1007691)) (node (lf 3227907) (lf 1062950674377408550) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104910) (lf 6346391613663047041048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503794375) (lf 9371873843126332932172) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 882793497424855054) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 8707718984583891894322) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 15906218155) (lf 900822184887795740) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644899552838074382) (lf 1071972721200316458) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1062939682751217700) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 918823944785068062) (lf 1006739465) (lf 1006739465)) (node (lf 16577454265) (lf 7822347315643144585246) (lf 16577454265) (lf 16577454265)) (node (lf 974937) (lf 7674638242969750470664) (lf 974937) (lf 974937)) (node (lf 8523833459) (lf 1099009161700474990) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573028832560988168) (lf 1144021520219095098) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 1144030862041055284) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9224371956932425629850) (lf 8560054939110678544396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326221) (lf 8707691958588081111082) (lf 3326221) (lf 3326221))) (node (node (lf 417827) (lf 8264916047727113371672) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 950340894631034892) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 738678309751390228) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 1153035866164822072) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3539277) (lf 1153049061915164752) (lf 90119)) (node (lf 11879620745) (lf 8265006119719660945432) (lf 11879620745) (lf 11879620745)) (node (lf 5302214667) (lf 950373880517230612) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 792714901499199508) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 878307490654584856) (lf 1006739467) (lf 1006739467)) (node (lf 104465417191566) (lf 1144026463994478620) (lf 104465417191566) (lf 104465417191566)) (node (lf 6510223439) (lf 1062965522885083192) (lf 6510223439) (lf 6510223439)) (node (lf 7449944113) (lf 140748898172970) (lf 7449944113) (lf 7449944113))) (node (node (lf 7748434236364146507923) (lf 900827139401121836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 7379562415175108132908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1630359) (lf 1152999579327774732) (lf 1630359) (lf 1630359)) (node (lf 2105581) (lf 7231925407792333471780) (lf 2105581) (lf 2105581))) (node (node (lf 1946378259) (lf 1144024269602144328) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 9371900854828492554298) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 8707691942095406694412) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 7674674293757002055728) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 32438613270539) (lf 774706000279355420) (lf 32438613270539) (lf 32438613270539)) (node (lf 100344827885064449117683724) (lf 130852622024799) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638241481) (lf 9002812830075578630164) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167489035) (lf 102265520603164) (lf 5167489035) (lf 5167489035)) (node (lf 63225878454323) (lf 837756396002246686) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709085556937) (lf 6789032397843495747592) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 855785095008075832) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 105564055535668) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244511) (lf 9371873825534146887724) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 801728703997820940) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 1153049058962374692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9371954901322555981888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191840) (lf 8781713105571002810380) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309863) (lf 1153035865627951152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 954857684640038940) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 1099000915631702052) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 1153051256911921172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 139646432993308) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 7600923336363444011038) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1062937482117349384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089207) (lf 1098986071956291652) (lf 2089207) (lf 2089207))) (node (node (lf 1237139) (lf 139651063988276) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 1144019866924613684) (lf 1564859) (lf 1564859)) (node (lf 1827037) (lf 8707601870102859120652) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 7010555475006696325162) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954585) (lf 7379409281792660979736) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777927) (lf 8265096221399022469198) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 1098966279539032078) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 9003074055346641010738) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 1008908577555300380) (lf 15906250925) (lf 15906250925)) (node (lf 131405532717255) (lf 140752455024682) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 93469226123302) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288440841) (lf 954849988058832926) (lf 3288440841) (lf 3288440841)) (node (lf 135252279705750) (lf 9371954882630858309662) (lf 135252279705750) (lf 135252279705750)) (node (lf 778263) (lf 7674647250169005228040) (lf 778263) (lf 778263)) (node (lf 8255266875) (lf 6567806592340562624548) (lf 8255266875) (lf 8255266875))) (node (node (lf 88520954912905) (lf 918841539252813888) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222979120) (lf 7600923351756606799930) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510321693) (lf 6567833600744187363340) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 8707718980185845383210) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 900803493190074392) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 116007872282636) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 828750302298963988) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 1153052358839484472) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1153051262549065832) (lf 1106053)) (node (lf 15637717129) (lf 7822320290746845429784) (lf 15637717129) (lf 15637717129)) (node (lf 13758980235) (lf 116009483894820) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 9002776801278559600660) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 954846689523687448) (lf 9597722763) (lf 9597722763)) (node (lf 130854635831438) (lf 1008922871206674460) (lf 130854635831438) (lf 130854635831438)) (node (lf 5436448841) (lf 140752455188542) (lf 5436448841) (lf 5436448841)) (node (lf 7315529777) (lf 882802294725836848) (lf 7315529777) (lf 7315529777))) (node (node (lf 46732801122323) (lf 927836086473162787) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824107) (lf 8265006130714777223212) (lf 12550824107) (lf 12550824107)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 8781451909986754379812) (lf 1941725) (lf 1941725))) (node (node (lf 10671579283) (lf 1144026463994478627) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 7822320312737077985344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 9002866868873060663308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 1153022671488221232) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 10994736873683535806474) (lf 900806791724777500) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 17181696160) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 8781478922788425629716) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167620109) (lf 105557613084700) (lf 5167620109) (lf 5167620109)) (node (lf 92487031319405306755432466) (lf 927828389891833886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123159329751240) (lf 720654014831771656) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852564533) (lf 1062950677867495480) (lf 7852564533) (lf 7852564533))) (node (node (lf 116558434312324) (lf 109964249595956) (lf 116558434312324) (lf 116558434312324)) (node (lf 1432179870104240158) (lf 864793387331960884) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1008925627771322520) (lf 936836692819181580) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17249067233) (lf 792726996127137830) (lf 17249067233) (lf 17249067233))) (node (node (lf 10551960982613777367054) (lf 837753097467166744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 9371864833728054919240) (lf 1630279) (lf 1630279)) (node (lf 827459) (lf 1153055654421626892) (lf 827459) (lf 827459)) (node (lf 3260715) (lf 9003074054247129382960) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 105557411659804) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 17181597734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 765702107344224292) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480971) (lf 89620801290270) (lf 10671480971) (lf 10671480971)) (node (lf 11363446580124630417428) (lf 7527172388865490616350) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510330671253) (lf 7674584199774221926408) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852597305) (lf 140751448309840) (lf 7852597305) (lf 7852597305))) (node (node (lf 1253401) (lf 900827140340645946) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 1144024264971190324) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 792710503452688396) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 9002803834970951778346) (lf 3547567) (lf 3547567))) (node (node (lf 123156108132504) (lf 9371657641756916432920) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729259986953) (lf 950336496316022792) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1153018271159943182) (lf 1925315) (lf 1925315)) (node (lf 3162431) (lf 7674701319752812838968) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1677795333) (lf 3441023) (lf 1677795333) (lf 1677795333)) (node (lf 15906218125) (lf 927847081589604380) (lf 15906218125) (lf 15906218125)) (node (lf 8191291231262545068174) (lf 950367285326413872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 129753110380582) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225005487863463944) (lf 1144021518340046878) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737953542169) (lf 918828887084269612) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 1153022668803866632) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056379) (lf 8707628904894762926116) (lf 2056379) (lf 2056379))) (node (node (lf 119307280490633) (lf 954870336271843392) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526449) (lf 7527172404258653405242) (lf 12953526449) (lf 12953526449)) (node (lf 15101305045) (lf 8560081960708442816524) (lf 15101305045) (lf 15101305045)) (node (lf 3375385) (lf 1153049059365027882) (lf 3375385) (lf 3375385))) (node (node (lf 10773348927598900822020) (lf 1008889885857579032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668971721) (lf 950367282910494732) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 1062937482922655764) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 8781587032269226901566) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 15637880969) (lf 7822338305145354944536) (lf 15637880969) (lf 15637880969)) (node (lf 8634004080183119200394) (lf 122607358967856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 7674638249566820237332) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 1008913529116033048) (lf 10403045515) (lf 10403045515)) (node (lf 4362477613) (lf 6862963501421172195358) (lf 4362477613) (lf 4362477613)) (node (lf 663629) (lf 1071984268823871592) (lf 663629) (lf 663629)) (node (lf 1657385142991847472) (lf 1071953479075741744) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46732801155093) (lf 1144008871808172067) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856939) (lf 7822320301741961707564) (lf 16845856939) (lf 16845856939)) (node (lf 6510288969) (lf 8707529812508821061644) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902398014) (lf 8707691955289546227748) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 7822338327135587500096) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 1153029266142167052) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 9002866888664269963312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 1008893184392282140) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1004399484933111844) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 1153029266679037972) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835723) (lf 112163272884252) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 7084387480700872769566) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 1153002877594271752) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 1044939577892864062) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910023) (lf 113262784528436) (lf 1677910023) (lf 1677910023)) (node (lf 106115691405471) (lf 954865381221548084) (lf 106115691405471) (lf 106115691405471)) (node (lf 761883) (lf 1098966279404814348) (lf 761883) (lf 761883)) (node (lf 141304291655872) (lf 828759092217905190) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 87421577519247) (lf 927825091356753944) (lf 87421577519247) (lf 87421577519247)) (node (lf 6912860231) (lf 9371900862525073948744) (lf 6912860231) (lf 6912860231)) (node (lf 942187) (lf 87970459992078) (lf 942187) (lf 942187)) (node (lf 3195187) (lf 7674674294856513683506) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 116553870114844) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465414) (lf 1004403883382341674) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 855774099891798052) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955783) (lf 864780749256523806) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819308723) (lf 9371846796239801221150) (lf 12819308723) (lf 12819308723)) (node (lf 9003002018649834406036) (lf 6789167505832317108232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872483031964266987576) (lf 140753058922600) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10330428896601853558792) (lf 954865386523361338) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 954876376337989684) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 6494019602851450667020) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 9002812842170206535722) (lf 3293449) (lf 3293449))) (node (node (lf 123158188531864) (lf 7379472332187444281368) (lf 123158188531864) (lf 123158188531864)) (node (lf 99135754527527676485877828) (lf 950373879711924232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 1153022669206519822) (lf 1597603) (lf 1597603)) (node (lf 3408193) (lf 1153029269094957112) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370119) (lf 89620398440472) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040468651) (lf 918844280247222300) (lf 16040468651) (lf 16040468651)) (node (lf 1712209) (lf 140751649767472) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 792727003643379754) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023082331209736) (lf 107213926858796) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1405158271937314840) (lf 1144008871808237612) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2023641) (lf 8560226073697495678984) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 6789194542823244169252) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 1008913531800387648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17248559281) (lf 9371846811632964010042) (lf 17248559281) (lf 17248559281)) (node (lf 1810645) (lf 6789203536828359393292) (lf 1810645) (lf 1810645)) (node (lf 3490073) (lf 6789203556619568693296) (lf 3490073) (lf 3490073))) (node (node (lf 15369281669) (lf 7527109335172172431384) (lf 15369281669) (lf 15369281669)) (node (lf 8560226109437932765320) (lf 1098994316951322636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 6272631656766815633428) (lf 15638241445) (lf 15638241445)) (node (lf 3539273) (lf 1153051259730493502) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 1153049061109858372) (lf 155653)) (node (lf 1324114368157466630) (lf 7527136356769936703512) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302231115) (lf 950352989795991572) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 8707601874500905631764) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490135177) (lf 107212584681496) (lf 13490135177) (lf 13490135177)) (node (lf 16040583339) (lf 927853678659469340) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412361) (lf 1099000916571226162) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976913) (lf 1044928582776586282) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 7822257251347178405932) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 1153049057083326472) (lf 2023647) (lf 2023647)) (node (lf 2056429) (lf 9002803831672416895012) (lf 2056429) (lf 2056429))) (node (node (lf 7969822190145161560200) (lf 954873085252239432) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 614467) (lf 8265069188806141919290) (lf 614467) (lf 614467)) (node (lf 778271) (lf 7231952416195958210572) (lf 778271) (lf 778271)) (node (lf 3473693) (lf 9002812845468741419056) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 127555698294920) (lf 8265096191712208519192) (lf 127555698294920) (lf 127555698294920)) (node (lf 59928551661581) (lf 129756533358700) (lf 59928551661581) (lf 59928551661581)) (node (lf 860261) (lf 6789203541226405904404) (lf 860261) (lf 860261))) (node (node (lf 7453250302387237781643) (lf 107213926793244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581233) (lf 7822194193255813709854) (lf 1581233) (lf 1581233)) (node (lf 114912858317001) (lf 720652915320127496) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 1062947379332612146) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 102259078152244) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581229) (lf 9371864818334892130348) (lf 1581229) (lf 1581229)) (node (lf 729113) (lf 87970325774348) (lf 729113) (lf 729113)) (node (lf 141304358953199) (lf 8707745998485074772004) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1279072873654468620) (lf 1144030864524427348) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 9371873836529263165504) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 1153035863212032012) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211559) (lf 1153029268558086192) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 900814488306286620) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629957) (lf 1062965521542905892) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 9003056024455457079316) (lf 16040943787) (lf 16040943787))) (node (node (lf 112161729912970) (lf 123158389325852) (lf 112161729912970) (lf 112161729912970)) (node (lf 29140480991253) (lf 9371783745845017919518) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 828750301493657608) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 936856485370658884) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893319) (lf 123158389325876) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 927847081589604404) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 6789140486433576091660) (lf 614427) (lf 614427)) (node (lf 3252619) (lf 140749836845094) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843072142) (lf 711652307498156056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512007) (lf 8265096220299510841420) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 936836692953399310) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 1153025970157371442) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125901) (lf 918836583665713180) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 1098994318964588586) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523735147) (lf 1071946882005975076) (lf 8523735147) (lf 8523735147))) (node (node (lf 3288457229) (lf 918841536971112478) (lf 3288457229) (lf 3288457229)) (node (lf 104465954128022) (lf 8265069173412979130398) (lf 104465954128022) (lf 104465954128022)) (node (lf 729111) (lf 8707655911099364409352) (lf 729111) (lf 729111)) (node (lf 8523833451) (lf 140753461575790) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330573028832560971784) (lf 900825489529700416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 1144037459110920244) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810525) (lf 8707628891700623392780) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 9002839863767970807850) (lf 3375377) (lf 3375377))) (node (node (lf 1351843) (lf 9371720692151699734552) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1004384090159480844) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 765699907515662356) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 1153051260938453072) (lf 155655)) (node (lf 15637815461) (lf 9371810764144247308312) (lf 15637815461) (lf 15637815461)) (node (lf 99740291179273090748661770) (lf 1062965520469164052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944167) (lf 6494019607249497178132) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 900827138058944536) (lf 2885787659) (lf 2885787659)) (node (lf 130854635831466) (lf 954876376337989660) (lf 130854635831466) (lf 130854635831466)) (node (lf 6510223439) (lf 140751649833016) (lf 6510223439) (lf 6510223439)) (node (lf 7449747505) (lf 801737501433020464) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 918828887084204067) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 7527136367765052981292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023575) (lf 720657313635139596) (lf 2023575) (lf 2023575)) (node (lf 2105565) (lf 7674647265562168016932) (lf 2105565) (lf 2105565))) (node (node (lf 1946378251) (lf 954875282128011340) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 9002839847275296391180) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 8560118009296671146032) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861259) (lf 86864908501020) (lf 58827831861259) (lf 58827831861259)) (node (lf 100344827939109294114947084) (lf 134154579869812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 1153019371074240532) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143932939) (lf 107214866432028) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289668610479358230546) (lf 864777994169122846) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1008921229322191048) (lf 7674476113383164837896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852679253) (lf 882806692772347960) (lf 7852679253) (lf 7852679253))) (node (node (lf 116558434312338) (lf 105557613084724) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956091) (lf 8265096202707324796972) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 828750301762093068) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099197104318) (lf 9003074047650059616292) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 711652306021744664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 7600977402648716738632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005126304) (lf 9003074034455920082956) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 8707908134668730171440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1008900880973791260) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 140751649669156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1153052356423565332) (lf 1941613) (lf 1941613))) (node (node (lf 2080497675) (lf 139651063988252) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 1098966279136378888) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023655) (lf 140750643003460) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 864793393975787578) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 918844280247222324) (lf 12819325087) (lf 12819325087)) (node (lf 1810643) (lf 9002749775282748817420) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 7231916403891613597738) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454623) (lf 7526983234382605828120) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 9371900865823608832078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 140748226936846) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1153051258925187122) (lf 3359035) (lf 3359035)))) (node (node (node (lf 891795199122014343) (lf 3359103) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 11611185293) (lf 1144016568389681180) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717199) (lf 950357389721616432) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735119) (lf 96767761055782) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435924489) (lf 954870333990141982) (lf 5435924489) (lf 5435924489)) (node (lf 135252682408086) (lf 837764092583641132) (lf 135252682408086) (lf 135252682408086)) (node (lf 974919) (lf 1153019370268934152) (lf 974919) (lf 974919)) (node (lf 2089211) (lf 6789167521225479897124) (lf 2089211) (lf 2089211))) (node (node (lf 101715631349909) (lf 927847087293972544) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575601) (lf 7822284280641524072506) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 6789194529629104635916) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 1153025969620500522) (lf 3490065) (lf 3490065))) (node (node (lf 10773132750418740527108) (lf 918817891967991832) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455598217) (lf 950352989259120652) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 855771900063236116) (lf 7315693605) (lf 7315693605)) (node (lf 3293509) (lf 1153055657374416952) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1153052362060709992) (lf 1138821)) (node (lf 12416589961) (lf 8265042148516679974936) (lf 12416589961) (lf 12416589961)) (node (lf 15772278987) (lf 122606553661476) (lf 15772278987) (lf 15772278987)) (node (lf 6912794663) (lf 6567833605142233874452) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 954846689523949592) (lf 10403029131) (lf 10403029131)) (node (lf 130854635782286) (lf 1144030862041055260) (lf 130854635782286) (lf 130854635782286)) (node (lf 5436448841) (lf 1062965523690389572) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 936845490254381104) (lf 7047094321) (lf 7047094321))) (node (node (lf 15944596496389) (lf 927836086473351212) (lf 15944596496389) (lf 15944596496389)) (node (lf 12550824091) (lf 9371810775139363586092) (lf 12550824091) (lf 12550824091)) (node (lf 5973385289) (lf 6567707499954620760076) (lf 5973385289) (lf 5973385289)) (node (lf 1153058959936815324) (lf 9002812838871671652388) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10671579275) (lf 1144026463994478659) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 8265042170506912530496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 1153025967607234572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 7674701315354766327856) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 918821190502694940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323595) (lf 950352990869733412) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960523) (lf 9002839851673342902292) (lf 7449960523) (lf 7449960523))) (node (node (lf 5167751181) (lf 107215269134364) (lf 5167751181) (lf 5167751181)) (node (lf 11289920815357025861650) (lf 954849988058710046) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123159329734856) (lf 7674485120582419595272) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 1071957877122252856) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 112161125400628) (lf 1237015) (lf 1237015)) (node (lf 1432213955031851066) (lf 900822184887795764) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 761939) (lf 1044923083876270092) (lf 761939) (lf 761939)) (node (lf 17249067201) (lf 828755793682972710) (lf 17249067201) (lf 17249067201))) (node (node (lf 88521357615247) (lf 864774695634042904) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 8265069196502723313736) (lf 5302198343) (lf 5302198343)) (node (lf 876647) (lf 7674512145478718750734) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 1153051258790969392) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 109955995041820) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 950356289807319082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 792723705108496420) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113810124955787) (lf 86865915314206) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716797751741530148) (lf 7600959365160463040542) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134704470204565) (lf 1153011673687425032) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825560) (lf 1062977066146562152) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 13745439023113) (lf 918836589504331834) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866527) (lf 927853678659469364) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056415) (lf 828739301008523276) (lf 2056415) (lf 2056415)) (node (lf 3383707) (lf 1153018273038991402) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079192) (lf 774702702281457688) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120437257) (lf 1004379691844468744) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 8781451897892126474254) (lf 1925283) (lf 1925283)) (node (lf 3244351) (lf 8707718987882426777656) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4899151881) (lf 3473791) (lf 4899151881) (lf 4899151881)) (node (lf 8707655931444491223180) (lf 954868679756480540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 1062965522348212272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 130852622024742) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080049508360) (lf 94561490010147) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4362543157) (lf 927836086473228332) (lf 4362543157) (lf 4362543157)) (node (lf 1777875) (lf 7674701293364533772296) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 9002776810074652622884) (lf 17114816755) (lf 17114816755))) (node (node (lf 119309428007061) (lf 1008911876090232867) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526433) (lf 7600959380553625829434) (lf 12953526433) (lf 12953526433)) (node (lf 15101305037) (lf 8707655913298387664908) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 9003074050948594499626) (lf 3408153) (lf 3408153))) (node (node (lf 88255274414894044026257412) (lf 1143997876691959832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035209) (lf 950373879980359692) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 1071944682177413140) (lf 15906709733) (lf 15906709733)) (node (lf 3408201) (lf 8707908142365311565886) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 101166882259080) (lf 8265060162915189489688) (lf 101166882259080) (lf 101166882259080)) (node (lf 1679437) (lf 116010423418930) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 8560081965106489327636) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 1144021517937393688) (lf 11476787339) (lf 11476787339)) (node (lf 401453) (lf 7084324430306089467934) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 1099005866588143720) (lf 6510223433) (lf 6510223433)) (node (lf 1657384043480219696) (lf 1098975076840013872) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 29139004465157) (lf 1144008874291871788) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227823600260169882) (lf 8265042159511796252716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794713) (lf 8781316788803793485836) (lf 794713) (lf 794713)) (node (lf 14093884496544365527102) (lf 9002839860469435924516) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 837756402512576650) (lf 1144027568137027662) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474209) (lf 8560226075896518934540) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260709) (lf 1153025970023153712) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 1144001175226662940) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871693) (lf 950357388916310052) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 8560226080294565445652) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 113262784528412) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089973376418857106) (lf 7379535385880762466334) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 738678308946083848) (lf 1990867) (lf 1990867)) (node (lf 134706416615636) (lf 1062953976402378814) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080563219) (lf 116561319460916) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117051) (lf 1008908577555300404) (lf 140200686117051) (lf 140200686117051)) (node (lf 680011) (lf 140748226920460) (lf 680011) (lf 680011)) (node (lf 3187075) (lf 1062946276330831910) (lf 3187075) (lf 3187075))) (node (node (lf 105014032031887) (lf 954846689523630104) (lf 105014032031887) (lf 105014032031887)) (node (lf 5302181895) (lf 9371954905720602493000) (lf 5302181895) (lf 5302181895)) (node (lf 876579) (lf 765699907113009166) (lf 876579) (lf 876579)) (node (lf 3227955) (lf 8707691962986127622194) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 123151745187868) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 950367284923760682) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 882795697656070180) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706439) (lf 878307491057238046) (lf 13892706439) (lf 13892706439)) (node (lf 12416606359) (lf 7600977379558972555294) (lf 12416606359) (lf 12416606359)) (node (lf 9002984002601856041108) (lf 7674611221371986198536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338057388088) (lf 1071986464424575084) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573011789929414664) (lf 954870335869190202) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 1008919572671742004) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 6567806579146423091212) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 1153019372550635562) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 7527046284777389129752) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 936823495659749384) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 8560226076996030562318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 8560226100085774745656) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490004103) (lf 107212584484888) (lf 13490004103) (lf 13490004103)) (node (lf 12819243151) (lf 927851479636181020) (lf 12819243151) (lf 12819243151)) (node (lf 44535523156041) (lf 140752455073840) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 801734202898137130) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 837764092583575587) (lf 1204243) (lf 1204243)) (node (lf 1581241) (lf 7084387488397454164012) (lf 1581241) (lf 1581241)) (node (lf 1777815) (lf 8707800026287440527368) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 7010555471708161441828) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969714099905612644488) (lf 1144019869408149568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248559265) (lf 7600977394952135344186) (lf 17248559265) (lf 17248559265)) (node (lf 1810637) (lf 8707664920497642422284) (lf 1810637) (lf 1810637)) (node (lf 3522841) (lf 7010564485504485965872) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 7822257240352062128152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262138234951729288) (lf 140751649472524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 6493992585651732906004) (lf 16443613413) (lf 16443613413)) (node (lf 3162443) (lf 1153052359242137662) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 1153051260133146692) (lf 286725)) (node (lf 1324114368157466630) (lf 7600923333064909127704) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7181279307) (lf 950356288330924052) (lf 7181279307) (lf 7181279307)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 878304192119652376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040419471) (lf 954875276826345500) (lf 16040419471) (lf 16040419471)) (node (lf 5436465225) (lf 140751649783858) (lf 5436465225) (lf 5436465225)) (node (lf 7449976881) (lf 1062942981286101034) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013723795) (lf 900814488306286627) (lf 12013723795) (lf 12013723795)) (node (lf 67624193450027) (lf 8264979109117012951084) (lf 67624193450027) (lf 67624193450027)) (node (lf 1826967) (lf 1153051256106614792) (lf 1826967) (lf 1826967)) (node (lf 17248985325) (lf 1153018272636338212) (lf 17248985325) (lf 17248985325))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 9371873833230728282170) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 7674674273965792755724) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 1153019372953288752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 1044936280432214152) (lf 9371900836136794882072) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 100344827939109294114947140) (lf 129757338665068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 860233) (lf 7674647256766074994708) (lf 860233) (lf 860233))) (node (node (lf 1155085) (lf 10939170844) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 6272523563778688778248) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315699) (lf 1098976176351641650) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235077) (lf 107214866432052) (lf 117108257235077) (lf 117108257235077)) (node (lf 12886425772) (lf 7822347323339725979692) (lf 12886425772) (lf 12886425772)) (node (lf 15101272277) (lf 765699906978791436) (lf 15101272277) (lf 15101272277)) (node (lf 141304358887615) (lf 9002947946860493013028) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164980977407000588) (lf 1144030866671910996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840311429) (lf 8265096213702441074752) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191888) (lf 8707908114877520871436) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227943) (lf 8560226095687728234544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 918828887084204060) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 1062972118612672548) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 1153049057888632852) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891447050372) (lf 139646432731164) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 7379562407478526738462) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 936836692550746120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023667) (lf 1044942876427747396) (lf 2023667) (lf 2023667))) (node (node (lf 1253527) (lf 139646432870435) (lf 1253527) (lf 1253527)) (node (lf 17114341567) (lf 954868679756480564) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 7010501415318493364236) (lf 1007643) (lf 1007643)) (node (lf 3293443) (lf 6567833617236861780010) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140077751713934) (lf 6862900447727854010392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 9371900864724097204300) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 1044923084010487822) (lf 1876163) (lf 1876163)) (node (lf 3522869) (lf 9002947954557074407474) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 11879686309) (lf 927843783054671900) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300559) (lf 1099000916034355242) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960527) (lf 1098968479770247204) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288457225) (lf 927848736225869854) (lf 3288457225) (lf 3288457225)) (node (lf 135252682408114) (lf 8265096195010743402526) (lf 135252682408114) (lf 135252682408114)) (node (lf 680007) (lf 9002803816279254106120) (lf 680007) (lf 680007)) (node (lf 8523833403) (lf 140753864228980) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954929301) (lf 900827140743299136) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 7379562422871689527354) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321749) (lf 9002776796880513089548) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 1153022671085568042) (lf 3408145) (lf 3408145))) (node (node (lf 1400995) (lf 837753097467363352) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 116009215295500) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 792721505279934484) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 9003074058645175894072) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3408207) (lf 1153052360450097232) (lf 286731)) (node (lf 12416491657) (lf 7527172385566955733016) (lf 12416491657) (lf 12416491657)) (node (lf 13893214411) (lf 140751649538068) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 6789167512429386874900) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 918841536568459288) (lf 5033271307) (lf 5033271307)) (node (lf 130853696258190) (lf 1008919572671741980) (lf 130853696258190) (lf 130853696258190)) (node (lf 663631) (lf 140752455139384) (lf 663631) (lf 663631)) (node (lf 7315726417) (lf 828759099197292592) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004465171) (lf 918828892922937388) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325107) (lf 7600923344060025405484) (lf 12819325107) (lf 12819325107)) (node (lf 9076798002143725928598) (lf 6051198665889813790732) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007277) (lf 8560090981101837107236) (lf 2007277) (lf 2007277))) (node (node (lf 3959660571) (lf 954875284275494988) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1153022669072302092) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 8707691961886615994416) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 10994520700901422022666) (lf 837756396002066460) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344827939107644646129676) (lf 134155385176180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 7674674278363839266836) (lf 1925227) (lf 1925227))) (node (node (lf 1946263557) (lf 105557411520540) (lf 1946263557) (lf 1946263557)) (node (lf 11289920815357093109794) (lf 900806791724957726) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 114912791199944) (lf 8707493781512778776584) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852679221) (lf 936849888300892216) (lf 7852679221) (lf 7852679221))) (node (node (lf 954846693886673028) (lf 107215269134388) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 9371900847131911159852) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 855771899526365196) (lf 15101272217) (lf 15101272217)) (node (lf 9445881518900173848766) (lf 1153051257985663012) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777399830) (lf 774702701744455704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 1153051256375050252) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 9003056039848619868208) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1144008871808172060) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 140752454975524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 1153055654958497812) (lf 7315742765) (lf 7315742765))) (node (node (lf 5301723147) (lf 878296495940796446) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864341) (lf 8265006123018195828766) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 140748226887688) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 1062963872007028816) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302679) (lf 878307492936286266) (lf 1302679) (lf 1302679)) (node (lf 17114325179) (lf 927851479636181044) (lf 17114325179) (lf 17114325179)) (node (lf 1810635) (lf 1153011673955860492) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 8560081977201117233194) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454617) (lf 7822131139562495524888) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 9371954909019137376334) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 6567779558648170446862) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 9003083062545895768114) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 900825483422728220) (lf 15906218149) (lf 15906218149)) (node (lf 131405532684431) (lf 950360688256548912) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 101165807632422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436219405) (lf 1008893184392323102) (lf 5436219405) (lf 5436219405)) (node (lf 135252682358934) (lf 864785690750517292) (lf 135252682358934) (lf 135252682358934)) (node (lf 581655) (lf 7674674271766769500168) (lf 581655) (lf 581655)) (node (lf 2056435) (lf 7010528450110397169700) (lf 2056435) (lf 2056435))) (node (node (lf 119307817394325) (lf 927848738507571264) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575585) (lf 8265006138411358617658) (lf 12953575585) (lf 12953575585)) (node (lf 6241820701) (lf 7231916387398939181068) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 8707746001783609655338) (lf 3522833) (lf 3522833))) (node (node (lf 10773348927599370608674) (lf 927825091356950552) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107668906181) (lf 950360685840629772) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 936836693356052500) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 8560226103384309628990) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1153052362329145452) (lf 1204357)) (node (lf 15637881009) (lf 9371846792941266337816) (lf 15637881009) (lf 15637881009)) (node (lf 13893197963) (lf 116009886548010) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 6789194534027151147028) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 954870333587488792) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1144037459110920220) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 1098994321514725456) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 1044931881311469616) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 29139004497941) (lf 927848737165393964) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845856947) (lf 7527172396562072010796) (lf 16845856947) (lf 16845856947)) (node (lf 729173) (lf 6789068428839538032652) (lf 729173) (lf 729173)) (node (lf 2089087) (lf 1153019372147982372) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 1144026468625399884) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 9371846814931498893376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 7674728317161321299980) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 8560145030894435418160) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 927828389891653660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724082829) (lf 1004396186398179364) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 1153022669609173012) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217805837) (lf 109964249595932) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 1008893184392462366) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 6493920521460625080328) (lf 696403) (lf 696403)) (node (lf 64328208916533) (lf 1098979474886524984) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677910035) (lf 112163272884276) (lf 1677910035) (lf 1677910035)) (node (lf 1432213955031851038) (lf 918836583665713204) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 761931) (lf 1062937482385784844) (lf 761931) (lf 761931)) (node (lf 141304358772929) (lf 1062942977795899430) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 105014166282395) (lf 900803493189877784) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912811079) (lf 9371873840927309676616) (lf 6912811079) (lf 6912811079)) (node (lf 942183) (lf 1153002877996924942) (lf 942183) (lf 942183)) (node (lf 3457325) (lf 1153052358302613552) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 112155286732828) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898083468) (lf 950357389318963242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 801730904363253796) (lf 15906726093) (lf 15906726093))) (node (node (lf 13892706443) (lf 107212987334686) (lf 13892706443) (lf 13892706443)) (node (lf 11363716797751741530132) (lf 7822320294045380313118) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002018649834406084) (lf 936823494652772360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693418338862825528) (lf 1071984265401319528) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759301641) (lf 918841538850160698) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564831) (lf 954875276826345524) (lf 1564831) (lf 1564831)) (node (lf 1728715) (lf 1062926485121449996) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 6789203553321033809962) (lf 3178761) (lf 3178761))) (node (node (lf 123158188531870) (lf 6862963498122637312024) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 950352988990685192) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 9002812826777043746830) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1153025970560024632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3506559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819243179) (lf 1008911876090232860) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125265038) (lf 1098994319367241776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 134151156957222) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225023082331226124) (lf 94568939159596) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 3825639449) (lf 954857684640104492) (lf 3825639449) (lf 3825639449)) (node (lf 1827033) (lf 1153025967338799112) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 1153014974101405732) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715631349897) (lf 1008911880586788928) (lf 101715631349897) (lf 101715631349897)) (node (lf 17248559289) (lf 7822320309438543102010) (lf 17248559289) (lf 17248559289)) (node (lf 1843421) (lf 9002803818478277361676) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 1153051258388316202) (lf 3424537) (lf 3424537))) (node (node (lf 11611185285) (lf 7084387477402337886232) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769540) (lf 1044951121422778380) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 1098966279941685268) (lf 16443580645) (lf 16443580645)) (node (lf 3424585) (lf 1153049060707205182) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 127555698294948) (lf 9371864807339775852568) (lf 127555698294948) (lf 127555698294948)) (node (lf 42336231399437) (lf 116010826072120) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365787996358) (lf 8707655917696434176020) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 13624270987) (lf 89620801110044) (lf 13624270987) (lf 13624270987)) (node (lf 532529) (lf 7379472335485979164702) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 1099008065611399276) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 140749300826160) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509573) (lf 1144021519279570988) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953542829) (lf 9371846803936382615596) (lf 12953542829) (lf 12953542829)) (node (lf 6510288921) (lf 9002677717688710758412) (lf 6510288921) (lf 6510288921)) (node (lf 14093884494345342271550) (lf 1153022670682914852) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279038238836817932) (lf 1008922871206674467) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 9371864829330008408128) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441489) (lf 8707800028486463782924) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 7674728336952530599984) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 94561490010140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 1004400584444756004) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 8781587009179482718228) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567463469188) (lf 116559171977244) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579237) (lf 7527109338470707314718) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 87970057338888) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 1071961175657136190) (lf 2023543) (lf 2023543))) (node (node (lf 2080563207) (lf 123151745187875) (lf 2080563207) (lf 2080563207)) (node (lf 1581247) (lf 1144016568389681204) (lf 1581247) (lf 1581247)) (node (lf 1007699) (lf 6272631652368769122316) (lf 1007699) (lf 1007699)) (node (lf 3195139) (lf 1098975073886666790) (lf 3195139) (lf 3195139))) (node (node (lf 8191075032088930599054) (lf 1008889885857382424) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217785703672605851654) (lf 7822347340931912024140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 792721504877281294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277107) (lf 9002839868166017318962) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 139646432870428) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 1044951123436044330) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 936838893184614436) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892837519) (lf 900809546275553310) (lf 13892837519) (lf 13892837519)) (node (lf 16577405107) (lf 7822338308443889827870) (lf 16577405107) (lf 16577405107)) (node (lf 9003002017000365523092) (lf 8707628889501600137224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693417238545760312) (lf 1099008062188847212) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560988180) (lf 1008908582051905594) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 1144027563506122804) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 6789167508031340363788) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 7231952432688632627242) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 7600833261072361553944) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 1004417075240370184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 1153049057485979662) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 8707800052675719594040) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10268778629) (lf 878288798956634136) (lf 10268778629) (lf 10268778629)) (node (lf 16040583345) (lf 954873077803057180) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412365) (lf 950373882530496562) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 828755800662409258) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 837764099630121004) (lf 3422724115) (lf 3422724115)) (node (lf 12953526425) (lf 7379535393577343860780) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 8781587002582412951560) (lf 1728711) (lf 1728711)) (node (lf 17249034485) (lf 7231916400593078714404) (lf 17249034485) (lf 17249034485))) (node (node (lf 7969822190145161576596) (lf 1144021520621748288) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 141300197630113) (lf 7822338323837052616762) (lf 141300197630113) (lf 141300197630113)) (node (lf 794719) (lf 9002812825677532119052) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 7231925414389403238448) (lf 3375389) (lf 3375389))) (node (node (lf 161630826807302) (lf 8264979098121896673304) (lf 161630826807302) (lf 161630826807302)) (node (lf 8560262142083443769480) (lf 950352989393338382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 6567779561946705330196) (lf 15906676933) (lf 15906676933)) (node (lf 3244363) (lf 1153055657777070142) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p38749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d043d2820103fe18440318cff21af0a2465a50d199ba084466b8cfb0c1e080485e82328e971d2c425509d90ce1e8a849c1e119ba096c0f18ceb03c2437c66e490d84da32b215ad09d19d60ad467782c321a10ad615a825b21ae0ad615a909d19d6424c027805703f6014c65c82c91a0224348648cdc921b1c3c67c8cad19fa1144212890ca127084467d909919c6079484950c58e8a1e9a84ac1e503fa181c67c860119fa42646718cad08a2109484a48438b7e1d2c42142b5a132338c0f28241056a436466e45df809e07f215ac241042233ec66b860f213a33ac0f282b519fe43bc0fe85df0c02181c3028cfd19f2340431883830d3e16fc862883ca1df4274675909919c6013c0298cad1972094c1648651a18e33f215ac24119ae427467581e5050e32d403181ff0f461e9439e87410fce1cfc3dd883d056a07f4017804f00ae014c6568cf91972022c1c180ff00210ad61088cfb19ae183c84e8ceb0bbe1804303860519fa33e468083830d3e16fc15a86b50ca200141cb50e783ca0b041618cb91a02014c30281fc88df0e24035846f0c3a0f3284ed09919c6079484e8cb900a6439c0fe85fb0c02244467d50ed848e43ae1898cdca1d318cc118463b8c7618f42b150e78646439a86ac2412132435467150e784b63374120909d197209b41378cad19fa0234319823521cb1ebc3a087a5020a079415e86a70bae014c5ed8bdf19ae07fc02d8063005a32d404f809b0ac615ec09850d799ba090484c90d719c5438e2ee802d0d9a0544176509da13a3374870c25b21bf079486e85c30b8a0c4c15e8023047d43760f281fd002a005c18982bd0ba208fa86dc04f195a005484c8ce303ca094c67e90bb862642ea86cc245048e32b467e804f21a718040fe509da132338c84e824121a633bc86bc21119ae33ec30782010f4a1d043d790d5a15208c4656863304e233f2869c2cf21a33404866c7091a0542768648cef059e427468050c9a132338c0f2821119ae33ec30782010f4a1d043d790a9195a013c0fe860119fa18cc1238230a1530234122822ea13b426467181e50c0a1a8c0fe801b005e013c02b8cad19f20234122822f0f5a1ebc39e87410f4a335c1c182010b5e182c308875f0bba33fc212863919f942660f28267041233bc8548cb9213a0b0484c82cf19d63374680820d03c2181466b8cfb03fa183c00b804f214a32b41818201219a42f63d290ad90d21eba84ed0a91972099c0f28cd703be42b46808605217a33d40fe820d002a005c0278cfb195a183c86482010f4a1d043d787bb219a3374867909d19d5433e07f82aca19b023411b863321971c3c67e50c986064294675830519ba08fc31f864519fa1a0c67f50bda15a34048648cfd0c0a099c0f281fd009e015c6568cf908a21094579824d2179432685690c78e1e3402862c7410f4a0802861c38700ae181c1d650c18e4e1cea85fc38700ae181c1d750bd84ee337285dc63f047d42b61048cef041a42b285cc1df040142de43387aca16b33ec3078200a167080415790b18f4a42be43487baa15b1b4c67d50ab801a0ac2854c05304ce0824853ccef03ca07f42fd860519f61b4c680445789fa0bb2228c4570a9e11423f5c8570fd5429635182bca147077c10350a190ae1e6a487c5ed007e07d2486caf3121e0b041628cef19a642640fe8ce30422243467d509f8c92028c11f509d8d460c4c15e5099a13232e484e820919dd427616082cf19d63404189909b8c0a1a8c15e801703f9426602981fd041217143028cef1a020b0c6758313020a0af284ac90f212707f430089118d2233f2486ccd715e6183c4868911005e013c02b8053195a424c67c8cb90bca425466e8287212f1a2c67f5095811a1d7c39e87a304011d7e3af87e7017204841cb5093995a42460728cb4a11f15cc29385a8a11b07840318202a1171d94844c86f0f15421e2ff8714a10b1a8c35e420580be0812841c225043a42062fd862ca0ff028c2b1507d8d821b7483dc3690ea3217442f87dc8e9f2184431874f0ea21fe43bd83df09de058283cc8530ff141de3138aaea0eb161c25c85270a1d0fbe2c384a7081e11ca1f2c3ef07ca143a7c6cf8d0d2a1a4c7f24f8d9f1a1a3c7c750738c821a0237ec6fd0df61772838d039038e10060ca802c840b183c10243fb880213e41fd506f870e135430183b08c83190c3208562a0db14c40c0506b8a62060a834c82f20cf21ac40d50658342418e40e885f0f0541862b581a10b26417e3c0886b105d41762028428a0b7105c23c50599cba082474950579a46082469448158ea2205282ac1cf146113ae27884eb0e35414e2c483c1081e1294239505184720a84148504f8b0e12a4826c3c108ed412e1e08587095211ca824c6f90e59411e2c384ab0aea169a822c78b10de1dca821c58503221b9c0d890418e361e4c41b8876a07f1b342ee503d8c92158a0c2d03b047e0c6c2b1417b830a13f40bd503b8632028411f50398292064c0e341f983f218ac10f50378bee18b281ac2f506c940ce32b865b0bb940c614f849b016603da817c6590cba1772816c197038140ae28484fb010a0ff2814c57f0a26159c2ca50278382064c09450258ad21264214502399fe33f43438ce2a04315fc251851f0b3116462b4857f0932147c2c8501f812a02642b1501d83ba07c280dc04d0181) (ReplayFast.packedGroup 6 0x334c0ee8bdb17be0a0c43387970c26182c0f8802f0002000c021803f007633e465c8cad070e0414094813102ea05a40b684d30d2e171435386a5203e143c01683c500d60eb421d8563062a067416d81c48d2f04140f4805b19a6077415e8303062607fc66e87a5215a08ba305c05b19a617c43058d008c2707a402d8cd30482093c1218251195a337467e80972175182e02d8cd30bda432a2fec05b19a600bc021803f19f232e426a810502610ec62fe805b19a600bc021803f007633e465c8cad070e13541d8428399ae0a0c67145df99fe184431b860a85071eb43d1805b19a6077414181ff0b6a1844005806319fe32d430982330bbd184e02d8cd30486177e1438cdc8b771eb43d18231045e16d40058202856b016c6698241048608fc66e428380b6334c0ee820119ad08b6046805b19a600ec0ee8797045a08cc2d8901c845b335c3d787410f4a1e5c02d8cd30076016c66981dd203a16bc10041fd8a52143a091c05509aa04c2044c05520dd01960cd81990059016e091805b056a07f4044806515dd07f684c805b042233ec671826f1221022602d828306be33740f090c906060c9a032c3771a05016e141909919ae33740f082250bf6016c0448ceb04021e943a087af0f7601941418cdd03c2048c15a81e50ee232e407f82b10b7608cc04685de80cb0a0c66e806521a1022602d828319ae33740f0812304021e943a087af011209b41378cad19fa023431982328113335c04482b52132338c1418cdd03c2016c10087a30e7a048c3d287410f5e1f9c11285fb03ca23e40fe828d005e013c02b80530c2e32b467c8cb92106023485483cf04660c0c2d8909b072a13146804089a13208942fd81e5011208b40fe8289009e4242305c1e10f461eb410185b9801608ca116d0991a061c2c811408980b60a0c66b8cdd03c20224100828319ba33fc31b81e102461e943a087af00ca08ca044c28319ba07842dc90d50c1608b4044460b850633740f090cf0b73016c1418cd719ba1ebc3a087a5211a435a044c28319ba078409187bc80b716e41418cdd00b60196046890c80b7335c3088cff0b6a0a0c66e81e1024608cc3d787410f4a07fc0318cb5051233d466b8283213233740f081230b6a08cc3d787410f4a07fc032806300b61eb439e87c90e8a33ac2dc81f70c2233fc30986150c1608942fd862119de022415a8ce303ca2f745ec836105f6149466384f3104620943aa874d0eca213c40880f508c2029c68186970c9a425c1be802d168a0aec33b85dc8b73182c2dc85b50b5e426411285fb050633740f08123214e00bc027805700a632b467c8cb9011a1d141198ceb0f5a1cf43f39083079e0e5426084c5210a3402855c5fb212b07940fe47bd8466024486b40898f7a02241418cd719ba078410890b48f7b426400a81e5212a08942fd81fc811342540448015050633740f0812303ca1e943a087af046618cc8698cfc8e8b0a0c66b8cdd03c2048c15a85b50b6e08cc3d787b10e821d143d287bd215607fa868c28319ba0784867c123046618cc87250b38f624314846509581120a0c84c8cd719ba078409182b519c62f745ec826f19fa18cc11987ad0f5e1cf43a087c90f4a434410081ff19de184430a861300c6019467f8cb501ae0a2467a836105f614946818cc709e60df44128b450e9a2044230428384b642546778123056a426467181e5216617ec0fe804f21220a1c1418cf506c22bbc811863f0642433a848ccad2132424467150b3a12a42641125097995a33f41c38cf908a2109449b509584b6425c32290b30606084467d812303ca08fc00a8097212943b639f8010a19f005411f50b3a166425e1088cfb2132425c67150b3a16633ac09182b5050e433c1898aeca19f32d484c8ce304ba039465650b3a166084467d8cd703be0ad484c8ce303ca0abc867869f19723404029860503fa097c48850b399ae084467d860f0f761d043d290b882470ad484c8ce303ca090409185c30bf618043028cfb19fa34041298247195a337404b823f060643b467581e30d3e335c30790b2830b077c10081ff0c22018c67f82871969048e120909919c61dc465c8123005e00e40208cad19f243cc67e8247030a3372879c44921e5061684c81e517b62f7c04b80c708920612091c2412132338c0f2812319fa094c2ef4185888e10ec0c286452045048e12081e50246177e2ef8caca1e7013c5ed8bdf21e3031c873c7130e0a407a1d8c4490761436e1c185ef098a0e5a091c2410ee232e409190c68ee3079402981fc8247090484c8ce3048a33740f2863f024607f2222c4450872158a091d09919c6091466e8241056a079400a805721b608fc67c8ceb06060e0c2f784c503c61a7c07f82b30f721cf43b887e7024602dc1cb477d90ce1ee23a9c7530ef943661c383b0a12703fc34f81e30fce1cf43dc82b0856b424c15a830303ca43648788cef21ce33ac84d8d01059e43ca84dc1e5213543ce65c8053020a07f42e282bca1e3436484982b506060bf419350d9a126090412d8cdd21b233bc136826f195a33f4046863321a1436686c90e584de33f286cd0d919d6096c66e824121260ad4181863304da32b404690cd1a020b3c65c90e504654366849824104b60ad466e826d195a02341378cfd060a436467a50ef8e7a1eb411950d999ba18cc66b82330f5e)) (q (ReplayFast.packedGroup 6 0x3376272859499af19d42ee4cd38cea19ec2ee4cc786b21caa328c4b70ca11cfe2c1873e997321bc4164cb58b1a0d04656c14f03811cfe2ca882d10de1e2c436873e8f27146425b879297bf0d945edc835106e1f8240ec56710392436416884b90de21b241ec0e30341207608d879a90370d343dfc58d029e40b23ddc51f0b291ee638d886d10de1ece3ec83648f5f0f041ff47ad8b0a0cac0c881ae8f53206c43587f48f4f217c40e47a38ade1e6e25b8513099641a481447938996057c3bdc81b10d61dd239fc1af09e21c6a34fc34f0e551946265881d10be1e0c0d146138c2e1ca2305c14702fd17f606880f88bbf20dc3c945b9865206ba2d9d05f034516c6435878087631b6415ac835106e218a159c365055f1e2c154c86f0fb10a160d1878b10de1dfa13fc143205908de2c3908e840f06540e041f1808607c2101c57907321362064c2f90a4a058a02dc6f900131b2c39540058ba2175408482bc80030324675805b19a607745ed8bdf000a338c00080090482090c128824f19ba33f465681e70c7e16ec04b903b0636112c0058cb9007e0b1407f860b03e61e5c43387b905661a7c863400b809a031a004c00b0012335a100c23b0bb907d64318169906e1dea006c097017d002e68180c919d6016c66982c70e123402004c05b19a60324675800103ba05a43cb88670f461ee40ff800d055900060008cf5019233ac1828cdd03ce0c0c0028ce300b6334c0ee8cd7001632d41438cff0c2208043d188670f2e07d465685bb19fa17b4128800883eb016c66980c919d60774127803b02d207c416385ed0ca1002e0028ce300b6334c66b80c919d6000467a830519ba0c0c0ee80cb00c60a4c0ff86450f461e9443388690f2e1cfc005816905520614656803b011607c42d98010830b079c04b8261047d002e0f3805b19a6093c15a8097195900160008cf5019233ac02d8cd303ba433468082c70be21a7c005830519ba09e413d8cb519ae33fc0318611040e1e8c3d2886710d21e5c3dd82b1000a07ca005ccd7030a33740648ceb219a340434f805b19a60b1c0ee82af0f7e21343d487b303ea32d41408cff0c6e184400541f58122018c0fa8236830b032467590cd1a021a7c02d8cd3058e077413c827b196a335c67f80630c220abc85882068017081c00582368003000466b4009819233ac02d8cd302d20b1c68081dd03e20ec4811400180b6334c0ee818519ba002467e85ed0c66092c00088570f6208cc001800b03e21f240ff400183ba1e6c3d381f1000207fa004c0c919d6016c6698009050a061466e805b19a605a41018797196a219c14485de8013061466e80c919d6016c66981dd0486338c13e827f196a33fc31b8611211a1e8c3d2886710d21e5c41e85b10e1e34042f8869f03e600242df45b1819233ac02d8cd3050b0b1c863418580b6334c0f38277050a338c67f861121721e8c4338797030a093c1288cad19fa0c442dd4185819233ac02d8cd302d20b1c680870f204505a602d8cd303ba07b40f7802f008600fc01d85ed0be233e465c8cad19fa3404224906e8193335c0b485b10192425c3cb88670f5a1e8c02d8cd303ba061410081ff19ba16d42dc40c98192184c67145bb8c7e025c132823e82d305a487544458c22212a0b4c0c919c6016c6698243060607745ed8bdf062e0c540b490970f2e219c3d690a921d232b467e844b04e603120b4c0c919c6016c669824302d233bc0ee82cb059a32e468085fd088a07c43cb88670f5a43a4865444580b6334c5ed8bdf088908b6050856281931ebc2dd890d195a08b402d8cd317b62f7c1898317062a33741258cc6818b031400a80c88b771ebc181816919de016c66981dd17b62f7c8488cdd19ae16ec4338797212e0b2c1668cb91a0217f418b831503e211162f985ed19f233f402a844520dd425e02d8cd303ba07bc0f685f10bfa3402848c3130f5f340c116837b064d16c60b48cef00b6334c16582cd197234042d7c1e9212108b612c822d19b9080e03181dd0b62080c2d785b503de24445ee45b183ba1e8c3d2886710d21e5c3d781ef0b622f72116c24100b6334c0ee826b04d233f41168caca12304148524bdd812208ca47cc57309b5212e0ee82008e8b18c432a41f58b6a081a0b4c745056e0c0c0b4805b19a607745ed8bdf0c160c4c18b831519ba42440fa8cfd0c6643a43d887b510ae1f5c3cd884b11f232b41348bdd212e013406381310af6407a84bc05b19a6077465c803f03e12f7620e865491f3016c66981dd21d21ec442b879b007607c20fac05b19a607745ed8bdf04d607d45ee8cad007623e411787b110ae1e6c0f84bdd88962f720fac05b19a632e4387803f1a020b440fa50918e8a0c4c66e8315062e016c6698bdb17be0904486824b195a331e67e844b21ce03125eec04d21e12f662b1901f0876031a488d0b70f2d1fb641587ec921b016c669824921d523e6046808b19ba09e465a47c9a13a1e5a225c43d0896158a0fac05b19a607740fa879710ce1eb4118822f0c6e024467f828119691d163a2816900b6334c0ee8373064e09a412c826b195a337467e822d8c660234877822c8f7b04143aac04d02511d3621d85628e8b05a41208373064d1d0631986548e7b18642ee469785421982269c3c500590a0e04680b882eb0e0c262839482d3335c67181e900b6) (q (ReplayFast.packedGroup 6 0xea21d7c387075d1aa625e86a8a077079c81d410b897e042a2d6c5870b5916ae2c385aa8b53161c2d445a78b0e169a26fc4b909bd136625c84d889bb12e426e441b8716106a1d5c3870755478e04a901a875b0e1c1d644738b1211ca1e6c389079908fe0f3823e88eb162423a44718b1211c223bc58908ed11e62c484788e63162c39847298b161ca2396c58b0e590af60f482bc838b16340e241bf8b1a06fa0e0c58d0381070e2c681c28e57162c395472f8b161cba8e5c52d239544e61a69138a2130d0c88450ad8d8a42b22ddc1e70b75427e0f3909ea08f14b482350398b1a40e28f0c14f06ae071e2c681c6a3bf162c06580d1161e0d641e0867f08f2157439851dd8786143a8edc1ad0a8a11728ecc40f08a542ee09c90baa3af0d6c2a551d58e0e11428a6c4b90d764532309c6c90c25466e360919a8f27046c3c951d38b120f0428751d18f9e1e328e7c34d029e0ba28e6c4c518ed472e2c38575095616a28e4c5870cc619b458783c1095211c42a785a8a38f051c83651c58fea1dd40ae84ef09420f7a404c8371011470e0c481a2a38316340a1819701960d440e3469f8b161be434f47a98f520f6a3ddc57f0f751fe642984ed0ff20f7a8dfd11b0db546f60a190f68b2b15fc2ca5023a046056a8ddc16303ea1b728dcc575094e11328dbc585027206ba8dac56f023241ba8d9c00903a146c62429186a35f127434d51ad821a4262154c2a906c51bc637886ef0bb91fde42f87f6a35743540ad51a98cc60a328d3c83920de1e263f28788a24f160c3739126a34b1b7442c886d90de160c436871aa1e7161c87951a3a1a6056a39fc56b0dce063c198873f09ca46862719040a33f1b2c2c5866306b21cc2663c6ed0b161b2c663519d8a3a1b9c198873ea32f16348cb519b962a466637680098b1a0d6c004519786ba07028a2c6e70b06163438d8719065219b48a281c4a09b163406f904c899312dc26451958b1a15dc29781cb0b55135e24c8da4873f135c84b839f0cc1459608b915fa2be0daa3bbc16322ca1dda3c9c6b50f25464e2b781190f2544962c29124a3231f641b5518f89e21b728c6c5b10fb5462e1c79004a3131b0458a5187876a0f7a8c2c80d0ec944ce2b89132a3070e3c1ed51818242068a8bfc38f1621194609086508e8f00444158746a2fb0d2c0eb8ec2a2f715ac0c490e58b0a43928bcc13902bd136e25c857b09b516e62c286bf09e216e4174405b8b16016a699cb0d018a02cc24c8d32a1ff43fc5865177905e1e064358781034945d60a3906aa2e71afc8b8c1470a1d45be0a3817ca2db142c0be516b8b621d9a8b4d0790ef1459e42e916590be452a8a9c6dd0cda454c430476f8fca1dba406c86f1019458e02280be82cb458c34d415b82ca13940ad50c98b0e072c86451639096213a8b0c5470a72068a8afc15f22bb434c3ee515b896e145c09086b50ade132a84bc4b9212d4566059848301ed080e25c8202a2af014405f51558afe43ec5ed9034a2a71a6c428c85310a1454658680b30351453e2be8714a22315fc888514d873e135a8a5c7dd06d540b61a6814f205945260c381a2a05b16340ed902ca203146488051478cda1a6a41ac835106e1f841b55111a22243ea8a2c0df161d450e08c81a2856716141594ff18d061a247f842af865604e41b282af0f594506373913f866241062c19040a2571494895513da2361b623dcc5830f7144ee42e902110be20c289cc58d029e065c0e3513780ea44d631383dea1d7063c875513381660682898c4ef02bd44be2078562a25b1ae42ee43b18a3a40a435a83b0a257057c0fa86d885cf04842b786b50ca10b96172850d05cd43be87786d4a08341040d751098d964422894c1470a5605fa884c58b0e6a442202dc34f00b5449e360832d0f7144960d79123855e0da2890c5830d820cb4373829f0e36447e1548366995b04340d1454b8aa6152c656511d8afe16cc87d511ba0ce216a88cc2f5222f1ad436c47cf90d61f3a33ac675222544564258858904721bc41184f2a2271b1436485dca2232f6c1b444db8a56136a3f1c7e50fc5443e43a881390a6204a886c0751989442e812854503494426376872aa20f01d40b1510580ea33ca881c29f06d5440608c815ea1ff03140598d3ca1fb02cc69b50fb8a3a15ac2ca50f98e7243ca87bc58d06aa40b287ac73321e715dc2d550f18a42189c36e50ef89da0f7a875c117034520fe3e585bf109a20fa874c07502b933762c68cdc840f16341a0820700ce0712103c58d068232d410381930059439e28d849f0b25337619d902c8f7715ac3dd42918cc60a423c5c7d90fc221bc41b878b106a33740d748f9897223e2872c7bb027220e40d787958fca1e5286bc56b0a3e1eec0af90d59062434e42f8776a1a31f643f0886f106e1e2c41a81af0a761652159c2b3035d0aa6154886ca19f1f641b150cd8b1a0d4481650cb8b1a43261a8827ea18f162c1a481c10ac21caa65cccb90f1542ee28f857f032233f40d750b58dee1bd42ee50b1809a04a401180c6a15b12f437a86a8a153162c37c83550e61429e25c857909b5426625c84daa12f0e6426b50918972135a847c837106941be0c781a2a047068c680c5b10ee90a160c48139050a06ba67ed04502bd33e609c87ac99eb162c1ae872a99df1e2c4378ceb8fb20d9a671c6630d35) (ReplayFast.packedGroup 6 0x1fec3a98a4323fe056c17b8aeea4e3019c0434e3d8d8238f2937c08724db007c094526b86ba1be4395526990261e42933c6f10ac5497e8bf8aeea49b1b843768e3d1629482628f811b241148ce919835b0d9611a43984cd78b1a240c482862b0c52053c1ad86cb0e62143c25e8cd6a2ff0bdc0af915789e21b6271ec66d0e3136d606580f49b2f012c022845097eb113402883ae8ef71134049915680d307444ec81db0ef62c2c03a84a10c4e00040a7806909f6168c805835704360bb2034c1d113b21dec585807503b615dc313814f094200045218069161a03140598d9d04360d5c17686cd206e18b42fc909122fe365a034c1db0aee169c4ec877b161601d42928627094200040e8924d162a1b045fa886b010e01a4033913907de2bf458786e7076a19b41ef871910961fca5fac9d90ef62c2c03a85250c4e12840008a43162215bc08c91c520ce13241c68bf5010e007400f8067017e04ac6da8d191c7a039410c8e1a97eb011438584508ef7076c2bb81d1249a2c54521858713b2240c482852d0ef62c3406280b309362fd492f91ff229a053c932924920ea1b1c36685dd0de2499c587866d1b4219041ab81b5108201f40365267882a158c0da8472a4c715c42d887d724c549965fa8571162a0ecc1e083c3161e1014336845b1b42203c34085b10c82061c0d05263834249862a28428a4bf2c3424d8a430166031458a89d91622046468c925f0002020c099525f961a126c05989d91622046468c806f24be0fe41ff80550c56436292fc49b07660f0458784050cda116c407925d95de419c8ad477b83b615dc29685a703a249343bd925b8406425c1cc8707089a11442099253809a02fa3bdca4313b22c4408c925315de0bdc8ad877b02b5496620885dca4a72c5492989d90d8214940ab8aef24af456c35a913ca4ab0d5c176525393b21b049228aeea4a31044226524f8a861c62926c5770e661bb42d384fb19e9492e2a3871a8187407c061524981060e841fc52478e66331a922c2f70d6a046c89548698a4e21a2921c6c10e3149060cb81c6a47f008c094523d8f1e204442f523b89de1b4c0b151eb8c4e0f841ef838d09de13b40ae86d5021a47aa91cc51f0c4e0f841ef84ef09da057426286d4a46f193434c523587660ffa919c14f038e44e4194835b15fa2c54918c6e7245f1b0438d522d8d5646b2915c64108da106a914c58d0a160ecc27f83c10ac62c3c201845b08ba19b40659229162943be31390eea4530d740e352278822158a433c15110cd475684b839923a9489609c81890359488e83484c6a4431c142b1521f8ad616540c4882d211206b290ed0450359486e4868594a433419c4178594884f0e3c2648427242f200c40f52098ace1ad490452158992419c41785928f5315b41c787a90991205640a8854a26b0ed489a5213829200b2908c55f08f1483e30183aca41b151422e520b8bce4072904c59320d2132a903c14902154816850901ca4070ca40e352018dda1cb28ffc11715dd47f63a387fea2cb1ccc8b251fb8d961caa8fcc73300b547de2fc83aca3eb1a0c22d51f38a5242628c7d0d3100214948c79100a3e31dec0ae51ef8cc60a4a8f6c097018d43b687686d4a1af188411250939002424c86b838d23d71aac26f51e78c8a08fa8edc057233b181c84a51658d9643ee376872aa1db13b41ed50d78c4e1b7a868c8310561424e3fb88010c4e0f6c27686dca0e31bb43945061880a116a82ac56b23cd410e848902780aa0eb25eec40f08e5243e21a856290df19b422d486b808e012c26c48698ae6169a433c14b00591d7e1c1875e90bf16048ed439f89720e7a42ec2f322c919462b78650840f053c10348578afe435a429c57f21a10a162c282848f1715fc3c5484d8586424a3a7c5230e9d21062c69070907715fc83048378b1a409a415c19123391e6e2b3879a90530cc482141f18be607c2413c57f21f520960ef8bdc8fcb07744874599839641520d8c585036107fe0ef81fe856315fc2cc41e383c60ac2156c1e3055908ce0f08232845f0784117423583c208d2118c1e104610e4e1c18392872b0e0c1ca439187060e421cbc383072d133625b84cc83df07740f7445d8b021172265c4b70995131e25b84c68b2f15fc2cb471b8b061c6a0d6c585035906ce2c281b28e3b160c38e47198b061c62390c5830e41118e2c0846288c31604230445b8b02116a22fc58108bd07ce0ee81f283db07740f647c78fca1f1a3b6c8370ed91e1e41b8786877f215c1df474390ae1d0a403c86921d91fa643487e88f3321a43cc480390a6201a3dbc8530f6d1dae429876a89e7217c279480190be21723e1c85f0f851ff643587fc8faf21ac40147c190d61f022a4c86f0a911f3643787cc8e931f5c3a447ef8fae1fba3adc82b0eb51f2e42687ca8b7f219c2df440d90ce10323e9c8670fa516fe41d85be8fff21042df4549904e15223fec8290a9113ce41284f2881b1ff420647f18ffe10323a4c80108190efe3f883be80231d2400847438e8600428f4c6c1227f1b9c0c8913ea1cf15fc87341af8b0a06ba8f3c51f0b2715fc2c951e580460af284bc5290af2425a38fc5830e3d45362bd914c8c27162c309427f8b1a09fa87ac58b21e943e62c390f8a1b7010486d50858c0a4212852c1e9214941262c59048a0b7162482d43a9870e)))) (q (q (ReplayFast.packedGroup 6 0x42541fc8d4909aa368a5eec70921312bf658985a5247212e42bb80690a5e161c5ee812715fa424437f870708a2496e80f80be95fb2c4c2d280690aee14bc91c925b161612845ee816b0002049c09286270a421ccc58a86c10972072c54e8587120624141c683a3256e20a457e86f325722c3c2078563033600b495dc3c901ba0fba6a4cd87059a352295cc4a1076a217c3f983daa56f2c2c31384a1162615dc2c38903120a032c06880e3161e0fbc1e483c7005a18b4378901f1b392f7658985a500d215dc297923924b62c2c313852109421ccc58a86c11486072c54e818909b242641c686ab0daa4ab4430878f20f22f72958d1590d0e10b242fc0691626072c54e9089101a212c42f523996262c4428b80691486072c54e818905ce2bba301c603075148ce82f859497bb0f6c1d98bdca337024c05f514990021b62868c6f90e612c4e589806924724344521856b0a5614742ca883110021fdc95886ab09aa452494c919b1616127431386d509da4adc1ef522980de060a8cdd29900d214ac25c8085246641aa8a4c0692472434409392b10d7642543558a43162615ac28e85951062200429584b902d605b48a4873b2336162c58586270daa45cc11191ff8c3640da8cdcb132292128c8ff514980d243440b6816b2472049c95886bb212a1aac5218b130ad614742ca88311002075c111919b229147fe03490d102d648e495884d50d56290c589856b0a3a16544188801105a203409381250af614ac25c873b0dfe162c0eb922923fd4ade03792b5828e060a958cb13247215ec03490d1021a290c2b5851d0b2a20bc295909125622c3424b838d1a654ace1e08470a56301a491c852b0af642441c690d114862c4c2b5851d0b2a20c43fb81270972425c1d18b0b212a1274313929907c20f6c03783b3076a2c3c0a385890a1e1b343168222a1a301a491c857b0a562c4c26c9099071a1aac28e92b11616127431392ad21a14ac603491c7810a0c048e352af8af2429c26c86ab071a43b2956c8010fee43b2955c4fb0a1a05f2954c50d02fd4a9e2af8452a54b180c1d752a3876a418290ac5670a2612441c79214a433486426552a1838e102606980d90059101e204840723f92f7627783b5035a2c3c0658bdca53f193438a529d88c24a6e073869aa49b0ae435450ff89f2142c0c047498e92004242fc3b501a2217c87f84f12499338e06580e719c611e286cc60721b14a661808068a52f14340c15295902620ca947c143030549d6277845ca4bb11fc830523996262c442b385131486165492e882ea453240c48283c5080248a28c4c6ed23124932919c5070a1647fe8b983fd2293188436a50ffa28a43fc58a51458cda44c6230845f09de27662a281ac921f18e43304069921e01a44ec84a109362c2c8e58b0c93b3243c4ec8a4300d24a542bb91490a4e43d48ff8b150d8244c458580750c4e45140ae877902d241e443183e10daa47261c686ab212144c6034890f0a4e43d458a85770b56276452191ff046e4a548e584a923922c340628b0f0e1202cc8488d3b071a44c48f5cd330ee944c620280b30d5642441c683eb1a6634d440786d32262116a8a4cb1122922c2c94a8a4313b2046403a856f228a49d48f8514593b201d4034890f252a189c09a84ef09e204e41ef8a9d0fe6206c4258afd228a2c548efc733233145265218b110ade276408c8069121e4a548e5852d161a43d40598b150d82472493c9149099545462d881a0a29349d458850ffa33e1182487c90f16222764589851f1486128c82a883110021fdc869857b23d62c4c4ec8a430946415441785b10ad647fc8a88b1313b2290c25190551062434c400890f1622147c9478aee9a6702cc931490f9486276408c8b130ad6128c82a882f0b6245244ec8a431626128c82a883121a61fdc400890f1616335e03a9238921f27645218b13094641542b581190a3e20bc83384cb0d5620b48448069121e335c27e9197153a04e40c491df0359243e58989d91486128c82a882d109601a458a873b0d8230cc6188ed321fe15f42528b0f249a243c38a4cd793b2290c58984a320aa20c486981190a3e01a466b815d026a04e48cb8a9c99af1bb458989d90a3e290c08c856b09464154417906709920e34416884b101a01a40379297153a335c69992330961335e376857d2452335c1fe5297a0aa20b4844851f027206240d680e310754a5629289d8a52703444145291a27a132a8f5cb0b00ea47aa947c5290406425c08686ab22fd4a363318718a5170cc48db528980a20eb21e5c3cb20e94a1e22d910f0e314a1609c80d102ba434c91e52838a1a07028efc6cb23bd4a060a7927ca3e347c4265527f8fee0f7a93ec357038149de0a786cb06b60ba2939c38d021a136291dc5230d56137c1c683e124760f7292fc4ef02c54716365835b0e61166e06581c680d301a423d89d903b6166c2d09273161a149493b8b11148615c405991ff03521e0c3c285b11002434c401925f161e12a458580750c4e471292fc52520ba0e3484886ab24bd49de4ec852524e62c342b68a43016604640d487830f4e132c3559273161a01a40ed8a43016603142d29276a4f7200c3c252799032208442587890e32151c0d04cf58dda33d293bcdb324eb1ad4577527380d2076c23d89d90956129c5858b0f00ea148c1da862707be) (q (ReplayFast.packedGroup 6 0x470a42bc56b2532209a424c085060245d241ec11710ad20ee0598d8e8fff063c0d247f18d8204e40c491408fd721b44164749831e0b9a099d06922b504b6099801702591d1624c80b310751b3e08c88568b7b037c82943bf8ade4a64814400797ba01a400381cd077e2a948848b2f13c204e40c486c122820c8458243bf80d2001c0e68bdd0e720efc36085bd1386062436787450a2e15bc265882120ce1e2442d81a10daa02cc31389dd208e276a3a2c12113a91b3e35a89d48b7b0efc0e686c10a2e1ce42bb856f023216f436784cb20ce216c36a8627153e14b482385a7154212a40598aa30cda49e2367c6b5153116f6360818902724504922832115d90efe88481cd13ca2aa4047c08f0d6a2bea0c5c6d31b51023e09c81890a3204642b791f10996206441090890f1220f40d6400797ba01a4481800713c22cb42b58595105a20c442587f722122cbc3608321160a1cfc3738aa50e320d040a786630cda2c9c25180df038e157c23c83b3078244dc58d4061822e0bdc42b400797ba001c4f19029105e419c8ad89d4800f01a48848bdd1206001c598806105ee2be2030c6c1023215bc94886b515f1003e1528224800f01a45ee89032212074c190856f023240a44179067099613242f786ad12361b4c367838310721dbc41890d30fee20042d8882d109615fc0a78069068212dc3a28061026e04ec0ab818b031e1b9c04781a10a921c64003800f0b7a02cc3368cd70fd5062e47e84a30346061c0c581c7015e36d2030c56f023240a44179067099613242f783831062434c2d8882d109615fc25b815d104600dc1e880610e92063c37381a10a921c6405980a90cda19a433283bf0fe11d262d888fd0346062e2a3818b0ffe19a438c47458ade0464814882f20ce132c26485ef1066214441890d30fee20042d88b090946335c0c781a1015e02cc1c987ed10921d14075815d026e04ec3a447458d3a1d1434d491ba05220bc833915b070620c486985b1105a212c08c856f10ae056c8c784f1026e04ec01b862315f623d40d187ff8a8e063438c87470ffd1d261c1891b1612063c0d08011816602a41c987ef0021107e02780be811f0e0c425856f096e063c37381a10a921c6401e808f083e1d22961c0df05251d2633686650e91210e421807100214b063f383928fff19943ff52bf8b7e1f9a95ed05f0f754a6641785b1238516ce2d987baa5170bdc1d852398716158a908c5670b252f760348bdd039a28ac4d78a4b0272442452786c1248a28fa5eeca4d135e2f744818a4b148a159c24e8593106220043fb90d319ad462628681c699af128c66b47eb8fd60e4a5eeca4d00d244245258a4f205220b442581d3029e0d041908a410d821b9c38c86630cda292406f83c12422071a58ac04f21292c4e36086d896230a9410f46298c5218ac2ee4b0f8c7217723f5c7eb0fe12c363ff87ed07252c2e0a782ec93b303444ec845e95df034407a4a9d81a206b2521c1912515241633690609207240c4f0851f1659240e28c851313c519e63f787a08ce719e433985dc90bf42648488715024e182e2ff83ac837f1ca4395866306522f74230406980d22c4c2978903120a217c588823708f6182c092812723122c3487a8b1524722c2c94c92bd161e290c54e8143030601e40168195832a03540df4a43a3122c34034860b14862c4c42f852f21ea2c5491c8b0b0166031494c86270a421b042b88aef021a06246968d3503421e0c40081470daa060c16682131a454af631385210d82160c20283b50cda116c408881322e621d429f8718a47301a41809238a573203422e518980d22c443058a43024e049442f8b13046e11ec2b984b90a5e161c48189052396129c5858b0f076a43d458a85210c4e1b04336929925722a740a1818300de01e41ef802d0fe6104c0ca884b2312158a95cc521076a16040c480d108c2204440b91730f2a13a40d652b781960ca40e25275831206ba932c3cd0a1d2c46588885f00d22c4c29790f5162a145c3608a4315de1ad48ad906710b61b5494c862724c9182e589885f00d214bc94c860aa4cb2c2c04292b4a473217c034808522e948a62639217086147fe88d86d4a2e720043fb84f30dba0f7c09a82f124512f7640b879503612bf6279887290bf2f745858b1300d2290c42f8b0d016615c40628afd24722bbc25c857703962a740c4852f0b0e4994086816d0342363c3c1880124ea1aac29086271b521b548ff9172a4eb42446d990c3059a353a932cbdd16162c4c0348a4310be2c34059857124722bf4434847b0aee072c54e81890a5e136484c838d0d56148431392ad0f0606925eecb1300d2290c42f8b0d016615c491c8afd10d211ec2bb81cb153a062429784a9161e03442028bdd021a0684855c77f211220346ced27503592f762b884d9071a10a440587890349217e91c8b1315fa21a423d80690aee290c0e58a9d031214bc82384a716162c3c06883b510be21645ee86ab0a42189c36a84f10d8206b458a87910dda467c409846097bb424421f87150de60c9a57ec06924722bbc58985771486072c54e81890a5e16943998b150d822bf458680c50ae202cc24d9265161614843138d9d17ba0434093816d03421e0c40086d521563522932cb1300d2126c52180b30e66169457785770a5e161c8a6808517ba0434093816d24ca) (ReplayFast.packedGroup 6 0x51c9ba53dd8cda116c38e43bf82420efa9e3c3090fa21f3c2ef8871278d4f6e67781b0a7b3073c98d4cdd839233720fec4b903f948ae2b1809f24554f5e0cb858d0de615f42b153d58e724c6a9e9c4fb05d546e61c3838b23714f4629385732121245e48b866d123d4f2e04293caa79f37fc71a82bf1c0d4f36313888ca7970e1c1c4853107f94f263888562a78f06449e2c33127871c6c9e0c4f1035d4efe9de8f6304a23d229dec24304963e3a9ddc58b09760e248b8c6cb22e14ee63798562a76f35b46c582471abd4ed682a905f21d54ece6f482c71bc54ec64cb898b071e269a9d7c2f925fd1ea6360928a884f0ed42b88523071e046426487a91032203421353ad8ae613629d5c0b101662a829d4c34b05d9439629790f49973165c65c81b0840b14e42a390e483bf077c10253a783ce08fc2e9802c83b3076461953a58b0e141c2c684f703ae05fa9d1c8352051306e60a8c2704a2306a9d0c425162d4e7e0b681d4a73b1fdc8c351bb827246ea9cdc56710554e3602f938c81230244119539980be428a9cbc58b0b0e1cea9cac797213a42e29c9c63704654e4603181fe846318cc1188796a71f185c2c4858b0c721a029c6c61121454e2e0c4856b03414e262cb82b10a6e138422e53878d8220a29c2c51d056148462899210a70745dc2cb53818b0e16340eb4911922208ca9bfc52f0b554df601a901ca6f700ec80e5379811a08ca9bbc3b5090a11729bac52f039e05fa7ddc0df2271380e7018e2f1e320b147dd530f808a4c3a713c2cb05823be2701ce031c4e0b2c7864e03857e0b047015373a6e60b2c1608f10a6e73c6c1628fbc975b125c5d653718902121c5d84bad891612745d6536f9bf239a41658eb89fc7390c79482cb1fc5499e2be926695df120c57752298a2a48a29b6c103013600b29b5c51b05614da6501909714094d9e290862725594d962b5936397be16527eec04b0bf20fc41d64f8b9fbe3e2c3488fdc84bf18fc300825f0cc14d8676e8e9b0d223b5a9afc25d009e031a9aec627116d105e3608416a6131474158930910654d6e00c8025017d4d6600b80c0a6af009c00d80c6a6ab29040598b00a6a7189c4c35351a69e127424b8980a69f261c243899aa69b1dbc41c534b839207029a4c0b301f54d1e25385a6a68b073c87c534381624d0a99ec6b526794d0e05a8a649b073f541388d82a683407c929533f9f0e3e4c16182c1057e3ee471192991e0d421e2bd86bb210e424299ed15b02421f1e41087c705b14cee77a8f2d048e3c1299ccd4d1e5a094c7825337858e393a99acf071a9e094c7975333857e39a2998cf67057e3bda7fdd09f0c8a40ec2b14f6d9eda3e741218247048a3c8c7fd82711b2945068a086dca65f01e4016532d854a0e02995c24b1be54af695e90eaa65345ac07b5327a64e4ca412582491af94ca6788824d1a854c9e7ac8eeb04aa35727dfcfbf264e3e0c1218f10a64f091c1258ef8a64b008c0984fbf9eb23d1c1288eea9c4b407c97980be9bff38947df8f15059e37fa7dfc2cd059638aa712cfbf1c4a0b44784532391f602c445451bf8d6a46fa990c04d02614c7e9859094a63b15c405b81a6a63715cc29385aa835302c4583419f833e14ec0d4531987ee086c1fc531788be14dc2c953158ad2164a989c569092e164a988c051261f024c060510b905e1f5c2d8856b22154c3602984dea617014c02b84d8a613214434c4231a16e08c2983c39907f14c0e3c888130f1e161498153058a4a189c03a816322d20f82981c0d1076a13cc29e845ca6031e348a8c0b30ae2454297fc52502bd116e2a1845aa5fb200487848059002201272dd0911cb6426297dc19703a5445684c9091020a396e02a81289a5f34bc72d82711d79105e36c91150e310f2625982030961053681c814d038e21042af83c908e50536285814d08e6105c01652f988ee11d428592f78abe071a101c52904054bd60598d949ae3126c0598d70a5e7013402884d8a5e3189c80a4401a5c607140e1814d08014bbe889872e84e3013c13850b5a16a19d639586750e594bb628f8594a5d73eac0758da4a5d3157422652e7832e070a777c2511ddd4b962e886bca3a3474418452e3832605240e052198ace4862903c193240d4b8609c883ca5bf197c22a4011815e004296ec46909614b6e02280c0a507101422f512b8d5644aa92bc51724ad484e28b82e6a3eb19b438f50c7829a484a437c493080a0ed44374427892610148fa84269b6b02cc68643498e6e0d242d584fb09fa431a2a8cdb505ad0d262a9855106924a0c1a4872aa5b3045c6fc52d7868a071296ac62716a546fe28b91bf09954b4e08c8df8a5a3189c76d52cf90021b72966c0b30ae2069289ed13d098d4b2e20d8562868f0d1c39752298ada0e3c9145279876a49e2964d2c51aee09247a95011a0223f241638f288ec342843b052c789fa16aa962c243049e359a94cc053250b181484a50bb866242ea90bc51d242d33f609c8cfd236d49e603a9284a48b14e42ca52178a2e1494512461b8ada132a1f3c3f307ce143a30cc61b0c32143a8f8c56d085a485c26547eb8fd6164a138c60104e242528e1c6b50ada4a428bac6d922830ad42c950698a4a200486986dd09e2057a117c091045d36d63e3886499af14b42d54bdd8946165a48dc56b1207147491948fd8ad6))) (q (ReplayFast.packedGroup 6 0x5202a6ac6cb06b20bb2a69c405298f49ec21442058a3a0cbc3608139281e081441694c72081534617c8cfca99f043442b54cd853e03449ed54cb894e16a2a64c3a327a1531e29d8594a2eb14748ba54c58d6a526aa61c6b50dad205634d881508c153063f18820a97f1b2c1774a11891e1284508515789ca455aa48d4910565452e36f829f229552f633f94808f871f0c3c154bb8dbe1f72967c4f1259d52e6a568b64a157034420290ab034952463ee84e5292152de1808eb8a96715c4a5954b5a31a0daa36fc6270a42200436f84ed21e152ce05981a5296316c4a57c7db220552b6197834b1d85520e4288784a29315c40c482f50d820cbc8a49483206a1ee435786b3027a04fc3ec87db0fba1b9442585b110021c7c0d181a50dba183408e94aca1db124c87654ad815a47f2328c5170d6a062432854ab865640d2a28c34f28a1131e1c784c6a94f0cbca5350ed8ada0e3c31390eca91b1014a4644c78a2e15b426354a990ca1f8c1b254a78d8221b4272907aa3bb1b348ee54a58b120f0425e86c70a1d528e12080c2a9431b2c868c34f21a143b629090eca93f051c1808180a2930cbc360941506ca13948a487dc9f8b3f1471c82c51e455276313941a9f3f3e9474985a51f3d526e17a81910656526c27282b2a9370cac0c882f5206a0acca4887dca8cb1b040c883310dce5194917887110e61f3c40086d505860c22a4cc2f5224d525e14d93fca307124c8c1480b893602d440591baa92b06441959123a24606c2a49c52d0952169a876c4c7103e419c83c885b21d941ee83d86d88c93192420d505d89064172a48c80122ad523e17a86d8a91b120c22e48f98a4e23e2a45c52d078212a41fc44d38712134a1e9c3d309e5202e07b876f101552263b280f8a90f04349d654858a4e4bcca2c54838d8250528e4c4150cee08ec32546df90021fdc36f91c907b5520636583590e6151fe3108fd2a8c30be429286c1065e518223bc3c108ed46ee24d80b50ca610b2845d08b01ed1fe68dd87f90ef150662c2941889cf139c3fe47298d961ca2a0cc40501a2120ca0c81ad09ce1ff43c6547d9fa62d020fac0cb2095058e29280750c4e058c0fa86d6a0e31b2c838547b966647a45a554798bea18b2a3bc6bb213151d63f68394a8e71014406854909ce4182a38d47116de0cbc5c6547186560cc45d5546f85f20aba722ce211c921a44722546d8b8e173c316546b8c3218b2948c517252151a60a382eca8130bb417286c70579436614e94088757015c86c43a987560ea4861804b0bf2089aa33c38f13f9519636086e706624692a31c6530d39518636c88592112212c92591b6a8bf014ca1f545d820a0af2a2dc6cd0d8e40baa2cc52711f2483c9d654578ca60a7405a8d74a8ab427c2b144318c7e08fa215c42b0a6e10c2a29c84b245d47de1f591f6a8a319fc868544f8b5e0b92a26c4fb09fa0ba29e9c4fd27a50f161e2807d07f9512e068845ca3f71cdc1a191faa8933acc6f981591995511e17282ed02960af2a22c4f70ac5510e065828a9773145c2908bb8a88311fc98a543f8c024252a1ec6c1283950ee2c483c103f9470e17b91c2a87308e4146543785fa0b92a1ac09d052511de82d847701ba00b2a19c60716290cf619e9048a863090c734542f80de50b6310800e88af13ec22b542b866248c2a14c51d0b2a20c440090d322fd06fe06881bea44712441c792230b25509e33f87310aba509623a8479078212d2a11c5630c8219fc20d479385ee1e4a972c5c325c9508635a84ca801f0bf4007439f8a520e7a86ad0d525d9507e435817ca83b04e489f4793a38613c43c94fd38a5a12a43d74eab9d5616947e9541b865e21b4272907ca833101406881ad24d211723d9c32f0f66503e844884b281d505e14c836aa82b0cbc15985470f7144960c8832b22493f7e7ef8eb2a8270af417747b385f21eca3c9c56d0f25504636683c720e921b6360832f06d244943ec854710d9503e197922f0a8e46da154c32d05524f7a7efcfe90b4a3f7aa06d089109606c42a3922ea817149417c86dca37714948dd5409893602d432984310d3a21564048854a80f1ccc87d5405880a0ed49f154039ec61b4c7ba5401847e170c84a53ff871212ec28753fd8ca61a629fdc21107d6016299dcfdb1fd210946c747c7a6761f1c12882431ee91f1e7d9824b1ea5186e3e3861aa55335dc2628d129e9b3d3412982451edd3d367d0824d1e99042e0a0810a828b13ec954406d828a01b29fccd1b1a1e094468953f78a0212f415e82eaa7eb051c9e98182a2db13e48b653f3878a01b29f8c32f065a2aaa88bc517222d4fbe43887cf06114fb645f88c100594fae40a869aa2a71b048a946d78dae138c36f53e990b2212c9ef53e78602060a9f2c3590d96051c18082eca0b7035c82d513d8a4215b41c786b522794b9e1a892e699eb43cc27d8cf4a58f070c0e28553258d4f8e36086e70cda4a1a9f0c6ed0e5619d427d9086a6f314b425485a8a387149408d91c2a6e3053c1ab81c4a6ab19b424086989f1b1a041464f8b9f1a3e2a9a1d34326a94d7e1229378a493122c9b8440d8a5249221c2c38508194d1e2ba9346a697050c9a55197812e4d7a0f8c14f232d07760ee81f099bb050c66e53ad8a4e4eb29a2c52f26890d260e68348a29b14a48a653df8dce0cb4917537585fe) (q (ReplayFast.packedGroup 6 0x4e2e2b5938b0b6220bc2cb55038a3a540a9b6c51d243d32e60c48cb8a69b126405a877da30a16de9a680f683c742743be93990b6e078a15ac51d0c4e439c15a86d480cf060c0bf8067008e4db2af0c4bf097204c2910c71324411a363468fb10d123eaa346c68d0d16402aaefc5d700360af4098814505d14b5e0a181c925ad507e2958127283d57762f281df07261fa43d255dba2b604844108789033d57669159188abaf139427783dea86b50d411f55d58a4613bc0ab83de80b314a402c55d38c8e08faae8d385121a4f7aae7c80d1096117aae6c52505f21b62a88c10d2a21572e12d83132b820af40119400ab9338041648f1cab8f399c6f184c51cb9367640690891b3946162b484990b2d45668c29158ab43393c7f682cb1e6155ae0818128a56302147e9524f893e55aa898c6cb0e61117e230845f09da493a231c48d262e20b4ad09130836706cc0d884ef09e215142a38463221e1c8240bc405090603442b880b3031206b440b878d0f221f5c3b592b0ab8b050c0e581c4ab870e0c3d287e9100e02ac1c955c1802e0054189825b047e174415e475f8bd610943af45e18062178421295bf87ae0e4aadeceb906f63a3aaddc29f106a2f72adcc11919f956de09c8060ab6b07240a382ff20d6020410355b38ad61652ad8c10d02b248eaad7c07f005956b629e9172a1fb031487e55ab82320a12ad4c32f28192e1e5c3833106562e925c3cb6b065e2e1aad1c66d16e14c5e40690892aed13863c893171026138423051318b2e0ac429b95a28e5f0344844880d241a0ca439786632261569e19793f3891a49a6906882d24d101f603e93f2ab4b0bcc1574cf58e6633d2085c19902154936363924c977314745dc51738a4245ca957c521255d4a76247929c99c703a467150938a42424a712c4b91c494c162509304a2ff14948bf485f8af6217a3afc03d0ebd4c0e2449302a55b148495644278902109aa25c4110c954a361d984ed251a11e29e2c1911096422437393c4a7830cbc3369244a4d3034424693c1056214ec29b84e1036249a4a2555a389ca205aad0c53b0b2d205e068881708bd2766068848d2782165c194882d0e624224406866313b1567e24f936aa78312342cb920d10594916844884b0e3a1c7c2a393c090a70cbc3ec87e110a6212c847924509d556763669082a7bb1c7c27693dcaac3414c140956ea5db1274ab051b7a11e177c976853b236d4836406908901a206cc0d884ef2419566e08691c697b7128c5ed54218a3a50825edcbdb0561566617a82f913e9565e27e82eeab2b0bc4174559385f254ca91cc4bb2471564609c82f92249563e0b58224ab1b128c158558b88aa114420784b2ab133bdc797824d1a9d561e0a3830105d556162e385d70d79560e03c949eab030c049d4557f897a1af2085c2b7021511d62078474a843159ca10557d85ea505aabdc139275d55e60378180a25f16248975573874a13628a2c0d1228944ae1019097021a44aaa99c51d0c4e54cc24e883129c6424a4ecd573091a2762abbc0d12261518e14e9462aaeb0a749fe50ef80ea43ba91bc40f094a55bc2298663246d55ce2778460aae3365c043556f881e1294959556d86a619d2ab5c07501f155a624685690b2620b4844880d2acd0d1e3658346aacf10146cec0d11b394c5e3c89089102620b498b55658736113288dc6b522b6446c36b55038ad6540c2c95563aa9221c2919c56b24664e2a8ffc6ed2901132e8ff84caaac3122c5c850ed8d6a43b21e3c3c70a1d557e191931d00d104ce0999028a52f13ec94b555d8cda29caaadc6dd0daa0b3c0d1555986960bbaaabc11909955556053819eaaa700640148128aaa31aac589554f8b6243aaaa6d09909be14a4861554b81960a4aa14c56702361ad4a1455498f9e0c2aaa3c5c50579551601a85ed03e554863dc952106c9550e082954180a604c2a9fc38f132154f630b828ca8f3427485146138c2651e481b8714aa770c2428482a705d554de24e85212a6d54e617a82f9136154de2bd9092aa6b095474c5533893a0ac2a98c4f908e5435667e91790a764352a97c2af14d954b631392cea35f189c8d7552b821a41baa07c4d9241e4262967c36505664b3c3ee51a58d824692820c32b065e29b21e9c2f9027214842c286c1281e0cbc82088590ee646dc29f86dd01920f4c3c75467a8ce27eaa94c4150bb9549e298812700b132b66569098aa4b1b041d8552383d20bba3a6c57b09721bcc38483150e9a4242a90c7db2a3f16c48b0551d85025202a8dc32b065e2dea760c7091d8154665ef82b0aa2f449c50b551583120acaa89c353280f43d427d9406aa231aac47c550f8d724932a86d4991381542e52f811b1529542633f8a8caa0f2cdc8298b38aa0b1ae4a6b51f38af647caa81c82f0b6223f28b4c10d11f905860b09169230d205e40b8795035954060379186a9ff34048bc54fd8d561372a7dc8010da953e631f903aa9ef19349db824d04a63d22a7ac627136d53ce1b3918d034953c60598d2ca9df0cbca76d11f27bd53ae29b81a4a9d315c405b81a4a9cf0a9c184536586564d92845d08b036153960c893c6a92352441b254e3821a41a2a70c2a11d3d537e14c8366a9bb16c4a6dc0b10349536633194a0a5474bcc0604059874221ac979930b00b133be67781ae88fb11f495154d799a6) (ReplayFast.packedGroup 6 0x2b840c4957b29a2434c19587dd1702505c1918b2480970d7c0258a1f2cf62f2454591ad104d59eeb3d8b250096287c545938305f252d614c80b1296a067ab3dc3231702012c50f82f92206012c50f8a8b27060be43ec87db0fba20342d890d320d2067c837967b02b6188407180ed0a6e13bc0378075176611747e98bc2ad1301d417c84a10c4e0da43ee87f721a65a1eaeb910680972a2c0258b58ad0b1024420404bad0a2f2441388390fc620bc83385b10ad60bd48ad9417178e2c942bd852b06462e04837810d21321364a4f91c70096483ab42c1cb0a5e2a2c2bb85a908f6050c5ac82f522061f6c3ee906722b62f1c36f8bb3060241aa2dfc6d70d361a7435586af0d6619ac33388f90b7e0434422819f01621952b41d1c7176546b641890d30fee20045cf858f0a4a0be40a981db2d062f1c8d68bb300ea127c883813922ae2b8491d83570a955a0e41890d3105e16c45cf858f02a62a2c0ed91b502322e04abd881b15c146b64188801173e163c17c81531516076c8d686ab22ae20f45ac51ad8a5220c4869968315c255ec2bd91acad0715ac294882f0b620d5c40d854b170254ac84c56818602582aac0c1472b0159fe432967d8fc6440ab3dd3af2707045c5ac5245865e49123cac56b031e02c49c147918f2a21e43c8881301a219b422f44eb90e21e3437384eb0f5919e62f9839503bb19e40ee5679865e491486748439036053c4218b4906824b8c17e940890870d7cb3c873b16ca206c59e832d06ae3b0a039c073108555560869554a61b015c986567983e21584004855f06b64b8c0a781c52cea1b2c8eb881b1282251420480df05022d74176848f2cf20bf45a4567986be0a7c74a92dd09660c9c385839d017a1152b3bc37b1d2159d60f88561238959ce0ed81d702864902b38c2ff0d960bb2230c3b509121182925d24b24211fae28e84850fd64ddc4068813105a21d42c98539245d1fae28e86c10a8614dc3f54c9b8d0e1a4464d566f831233bc1b384f10fb21f6c42585b10e37458438d566d8ad602c4b27c2992c9d59ae08c84c8a2f70cbc8bd56698ad641baaabc56f2aad599e17c9157275d03c608b82f32cce067c3c185b121a61f6c0ad80f106d5599e07780ed22bb0dac8ae815aac7f216c43188650b6205a43f19567822e0bccb1f51f18a8a47c2577c0b32ace1d94577566583124b32b31c045010e00740605661821a067ab2fc56f02320682b2ec7390b59596e0e690f8a0bb15c4059905ca47748ec086815b02ba1b4caea56598af6158ab2bc14306a24902b2ac06f20d9594e1298eb2aca301240bd564f8b6e165ab26c36b01f20bc4abc50ab831202cc24190aaac97559c3bf5649905e209a436c13905f221b23b6c76d0fc1582e0a1960aab7f07a417248258bca56fa2dad09d216e42342da8824a2b310148ac845cac8f1b0438f56458af20e64226455d86ba037c398855d0ac211e428581c6ac870bd436086b525214eae98d816d11f141ae042906aa35746ac2ca531f8d6a0bdc9484d33938628ac699931f154d34ce4e18a2b0e7221a423d8a992212045c55485250d820bdc699815b00ea4eac54f9047018934ce3ba875310ca1b6487886ab153e4f4484b838d1a662a829d5c075153e411c17e93ab1b1d08b684f863f045a08fa5efcbdf0f754c7e54c931f00d259061798117104e20bc41888390b62434c3f1963f833e056c075836aa63f0bf4152835f1532045c0a9931f025a001cb1ec2f71bd54c7e3dd883121a62a6408b82f720d2056c310806f0af6189c54f82270a52453498f563b81c60572b1cc4b1212e12cab1bc10d11f158d6553866321e219b454f8aa3209e55bc0659031154158ce05a842aac63100c8dd562f857e3f2a488c6332c320234488562d83d2079c18e562b955e0e3c55a5629897a0af28b8c58b22e1508e1268ee88e47162c3919422ac4f1904232841aac4b1b0488b5623a9da2a6ab10c0bf2c3f03142be901ea30315bc8c0561d891e4c5ab0dc313057958662f6825526f51b4629084890fee434c8c386d1220d585e36082b4a99715d4a6551a58a4a46929a5c147067e0724033d34b038a019c27d82eca78f1b9c0c88331278d585617e8fecac270bf471b45b3822e16cab08d2e32811583e04283fe96170d643658b0aa44f489c2ee560d894e11d2b05c1cb0a5e571403381c0a497573c416521b8a3a486c9ef48538fb2214c3c5884b09c6492ab04c6c105f21ee2a8cc2f30a3e54628c4d1890e61581e17c9126ac0b0d2c1978d9499d70cbc9228ceaac0721aca0756018ae621aca2c55ff817602f401655fb829e42ce0ed81c0961b0e0c5864421a166209220cc4190c96158405243af8bf20eba048c63301210e4e21083d5072551d62f6803f28ea57eaafec2c50592399a11ac08d0c6608d2a3ac79f098a51d2afdc2d10fc957e67708e9f0d0e3b92988c4c51da138ee01f80431c754c3e988930f07f13ff6761836d1d3d3fce7f98ebf0b4a3ff2883c523220d57de29884d3005a01ec1fc55f581be076c9b855f3839e4dfaab3c80d21120624ab354d38ae223e49e8810d071a534c0cf474184961d02af8d5f105960b147e055f19c6e0afc71655ef9bf20b1475455ed8ca60e4aaf5c41508f1405e3458691202d57a6081819cabcf20b4af2c66d2b9d578e2b385690ad62a1a8a0c51d2281))))) (q (q (q (ReplayFast.packedGroup 6 0x2f62115c051018a0c9c05f84470de6407a07fc2091d2650cc6944041875a0934123805d0482010407f81e3041234a43ad8e9683c7395410b8e6081ff178403783ad00ba078c570899302f639446f18159049a348c01b85eb071a0e0c02f80ff1cbe0f543ae839281ff378c0ac8c151826090407f8e570456399cae38cb3059e27c2115c0c5086e110c38183d90ac6005c18a90a481ff03fc16081e100be07fc3d290af100e08ac156499380ba078c1d685e104820934691804d233636e460a8c13018a02fc4c98443197f407c3808e68932703a472f41e38bc200dc03780410bd60eb41268241132634d4758804f250a3b6465f87710b8a39c46608ea30586332409690b10252130420e80fd072e078c3f34cc980de4fd2660c10528ba04a4187929728d132fe120804f250a3b64758806f071a37c40bd8159059e13144f889958af6137a4c9c3ad049a19344c9820d0e8d264e120875a8bc301041d682470bc2264c661820d1991264e109820b1d2d178602e8cbd00ba010473083ad048e086472a4041875a091c02e804107ae17844c98209041e330a4c9ce55042a32f2426c13102521d6629590908bc301742f08ae1109a01743ac45e180820f5c1d682470c9a17844ca8993132a082c3698cc49967137c2bc80c4932b3a741058ccc909b1b4c73340418bd60eb4126805d04822134017803700822654659860f197e348c6f180c5017e466c20e80231b7242343d287e9072213040984cbf932a0904104820b250a33143698ccc932b091c1208e5519864a141078d26909b0eb4123884d0c1e39b4426860f075a09341208cbf00ba21343078e50909b0eb41238995109a39b44ca884d075a09341208cbf00ba26544268e50932b26541d6824d048e01748468241198239b2693ce8f0da63a72660ce51197f08247378d250da6013c9428e76996732fc1058e50932b17ac9c187a4909b1fb41d6824d048e0174120884d132a082c6918db9183301148cd4995848239546948dbf0092466a426c241197a3294659804f23351fb61eb80370ca657721d6c7ed1cfe01747298209075a39ea3f6c05d1ca619343f685e1041a265474447ed80ba394c32682410f561d1c02792851d122c542fd899482eb01040ba479f80ae09048ce475b8bf62c521d6c2110d223a1202ec251049639ec02e8cc1042a0eb21ecc7030e22496a1d6c1eb15c2193412582551a4e017466083ad07b2011460c932b0482031405f875b088e407c3808e8a8eb7092c12a8d270482017466080c5008a02fc209864d0afa11321ecd125008a306499581eb04820f649b280c5017e107422084430046407c74090db109a0c5c73e43d9808a30649958241018a02fc2218703203d0eb612582551a4e01746608045183219349958241018a02fc0118131025215e4295901f075a11043819090875b092c12a8d2700ba3304022824104a239ec32680bf018a15e4209844d09aa4d9410c944880bb092c12a8d27048201bc1d6805d1bca013405f8023026204a429592b4875b09441258e7b042e1934851864d03d60eb474083d7049600d432995dd1cd50eb612582551a4e090402880c5233611046de80e91d0501760f58ae1059655143cf875b0fda0434037817b02b200fc12582551a4e19341208f3b26ca4e648d68051075a01dc02e919b1b790eb612582551a4e193412082cb02b255143cf87ed26ca4e648d68051021a0f3c1d684411d060f6474283af11f2127c4f943ad8496095469380510c9a0eb42fc94498da6428a9ccd0db083a031279dc24b0e123a2a740d1ad1cb92b8672c824b1cfd1d663848e688bc3090494c8605250a2c54017805700921d643d58f3b041a08242f08ae11daa5124739860f00be01dc3ab909d273117861268de51d023a1473f8e6b07ae17840ac805f0ebb1fbc3ae80768eb334343a38d371a62329410682090bd634d46928d2d07ae017c0ac80770eb24e0e3f495eca6cb3a241258edea657305c1258c24a35b3b241258e80a24b4cac6f250a39d0a092c76a4f3b999609346604bc3862a00125d9d09d03bd2e0605a80b113712b8676a83d71d91287e7738edb0da63ae24cac6d31d09264e3698e8e8ff309040624317862e1a9c15e47ab8f56094c1268e7a8f573a1c1228e988e8f34a469b82471a4d19ae09c852505f2189c25080750ff2441a333c40b151516fe068818901620a6407b87650ece36742d894ea8817012c570840b178e19445ac440b96b20bd488187db0b62199c08691ad143e2d6420582f500962b8488187dd0fb214ac2bd81890346067c29b85bf046e11ec36f8d9d176612a45e14667a35a287c5ac840b05ea440c3ee880111f21aac36b86272d0516fe8d68a1f16b2102c17a804b15c2440c3ee8801053e264c4ca80af016202a459285bf09ca13c409e813f22ae1b743a386ab0c461eac47c90a302da0a8479d45bf80962b840588b2516b20bd414f912506462e02205c40b06be1cea205c04b15c246b450f8b5905ea14ac2bd840b17921474413885726ca20c40868b811002426435586d90d7e5602205d1ad143e2d6417a852b0af6012c570818913262654434847b22060a7c3ec87db0fba1f7c84485b110021b7c3b58851176612a45e180d12c3a367454e85bf01f203dc3358667081604f409f91570c4a00c435791fca35b4e0c29282f90096) (ReplayFast.packedGroup 6 0x3341e785e7075a103451581d1283a0c84520440d823a0eb42968a3f05ee596c034829f293229047dd91391492032c3c043ad879e179c29686c1023a14940668577075a01a400387391326411c2d38139283a11ec254840d114a0bdc08b91790ee60c84406914516052296579881715e91036360878f1002434c88f82f70f222bd21d6c3cf0bce03341af81d1023a1b04b0383ad065e229447b8329120e2c1448088ff0cca037c25483c1081a0532483c11d2c0e0eb419788a51f76199247bc1170ade4c7a332c6c12c7e5734357940b0bc6045c17c8525053e440c311885d0fb21f6c3ee8137109616c4869819f22c2056c05492430cda199448a891300e5229608e82f915da2a647dd913915ea032c14f87818cda123cae79190875b047417c86c10a4a1e0408683ad11f21aac14f907a8f030be4360952089d7045c892411d819a26bc08e80690aee161c36084eb053e41644eb86f313aa0bd41b587db0fba1f7c83388010ed6456c87889e10bce276c2938e2503a216948ea913913ba032c81844eb819a26bc08e806909d607441ab878113ae3eec89c89df13aa032c17a88a520ce456c4f0886908f619b46849102914b0bd4a5747818dce063c893832d27be0bc443882e50f9e539a275c6c100d24c6c4f0856f114a3b0c1ab834b1386275c0c4882920b213ac0728780914b0cbc1968ecb1385047606689af0e720cfc08e89c30eb6053c2f0965b25c64c6c4ea812d09f6278409086b51c9e1b042b79291214a565208ec1ab0e7203342bb811d0b5a21a4740411d819a26bc19f8739114a277406280b31b2a0cc408e48a58d82129c4ef80d11052047619089d6819b229454f934500d20cbc2978b19053e4164066811d15da2bd41a59347018a4bd4579411da68a01a44528a9f019a0a7c82c8b1906020cbc0a3852f15da2bd447b88fb0696560417285090d8e0adc08e890715e2128448485a51d22060c10c8eba92130cbc7f78f950432527c086966e920f14bc8e3808509520fe47e980550c5219dc23b411d8a5e188431385e715e21694b0740cd853e1b040c4832f05ea4494a8a91232cf2506c3dc810d023a043c09f80cd0cd2199431386250dc6471c483890923f92a7e9a28069114a0cbc1808a9f14820d2c51f82f51fae3aac14f96790d12506a54fd34500d2526451f49178dce5392452c917114a228c8ce8a2a922f4d140348717122e2a7c194834b053e4d14b118068953f1c5c9a28069122e0c040a3858f05da1afc8d68a9f238e043454c82f522061f643ed87dd0fbe212c2d888010ed64584b1a9242a35b1afc54c82f52cfe43c248bc301028e072c1ab85e710924dc4adf82ed01be582c36685d328da245c3408ed78c4e3b5a8cec3572d01449636082f52a4139f608c8e7ca23f14948bc95110db143a617f834100cd432e0a39670a15f37948c250ab8166461482f819ea1470bfc95a508d80aa47da3d6c59509ca1eb258cc48f1631415e425880d0cda123c9ee4aef819644e2550c48315dd179e2f38849154133d6068829f102e13bc8ac4b19865e06ca58bc66d2486139e9f184e710e1179e58c8cf5162e01a452285e705ea2bc258cd057163e33d40348a45154214bc2ba85a908f6129c14f8b1920b22bfc8658a9f03120cbc06887910361416619694eca0af43945504ec7853e440c1b382f11d630ca4b054cf5a68a2a820d9c66d0f2203440d94aa19542276c7638069053e33d454f8eb110da2c7a758caa113b633d454f8ec700d20a7cac8951315fd33d667a8ec700d22a844ed8b1f053e0be41548eb09e7719b4684d5cf0fb12c0633f96748bcf107403480c5053e02cc2f38d2895433b1c034852d23962a844ee89af0aee43d49bc89e513be0314336829f016634a469c82811a1203449b889c28e3b447c38e4aa1a39614b47638aa08f931f240ef4aa1a1ea03140348f3b164a0a7c17c912710da2c0440d8aa09e7701a479d8a4f053e0be4154886d1482206c5154f3b80d202cc14f8d2905f2179e6969057042e3b642f38d349db334a482b8217042a34d46928ca503be1f249be4ecb9036275a763cec70a5a43e2763c9db148a43e439c8527163604640968df89d63206c57f4ead8272205a07fc3ad01fd3a8e42587648a834c0c279854115393a160c48e83ac9644ca740c1d106be001a73ec52321d139ee1ad92009ce315d4af94e6b81663422730d30b250934060d18d012af53976194916499670be46594df18032554ca2c4de5a0be4b326dfd03d063936f619f83809a6714348158085011241b2693c04724dd209601b8824999306b441684e50b2533062d892cc997f11bc0e3439f8c760e7a659c1890a3256e207fc0ff147d2f66013802b033a48e2403c121100d2b8608d9420874314a48489099074220da4c9c5770eb6335a403c56f237d0eb608b83ac8eb70d7c00381cd1a6517860e6881a888f15bcad543d58ae242aa1d6c11915ed0e4e8bc87730eea42242d88a9d22662cac9a38b2483c7062467e40ff8236045c525405d8ac61bb4839404180ba0eb412680ff1a46010472e8051182a304c12080c5017e111c65f40ff81fe01041d6824d048e09043cf8e931a623ab402792851d9608343698ec681ff01041d6824d048e017412080ff20ae2c54303905881ff03fc6918e5d0d1e397c22080c481ff03fc0f142ad80a2)) (q (ReplayFast.packedGroup 6 0x46442c383031cd546c61c3801b005646c2735c5770dda1ccc73551b182524eb28c8c7fd0bae464489091ad92de23cc19594cca3231ff48908587071615dc25d946d2322158c0c3801b0042262c31391ad232a2274682c08700ea34128d6c98b0a4223341c3870927a2269c173894aa32344844c586270e0223341c3801b0056465444e870327a2269c09581191c8d45760688dc6a2573cbc6d782491eed447e3768bd8a19f091469e4c6b849631aa83dc4bb071214ac8b8503f89760e2478ec53122e12fe69d6929927a11ff63fe8bf90aee1bb439987fd0606162c735c00917b138ae08c8d209bff162c2bb86ed0e6646545ec4bf98ffa2fe49f2888a97f325ec2eb848f116a15ac9da892e8ffb175c247897f0dce19b49218877211e1ff49c2897a8ffb175c4bf866d0dce490c43987f710ea204c428875b12ce21c42e985cf0d02160400d8027116a063c6af896b01821014059857117f21ff26afc38700360e2c013857509562cae227844d0cbe02fa3adc48f0a42189c1da875a933b144c911499b9c5637fc16182c72b91260e256900c92df06440c788a092b3158438a493b81a239aa473c1910ada22f2213c8cd134e109c4c548bd82725062448c785100641722ebc89111ce175c4ce91df127522460d585d7133a24ec2c385770dda2f642eb899d23f224ea2ebc93b1abe22442eb896f13061dcc4ac88e72af62cac45e4959927615dc4cc895913061dfc42c8d5f1122175c4b7838705f21b0429286d90d564f4478e4983927615dc2eb896f1096260c473899927be25624ccc6f31c0d260e8448d5f1122175c4b78139065e49d445e493b927626746af88910bae25bc4cd88bd0f7645ec41688e71096260c81689589307175c9ef896e9277266c6af88910bae25bc81f88bd0f7624ec417883109e216c4400940b0d9634241ad86272bf6260c0cb852912b246d44cc503f9336239c6af8891027222f449dcd5f1122018449d4f1d933246d445e4d5f917a24ec2eb896f1e3a267481f88e7065e357c4cd83870ca24494a438998a07f3c744ce8d5f1336175c4b781cb103625649ef88790fc60cb481a893a9e3b357c4cd852f2775357e2eb896f117a209c416884b1abe25649ef93e51339357e45e86f31abe381c473893b070e194442b89991d970434727c52b09b1381e2c681972471357e45e8827105e419c2bd899922b624ea2ebc321127625641c3801b0056175c4cc8e0713361ce46af4e079c0e44244ce857b0d560e1c72788910a56136445e810d1d03063c2b5911c9c9f147436082f70db2218c84787bb1179381e1c3801b005615ec84884df0a5604a22ebc02b0bae0af47034e2b9bfe4f3c16082c51e39381e17e84c12b0a1ad400d802b0b8e22f409881211c5638d415f8325212a381a6afd3ad27b204a2684c58d029e4ffa595c387021a04649d6899895e316c4b324a9f83124c0493a45558ab21554287451b8a3646c24eecd451abe092c6c549db8b6e164a2cdc1870b351d0e3a187d4932753fc0cf49158af64242489c5770b4d2436365873a82eb178c1eb817492131a8c8529447005640fa483c25b06265002480c63326bd23fe2518794914b1dfc966475ba53a461a332cd6d1a8a090c6af46138dce48bc4868bdc8bcf19b477244d38afa44ba1d6c0eb033d0e4e33180cb2c19033682b90ce8097033402541ad8dda184a08ec11722b9023e1ff83fb073a134a025d247149e247448f85770b0e023c08e83572d02279417c81ad0de63eec89c819715f62cac065839300960eb459788f70d6a13c48c943ad81e20be425c856308060eb43b9880d08ba13bc27683b522562c7a1d6c11701e20eb4ab393af0fb213bc95c43ad8efe1e0c40690d308ba13bc9d74393ac7e03c408b879301662cbca69819f0d561e0c8699666835b293c584818f123e2474b4089e505f215dc88187db0fba16c440090d3236a4b34597804b0a4e2bec08b80f12cce1b7c3559097163d04769238aa9149e023c1af811d13ca0c04297891d123e15dc2c38afb05ea194459784b9035a0c9c379834b2b02389484382e50d8e1b346c785dd062a02cc2b18411081506b69238aa9149e023c57d8651165e0bd41af811d13ca0c040a3818922061f6c3ee85b110024b3420581ad27520c9a0d6c52f0a121afc87885e7163e16940429306823b062404792470a4a04e457d811701ff2174abd87730eea42242d881ad01ca067a047d24700d21ce49a289e50a4a03fc55481390312023c003852715f60bdc08b8392811f4d144f287392636023c59740ffa68a2794292965b039a32d4293818715f60b9c59740cd823a1b0407f80cd05f20bdc034832115da507454c40cd914a01a419f8739075a1b0408e80cd05fa0c8475c8fd70eb60cc433248a581fe1b0408e80cd06be074420685e688b70ed4243866d08b6490a07fc11d06ae03fc17882f900d21ce40e6932c81ff03fc0348739039a0bf475c47818d561c5207fc11d2c0e0eb436080ff0ccb2bfc206c0750c4e1284878886110c641e40b4968681ff03fc1d6811d1f76199414f840c8ccb1994578440d8a4a189c250866522a62bd207fc3ad023a14940668a45081a03fc03482f90c4e128414f82a922a629047dd8a4881ff1ce40e6931b147e03fc09682fd2c791036515811d0d82507452087b3064201a21d6c6c1023a) (q (ReplayFast.packedGroup 6 0x23cc340866d11421fc4499468d8986175c19e88f10916033446c868d00b623cc33686c10a3a22842b58593228220b4419884b10a21c7c34d836106422372261c4c311411a36313868d11c1130e19e80cd11b2130c190873a8987442446e84c3019a236488488dd0bae0cf4478848b0a3a15ac2c988390fc6505c19188ce87b34f9439d433d867a2374261898111e6033446c8b170aee175c2e985cf07b21a0433688ed0b4a0e1c1c5870b0646113459548ed8e160c8c18c8edd0082233a1ecc0cd11b2161c1c3801b0976009c01088ed2b0a4eb48d8931b02da05ac67980e106460f646ed80e31b1d260606691f911b123b658b818711420e1c9e888ed2426235a261c2f511ad0cf619e888d11d90cf619e84c11142175c00d85d30056173c9a28739221204ac823868109850cf647288a10bae033446c833d0166006c01380c10982174c01585cf268a442443f812b0d02260219ec663067a19b4479433d8e6e0cf2595c8e51142174c2e388cf0cc24d5c32980b71b5524ce49988ec962f161c1c584bb0aee4ee20d9c48f03651e46247879095c3010474c4987816a367a23ec47d1c99261645680b312ad260608c8d1c92df11fc2b484e309da164c94a9060926704ac08c8e4c923f20e43b780f4921759cc97348e7821a55e244ec1191159223e08c866d1c9913862b58189091a034427093171991055e08690aa819b03342eb8157111e122c44e882d2709227642584272212233244bc56b2285223e06691090bae03340ab856b0a3a122c2c9882d1096109c3ca8325123d22162988387071202141fc47fda21223ca213c6e71c79055e0ab85d7019a109c9a287fd0ba6173c4428681111e269c39c86c10cda507477281cd11d9223e066888da68a46c2442c0cd060622f23fed1b1112d109e44280cd0bae109c446447d8b4a38fa213c18f0036130401588850256033418185d70ba6173c39c88bd0d02109c261852d208e596c447847d11c9130ea3684c3023222749e691908987391c72686270cda262a213c303117a006c260802b0256130c202848111021ff4213889c917b15dc2c38349223d1ff62bb8587060614b4b2d8bd90ffa1b8437688e71139223600d84c1005604ac2618587060621f42bb8739111a22ec485852d2cb625bc4508bd90dc222f2485c38728da22dc9ae918a911b21f400d8021208e51b445b935d1a09130e1c3856d0ade22ec39c904728da4d7472384c3200922169a280cc82af055c06685d7221226ac373866d1c7a21cc43a88770fee204c42885df091e55dc3ad88f1130e07244244157918a174c06685d70b9e226c884868113561b9c360866d1c7a21cc0ab87f1134623dc4a241578fee200429285d70b0251b49a9934f130e32648c386dd076a055c27948818b021b9c58b47fda23e23ca3f8c5290a6715ec1c3801b005604a426c447d91761fc44cb42e78e76179a066c47d0ffa175c29980cd11020b9c14f888520b2226c81f89aa85cf22040c7851705ce221414f90590a5a223444e90f50e661bb48d9488d853e41641818dff1295221617c94b1236922064628d5f1176220443e879311512206247829f060637fc466832d20ae19b4427869b0d1b18849e540cd8a661ff42eb868d1182231414f8303236237fc45488cd05ea0cb4066468d8a6611f43fe818f0d1a268c14f9059134e357c4c786978ae202cc72e94f28d1b11f43fe85330bae006c29483870af613640159091025244849dd89ab235a1c248ca440b9356357c205453388fa1ff42eb868d0d2e063c2b58827105e16c40d288390fc6486c299871d85f2440a34bc8c10a52122cae888cd070e006c25d802b071215ec26c917102511a363fe847d0bae159c346921b119a1bb436585d70916159c2cb882f20ce27644508d090a6221f457088a88d1b159c0c78827243620bc2d891b5034a14ce05384bb071212343ca80b30a661a343338f1d111d1a361c3838b0afa4b7a299c881123d12b6373832d0cda1c7223ec5d70ffa11f42bd8387095a14ac84886ab0a661474245868d0d2e189c83d95d113151a5e36b86d505ea1b0483d894a8d1b2164431884b211e4f7c413907b119914ce23e84ad1cd651b49a9907b237d12b63fe8e6b08fa51b42569353269e12cc2bd8387003600ac80587090252137a256c5d70a3a122c15885d7091620bc2d884ad021a14ccb34887c8a6715ec17c95332cd222da256c8310af60e1c26f86ab0a660be4849883121a620042bd9667095a22da299c88d110a0bd4a9b44ad822e24ca23ece6b16561ff480186ed233e1a349a884ad177251b42eb83870d2e189c80090090e4e1c947f7832b121611f429988e488fb4c4c94a847c921754fc4d146978d1a4d44256946d0bae261c4c289812422159c4168833101a214492e949709da242c15086971f4e40248a0872706c23fba34bc987130a48444198851292e242c15086970d223ea439387251f2a0cac29988e08d2f0a7c34c468da6a212b4a36900b26a6189c4c28981242220cc428868d292e242c150829f1f551a3680585d30b8e1a0c34686972019400e9a884ad0bae0e1c2e985cf0d021cec80790030cda4ec2595ce6b0afa0e1c00d838b004e12cc5954ddd81a237728dfc5d30b9e175c4d586810e76464633690148a6734249f2853291034f94440493385f22514a9989329cd7) (ReplayFast.packedGroup 6 0xb141688e8d067a3a720f6c1ed1d36379c72a8e990fca1e5c84e844483db0d7c0f68c2b18523afc76e8e651bea1f943cb879d213a1f4c3e58ee506ee3ad485c81ff06660cdc17d86c30c2a04ec37387190a4a2bf20f6c34703da0ec63438df2868f1a1c73141ed8c2200fc9ca81ec868739d473686871ce50cf640d90a485cf15ac65c4225a1ee143485441a18cfe157208fd08f2b3d04561a190ca819b15bc057811f0341021e2bb85ad122614bc0e8405d80ba03348848347010e175c08a897b29b2118a08ac05d019a0d1c04381ab067a008401380e10bae03442478dc5096212cc20e83cf01a20a7c1c38dc3091e52843318463262e36ec46283b10eca1dcc427889b01f21a6c09c93af022a5772066c347067a021c0d585d7004e0084066835f0e760892066c5d30b9e1a041a3833d0bae0334173897e868f0cf42eb85d30b9e15dc1a38681081611f445a88cd0e72179a23ec05d010e06ac2eb8027004211f49a2897f0cda03840688dc888fb006c01591b102560c844bf888b12e619b408c8df48817021c2eb840b16322332205c0870ba6173c340858f00ba06ac2eb801b004e0084070847d0a5a357c2d480c108f6121449d840a890b19b4197834b1fe511f6a36915d0c4e2c644c54347867a544c02e433d80ba021c066833d068e016c0d58733118a07541d8d07b128a19444d143478ba6173c3408347067a033404385d7076219b44d588cd08fa11ec2d28485208e33d44cb4485810e06ac2eb8027004251b44c5862701c203446ef447d8bae021c066833d068e174c2e78681076219b40d5847d28da262c2438627010e06ac2eb8027004203846ee43b183562c644d588cd090a16941d8847d131512160d58485208e11f44cb847b19e91216a3692f113150d1e19e80cd00ba021c0d585d70ba6173c4bd91f912fe1a0433683470b4a0ec44b3847d910a07421d8c3cf090e189ca369008868f0d1c4b3946d25e10d1e45a801b004e411c4b580c1016636c219ec0cd0b1e021c0d581d682af02c407b40cd86420176066833d12c6055c02e80870bae1ce44b0866d08c50cf602e873502af03344a7805d010e175c0ab8961091a49a4231832f0cc647fc4b14157929e2c64399896280bb021c066805d12c206ac2eb8027004203840688157208e254ca3686271bbd055e00d802701822614685405d80ba021c2c781ab03ae0cf202ec087035603342eb802700420174086834712a651b429084870c4e0ec407080d124f2055c6e343b1819a0d1c4a985d7090e0174086808712c2540c4564347819a22b402e810d010e03342eb8189068e411c4ab84831d050d1e043805d021a03342eb89610916540a02ec0cd010e175c02e89610a3a122c45695b3105a422440684e1228a198c1a38962867b021c0d585d7004e0084112c0e101a2373202ec0cd00ba22b20abc1cf110d0176013802b010e06ac0ce80cd070e4eb44ae85870bae0e2c25d85cf0aee4d1445e805d110e223c4b1408782ae03341128887115a021c4b091b112ba046400d802b0256175c19e91df12c6174c2e786810cda37d4247847c844b021c0ab822511360cf41c584bb27ae11fc4c889a30f262512112c33d032e2c5a0abc33d02ae4324043833d02ae0e2c25d88c527ae11fc4c889a30166576c4a24157867a050c043858d019a258429793ff0d96175c06689630cda174c2e78681268a253c0e58387044a055c45693ad12ba249c2b781212c8508960a181cb24f9055e0ab895328da3b5a0fec81110e6116a0abd1cb23c6261469c4087867a03342eb851d03fa021c66e8143039222b42b5910912c60d040e280cb091a579c2c940878bae055c066832105fa221c4a98485115a415441887f7003600841528087044a01d4310851a82af0c8406681570761130e08c92188763221c1d887f112b90ec628e889d2431055e0668157019a257435a892682af1aac1c38529212e1374456815712ad07f619e851d019a175c1c383890762253c261888705f21a3438f806f0ffa165441881fd0d5621fc4ae852907fa137431094e290ff0ec4066894f110e147417c87fd0b2a20c4869882f0b6222b48808135115a221c2c783572166061c44b41fd8a3a033417c87fd0b2a20c4400858d071257348ab86bf029e07f44ae919311591ff62b588ac8e3f22b417c851d070e15ac41391ab1062043408c880121a62574064852929fa455a346c94f110e254c31382f9115a12149b5883120d2045c49344c3867a0ec4066894f09864f944b144c3915a209c4188801105e419c28e84c312ba456c49344c38d820e1c295857b2122249c355948e87630ec423fc57b13310ec64cc84c30a3a175c34683b1134e265ca20882f20ce23348ad894a87631a342eb86c10aca006c015802700421c7c23f93ed11520bd41d8447f8e3e1ff44c7847f0646246489c80cb2cd91ff6413882f20ce456c49b8827105e419c8ad847f2272032c19193232c9e23ea38fc51d12d622d44b99441105e419c8ad892e8d1b0e2c25d93d689871be4703838b09764f5c2bd84c31176263c413882f20ce456c49b44c3a272175c28e9441105a203423f86f901964a0c33191c4867b0cf447885d70916130c346887f0e3e2384a368627114241544168edb101a212c0ea845b0ff91c7e346887f0986175c2e980cd11b2006c01585cf00b6)))) (q (q (ReplayFast.packedGroup 6 0x45c29289929a8f36441288d469de70a5c99a8251049e36ba771cc5f2ad64b2a76ecedd06fa0dec74c4edd9dc20de47da46c98b862c5233dc67b0d9243422dbc4a30b6e408276bc02326b108be11790bd27213afe32f857d2b153ad632f91d89d3714e420b4e838ad6536ca6f966d030e032c901491f923e484273ac18102f6050c0eb4e6b89de4bfa732c6f9063920264ce8f031ea209246ba478781661e1c40492612599397631384a10d3539366c08f1704923d7271ac56b234e40a26ffc2bf05863cc26fad03b28a91d1e3d587469bbb040c0984ddb93ba093412a8eec9b931404aec4dc59b8a37247c282bf1e09372616682c31df1371e6b582c31aed37167c88efb058e3dea6e1c57b28ed36ee35a879a9abf053c1ab92a09a7f4f4481388f89a730ddc1ba8e9e87bb148c3fb90d324be0f7231bc08d049218da68ec57d08a534566d78da50d1e36a2685c0411a6e3a1c1248e629a1315dc9bc4d058af24762677c05d216a1a02664c60104de1dc237bce5b02591bd637a86f719a64bba65cc7cd0619326624e95b12a650c161829330992b149c72d4013802649b2634c18f2425319678f82c11e2d318e3c392cc98c3048408b8a0898bf005491f4b1185fa2c4262ec2fd288d31661ba8fd698af046c53a4c5585ee046c35a8e348e6f1cdcaf94c518bf217dc8484c35829e0bba615c3751f8130a617b92fe982f15ac95e4c058ad6439a5fad3e503b52fb60e5937e97b3046c4df4bd78ac207c25d8c2a705dd2c3e25f96288f93129c2078bf523b11d5e1ab960a8c230d4495045f18372075a144c56722e907ce6068c9f098a32520f7c557097215341d590bf07d6114a0bac2f1043d00ce280850305d500be0178c350066084c0178c350066083c0178c35025607cc632412b897a12e430286bc806700cc62a802f186a04ac62f81ef18be17c40178c3517ae13fc27a91db18ba0ff41eb82890e1e517c632817518090a2662e8bed006631542ab854d18c2115412993a082eb2f5c0178c3523b631740ba82890fcd17c60198c55005e30d41388bb083df09bc5d8412b97ae04ac5f6803301d63152095c02f186a17ec027826d212901de25c84bf2a8100ce0178c3504ce04ac5eb802f186a07bc94c8c05006608241068c5118b2317c02f860f0be231741eb807728f21d5a2f8c02f23b630d20f7c1ef18c907ce3088c5883df00bc61a81ef041231620f7c02f186a0834308412b805e082c61a40358c2e2c3a017c02f18b204ac628821718be305c5eb81ef0be200d45ec87c903e5305e095802f042a316233cc3d70cf12ffe1a8831c85132ecc628412b825607be1448c64825731540f78251025631820f7c1ef17b300bc62c84b905a230145e1c301025907be0178c590be207bc3cb909d1786317c10d8bd718a2017c0ff4bc398aa31a43858bb0961f12f425d85f5161d00be0178c5097730cbc5b14bb18d223182308c6d318bd0a263848c6882571c2c6344063809a5782017c2f1176200bc15f85f3061e315a017c02f0f2e42745d890b903fe18440318c6305122ffa017c12b005d2ec617885010a060bb2095c5ed0be231843878c64805f07cc0178035007e2f5c6028c17097212fc0b5812a965713d4a224b178482091c3b88d1095fb53dc9db82451ec5268ea7b8f8e933b26741278253048a3bca4cec9971a96090c6b24997848e094469f4991849e094c6224985859a58ba4c0c667173d258e187899a8f5f14c404287ae928b126c2518bb09277021c0eb4937ab1612d231bc637271a42f4119473d8d8e1cf2499d2a91add199633289331df609147764933849e09247a44157853a055a1cac3d70729214e197885292331be4ab64679806e5772261c513098501b603c806c8087010c33c49078a3259aa47dc5272c011d062f6874090ff15a44ce45f3897e21fa1cbc5f3072d024612380908ffb570448346fb8a32555a0a8c6fb0ff901f60a8807c91e7098ca7c464981461922478d1b900b923b629090ee91b356fc87143838642557a0b0c52302c100461c18010919f123c8a244cb8a2e132a405c29d101516062c09472917b1204a0248bb84364fea42fc52b10bd227624d9574911f126ca3148878a3e435243fc50327ed204628f91788ffb1b1ca8747e58d9a55623e9c57329091f2e0298128872f010c1cb479d8e32443c230477d89321df238fc29f19de0d9c2728bda85231b9c0c7836f06f2072455b80b1066206943bf90890f9a212c0d8830b0e42032c11482908d8727d408c8a5e82b31bec926400d808a003203bc15900ed1a3618a8109214918565e186408bcf09441298d228baf0b141648f308ba715e4ab9455d9e36094c6a2448589f6565a23ed3371c1107b600a823e83873f1c72082c11fc1020e0f68345038609e404e92e301b24e9c11f85c30b96174417e847d2b96020a23ec345286d102e0d280b11641020e10e821f010618b21d8cd171a3e0b0c68a43478bda4df21a1c2fd07010cf62468794866f4d8419b86870d163b5219bce990d063a5a0e1c34503da16340e185530ab615847fd82a5052507b60f6828726e10cce0a7940883db0964131831f04b609040d58343068a4b8c0f68333066e0d1c7324337866e0ec46fa4337868a4b8c16282d105960cdc75090a51d6d0cde1a292e306ee3aa419e8edf0d0e3b8a199cde71caa) (q (ReplayFast.packedGroup 6 0x2de4701848917093e3e086890315fe383c2bd837906ea0df4192858711f21c0c38780b121523e3a709c90315fe383c2bd837906ea0dbc19083251c26464c2c393450a4e02c417291150e061c3c2d790a927f1464e2bd84b912be25844ff852b028e0b945888c51043a0bb4a04808502d6580c28286cd0e7a04248c8c41124cd384e17b8d4715fd240e57f832103920734481918b13fd240e1be837515fe0c841928e13120604346a38ff505960b046a78f1722bb43bc85249038ad6240c0cf4e1381622bfe1bc837506fa0c84192804b160e15ac57f81c913ae045c3dd851f105e0bdc2d88f93075a46aa57fc32500960c84583856b1536384c47e8aff022e275a57fc321064a383c0258b07153615ac70988fd021a0dd41be8f7d031206942bd852b2686080c26c8aff071a301424f8b11106218849564e138096240c5834e0f86420c941af8e0f0096001c5838b05077e072454d4e0f8642383c709812113fa4d140e48b8922862b02709c3211c2604b49a281c91b222e24560851d016248ca880c2cd1a8d383e1bc837506fa054c08b915c97cb0de41ba8321064a1c4c387870513362c3c880824f0486383c2dd8be50459384e1be837506f24512707ce0f059a384a8c5c2f71a8d457609691459c463fd4704870f04a2392a8a1c56b0312447e0588f98a0770de41be8321064a40fc7798c4d189e40ea887c37906ea3bec61d8321064a43bc88793211c4e37f485282cf1e09443e1928321018a15f40e4837906ea14ac85487030dde3714a2e9098a203385c1668e209c4f389c8808e17058a3dea880c2cb057e3852713cefb1c4e37f2877c023002e02fa871cd411ada0afc16682cb1ad635dc2d78d12a1bf1c4c0318ff2a1ab3d541248d78a19731ec63e822ca17b08a418587cf10e250aa85ccfb5216b09546bc50a99c4a149c29581d2a13b15ac7ccc90303493d2e7cc824b1e95424e00a932498b7025c00541ed98b60de41ba8321064a371463b945d020a174482a87130af61f1c0f68130a0ab0df482a871498b70de41ba83210dde316ca2e82511b8941561bc8321064a1c141168ff3259130f61618c3ca07f353c78382451ded3fce38283252681316e19086ef0e0a51747f94bf186ea41541be83210e2a40fc5f885bb18b541560318beea07f0de41ba8321064a08b49a086649a8f0de41ba837d06420c946468f1f1f26323c1218d471ece40ee38987050459409e0b5900f808e04a2637c25318dd38e65878e38a0134fe47c7d3350596351c6b64cb9831e0b341678dfd1c0a067c1238cb90efd15767c790090aba3bea804c2d11c2e093c9fc500385a2385c1218e0ea0030b2c710824f04a2090c68f8e490b76384a7fad5a11efb3df47c7c2cd059e38227bece3705a23c7a7b5c6e729ca28aa7b4c5c30b8a479411f4f218bf61dc2305c60b1f113bbe1bc837d1e0d351e7f482511e3d340e6818f2104863daa681c2471ddd33de7fa82471ed1247e3028b148c173e6c1618f7c8a0f1b9c0c8833128563db443882292a9105be7ce85071f1e442452f832114da0c94527837906ea0df448f8d4728ba041467b86a70d8e2a542bd8715200227049a281c902ce05bc0b58127152e28f484881911a0614743058a8b2876400a681c57b0e2a425c541849d089210fc9758d02a003054c17b8129009a19926a3d10906fa0dd452f8f8f123e40046a35003aad22a42800c57b11f2426454b852b0a52270454182f72a65351e54a86b52b41247e8848a5f06420c94527837906ea0df448f945d1b75247e19291db1f1e44241ba836f0b8a1b1c3b882ed09fa247c26e8a94923f442452f83211a8e29b2283c3251f3a437c19283211f3a2c3c84f8f8f22120de41ba836f06fa247c01180a1200248842839408a0030c841928f9d06fa0dbc1ba910906f23e3c48f80232c361b1c353801514be29b438a857b152a04c41768d47828e351a48fca4f2ba610c411f8715229e19142bb857b15162a5c54a821d052601bc0658499016a247a7f9c9851f7a0b1c7f34f8fa212297c1908325149e0de41ba836f0e221c0c3878f8f1fe609441218fff05ca3f8684f8b0f0d1a1a8c7f04fff83d63d8c16582bf1c0216bc7df4ff394be293c1ba836f05ca0de41ba836f161e16bc34686a31f52427c7f0c5630a0a31727d4cf49059638347d3c24b1c3d3d269de8f489f1f442438787030e22297c1928a4f06f20dd41908f9d0b5e426c8528023002e3e9c7c78f03213e3ba412680bf1a813e9e192832106de0dd4884870f0e221c0c7ce90a50296005c011868d21362c3c52782ed0a0a158c84f80bf13393e761b7837505c93e3e77d8c391bfa30ec7138e398d1a158a700ce111c1a09446fd4dbb853a3e9a6a3d10909820c941af80071a8e32444e04d4786f20dd4190832502360bdc62a8e170e1e426c71882511c0133de260812d268a04348848c911b762a5a648cc691f1e07241bc837506de0df419083251f3a1ad46488c93053a28aa649c6e7066238e4a7282c118b132460b5810d268a0dbc1be83250f363c745268331192632447ff8cf70e221c0c387929901d64d046a34f9d9f3a3e4c1988f511e3a04346dd4f8f86f20dd41be84c106420c940968f8f1f4f3d447c94f8f86be130414e80069ea3388c99f82cb059e3c1c84d8fb89e3b4d140e48a3a9b2302c4aed499385ee) (ReplayFast.packedGroup 6 0xdbc1ba82e50d820de417686c72b960a3433187190a8e536a116c37d06de0dd41928321001a0b9484d80e123b60de4148816f14ba141c516814f06660bb40119039020a13ec3fe80cb01be13741468a5914b6198c246924a81c30c94190800d06de0dd4172909b0be607941bc837d0b0e15dc0e680e1062e502415e871509fa17142e685d1045a169c146828b08d233ba070c2e5003e008c0a587fd05da0a3414584fb01c211a42d34291864a0c84006836f06ea0b9484d82a723b644241be863f16ca1b0414889f316f22adc0a7833305da43bc08280b109f613747158b6085230dd41b78147052250242b2856f020a137c5b0463f864a0c84006836f06ea0b941bc837d0c7e07240a382ed281213ec363801f0046005c8778105293e572ca1f8213051a0a2c07084690162345231fc325064200341b7837505ca426c15396490ad6063c192800d23b60de4884836f0b621f3c0d194e9104e20b4425863f0dce1b041868719045246a231fc10d0d862d645b1857d09bd0c168ed835f15da012c57d8a3f15f2063c39f856b1532072400389d50af61eec41785b1034604340d7c4df006b426c172400d86f244241ba836f06420c941af81af001a2bb40258afb147e2be40c786e70e7e15ac54c81c9000e27543dd882d105e1b0442585b10e32068c9668663021a2bcc149820301b2034c06f821d051a0f242189570801b0de41ba836f064a003401a41ed8212067201ac1ed06f20dd41b7837d06420c9477987130e1e1c1481d803508d9003610e800d060911b6121824f1ad10fc686a8f0683db0dbc1ba837903da18fc3899109064a087c10e828b051a0c142fa86170c721984340846908da113c1f8862c8c7f07b4382871306f20df41908325219500d6218809d03ce087c14980350c7d07b61bc837d1f6a0de40f6837d216a3bba30ac8090c2a0954a1146159a82092c6ad41ed83da0de41be8f071eaa092c76e43079e963bf2182c21d18320a2a0f6c321064a06142e8837506de43bc15e82e483634efc32341af86ea0df41908325036207b40d78307060a3d9c78f96150e1e42947f4891121de363a182c665059607b41bc8375060a0c840f68b0f03620de4884837506de0df47fa8c110c291996183832103da2c3c0d8837922120dbc1be8c4f1e62185638887030d4638e462e828b051a1b3423686150d010c1e0f6837906ea0df47be8305820a409c10e41af83620de41ba81af060a0c1c390866518e23bec86f90028e430c1c182837906fa0b347834307860a06bc382870f0e260c840f68b0f06f20dd47c88f0518f241548004305835e1c3c0d8837906ea0c841828243060e3d94633900121be4b12183c305049e090c0d787050e1e1c4c16882cd17e22f92182c1af0e1e0dd41be83051fea0df462790de860b06c41bc837d207d06be19081ed03620de41ba837d064a06bc4ce83050c8e0c1c2ae82cf22ba1f1a183c5af060d191e77682471e35157670082471c090c1ea2e81050d4e4c842bd8714860b090c9df8251059a3ffc7ba41af83da06c41bc8375064206bc9df8fa9059a16bc3e341af83da0a9c0d881af12060de41ba836f06423bf477d8f031dd2093418390e3221e157418287030dde1f1ca2e8cb88abb07b415381b1035e240c1bc83250afa1c448588cb90f8d0c1619081ed06fa0c948ae871483db07b40d8890306f20dd41b7837d047e0c147df8c87191239343898ff283db06c4481837506de0df4192823f060a322478b8c2b1eba0b347e8870f03da321c38189111b020134b104305860a3c8c18282bf18b108feaf88c651c1107b67f482bf1f9906c60d881af06f20dd41b7837d06420c941728b11161e07b411f86470c7e15dc2be87130af6157415d833303a5157609682e5057a008c00b80c70aba4ce480080b11b19191e37791e52ba518fe38a822d0c7e4e3ca1a423f86420c9438887031fc107b61ba836f06fa0c84192835f000e15ec0f686470c7e3f8438a41ed9ed2079c11f890918be3fd20d8c321064a427c1ba836f06fa0b940a38b0f28120bb4011810502121414ae993c91fe906be481837906ea0dbc1be8321064a05bc7ce82a703da07240a38aff035e3c740d894090046041487784311c0506c60a3821d28120a2c146808502d601e401180e1146611a424f8fe2835f240c0b78f9d054e1b9c1bc836f03220cc418487d10f9e177c43881b1035e032c27891ef0e412bfe51583311ed507b6481816f06f20dbc1be832515fe26bc0f68507135907b61928aff135e16347ce837906ea0df41908325053a36ec78385af220207b257fc16f0d82149417b8aff1622188489d86dc95ff0bdc1928aff039a351c5264aff920605bc17b86c115fd2de63738191066247445214aff82de0c946a3941d1455240e19283211206290457f918b13652bfe1928321120629047ce837906fa351c57f82cb059e3c1c81d915d1e612bfe4818321064a29041bc837506fa45140b5821c92072bfc5bc890312362e16058819e9207383c0868b790b1e240c57f857b06f20dd41be8321064a074c29590990e061c3c5c28e039a8e3bcc7a84b85821a42648778e2525e6429405f8e2726e6025c1238251186d2de657f8e0f0af60de41ba837d06420c94709810d022e3e3c4ff852b0352426426c87030e1e402487780c51c4a429410184410b12))) (q (ReplayFast.packedGroup 6 0x1c24386800706420c9421685d10aca28a22e8c56b0312159428e88270d8620bc2d888fd034a0434053899523b606ba216c9c105ee307c759861500810b4e14883770e6a0dc439c800706421744169430d824215bc183d06522b50b4e5758a3d11fe2b12148c37b052206a404183070322063c51642918e021c2c39c87090e1a001c1908325061a0b4c1b8837706f61b04148830b0aca10b44ff456585ee264cb298e8e885b06242b581330a3a56cc3e8882f05ee16c44fe81a505ca18fc3d542d3885a0c341bd83770e021c2c1b887390e121c340038321064a1e74373856506160b94153828d0cc6490c43887c10d92274408b82f7277e0b4a364c87120ce456c43b908f0ad614743ca931321ce273c4e6909713951596360830b0d920bdc4e8856b05ca18fc2b2821f139e188409087488d93201c47b88430d922b9a421c56b0fa1201e172863f0aca087c4e78621100d1f46ade8eb30d221a4c8a0479d86ee0dc400383210616271c17b829d2b791e5617b80411d651e36090811713f910062048400885b001c1b8837708591d2635a84ca8c173d2477d430d86f60ddc38583710e121c340038321061a054c2e8860b05ca115c88a46c985ca18fe84f911509fa2cac08494088c2b427c61082e50ac600146fa460b82a604b462a8a39052229a22f3c04d009e266a186c37706e2001c190830d0ba34b8c199430d86f60ddc38583710e12001c190830d061626ca2c8c52b02dd0c3614889ad0617051c172940905da04140a242918dce064419882910fa21f3c2ef887127850a461858309054e0a42183c3770e160dc439c8709000e0c940d480830dce16445168a5d28560cc443888770f9e46dc18589b104520c1c31f85d10da60c341098f2102f5164604181a906e2001c39c88ff156e0a741989676861b33dc7cb43079a060c1a158c493071e10aa127c007064a093c386870b0e020dec15880410e8e0cf46138c25203e107a158c0070352020c0c7824f06e21cd41bd832506421c3438587010bce0ddc39c87090452164425c82b11ff613dc0b78c1a85630ac455c8b650272552c9b642b1831e1b9c1588ab70ad62f74416882f0f9a16c418694e903460a9c558810d289a429a2f3c153098204640968c011bce300c6f9804104a609446fa8d0d0d92378a2c8cab522122d8c19f82b0867b01041a1833d1d31093e17e824e86870104743433d8486398a158c6e714860cc43c68e910f9e0c2c1228247048634ba127c2a5000e36f20d7c1af0bce398c1278d36835f3954a9a8d2881070d14003859101061ce41a14083835e06a40038083136227cc9b880df067a27ba041d1090352001c0418a5f14ba14949b880df14b21234158882d1096109a041c007108606a40c78591000e0c842b587bb105e16c40d181a5021a020c00387ab0e160d0a2c8c373000e10b6971832106650df64ce8614835f0d140a193450352001c0e2822d035e229c4a080df067a24e2116c0df00b906be0039345108606a48848143000e07140d786e7019608b43ca95b50d82037c52a8a59060b19b43ce422d8286071406f848d093e56d45a741af94be037c19e8b5e83530c8400381a9155606bc4f3814306820bfcb0841af8642294400381a9155608b459e856b22122cfc1828b370afa2f7441785b1085a2cec1be81af034510b644b837d830e32d2182c32114a202dc192800703522aac1168b3d0ad6164424c882f0b621f5ca74819f030e15140868119204a10b459d838d008215ec26f84d9213e1c0c595422d94a21ce49a2965b0a4e04b44f392d3167506a61908007035229420d7c10d04062cd40868bdd1062434c3fb95372c2e0bc464c912913cd06a60c480b103522cec9ea909d167906a60c4856f034a1e0c86981a9167a15dc39c934519ae279c59a81391cf906a62b78f9882df15ec006d1db0609001e1928321001a001c3058f9c800f05bc1928035045a00348ed837506de0c840038a41035e3244525400782de0c9401a804b045a00348ed837506de0df419081af000e324409086b52bb61e6c0d4400786be001c0e48b0519262a920d7c57b035d05be1928035009608b400691db22120c840b78b091662063c2b59213104e2cbc417857b0b6243ac8378ecb13c91b0e51387491401191e0908117144d03861298f46806b08b4006837506de0c84192803501c21b0c192832106ea00341bc86471f39202616187208c8f159430586470a0e1c841678e110ee338341298d108e433d4c6b382531ee91b0e006837906ea0c8419282290d861c840538245049a3e7484d80e10a0e0b3c7d947218d860df41ba800d0e421c3c1388db3059e363a390c229001a0de41ba8321064a3e7484d86470a0e0b3c6bb82471b591b0e7ce832506420df400683790c16191c69082451c4519963328245049a387a332cd13048e346a070c00d06ea0dbc1908325287e038400b83332812051c0e94647962a43bcaa3463f9f12091c1228d828ba33e6c12285d08c171dc42e2945c8ba33e6c6c9824704e23fe22b2cf6921b9141e57e89a28523182c1238290860b398484842919f863f541618ff8845b0c94006910906ea0dbc1908305064a00348ed910906ea0dbc19082e5213603841168a51167e2cf42b58bdd105a20bc42585b1052213f40a58147029e1f2c4f38aab09ba062444b8b3a8523) (q (ReplayFast.packedGroup 6 0x1c7a1bfc06122120dfc2b5898d0f7620bc2d888eb105a212c60b86e70e7e2ad419f8af7248638f4151866325862d6a4c6ca270dce1cfc4e7834511fe209c4f0882d0546212c9218e3d0cc64b0c51048eb831e536a420c07d108123a62b58a092436289a1bfcb63182e289a030c06106fe1474ac688390fc629d414f833914b50dfe030815f864229a2030c06102be0dfc5b6856b053e2f743a1c8390fc60ce459d46d183120cbc38f437f86fe4f945c5437f92ba256c2b584a30b2e20b4406884b06fe2b0496b95b501be2ddc22d8b8286ff15ac25185971062200441785b103121474360833f05fe051c17282ed0d4a2ceca2e955b238e189c5bb415f80c20c840af837f001e3eec02e81970696163c379962d06024f94ac082e50e76140436686a5056e4f5c8198d5f0822453c03f85dd210a17dc111437f8ad62b344ee8ab4869f01fc10e433985ea0daa0afc061001e4f941918301031215ac413882f0b62057ca6d8b2e82bf209c419885110721dbc4188801105e16c4416880d211214742b5815f15ee128c46780b1053a055c5ad923301f6032c207810d00de414c87f8b510553189c671415f8d820624aad862129b6233c3138b27163612943d740618b1e01845348321205a26f453a8a39040a2a54a50866308c65422030c15f167626340af8b6d104e20bc2d882a90ad6163c08b915500c2215c0d18329026a0dfc560431f86520dfc0d1415f931a163c816858f131a0754154812d031a1eec4169089063e1c5ca50834f02be2ad409c81890cfe2a745ad431f831a163c39d831f0da106365a395b71599057e3dd883121a620bc2d8851f0ad6045c1798ded033e057c8d5917903460ce40188137027623ac474818d0e850c7e8bd831f1bf1263e24595ce931b0aa43dd88310642147c2b58b3b022e201e17b9069285e46aa368cae92b6e2d8a154c9fd0da2163c8168a090b1e07544e78807144e5284331867f0551201e1a5856b10a60cbc761812d13e237b41b282cf1d811b4619089fc89c30c8c597437f830e42ca18fc11715690aa64de89cf09c22882007c31f1736003c5bf86d1178e0aa45e295e324350c7e18f8adf06fe072450d8a8705522f141a087bb105a212c0078b7f029e1b445e386e70d821c643318427177e037c205d2f728490dfe18f8adf06fe286c0a1898f131a43a21bfc00f16fe0aa457f8bc4863f0aa45e286d1178e003c5bf873f150d003e007831f08162e6a18fc00f06fe0aa45e2851d150e201c41785b12bc6062418f440b95e60dfe40d8ade863f0c7c205400f801e2e6c5ab82f5001e2e6c1548bc5150e209c41c87e30646505c590400f85522f14af184a30b2e20c417e8a8716ae003c50d81d3025a045c17b91391c6e41a471792dd06fe38cc3458e16801f1b445e386c105522f1428e95e30946165c4188801105e16c45438cdd15be0624aad86210c4e003c0428bae8da31b4456f8a4322122e6a368cac505522f143688b7f15ff2a1c60b8b568da30aa45e286d114363374af18b9b16ae0aa45e289dd85ea56ea368d10902a60d540cb82a92bf5161687b850d24d5150637c8afc8a7f034409c85850a4601d424483b5247a1b442a0453d8a7e14f2154c2a915be27745cd8b7914362bfc5e381390d8244fc1908b7e85530aa45bc8a1b05ee2d5a154caff178e1b045bc8a1b081a2ebc296965b05512de657f8bc7268a0aa61548b9a960b4bf40fe4affa2121bb43998b9b15e6002456f4afd832e16341aa926b1b92412241ac29f10692bce54389dd178a290c5e3832f22aa2d5a521ca43158b4f9450d49dd93ba491c5e34a438a4a04e414f8a8710ba2d5a154c2a915be277614f89dc8553290c50d814f05f20a7c154835716fe2a1c92083231f76032c5ab804b177e03c479d941693bb21b450d8ac5053e2772562c29f0696290c56f832f06022d5c17a8aa599d63f5ca0d86891d55290e180898d131e1d5a4eecb7f13ba0ca41969165178d27761b387d91096491c9ef8bc693ab15dcb2e49c786260b924d1c33f05c914f629e9286933b148431394fa92830c643248562920701bc85144e78b061b9c2b88427080a139a0bec52f0396050c0be43978aea44ba0eec1dd072d23f66308c571369210e1268cf0900f578c2ca47d19c2e3e441648f7a8f571bcc5ff479d9bb63d8c4ee82491e35031e06393208f2b14ac0b89602818712e497980c28e931d24364825113091d2615f82c3267118fe31f8fc11e2e0b347e8473585a23e12364cd431df2094c78846c39dce0b446fc463f9bfe3c7c1638fec8c2b32a46a98d6f0fda35ca1c5c389071611c402e437b86f628fa305d46713f1174635a8a94818f008c00b80c68abb15746fe4565859e399a216c4b92cb10aee2ec86c7005a0aec35442d38b9a1b34a09424f95f22bec51f8aed0e7e2a620d8c12122b6418c98e41a98362182a041c37b049e0b4c04181a90522001c2b29345085a27122b2c37b035223fc04181a905a60a440038ab7085b0cc414e8ffc86f706a416986e7010628b40c88331217a0dec14b82d30352020c516833105220cfc7b6437b85a606a40418a2d06620a440038ffc85a7442404181a914be093c4fa934516ca15ac55c8191223d0a4639c873505220b4c1bd8a5f22862d921bdc37706e2001c190830b05a60a441bd83770e021c2c39a83710e72) (ReplayFast.packedGroup 6 0x379a0aac89d10aa46ea06ac035141205540c691f90aee2ea436084f3081a2e4c29680d5001e02cc24d85a117424de41e084a903a244e4987812d168e23f468c45a1806a15c450484051d5a2b342cfd13901960e7640580db8646012a06ac52d006a25cc4b8859f1742129c20791cb20a60f040e880d501b64f5c0968b47097e23f40168c09073a4c622cfc03523f22ea42bb858714121164247866d039a2e4c29691cb095607440a78197025a2d1c47e8e3f1816477483945558ee61dd442585b10a6b458471e418d82aa00d45048ba703b6206c0c64155806a2db42aa803516da063c504924717521b04a0e86e7159a05540078571093622045d0814f0d820d5c06f81c70abe412c5c9840d05e20bb428484790cc61c64660887082ab00d45d4803514120554279c2f7168d0eb606f83ee82ab00d450486c1283a2b342068b930a5a12ac0aa85bd1741055601a8a090d8210345c985830a4a123c213887110e621d42d8880121a61dac36e862102aa0a840968b4711fa056c1d68e1a82ab01a405888eb053a067c07d853500de055491a84f28aab00d45d38a09182e2d1a237c4812505073625081fd0fee057e29280752269019e1ad814f0d96162c255806703e259d40e2855b0ac211bc004859f0a1d019e1ad814f0d9612ac2d285a1001239ec2b08cbf0aa900d60e6815f006a019c51c40358642073453481cd02be4d145498035001e125c2b4851d0b2620b442591090d310d26276927e85cf4614578882e839b0c840e68a1b02bd073601a800f0b56057c0e69345215e2e220e6c035001e16ac0af81cd268a42bc57341cd839a16ac01a8737001d07368848035001e057c2d581cd177602cc9a28bd115d2125cacd938a839b4d148848bd11bca30120b2c14729a9057e323816502be0d2454a81cd006a003c2f087390aee29a466b8a7f117a205c546415f8c8e057c32382e68ecf45443b346478642201c3234817839a0d1406f92c6900f059439c81cd006a003c0598d3d064a0312323c5ab0c8e27f4560813902ca15dc39c8035001e205c5c1949313c22dda39bd3c51149191e0b287390c8e273c8848a2706620cfc0038ec28c8f201c0b285770e7200d450987372926001c323943d15ad284e88481650aee1ce401a8bcd29262eec4f0c0070c8d201e01a800f0ae2230488488069183120c440c4051101201e7568ae88e6f50f45714647801e02cc03a8d3d2cc6333a2d5c189031e2b020b2c32102c9138e3298d8a839f032c0ab4165a42e00d400781650ad2073c53489fd0f7620c459d878d100d073e01a800f02ca15a490b81cf22122a54373882b0d8228e48c2882d10961c6433183411c7a2a3415292c2839f063c6f2931282cb2e24549818f006a003c2b88a2516c2045c17b92cd20461e0c037942d20d100d61908165268a00d44fe81650aea001c8e58b770a4a189c39c89d508f6129c03a8b831db6461c0d687f703fa2e2a0b2c41d00c200d41908b88806b00d49a28165039e0c9452541cf806a1ce401a8165039e001c8e585750b5616b4288847b094e138c19289e089c704b496c8b6316a22d6c3138075273a07f20e7c0350dda47ea0b2c0350aea059429781cf0e6e16a48e5847b094e2c6c56f4165806a1074030910902ca26f454a86c109c6472c53f8af31181138ea0e84e282cb442401a80072396020c39c89d5025a11ec253829d0c8e4b645098a210c4e19b40b284268c8f191c6fc4035883a018401a8325165900d654382ff06060cfc01a830a950f001c20e8061064a2cb4549910917a22a1c0a78341038a032c06f8bcb091e109c751815696370a7405881cf0a5e4dd4851810d00de2bfe0cf916b01f52bce1a4814f06822a540e286e70d82032c06f830515192b7e54a8a7f151a160c360862703fa0ed4ad693e2958b4f945e84a87944a50f457348c1937a50f451c4699a8562a52271ca93039a28e21f4c329061501860078061022a0fa49f284e287d3230453a89bd09c61b2c2c5858f03b6128c14f9021105a20e441990890ede214467c8a3906b6053cb3a81f123ae0714331855b0abe032c34c80f7249e19340538a7f08a611541f183e90a1d230688484e389c62a5453a878189465742271c4e30f0226f4033c2ff0682050c0e488c1117e019a3c0c4e3152a147c2519021105a20c442587f70dce109c546840f01be414c946913714fd138e54a8a3906ff4f14416958d09ca138c89f42e7947226f409c910923d22a5208ac061001e0dfc08a82e727ca1e042b5921b2b760bd45b147818f0223fc0344781a7ca197c2be81430ad6163c5d486e7104e20b442583570e7638f45d080df20a6071c5c985610f02585a3d6c23b28951e2e971840903891c7e058829929e50b9e030837f022a4f9438f40ef831e15ac195878b06ce1eb40d280ef01ca0b9a3d6c77f0b62422441787ac8e3f063c2b58a8724361c7c5744a87959a1c7639f8ba8822b0dfc08a806106fe1c7450dc1c902860bfc1a081c52b7e037c02e934a8e3b003c38e88ff064a2cba38ec18f0ad61b9c39f851d0d82209c416882f1062212c2d88801248638f43318ae32ade2b5c313955b15690dfe030837f14361eec41c87e3182e1c745a34a4395d2581c5664a1b86fe01840c7856b0b1e282447492170b2a20e43f1898d029e53541789102931b28244e7871f8656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55ac37546b791ce03ca08ec65f0b0101c61798519024215bc14f9103023a21743ed807500e204dc2d89067033e1bec48386b700210ba6188831305d119c61258dae8cdf4ddc33786711619224e21b80c48d9f04d43674881853e2ae459f81890656102ca6680b316be129c5ac485583120cbc38f4765891e055c33695cf0ec9205e0a19254900f58ac55847ff86be40b23e4c45108a60e6c92c47af8aea1f2238fc71f00951e361c78f9e8efb13fc1f74757970a012a3a1c0df2cad1cc60c386eb86ae57ea374c19706a242ca34cc0dd064d0e9e1d3844c8c8f123c2df43558e660d522c0c4a723b10d561aa828108e9143674f83611d8510061ae8b0125c6017420044978dda1cc21aac355209111d693583550a1a4902239c355032e0c72221c4370886158a0a0c01f02824992232c67f00ba334a1cec35d0f150da65eb800881bb197c8a740ad85e60472030c0ad00c20e7406e829f06964324ac083010d7e0b9415b836908ca2ad417a83390fb21f6c3ee884b0b6220048788ad7010a471c086813122c2015471e948b15c50da61a5830105ca0adcadf95810d7e14249f2829f0a5e0da417a8b63127a0cbc58c8b5b2cde33ac0868663293e560c82d95ae86d30624180829f06d21f6c3ee85b1100243c4239832f154911ce2978bbb010a471c9668131001e015425583f886d30ce45dc8368873b018406e80ad053e0e74180846520b2256c4ae87571581119618093e515d226944d38756873b4f940c4829f073a003c2b880b308162e2c19794f28817062419594f2873b062414f839d17160cbc58c8b83072733ac1c993da873b062414f832b20b24f6c1b394cd179a032c3ef960d20a621443318e5d1775018606e80ad00c2102c059829f073a209c3be883901961f8c19c846522722ad2232c5710166209c41785b10ffe0a7c3a1439d853e2b9c2328b892272032c818876b0fbe0e72232c29f20b22b12205c0ad00c202cc06e829f006a06ac0eb841d27ca1cec74f8d3d021f09a4062406181ba02b401a8061053e4f945e8873b20b22e240878ae70286065c1a881c70196037c5e5866d091e573c3ec839d86722d82087d059171200d40d5832f22f9037620580ad006a0374566897312e2467206ec035015a16045d4840b08ea003c2b8810f16da06242978647174203742548465209e4acc065840307391196254803512e625c433b849681bb0d2c0a380b3093614bc4b989711726189c2329581060211cc36682e50196035c06e82b7005a01fc0c09083021a0a5c994913288e70d2c2b8905100d2223ca4194da88cb15c437985770b0e25cc4b886630cfa560418085010d32158c23280dd0502019403f908288cb5604284846508e51a66201815501b51196232834b0de615dc2c395810602140417283150ac5191e24d8aa11d0a16de037810d293d11d60878b6d0de615dc23a8ba106965604180850105ca0c5489745ab881e55bc33b867d294a17748199564892f56043d786c70c5111d6336848f01a258743b2815701b5043e0c486c1227e4f1494988290fe61dfc4278ba1021e032c253847520a6198c5c9862709424a6caeb440b806a2e9c03085811752147498988390ede125c05685ab0286102c5b6819706a20c8c0e381cf839e01a2205cba70a3a4c4c416884b083a125c2b5818f2462220437383291742490c06f8663081516ae01a8ba700c21474989882f0b62599456645a186aa242a2c0d3e50159117e331960c877b46340cf418d83a2335a087d2cd001d03560cb86f306a258b42bb89990e662bf448c865b0e2902b605680d5021e06344fe91f9144e0ef44e7913913e2032c14f83390fb220344258fbb144219b4247845e877b47e451383bd05ea27c21dec32f112622544f890352a2a1f642729245278250348a486631442032cb06800e831b491c8908a26821f0354056810f031a0be414f913901963eec191804b282e02c43ed87df0b621dac0cf80f7022e123c5ad418d821e0354056803523f207442c091cb001e47e40c683230779160614f82f90b021b04436840d15ad1606574866b17750ef617c804b0536505c05b886d0fb62ad42d88117033d06362b88ae903122d8c08b8d00821f0354056810f029e477c14f82f906ae06345c586c1081a2ddc1de800f0ae2126c2798b830cda10140aa812d1676012c3c682a11bce388c2d28e1a89e7037c97b904a877b0a7c01a84ab0b7a2e0c247812d16761e341de418da3be0a7c17c80352c0e16ac881800f0fba434c0c68bbb095616f45e6848f025a2d8c08b83bd9c360a84193418d85f210342789106821f0354056803505f2491c0878ac10f662e2a087c2af148502b606a80ad144a209c41c87e3053e0ce44f840ad81aa06342b882f92b7603542798035031a15c490b85a1112a224c51289fd092e209c0c788e9105a20bc418898d0dda1b2c8e2880d0b6220040a78663034241bc0d28a21007202b4a6a896f24ba16044f882f10db20ef41dd86e90dd61acc08791fc8b4300d406a818d0b42053c0ed80b3053e0be42d58b890b6e4adc88845ab831e52ca2d0c0d5031a15c414f82f92b762e24ac88ae6831b063406a8061144a13ce90b803503b60a7c40d8ae7027221745b0418d80c203545128b892c0e2f4437682f9055e2b9c01a814f06b6076c14f81c5144a54740968b61022e) (ReplayFast.packedGroup 6 0xbd434cc52715d115462b980010a4e15448ef82f50f0e27ea2a8c0010ae6149c31e845d05ea1e1c191804b22723eec06587651431117617a8ae8877b13ac194962d029e47740a886fd054e445435583a58aa22c4a035c3a5077a01ac17c845d0e2e1b0420686988cd71e1c5ac464b8d820a7c1918b268c7b1ccc2a043bd80d60be41d2845d0f66581c1de8a1115790ef6035845d0f660e9408b82f9000218f41de8ad28c7b01ac17c862715e21f74a0b80da88bb0e9403582f90002149c2b9835f03a243d457443a580d60be400085270ae6477c22e9607074a18f43c38b728c7b01ac17c8a10874b00041d2445d85f2149c2b98ae8874b15cc25c85870de6065c2b19139013e48ac2938fbb095e192420d88690b8618f4384864a80d701ac00089ed074a271492389f5065e15c40c4835f0fa6074438f829f01660a8469443a580d627ac313800113da124c2b987d3053e02cc1d289f520b221bc4f38fbb13dd0e9639981ad1b5101ae00082f50a4e15cc5088787141d00068d885270ae612e42c3835f0002472c82384ab229a080c84b839903a2475462f95530d721c1c22692f30822431c2ee83c30c320fda000c52706be00040e88a27299601ac17a82f916760e94acc406b8a4e0d7c00081d12996289c035845d0d3219ac20686c115711a665578b1b16a51176293835f0002074487982370ae612e42c389e12122426464a843302061c042b1406b80d62e6a1d2cb1913dd01ae1af81d1046e11ec4e5878f1422285a000d1df0f860be40358001142202b659a912716a5000629385730002169c23d93470f86045c03582f9029e477c8d884b90b0e0d7c05686ab2132532434c91152aa61bc4366850f05de0ecc19484eb206a1f643ed87dd101a16c4869819f02b6038c03a845c815b58fc29282f9110500063e1811700d6149417c814f23be46c429385730972161c07889e121224264a648c95071a0e946939553032627e4000829f220602b48af87d90fb613bc406884b0b62067c8b080e308ba449c71e8b7488bb2dec5db845d21d527e620783c724cd000603a83dd0fba0d9419488370b4a00024f0d63f0a4a0be43558883a2ae2e4a009d1b10a4e15cc25c85870e021c248489099299232541d28c5f0026554c0c982bb0ac610442ee85d38d9a2782035c14f2362149c2b984b90b0e065c3799139069a05449eb962d0196052c20886bb0bba27c436682b70a1e01acb4283230ba6012c086829901621d5c3c287090ed6169c23d80f68f87053c8ef91b10ae612e42c387c305e20bd4acc8883053e41641ab82e513ce052c35182ed032e1aec36688e88f87477c3e189f91423128457e49f9aa2e27e23e1c14f2362149c2b984b90b0e065c3799139069a05449eb962d225e052c2088a110d561aec2ee89f10d9a0a9c15b850f00d65a1419185d3021a2e0c16b87c30ead2e6e4e289ef163227d25c9c29f10b92e0e57e89ea96ff2b0469649fb8cce449c4fd47d38a4e15cc97980c118be1f4a23bc55708ed2de61b98d389223092c488499784a6265a1cac5e507292dde1308c5a86f70c941bd49078ade241a53ac03514e9269629589a496c7148491d4b618056577a018c0312b852d6e20e90fc91db1284476454f890233d2241c48322b111de2a7962687170e2c23b4b57853e5a225a8c11b263d2cee17a82f91389272e57e89ca965f407c9514b2785f20dac3ed87dd0b6220043ab95112b990f2e36683ca964353743ed4b1b8a4a0624a30832f0d5658dc67e414b8ae6149c2c384b9222a32540ac94c90332052c4f84b0d8d9a0bba3c7c32f05ea449481a9515021a1f7427288f9100255422dcc571054221521f0c6270a424d9c1f0878f20f216e443086d495fb15cc293914a95e752aca4d87db0d5616c4a9588f895e3200483495110dad2ba61af878713012b8e15094388ceb476c5fc435d86ba19d256fcc510c592ad682384ab156927f62b985270972161ca64911513f92b5e8238709212d2b162b984b90b0e411c1cc95270956475480f95f6958316946a487091b452ad6101955523a92a962b98bed0a4e14cc1ab814f01be13cca0890391be2325485286bb0d72177433b95eb0a120bba550c05b0e4652820d0c6cb03412a1e2b8806d86462152032d5810a121bcc14f80b3093615c42b985270972161c3b58803206203ec065806f00da527c09380650646158cb18804a8f0f02cc24d857122061f6c3f085b10f0e49cc0cf4a43824a042a437c66d27d621ba1dec323009602dc1de9416944f074487a445d8a6e1172512c127028e0d5c512878a912322449664a25828604940b69408878f162436683c694431d0c02e9139032e14ac473810b0ba6357a45ed2f3261609d2394d66121311be614f94ee8ce71bb439486cb028e14ac84384b923a619cc35c88bc8deb0d749f046758dea19d22c2d5bb08e70bc4585422583b6168437c86e90b0a0894143857b09fa11cc384911494271734a2e49fd82b20d2c4f8c7e50dfb1bf46df85dc93c315cc47c8c95222a040417549cfa57601941cb49a79d1a3a741638e548c97192ca25854f208642624d2c1270ba5263605994d292df0d5c9714919832e0d4448c495d8166442c8c2495b800a190249ed0ad08c92466b1692a091d31bf491348e7824a049c20448bd8d32217a452c5b1112b154c0c38cac8df7)) (q (ReplayFast.packedGroup 6 0x463c358819f120e056c1eb801087271944030438b85ea000403091032982456a032c0610003117c1c580650002149c25c853503120cbc58c829f20b2249c4918b390602051c1e38393166e15c424d80b310aa422c15080cb0a9e453482792b12876154633b873c8a9f420c03788fb269204343b343938716019422f829f20b214d458c8b3903120cbc1c9453588be0e2c03280010ae60a7c82c8aab124e248c0a181cb09d7507c11c445f8716000427585bf08be411c10190970e66049437f8949158913ae14f84eb03120e2c29a832b06ce1f6c2d892cd248e2d6229ac4eb07160194000835f167e249c4918b370e6619cc2a78b3888bf13ac14f8189071614d419593db299a0d9c06587df10a2491c5a992d516be128422f869a8a6b0e2c0329247167d13ae1c58065000215cc1f7818f09d614d455c8733053e411c34b8ab08a6b00041c584eb0ae601941f7818f17da072c39991cb1292252c5ac92cd231a3b1a275c38b09d6491c55c44eb871600042b98bed0e662d4c00081cb071615cc5f68733129625240a180650a4e28441788a2502fd0fbe55584eb167d0e2e1c5878f07dd08e60a1823887df0e2c36082f500ca0004293857329320fbca9391030f0e1f643ed884b0b622ad455f895712aa050c0e5878b26f20ca48fa8b7c87df0e2ca4c82f500ca0004293857322061e1c50887d912a62af44a88b730286072c4d294cb0f162dd419490568717491c1c582f50a4e15cc88187870fb61544333438b8716062417a80650002149c2b9829f22061e1c50887d90cce546c5bd87cd028e53348918af3176e032c29c83ef060254ea275c73317d90e2e17a85270ae6440c3ed85b107162ad49238ae88717149c2b982f50f0e28441c5800127ca2b6a1c5c0010ae62fb40a181cb0e6608dca0f86670b7e12ac4c4823986ae1e2a032c5350002290c0a381510a4e15cc25c8587071613ac11c9527229a477456b8065095222142db8a8712690196000838b09d614d458c818904722b5c02e8b551272471c032810d0f0a44ca11cc53509d60cbc0c4838b053e167c1a585b9169a15c4059849b10aa422c11c82a1288516e61a5853509d60cbc00081470a4e15cc25c8627094216e41e38adf1fee3fbc2d28eba8b730d2c2cf853509d62c64197838b053e12bc5aa85b91f29167e29a84eb16320e2c00086f3097226942df859f169e24c44e745bf8a4e0e1c02e88f1122a1c1c9a3459f8a6a13ac0c4834b053e0cbc313852120fa0bc4172832f19d64f6c33180cb06260a52275c38b0a6a000452184eb11a6235c2cf8ab10b7e471c08680650f0a0c8c3ab463d8b4a361a2dfc00109d60e2c52185350b3e2ac405988d711a61b042938573155e41dc290806510c21e1436a86ab0e51167e46b88d3053e1bcc25c89a5158a2abc83b84a1139e2acc22dc66d0d36213c406884b08b50e2e14f85350002290c0a3815109d6149c2b984b90b0e0bd43c7833914221e1c3ec87db109616c42cf88e515a6238ca93914d23ba17742df8add09520e2a2dfce3d2b3645822cfc29f06721f6c2d88ab50002269414f83390fb616c43ec884b0a6a0bd4508878f09d61bcc25c88e111be273c56a8e3d0a8e14e419194db009514d60008a43028e05448fc84eb0a4e15cc25c863d1292252c2df8535078e167ca93914d0c9712a42dbc5dd071719dc1c5459f800218f48fc85bf16b2126c2cf81891296252414f85270ae62d4c96a85210b6e200403295810f0a1afc899922d0da916de3c18769226616dc9a445bf800247e431e894b12921bcc25c89a50b7e273c5af45bf800218f48fc894b0de6290c4a48ac516a6128496a859f053e0ed406885bf102a012c331834b15c518f614f91f90a4e15cc17a83390f0e1f6c33385b1156a00048fc85270ae60bd43c38667134a167c50886f3097226244c589cf176e123c2df80da8b3f47e427585270ae62ae417a8ae9053e13ac55c833914221f6c56d85518b622ad2277c6f31a9e1c3c6d7824b128235a2275d0c9000112060658840877b01d424a91eb02b501ae9ef832d27dd0006275852505f20d7c2b9806b0902063439983bd0002149c0e882371a120a7c23d85350d822c6c5938ab115660904059915309de189462f92a31db234b229acab916b2153c5af44eb80d612041de800113da27141af81d11a12153c4f74481877a01ac00085270ae6120417c84eb23be19ac3609607166e0a7c0598b27029e0d5c2798b39054213bc62f92a31ae234a42d28d7889df149c2b99099275a1aac1c695cd100a4172275c64b0ae618f417c85270cd512062b983bd0002149c4f6829f0902279c3c3905923be5662240c001077a27b42b885730972161c0cb86f30ac6100c2cf445d8d8212021dec45d06be15cc03583bd031a1ccc17a80010a4e13ac27787b32c0e1e1c55f44ef8fa6199a275c45d0c960d7c2b9806b077a063439982f500021a6222ec57300d600041de835f031a1ccc17a85270ae611743c3878f13990ef603580010aa20ef427587c28903101433684810aaa4bfc2779061250e547c40744eb89d60ca4b0381170a4a0bd42938573053e1e1c881885d0fb21f6c09a84f3109616c429a8b7c8f871f0c3e9c5270ae60bd43c347c38002477c33343bd8aa2045c292857300d60bd48a680012362149c25c8587032e1bcc1de85730c7a) (q (ReplayFast.packedGroup 6 0x516c2bd8dc3281e1bc42ee823b12b6512a1b4c357028600040cb90cd0e86595c02e830102160b94adf816b056e239c3088053069e088c150862115f2446c596435580220da41c593e5104e20e43b787e3105e16c42b581431d060a64a6d94df091a127c1b5818706520bc40e380cb01be0d542988bb687170da400893e5053202c4000824106be2d94aed8bd10af60c9c00089ab1352050c0cb87432cae28845218bcf0196199c30884832a4e0ed45de436980220da49f283a706ae209c41c876f0fc620c43fb882f20ce20b440681430b1a0c0417295bf281217cc176802b032640e408284fb0d7e1b3406580df238e527c03783a9031e42bc333838b022a456c5af8b53091a146c230868b2c990e2e1c58dc3232224221d4c8271062200441790670a3a2cfc17a915b0db22e2c355838a874f209c41790670e86595c9f2805d0646247457d810b22b6239c270410b86ae0c04adf958109f61d0c02e81970286042c0c0807f1abd0e763a1805d2cae14ac2bd88e721310e2e85384dd0cce0e344ae436980224f94008836900020d5c5c6818f135626a45b282f524262f44512910300022e340c78b6524262f44295857b21321ae435582f50fb61f742d88801259a199c1018bbd0a421b6435f8301288d0da69f2800106462cc21aac0b10d6e067a12bc0c50af238920fcc16d2b1d04ee25086de8023095c09d81f9104e20e43f1838b04ae07e4000856b24360d7c38b873b0276076c00889c3295a275a12bc25706aa209c41c87e306d20e2ea0b8827105e16c42b594db03122cea1b4c3550ad6095c00889e513861bb4a4086cb0cfe27644ef435584ae00440008a2913c627443238a23052b1bb4a5e425780020d7c0ed82570ad6209c41788390b621f8c14a94df0652053c0e0818729b50a5612b856b002216144f2425780020d7c0ed80111452278c14d814f23fe0d6c1b481c505020a1c3858ae083f304ec000801113c62744058829903120cbca7994df0a72117a09dc00100220d7c09d856b104e486c41785b100ca275c39894da827700041af81db0022278c14c9059103627fa087c66d131d004600880010e2e0d7c05ec73b03b60a7ca70406580021ffa008c323017a01942b589dd00222712032c0bd104e20bc2d8856b00ca00041af91ff0dd6061c0d280a703b6002206ac3e70c5900260d0805d06b61b2c0a795230dda00240e2839d2a3a0a1c0fb870b04e902f603286ed064600044ff818f017a274419594cd297a288a05ec001064627fc0c7806513e6484c03081a114461bb4004835f03b64dc414f848f2a3a3a54036c7092c7101960008a290ad65664add401181de279a000c06d00ca004400080610ade215414f9059065e32cc0c48b1907162ce429a892712460a842978147060217cc05e8b370166126c84580cb01aa07e482792b10aa2474a06acb37166a0ea43c640bd854215dc32f84a7081e16ac2c0844d017a42fc1d7821e80db0194008800100c215bc03640ad8ade15c40074065a48e01940568011000201842b7829f0cce02cc205838b167d02b600080610ade019400881ab0716220414f800100c215bc0328011031215dc1c58b3f0656102ca66871f014e3ad45af4065800201842b7801103120c8c02594db0f0a21443db876b00ca0bc48fc829f0e3e0ca4adf864701620e2c4a580d516be14bc0a395810a021b1c36680ad0cce126c329903127fa095c065866304520a52056c577094e16ac09d406583122c84a0b4011815a0194008838b053e416455540ad80020e2c032801100c202b4087832300960a6c178852f0ade0d2cac080b105ca140428486c70d9a0adc1aa8aaf010a471c0868131033e01543c2948b20560fe44288ab30c4211ec8a3435591a6235c1e7862708ea2acc09d8ab1100e436209dc6f30aee40cc20784a7139e0e9c3d7410f815a0194008838b0646012c1aa9417155e1f6c2d8959b0ead02b6056806500220d7c0e8800100c20e2c09689c51562046414f8db5021e379a056c06500220d7c0e8838b23962abc03280110d820e2c4e28b3b0819004609d8001002201842bb81cb0a5e16a423d814307160a7c82c859f015a0bc42a740ad871600442bb81cb0a5e16a423d800100c204ec14f90590b3e04ec00881cb0e2e0e2c42480ac8b3f145c2a0829f08b6189c83e83292b8a037c59c454fa0d62cd22a0c2f107df0d5cadf83ee82774324008c13b0a820a7cb03800100c20e2c00845418002018409d82f902320c8c02594170fb616c43ab4535a242279a23ac48708b7189c22d445fa8a61f621aac6c121e21d44a0b417d8d82103209dc38b053e41644f38323009644e47dd80cb0eca27ba032d24700c900464f389210021019609d806502fa0d521f7d5c5045a582a0bec18f000201842b785170a5e15dc1c5894912962ae476381cb0fb61f742d485b10fee11ec966906f16b2043425594cb02fa4b545a9950116bd0d562bb838b07dd04ee1c5800100c2035614f813a80cb47e403290c907162ae2032c6f30aee00042c3835f00ca1ccc1a9867b2a261a7c39681d109f61404362899901aa065c1aa854108ea0c8c4898563050e58b47329033009610dc842837c80cb0c8c032838b00960a6409dc9f5128e004209bd1670db1004617c81190ade145c8af836b09e204dc09d87db0fba4a442d8906721a6) (ReplayFast.packedGroup 6 0x2b1c68491cb1596139c56442b78a5e16a423d8147283e000455d818f079e03fc56594cb159251642b880b3021a069c3bf8783109603cc91882f107d104f600093450d822aec0c784b9028e1b9c46d88dd0a5e161c15b8ac7229a477409e877f1096109c38c8acb0cc612a41e0943b08e21b1ca9442b7a68a00043608abb028e1b9c2978577079e12842908627044a2b2ca0882b710021b7c36a82f10d560a84841816b11f10ade0008abb0dce063c2c3878310e64b3438c8ac90cc64d1cb06840f0e121c0406b842d2bd223e2112c6270a421284360830503fa0ed422d87f701ce0f7a0a4c30107dd0516000897d12fe467209fc1cb028615dca0f9345000204fc0e58143283e116402e81cb06ae08e418095be827f0d5c9b892e301be036402e896d2d0903fe360866d01fe0ed429e413d80024b3455a8ac881ff1b042c1862703fa0ed48b940f182421ad431384ca803b0c9400089e9141a272419189f7031e00749098a08803b000419189f706ae053c00086e7031e15dc00e8a0309e6281c21388710b624b3455a8a04803b149c36080010a42189c00e90391cb61aac36a885910b6200442585b103fa1c649668a070cc65834502401d8196037c00e40bd8a4243c431382c30da901c61a292e3103600261a2800880db0d5c0a1854b09d500761828a06802332d41a0819300130bf419940018022007409c8001104e20c486980c905f220e43f1836b031215ac41785b101d60692000c06d0dda004400e813905f20624159832922621494004867f00020a6c42e4001803a00043238b5c801300740008011027200242928b9315f101b60008011003a04e40c4800905f20acc1978b310162264c5b240658d9a0bb200ec00900220be4036882710721f8c00e80bd00120d7c193801105f2054c000835f044a1ba43678060803b01b400882f900ca00745ef807127e22ae200ec82710721f8c00882f9003a505c004801115da581c57d406580da209c41c87e30012004417c8065017b01c4a0b8a9880e30044b20806c80cb00440a9806480db00241af83270012004417c815300020d7c8168ab7154e045ca5a4009801215ac00882f92b750026000801100120be40368ab7055e0c8c59e406d8022149408b806d031204e407f406d8012000400880bd054223bc37686cb06b21caca40867f02a60d7c0ea80f1053e01c474a806d00c10026000801102a60d7c05e81db001103be35d95048013053c1ab86cb2a4600041af91ff0022054c37581930ac2061c81682f926e20024200951d014e0114028804f009a0bbc11090a50c422654030918f0f06597a05ec35f000200440a980bc81171884a05406b8af2115201cc149032642ca00ec827105e16c42b5801105f2054c000835f107a455408b8135063d004601c806b01de01ac045801d007200449f286d1167d01ae045801d0072209c416884b00d6004455593df27ca2ae2045c03922aa0ca4413882f20ce456c00e801100d600041af8061028e0c04172807f020a502200ec06b002200041af801d060256040eb80390022533c0a2407f8602075c894401d80224f94035801d0022051c000835f0e760d2c180958103ae41ac94b8eb920ee143410c8eda803b00440a38039104e20bc83385b10ad645548ad832900fe528436580612a4612e429581510af645c430e84650cfe1aec8a68915112a0f341d1801d154101fe01c882710721f8c19c882f20ce456c17a8831100216c4416884b0a3a0044030807f0d822c4c36e86ab09b604348b0868b0e3101fe01c882710721f8c19c806b06460a6c554403980fe0044035835f0116000401c82b7065e0bd459e8917054e561c9e2877f29de1b0441482f103ae05140729660811700e417a800100fe1c5c15b806b06be075c000835f0e7652e201cc01100fe0adc19781890d8200043dc8365282a5484a4885390dca1b8c3ec87db09ca04f409f810d0d564914a0685b1259e18340d285e30072022c26d834f0ca2250c49f91fc869f267c4d091fc856f01fc0358001156e0adc008800100d62adc17a807f0d82495c573852b06be0c041a58a4302a2560417285050de615ec0eb8eb90646586c3858aa702de38943ce42b7a9322b0a085c2eb1426420a079c4930dbd02be7c382c51e0d01fe035800106be075c00893e500022d9417a835f0e7652da035c01106aa01ac41388390fc601fc3b7856b2436050c1ab830105ca0bb419984fb020a40e48e380cb01be56ec17a8b351672127c3f583612c9901feb2b80cb0e86209c41c876f0fc620bc2d8814300fe0a640588e8306d60ce40cf80f3091a127c178810d00de41b45a7407f8e860c8c1a881970de658b4b2b80cb00ba209c41790670b6220b4425880d0ad61474360871700020d7c085807f021a239c17a8af711ea2bd426487a30d5a17bc2b590ab033e068c8b080af0a8a19bc38c406b86aa00440358001056e0bd414c9059167a1d0cb2b8b5d01961d9215bc06b04821c5c000835f064e01fe1ab83012b7e0b940a190cd0e86595c08582b70de601740b588e726422464029834f04f20a0439d8f671fd63d1478f8d8f0c6e33ca035c357000201fc17882f515f20b941538323167a063c373806a80ff0d5c36081430b1a00048938369160e25844af8b3d24ae2e2425c852b144a0c048e3949f05ca0bb403f86c70d9a)))) (q (q (ReplayFast.packedGroup 6 0x6ac26d8759299204341c68203174a27e42c080952bd1080e0c483b507b61fcc3fa8d9d0b6214dc83741c9958a049410141b58c4e4aba0a6c41306720f2c016413d8cda11ba078c57504d609a42c0401da3ba1bc2009c013003a072400980118642001c008401d864a012a009c01d000201a40098b49155a00045a580f1168e04642b786c106462ccc0c786e703461dfc42592310e320ca433182a10526037c3368b4481e3000436083231666063c373814f01e22d0c966877f109648c438c83290cc604f45a280df154a07142d292f8827b063c000838b168503c60a785270972161c000892b125e054c09e8b45039a2d048ee814c8027000400e8013175603c415c8ba681e30074009800117562b3c03480f105e206d40008bab02a6076c40d8b6f0dce160c1558b9d0ae20d5420295f517450aae0008bab0a4a2e5437384c102a6076c4ba8979022e107432f909707321cec3558ecd1dc20e9420b85eb072218c41558669257d06d6000806901e20bc40a981db10362dbc0c7814f022e148c03a815b20461dcc3a98571109621945ce865f0dce25ec4bb86c124621b7438c83290d061e2c6f98047199503c608b82f70af6054c0ed8deb1d721c2462f80f10a5242441cc8001173a4a8ca7840f182a6076c0008b951a4e4432009c00100260bc40788ad102c7045c0a9800103a20ae43608acd046e103456384ab09522b2422e8aca81e303c4009414da29a46c42bb865f0406425c0a69553225905361cc84ab24a104f629384b9029e15dc2c3865f094e103c68294cb089a4bcc1d189f9036a06dc0a640f1800201a419180f100c20ae40008c6916e103c6000806906460bc418f81630a4a054c8d885270972053c2bb8587022e000407882d9229a524c8ee8345031e1b9c1a7845d259a25b43c186f11002554409e434f8a4a054c8d8800112d22e64378866d027a1aac20b434580022dac22e8b6885b321a455284ae81e31b0429281532362149c0a78577022e411c9a3836102b6434c3a980f110ca0ca458986ab192a445409e94c900522c343784163898215dc08b800116e2063c1a2838d27a21aac0b18b970086411c16c898118c61f120b1c40d09e2058a1a2c001068a2e5c8239493130222445d24345881a13c4982431f86461c24380813d8b0e054c2bb8c95032610b420191b1003e008c47c93d100aa0aec014838d0a4e12e40a78117063e1b0409e818f069e0e5c1e384150bba45340008345081a2e3a1a7d3d1071a0d3a1c5c57111810d3e0c786c100020d3c1a2840d1732425c5c8431f80022dc40c7840327a20e3447c85270972161c0a98001068a2e7c84b833908662e5c69386190c4e128403a8cfa8027000403480010646004c5688abb063e0ae4566431f8dce160c0a9831f03a24c6a18fc00102a6236c46e85770b0e1c2438093d1192a23e417b8055003e008c08182bb063e10b42018339159215c41aa401386460bdc00943458ae202cc966849b298d004e009834506d30ae403043458026045c0a7834506d215dc0a98e3718be149c9518d8f0972161c00080b316d21b9c292838b23ba524c5cc866d084e0d3c7f5841710e214dc83986ab11490e2e0a980011a4e44145c74369822e38dc2938153208e4d1c6938cf306c3045c000807516ce2e44213834f10e214dcaa7434582a646c4293814f0aee161c384870127a2325447c8055003e008c0148193057610b418f833925460d121aac18f022e43ac3bf87830a92434c27492fe868b054c8d885270b0e045c09e815323620ce420193d1022e00043608345229a177420a834f173202cc24d863d1a590d3e24785551cd64f8a1a2c001218610345c780b309362dfa19cd4c924b10c7e29385d2827b12e400086c1081a2d9c8a691dd212e17745b4841508ba2daa009c00116e2063c0008577022e054c9098ba90a4e004c71b8c5f027a411c4c092a3107504f60008153027a2e5a009c527097200044bf897d029e15dc2c381530e121c049e88c9511f20e3402a801f0046064c15d842d00262e941e3840f082a26042ee83bd229a2e5a009c48f002626344c043058aee00043b98775109616c48b0819f0e32029c0598b690cbe1604ad18b6a85731b0447b42a38abe1baa116c6632099081e36382b9239d04f6693910481e31e0c439871a803b007409e82a301e207261928aa681e333740a181c9040e00d42b7834105fe56fc5b095b5064a2cc457c8b1d0d8203c2103c1c9028614ac2bd941f06820bfc85181c52b7e08b410342a3827a0074000806916922b3c1918b6f031e0a8c15bd213174d0a8e0008bab06462dbc373818f028625ec4bb84b90a5615ec51284db1b86136435586b9071a0a8c8e38b9485471b04000897b12ee1284112936717461e0c43983c7259a1c64378902f0bba2e7433187ac840311ac287413d803a000450589f313a2278c19189ff031e04f49098034827b00045058a2906460024294813c80130d044ff86e70012285209ec00114160a8c25c8341029e0c8c2c68899113604f450a914d23ba052451180df28761b1c100828a829327fc0c780011416109c43885b1259a2874101909705fa513a09ec34113fe1b9c004c2251446037c81c8008803b012c000801d268a05245568ad101b62aec0c7813d24262b3209ed34500022aec0c7852f0aee04f42d4847b056e) (q (ReplayFast.packedGroup 6 0x161c12086f304ae06c42df8577000207d40cf877f0f0642244068801119e25b436081c91722148431384a121e21b5417886ab15821c520fac10d11f21c246a782cb0602363a0d8c577268e1c2c2c040e98002074414e80e8828b0414990413f803a004c00081450a5e04fc2bb81f50b52018423d81f904062ab456481210a2e1ad405b81b10ca647c2101c013003a080c0a241f98aee14bc09f81f50b5211ec03080012396532c0fc852f299600042bb85a908f6472c1428b4501fe2d02142c6c10a82495a101c24121920c9a0fac00103962ab46c88acc827f07d412086752636000410180c5027e2ab456480b10ca61c243858dad1a960b341808d8a840714bc0fa823708f600048e594cb027e07e656580ff158d07d62978241039602c40fa81f900022b24120852f02de02c455685730972161c19386f3210e095c3298daf0e1e19849d5863f062a18ea0fcc001208e4d1c5638acb053a11d20fac52f02de072c0008aad0002072c46d88dd0a5e161c380870904ae23e40b68ac10942126c56381c91591051600089c913d2051450488fd22b620843c48b8481d3472ca6580e914050516120852702de05141938869000202c429384b90aee161c12081970de6421c12b856303ea28143298daf0c7619820fad047268e10d45018a071de611d20f1c5270aee161c87782570dfe32520a2c001053a02c425c85770b0e090419387010e12065c2b188f9080604340cf87851006051450285712375051625c841d072e4da4074c475140d0076009801d01d228a45b28013028a00045d5818901620a7490980350a56078c355891509b60e34086819f0f0a200c0fa8bbd212e2f2424d8653085507d62958001175612844818afe83c715ec1208291186634f477387031c4905160008007175503a6074934513ea03a40d38035064205120d3c00727a903a60008a0d0a5e00045a581890482484c5d4816f064e0004297818924262ea42c382410de6095c074931b0e16047668580f386960c044e340e9800206249098ba902a2051c2c3852f04821bcc12b83030ae612e4058897f12fa0d2c07490871a9e365419a8d590602019417287d50bba0c548628641088a36c2074c0e90e120bc447c8ac102d61284247849b172e2e945cf9561043903a614e87090e1623e40b6816b1b162b046a28d8d0f3a35b46558685058e0c4c13c827b01d2375200ec01d16ca27d4000934516950076009801d00022eac5758a1b14510076079801d023a00d49a28145824215bc500915b031e20843c480b1034d047600e9345003a149cb2d89d281e700749a285e113a500760008a0d00020514568401380260074079811d03c6012c57c41e38096045c00080690272062429282f70572264c3608c29006a029c3b987750ef21d4c2bd884b0b62214443281a322c21b742b887190c4e19b4344868b16462c7491b8b28823b012c59840f3864a004c00e80f3023a0004a1e832316dd060e09c8189050a078c29c91a0823b04e4000811d064651ea08ec323022e04e417b943d0d820c1497f40f3803a004c0008bab1696045c09c818900020bdc4c992ff014e1dcc3ba8577211216c491281a30ae22e7c32f858101a22e9200ec0f3003a004c0c18b3113c60c8458382ff06620624373942b10e21f3c08e830883070c94079411d854e268a079c01d002600045d586c100d22d240c4832316de51c49e288292526245c42c877f01962e8c05e92cd172a414c5ce401d8026012c192804b003a03cc06d8577031200040c1839316662d1c36093c50ade4a4c3bf81a5168a4b34053811d1685060e2978577031206ac000818316661b049e292930efe2d149668b430cbe0ce20c1c2d9028e14bc2bb858700021b040c18203282207d456f831f0a42189c0fc946526fe2da438080b3021634d20fac1470306080ca08818900024534254943b110a1b1c0fa92cd0efe4f144a686f1055507d64b48b690bba20a420a81f4863f06240008b8f0e6e2d9a0fcc6c1031200041e785210c4e2b7ca328b69259a1e0c40086d50d560a840fc84da85b3197c297857703560b6418f83398b024d1c05d84b90e021c2489795e909b50c7e360800116d62e1c9e2891710b21dfc05e8ab517210b66360818900021e443369293153a233cb0e84e5102621643bf8875156a38f45b391610c4e43c416786d4840706240008b6b0e6e2e620c1c00107aa4a4c5b4410b89722cba079c01d000227a436081ab0002074419189f706624a4c9e28917140e216468480bd140500760008a0d028e14bc0008b4b0aee06249098ba9064600742d4941f08f6042c4c083d5259a2e943c18d090fee2e5ca2c862701e60434178818300de0c2caeb8329153d042e2bb852f0b5211ec00090f30312484c5d4865f23962e5c29086270e12080a00ec001169606249098ba90972051c297897f12fa15dc00e898107aa4b345d287832822042c5cb914d23a61bc436382aba8b647242ee410b930214bc1e780f305e20a84841816b11f5007600081891696484c5d484b9028e14bc4bf897d0b0e042c5cb914d003a0722085c0010356197c5a583230312484c5d481470aee0f3c29084a10c4e080c3848703010e0c0415082ab02d6567408542ab8d56051c2978587275a06041c6843300de38e41f0420380022dc425c81470a5e25fc4be85770b0e) (ReplayFast.packedGroup 6 0x2952157c2f90a4a0a7c1b587dd10020abc16c4397853e425c17c852500020dac3ee880105b21b04157940b032e18841fd83ff073613fc1e1839d2c4a22fc1cb439d914e0e5e0ac88e885b3434c400800114be0e5454a42af8002449c5898a510d6a29a20f1c7330002270414f81e3239626dc23a89bb094e103c06f95312995078e00089b105ea1ccc4e086c1053e1694a4c836b13661f7419188012c4a43c44de89b703c647520d3c00106be07448e5839d05f2069c191804b05360dac3ee87f721a60abc43682d906d10abe0008397146507d6000886d2a1655ea0d3c00106be069c0b182af03e90e7600089c1136226b4a7a82f5053e506a1cbc2f9072d0e5635a8394872f189c03a84a12d0d022e1d984ed01160ffa1cac11b2ccd0e46086916e871732ac4218cda8707018453a43698a4a0be409c877686c304e428f921e86ab00dc1ca4345868a230a1a7c6f10d5240ba101cbad04050d1600089768683119c324433b84960cea12ec09704ba107a19dc5b50f2e0d1a19cc8fd13d10cd62a992a6838f050c0e3431f89422512183c1e912110c1600d80c085b3270403a8a8285732ecc3f342838c660934210403b80761d849bd403b80760a0a15bc61721010ac60bb81da855717fc9444285aaba29e2101d249176a124c5e0418394c2060c4da41f9a9de2a420faca6d14c658242a383d2834f26b45178a3d03460cb437382f92349068e3138a32830750f453c4005800a158a0b1d04114c20cc453c415381a229ca05bc72f0fb102b62ae8e0104863e9a009d2e908a211342ab9340801300240a9801304820004056808316962d2419380b7030604b45a3811902c607446fc418381064c6c0e8824101060c9c3798527210e19d40a884b90aee161c000892b125e0d340a7819713e2389418991150162353c6b481698e1e19c205bc24101060c9c2c180010e12149436080b700c212dc2b7811902c62ab40c4813903461dfc3c190891046434c3d3815d120e01bc1e8838d1682522c54e8b4482c700040b19138823b037c5a240b78482020c19386f30aee161c000892b125e054c47c93d1192a04341c68101020610b4201811d155a06244fe8b430ae202dc1c1865324f610ba0b1c0cb01be1d945a240ad815a001c009829105fa002417b8eb8827f094c69640ad8012004c0568241064e054c000902d159e02c44c940ad827e02b20a4c31105c904fe17b813f022e054c0b1818306520da40e88241064e149c8d8931b03ea1c248539553029504fe120832705ee0da40cb86f3069a58b40a785771c0e161c08b815309720544216811d0d561aec4f882a705ae1f143e0816910b645fa08ec527032e0d34b168e07222a052c18e8fbb0c9102b6120832705ee00044bf897d0aee161c08b81530162264c0cf95db15a21e0c5d4834d032e053c40090d30972149c0a8917f02b61aac03a9115172e01c68a689f08013002408e801d85fe001c190833f0615002608e80ad002609040588009018a00740d581d3052234f200ec009015a287408e89d1000e00742b880ad023a04fc4ff818f26e2037c4608a22801302b408e801d002600240d581d3064227fc198833f05223b0a004c0ad13a2004c05680b113e6047400495db0069002608e800900e104fe19d87be801312e4056801d002604741a0813f053a052451185bd0011052623a8149142904fe2be86f325f644e489780cb0eca288a08ec013015a000408e8b9d016e2d245058241018a04fc0eb8d3d064e1c34385870902ce476c3ac95db174d04fe009811d015a000409f8ba700022d245ce80b72bb504fe00980f3000202b40098a0b023a0904295816f0b1a15ec25c8241018a00045ce80b712ee0e743a1870909dd04760568001023a2b3c0c48b49056e02b40008013141604fc12083270a5602c42be82410de61cec6198e251a7904fe08e80ad03ad04760568013023a00045a48d91174d047600980ad0002282c25c801d01e64f5c2078ba323821d92079c241064d02b600980ad01061ce49a281a7006a04b409080071bf103a63298dae815b0074009813f01d203cc056806103120004058811d16860a7432983d5259a126c5a287850ed6200c42893490562223c037947f16810476058818902420c1a079c52703120004058811d01e62d0c14e865307aa4b3424d8b450f0a1dac4018851269210ac447806f0c420f5ca3e40f381e607d629390f3016209040628675064e1c2438581679a4634ec68582c7062634aa079c241064e1bcc05880c50cea149c2bb81671a9e421c0fa94931a7e1c3c6d7824b01e635a20fac8690162090406284b90aee161c25784ef2a4e021418093d123ee088a0b3c5270972161c000870911f24f440b68167024a049c1c38ac1093612842478969171e2e640a8914d23ba192a08ec241035600040e88a0521e6194c3858b5a81d303a40c480610ade15dc000811d0a5e0e4c494892d125e24ac058829d0d82145c0d2877f0f061e14844880d100221444678b45028e129c2d58b410c4e128487886d50d3a1a6c17d86b10d5a193c334883e823b0624000921313d103a61208527035603a408e829d000224ac2df85270b0e0c9c3798257039206c45a08475168904760d5852701d2090433a85270356161c19386f304ae07e40fa811c83f31c3c38593d1087e021a0fac0b10a4e))) (q (ReplayFast.packedGroup 6 0x50f45b4401381161ce40a6801f05e2004c11289b505ee294a11bc0b50752194c1ef4225835614bc2cc928e829b004c00f858f08e60022009c739003e0bc40458587084222d44588a3114a61c2438587010e1a1ccc53c82f7136a14bc0a392b5293e1694112832302b201a40098e251486049c1d48a71029a114a009c069021a294c53a90930a2e1ad492983a914e247640098a73050a0e34247931710321332112ca5314c20c9c8f484e5078e51920fec27705c907260c48aba83330bc410e413babfa3a9c1688e5681fb1b9c11240ab8dce558a039c9f70662272200fc733039216742d185a501161ce42108a79027626d452985870d821c243858701003e0c8c03480230972245472d8199055a10341d48a6f212e29c2011c6c10a4a0e0c0fe8236803f29e436089b50a4a294c45888af116a22cc2c38a6103061b9c518814f081a29bc11b84b9122a396c47c914d212e477402a801f004603f40c98a7102160aec216849b0bba100c3178643082a29cc14293e3082e368467f83bb0d661abc0558072846f0e0c09688fd0d6a39247208685082d0726210808b0e7204ec384870b0e021c340e48323045701a453c86c1136a294c2c3813d0a4e245411b88f91c4a01540868c5f2ad60fec2168a6f086634245388477050a02d43298daa827b29e436089b5070604f40fec53916a1072653c8a5314c2060c51886e7027a149c48a88f900aa059eab59280827b29e436089b5070623f421583fb0a5a29ba09dc52f01161ce42108a53116222d42c387090e161c04386873314f204f42d2859902ce23e40b6822b14c20c8c71283ff039206c45378a73027607f2115c6c123d220a49e293c709ca054c42c80bd0dba51fc53741678a5e294c53a962510b2422440693c5119e29845398147064601a40b383e114e1059e5298a750d6a22c445a85870b5606c420787af14de11342fc8627193a08aa09eca790a5e294c2c385a908f60e4453a88f9085e29c4085813d064601a433a8166827b29e45308435027a28c21c8ca790d8214bc52986b5085614e41c89290886b294c2978a7914c21b9c2158a75116222d4512442f8a5e22c445a81c9299629bc07f8a72827b14bca15887310ea04ec4098a6f239634245388a7302a604f2215ca790d82145c35a8417050a3424a658a6f227a29c2210c58f0e660022205c4bf21de47743e443ff80d229c406280b509c50fee250862700ea0fbe3a790f087d3053ca3543e1818a0ea21efc5a51a6d0f560c894cc82cf02d40b342b38196052a045c08b0a5e0acc0e58301251d0f36360800106c61f643ee884b10024f7c8fa90f114ce4de453142b38e661c24045852f00020acc191804b079a28f451682f50002505c067c6c10fb61f743eb88012c4a43c451c8a33122a0e641c680cf14690f36191804b0e661c343858709011614bc0008587079a23244668a5f05360bd41b587dd0fbe20043b58851028e05641ed8a8307aa2a4424780d101ee029c05a8a8b0956114c3e4855723b90f6e400862709421b7c2e886d687ab3f4c310888f0dae2a2c35a909715290f4e247920c879b0c8c025870b01160a6c19783cb05ea0d8c3ec884b2c8e506c344868306023f7a1e5c29b065e000458c8ceb06ce296433187d90fb6212cad487d7245e032c29c85432c1a46ec52b42b38e661c2c045800106be0c9c15983bd947a28bca4c8a2c85670d7c0008163077a297c53682f503220acc27292cf06020f1e15090d6877b14bc0a381a327ce0e6e2d282f5053e0c04150941b0c423e2a0d1c0010df229420a5c48f2bc9022e0d1808b1036052c0d183af0e121c2c386873301160c8c025829b05f200042d285a3018a0dac3ed87dd0fae0ef41cd88f9212204341c690690c4e29ec067c653019d0ef614d8587075201c2067c49b2c6501c617c836b0fba20040cb89990a4a00041af89811172295c58986b5001e0d440a7815109724454038408b8296068c1d787090e1a1ccc04580ce874b29b45318a670d822c12067c2af12de3252045c14b03460ebc38487010e1a1ccc2d285a305f20ecc24d829f06d61f7486988010fb2212c40680010b0e0abc47c8c95021a317c08180fd074a41a40ad9667085a022c31086230c4a3f4c20d862f077a4f7c46388cb14be2a44357948d019e01ca1deca6d120a299a1d9c00106be26048938a64875f00044dc870b0e660ebc191804b0ca603145c0849b1b3e169440d43af800207d64e089b3065a0eba0d1c14b0e121ccc1cb83a70646012c14d82f900020dac3ee87df21a607d442888f9021a55ec8348a35147a18840d1865326aa3f4c51b43978e661c2c00089c1135a26e419783af13660c8c1cb804b0b4a194c1a58ebc875f00049ef88790fc640d44d843a98936194c4c341f5a1a6200417c800105b207d4516962514710e9e17c8001074e54bc51e43a785f2000489387b3145d0e5e00089c1136226b436082f529320cbca0a89b306ca1ee427287d90a8e4914967834b1fe1052e39987010e1215d42c381a703c6052c1cb823711f232549e88103086610b21cbc81b055d052e39981a703c61c2c47887090aea161c2d285a3072e0e6c47c810d2aa60e941a6814a874b0be42928001053e457c278840d073b2a0c8938a6287370be42928001055e0c8c025829b06d61f7440082d90d822c4c2068a7f0d6a) (q (ReplayFast.packedGroup 6 0xc8c0ca8163012a0bd41b283d30fb102f602580bd05ea505c3ee8801027a1b0458c90f114f904f61ed8a8281ff2c6454640fd853e0f7a067c2f5065e52a4b1240b797620b5a045c61701a9019e03a852305f2022a011c02300ce15d400984a7000e16b2043c0072635008e03391090102019c01189bb010e44244e040878026411c4db832101fa26ca011c0670aea004c823837b000e16b498d847b006a008c884811b05ee021c54880750c4e1b041f7408782361ad417b852500ea189c0b0874f09e21b6a011c37b0026001c98d803514fa008c8848a8280470bdc336802280cf15d40098067094e4d1c2d6893b09f20eb2033c013208e163c0338001016e021c0e8847b21e613ec0678a03140e272400483b503121bb40df40cf80ce000400980b703a24c6c1c18575208e02040d694070652111c9688ac6816f477c04080678026411c0338a7314de26d406781cd23be29e2033c5750026411c03381d1016e26ec4d694f5163204f476d40b78026019c8238013010e11ec0e8801321e613ec07f940706522d5c17c8a3314fa02dc88140ff853e01c443683de80cf0174009904701fe019c43d89b713760a7c23a86f51381019e00980ff208e21a4033847b0a4e15d417c914a80cf11ec53e82f922061f640338a8301f22bbcaf240ff8026411c07f89b713760a7c23a9247138103fe009904702aa477c07f41558026411c53f82f922061f7440090d3072a295209ec1ad138103fe07f84a1039a01c207fc2f902fa2a4207cc0010739033e53789b514e614fc518408b8942440c206862706921f72038c00115062704548815f05f259f43fd406d880a19b40aa40238a4a1b045a886b51d35004e399802301f20c8c025829b0116065c38689990e021c2c384800100da004c0378587019e0be440d814f22720d340ac85a50b463064b16836b0fba200486980c909e243c41d480ff00e2102c6cb891881ff49c46cb8a7a81f31c24011801300de033c17c82af220623e43ee810d2345033e045802300da078c1d7408b8e12008c000808b00da28f44d683a7064628b40258001135a0be4360840d220628cc29680ce8047108439c873314f21c34380870b0e12022c518806d136a004c037858714a60bdc0118527122a23e40868d27212e0fb408582bb0646056c53087730dce212c2139243045a29ca011c9b514a60bdc3998a790046169409e40f18c4e29ba045c733011606ac009806f01e20da41d3829b01b503c6036808b0356069c1cb4095853e068a045c73300da1ce421089b50356060c384870b0e021c341918a5305ee074411540818b1e0022036c08b00261c34399806d012a0204191804b0e16000406280ff05ea432451a8653016a515c10a8d8a810300040408a5f147a021414f82f50002232433388cd0a5e2a0c87683db152a1f743ca8eb106c502060e18001053e03c417a83cd03620ca445588ad145e571411c80df01020e92078c29f000228b452885410361025603687330e16022c00980f10646012c14f80c5012a08dc3334095800201bc1e5832f05ea0254a0d80850c4e29ea078c7390e661c34385808b0002004c1938163032a0bd4000852f053e0d8c3ee80f107b6021454140f1853e065417a839b0799025614d849b016a0d9c3b680fa80db1ccc38687010e161c2404580010a5e004c03788f101e201b4191829f0096025407c82f503f2072ca0b80cf147907e6045870d0e6603c400080130a5e1c2c380806f11e201b41918095053e472c2d4847b21920f7a036c52f0386532c03641c38002072c1de406d853e000407c82f50386472c03683a503622a420e1c1cb017d01b624782f5053e00048e583df074a06c44648a830a42189c8c3907910c21b5c03685d083630cb41e640f994b228b452f84750396472c52a40f18e661c34380870b0e12022c297801301e20c8c14f804b01f20256253809481f30004297806f017a0bd4a0b87dd0fbe20043b580f902d623e40d88a912c4a2a320d8c48f0bf903e600091cb0b5211ec07c80d11522527453e40f181161ccc0ca82f500021ce40b183270e1214bc009829f06ce1f641e981a3299606c4078817702d609b470b8f9105a23bea0d1c00103f2299a0cac0010346297a07fd0c9145902f60008a591632297a045c7390026163c384870b0e1a1ccc00480bd14e2022c1918069018a02d432994571b5a086410a8da70da60ffa045ca7109361ccc53c8a5314c2022c2d2817702d616649e388f9054e29d435a81c2811729e45308a7114a622d4458852f0b52022c6848a6f0a42189c876946514ea28c443588f902860654092932e817b1ccc39c858f001229e4529870d0e021c2c297801300de02f41918069053a03fc2d28599012a054c539814b091e522207fc52f2996472c2d48a7314de11ec07f40bd8e6629e42978a610dce02f42cc83c6817b1ccc53c8a610dce1b0445a88b10a5e058c0c8942b10e221cc43a88770776051c3e788011026177c2d28309119e02f453985ab14dd02fe0008a3d145e12b451b40959b2e161c20781b1089a306405f80950efa0ab21efca3d146e116c51943c7a9960eec71e8a72877721d4428881310e61fdca6591cb050a29cc3ad8a6e8723003c05a8a4a857729c41d4806884ef1134139844e844b2b340008a38829b2b1c0008a3281170214257401f9592) (ReplayFast.packedGroup 6 0x78c1ad81c523ae1bb48e289e90f7620c4495892f003e02545a080ef0741007e00084a313d2163c0ed812d168e036c00f92dd1bdd078e00880011696004400089e90f7620b42c781db2bea4dc41598b44839b04341e44157a9b6166c0ab41c3824238d206dc41d0f7620bc2d880da837f00045a58c1716e106ce24e862722810576000913312d504462b59215071e124443f83b70772044421486ad0d62101a054c7bb105e419c2d8882d0ad615fc25b81190986241c066965f02ba152489986b101520e1496040c38a56030a0d8c027060906b628a91828317094c0c541a7806a08920d1c4490555065625285aa831b0a5c3a44141897e05020c5cb17132d060e587895a82bb1eec41890d30fee20044179067105a147c2bf849d0c4e43c4aea815c82fb037c02e840882ef0a4c8f3828a82d315ac05884a313b5058e20784a520a61dec8ec416187ba20c20afc5130a3e26f20aec4b70232241c41183d102b903f619780fc82b72314000897a82b328f40008ad0819f1aac4fb801303b6152c0a781c1112a14a40678b6682ab3bcc85c933482a30fc4236903e827b35a412a8ef681ff2b3c0008a3a81fb1f644299089109614ec29c93c281f3076c74f40f183aa3b0a074ce1f1f4213147d940db822a063c44b40cf80ea127c5b140bf80823b8204ac4a100ea20043fb90d316c623b2043cd8f1f26094c7f440719b6e37641628dd080db1ad453a40238cfe41c2009d2470025007e260800102320ce2009c01f0026021c00f9345003e008c009806d06420c942bb800721f2275409680c5009600d466b851108f6020c05a856d0d6a01c404a915b061a207c2a2818f1006182c2144095817e26da038c0830d6a0bdc08d8d170c36347c1b981eb0e1e4fe2036c58f0012008c007801f00260dec09689b905ee046cb09401f8b1e01b400f800914f1007e036801f00e20252061c16b2c0501c6297801321e615dc360858f0012294c2cc807114c244fc41484e502a65194a4980f080e3004c011858f001229c429789130aee161c37983230186421c03480b50ca636bc387890f10be01c46d84095803e01b4297801321e615dc36080230b1e00245388a7514a6166435a80950646298441493c502a62064a4984c714dd02560118a71002601a406280b51b661c3c074407189520a12036c013003e000403688692636072c0388a3d14be0bd404a8a83019e29b40b181910a420bd4a9640cf8026000498d8a5f0046199c2b9852f0b0e1bcc19180c3149e02d417a8d8f02ee05b4a4f40958046199c23d800109522a4414f9103080a03443ec87db292a36743eb8a6d0a7646ec06d4071803e004c036931b10d211ec2b980010a5e01c404a81c3065e0a7c37c819506ce298c17a94ba812b004c98d81cb0ae614bc01185870de60c8c42f80c300961aac3878299012a02d40744095800228d452b808185ea529a038c0132636072c2b988690a5e008c2c384a900e2020437983230186012c05a86531b5e1c3c9d593d11b66363c1f5818a80db000400f802300da02543338a951506033c53680130002465451e8a95298a297a067c4950646293c52f80b50d6a02fe3299228812b01b4000801f0026465404a80bf14d2526452d40bf803e004c8ca8001053e416451780cf14a10256000802300260c8c062804b012a08941c89604812b0a643608001012a02d405f8db30d6a0f2c51640bf8a2e00043558603026e366c17a838f14a902560008a35019e295a036c001003e004c011806d0cce2a542b68577232a524c51e8a91080a0344405804b064629b40b183d480db000400f80130aee4654a49808100da03fc11240818026465414f80bf065e06cc04a406d804601c42b680010646012c0368a59019e28da038c001146a2c64542401f81f2007c04089b4803f03e403880230026163c07e81d126360e0c00f87930012294a00fc01f130103f629280f900e2008c009858f01fa00245298a7914e2298417b86c10dce470c0a78383027a1034537413d8a4e12e445888b514f215dc2c39493229a477414286f1082e1aac09e40fd80e20c9a07cc00100e207d417c80710026008c19382af2636074407e806701f103f617c83b3055e149c2998869097215dc29280010b0e4534a49829f22061f743ef880121a621440a791dd01fa2324378813d0d5604dcb3386bf021a41d41f193ac827b12e42bb8587192a23e438a80170cb23b8a07ec001224e2c4c53388ab0d564d54378929e81ef2a548938a6880e301c42c780f7001226d207bc0710046004c2c3858f001222d44588a7114a615dc37983230f2601a40628383016a2ff4434931b0a4e421c0b781d11a9e065c89c814f069a0544216834113e235a40b4911480e30a7c03880010046004c07e836b0fbe1dac2bb8323018a012c07b89b9150a524c0338a7a81ef126c05a8d3d01ee2bbc0e8407180460c8c062804b0aee123c14f84590002004c2c380fd06d61f643ee87df10a204f4333807113820b6432980b5031a12e46d781970e1e0e7a09ec48f00022c6433695e5292e032c89c8a3481fb0004a9c4023a48e020401140bd83222982011c0bd0026008c73885750a5e2fb4518904714de4d1c539815301fa331c53c40fd8d8220a423a8a61053a0c8c03440bda48e15d400980230a5e169c23d934717da39c482380fd017a))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc428835f0e760a7c376919f235d058e0258a4d03a655bc331857d02c61934251829f261107b602581e31499074e02581d2811f365c04741d3949a074c0f1c00d00d1074e5268a49091a4e14416884b03c6293c0e993df1481074e52481e3149e29340e98a2b091a4e144188801103628fc36082f5222e05f40e641e3949229340e98a2b06be0c9c365814f06be560437441d388c6569c9f98663149e0caca508a4082ff076c0e2416180ea567c24f816082fb074c526800d03a629340be8a470ad228fc4ee806882fb074c51f8a4d001a01a40ed817d148252640bf417d934a228c89c8a4302f9074e000801f019e01a20e7c7d90fc220348479388839b00d403480011495070e5ce8001151106fe2bd86bb18a20e8c30441b592fa25dc458894d003e1cfc46d41b3803e22c20d6c92b0002229a0c1c4131a3905de36685cd05da0bac187945c826f0c04366814705da1734175830f28ba44a41b7801306ae01fa09ac51d026d031648d94e8803b03146f5400d85fa0032008d0cf1d150036008800d0b1e00740e980d7867e0a940d6400d854a0c9419f84570642442400881b300de15ec006821d0ad6035c5548b090312209c251882f106216c440087f715f643ac83789e5215e04340428b25036a2c7a06bc32500220c8488481b300de0a9419f82e501ae2a6c413882d2112203442588cf1606162409a80cb05260a2c0bb8663213e028492186e1085904d619282a500de15ec19f936d06c204d44eb80650b22060a06bc56b0dce20ac413882d1096109c9218aa30cc61624149828d01ae427cae981ed085906ce5278a4106fe28aa0bbc325054a05da0d6c291070106961638e58832b10940ee4187859a3b9a0c1c52b05fe0874588808515bd05fe9f28a4e82d309347aa41579cd23b8412a8d3c823b15e43ac411194be007c5b240ef81de21da054c1170a4a0bdc054410f80f2087207dca51285628b207ac139243a2042077d08f2709033e8848008819b007c00440a9a2f241149124095812a20c2037c32100de00d4289856b0b2a20bc0548189019e419c8ad9109019a1cfc1738b58819b00d4289856b0b2a20bc2d880cd20ce456c41887f70fae249449089e7166e02cc3a28111021a471c59a406f864201ba061c4a5110a030a037c32500dd030e0a380c280df107425180350a2615ac2ca80a9019e20bc833915b1066214441c876f0b62442400f858f049e02c4475829d02d248cc4f380fb0196034408682ff00de2ce4a8390ff081e0aa459a40a9864200d4289856b0b2a20bc833915b003e442455c86c1094620e43b78831100220b442584b70afe0004555818f0dce109c2a492431566100c31a8663015227140a382ff021e0f04ab784791562032c059874501de03d2087d2430cd21b0446888d520ee043a08cc18922ed030e29880c28223189c088410f8dba1b5417d86b10d5a20fa077c10d2ca9033e41890d3105e16c441690890312046409c92252c76597a062c2cd1bc5030e2be8194803f007c9f280c3003e050c07780cf0ad600045b884a3104e20bc41c85b10ede0c8c034835102ad030e00f811d018a15eca9380c308fe1bcc0a1858f0e86246409283c9094605fa062c01f01861d0c06180cf0ad600040628ba1022a10148c28323105e01a43eb91ba818b40a4416810f01861c5c067801f0b1e0004258873b0646595c03480c5019602c426b814b1731043e061801f0e86107408a9029018620e43b7801f019e00040879029105e419c067848d0002456c5a2411d8186007c3a1811c82ff007c29580c30de61c5c067858d0b1e0004191806904ae02c439d8da4823b033c00092ed0ad6165c41c876f0186007c087c323039e595a061c01f0186033c0778001023a2db42bd95270ad62f744188801105e1b0428e81430946043ca1d817f16d202cc0c186ab0daa45d431082f11a65043e5ee882d129e25345b59057021e0ca4240417f8b7a030a08ec0ef019e00042b58bdd105e419c08e40c381de033c000856b17ba20c43fb8801003e05fc2bd80c2830714ac26d8915021a0e3493140c396ce127c360894f129a050c31381b305e22894061417f81de033c000856b17ba20bc8338b6d023b456c59940ef81de147400f856b0946164c41785b12a56471a088c111035903be2b5851d0002033c251859310621fdc400882f20ce16c400f8143060203bc8ad8061023a189ca95857b0185047600f856b0a3a000406784a30b2620bc83380ef22b6018429583010b62063c18181430b1a259c4b2857b11fe42bc8378069171e0434853865f1b860d5c03282e5060e1bc40c187ac81df0c04416884b0606050c9f2835716965024213811d2071030e295817f03024abc06140dba6663aa2067ca1b003f036c376801f0b1e000400881db0ad6053c1ad91c5103607c40e280ef022e1eec60b882f106216c440087f721a650a48bf80cf00c103be0c3858f000215ac4fb8827038623fc41790af141201a42d88a0520de069432f810d014e0cd423483c881b7036c2c780110f7620c486988010002076c00f81170e7637e40968c17029e206c0df84a305ee45fc3608ed3081a3ae435596390af62d9c1d082e32875036e00f858f000200440ed856b104e128c41785b1103627dc39d81c320de3b4cafa81cd1411007e00880010b1e076c40d8b33029e) (q (ReplayFast.packedGroup 6 0x90492943a7917a008a06ec0dd0045031e12080c6874b0904b0f43a184823c821cfc241123d0e76120841e8737090460c43979d7e008a0b7c24102dd0e5612090ee872309046fa438f848210c2156c24105590e261208b14870f0904ae9438584824a121c0c241287d0dfe120945e85f70bec011437b84824cfa1b8c24123350dbe12092988017090400543698482427a1b2c24121350ace159802286c71964011426f84de008a0fbc1f700450d86120909484d709ac011426784ce008a139c273004509b6136802284c30984011426984d2008a131c2630045096e12d8022847708ec011425984b2008a05dc0bb004509d613a802286bb1974011434f8cbe008a1a4d25300c6424c2bc901e868b125c39d42b985720d521a0cbd914b90a46003832500460a446de42398082398a0c8c2391dd63bd41618eec8097064402543398c8a0aba00dc01b2bfd0cc600d834e8657006c474432780360d72191c01b0df90c7e00d89f8861b006c512430980365a12183c01b0e790c1600d90c685ff006ca6b42fb8036516a173c01b10cd0b8e00d926685b3006c31442d780361bc215dc01b22250ad600d90328567006c81742af80361772016c01b005904f68959589049604f2155c7c703520b0c7df4055825204b402a891485534bb45ca848717450a8618f8fe2852707549b7401d803a0a4c165856485273adc1688e58803b00746fb4285850a30f46244285857e0b346414265991e313c15f8c88830f3ae40c38e6884af095c6c682c71af5095e15f82cd1afd093e63991cd180d00460088e9e800b2c3c002423984723d9415f8f5a84730b341638f56846f141c0708247049a371a09fc13f1d1d08b61648eb6845708ac390805d098a1dc2115c247049a24ca0c5c22b01c20b040c58e0c81c303846ae422b8cca091c12682c11ad50896658825319d10816112850683eb141c10282c103e907b60f6822b1f7a0b247f3422b83da0b3c1608fca844b08141618fb31b5a09147ba42059f0635f41228f5883f30c94148802283eb199470841ed9c9238a41618e3081070c94041802283d30b3c3e341d383a637ea0e8c1d11de9074e702824d1a1d0746796824d1a99072e61b8c47048e30ea0dacc411886158a0d9cc3913222fa20d8cf0d1e4e0b0c78c41ad99925944a1f40d785fa0c9400380d700450686247849b09462f020aecf3304a6354202ecf4d1ac100a679e8fa10cf23eb2012c02500520174495815d11120bdc458801f25c2236a0aec025005201740d98029004a236c02e892b116204cc4138971105e16c40d086ab27ca05720d0d16909b50576014802500ba163c4be81b51162209c41888010a3a2c4c178834b2b7d056e28f82f326c504d67458e69049234f207ece691d520b1c77340b38e1618fa014c135016600a4000805d119203f444f41358002079c0f481351156065c3d54135804a06b4059800129322322061c8352b1902ce09a8001004a06b4059889f2b4a030a09ac05d0a3a000401281ad11560bd45ed80cfa82e00aa061d3e510f502ce36581e906b630d204ac2a1004502062eb847c80bb004c0128344805306b4012c01b0baa00a402e8377003200942e485d906e2236202ec01b0baa00a402e8373003200942e485d906da236202ec32526b60794192802303ce0542015c3230045009e7c98f67048e3fa2010cb490002297200dc01b004e07e400d800d019e006e010801b0056000446e801f02b646c40e590e5019900ae010857b0036228445a805d0b120e1c25d8389034202042958759028600ac45486ab0a1e072c17a86bf026a056a040c8b5004215ec040402b834200842bd801b1142266445688b500ba16241c384bb071214ac3ac814311521aac28782f529321afc466813521ca056a00dc01b00560004010907b004215ec3f891b103a6259c04a815a8057006c010857b116a00ac040c7f12362074c45b959302b500ae83d80208037006c0d0801b116a07b4010857b070e21b40e9875911521aac040401b83da1b040d5801b005600040c4815d0166056c39d80c30252074c96c892e818715ac28e8001004215ec02e83870bb614ac3ac84d90d5604343a282b512d6030c4b340b38002008402e85cf0b8e16fc0d88d0912d618b44b380b30c4e34d20aec001004215ec02e8387005607440eb8759275a16fc81386ab021a522c0ae8967133a1e0a0f6c97f00022332037c1d71a15009e446802180420004009802702b625cc099892e804f00840f6806f0011008600981ed003600ac0138021119a4fb4462851d205220c4006880103ea22d20fcc00d118907d603488a883db1bb4a5e805c801f109400741e3815a3efc16487c683a7222c000887c839b3be478282c91bf9068614f88b482fb09948f640fd81fa0cbc81a41638e1202aeaf78e68812b0254acf40698d824462011c023000201a488480230012008c00081e280970cc405592308047012c52681d30046003403481d702fa07342b381a11f76293c90d8a40804707b452781630046074a0f6c163009629340f68a2b001a01a410289af06023ae417a8a3e83db012c526800d103601a43c08a4082c7012c52681e30096058c52381d306be1cec0f68b01145507b60258a4d0932147498a882d211207b45208cf927ca26ba0f6c6cb28a2074a0b1c1ed009629340b18a452b3e) (ReplayFast.packedGroup 6 0xe140248087042208947da8273073e0e14024870f010e084438482250f3e3ec40cb8fa4850b386470587ed1c3909ce1cf838500921c3c04382110e1233a4112c273044a341a139c79f04e603ac6d7427384a636a46cd825304671fb46ac41b18fda2faa0d1cbd317aa158a0cbc7ed1e8106466b482471b5d021e384839f0e1e021a0aecbef18de322a02ec24702ba01746b187ed194d06360eb874682fb065c07940b38c2e0ce204ec1ad0ff1000e178899b02fa02cc0018191013a000c178899b1cae05ae009816a813b000c0c68191031a0bc4001809d036233440be899b01e61bcc0d182e1035a3c44993827b0d0a3c4a0d1c2f10ff203b4119418d85e205f44cd80b381660ea43fc909318be025c84b811d03463efa059c2f102fa000c05986c8813b000c668809d1b9e0bc44cd817d031a038c119419986360e1a0c6c3a90ff2424c62f8441023902760be82f104e60bc41428dc502fa066404e818d02920e3a142c17d04f20666178819904e7179c1b8419985e202cc993419186f2395a0bec00300260bc44cd817d046609a40cc832505f505f60018f1502fa1b4c787417d81a6029c0be827505e206440018f111e2a004c4cd827305f20a1478942f9811a18cc2f4939305f21ed2142c3250502373c071828485f705ac72b42f98e961952139c99b083a109413942859cae05ac668427388463c2c84681b082fb0bc412c8dc50006034c78886871e260a1c0728dce80070bc416682bf02fa034c4c28003046609cc7ad82591b8a1a1c7e7828701ca375a139c2f10466034c488898480070b3415f82f10006179c1428fd10e021c3480f80c0800705f4069898505e209840c886330bda1074001874082fb0afc16682f1050a09cc2f382f91b8a09441218fcb1eb605f447985bb0636112a17cc2bf059a0be41bc8ea685f30b3415f82f1133609cc14280f30de60b844c2824b018e3d6c386831916ee09ec2b184371f9e1a147e340c78e2a453c2bd80c685c30bc40594273857e0b34178823304aa02cc7e5425784ae0b3415f8c8484af312c1618c3e8467095c1394003908a211c85b90a1203a000c11942b3831215ac2d9800c81b7036c75c428d801a004c0008075147626b440e81a684e7350c1618d4c82d705ac0ed41cd847e00320e0c1cd038238541638e2083830b1439a41a585ba1a3416d81c0827704ec9d98df6822b3adc0d28ea081731a94a2e403d807a0c9486d84c50fde1d8c05c8001022a2e9a137ced11d5e0b3472f40d3869e034a135c013273d098e16d828c815f02bc71141c38156003206fc16d01f902060408f1701be3f42069c0d3038609bc012800d00261c3c1ae870b20220bec19882630cfa12c2131c00d04de034c387870b004a0d7417d83310386404400982630c3e0f0c25a4263801a09bc0e180d30e1e1c2c808863f004a0d74131827304d60c9417082b30d8e0cc2170c0132a7a0a3c17084b50be20fd41f98c3323ba00bc6298ca317fa313431b8be081a7034c0e1826304de09ac006870f0e16061c16d828b051a1c2c00982f3a5ba3b4a069c0d3037b004c19281d683771b0c73441b59e52390c1628fc881bf0b4471640d38b1a070c131826f04d60094009802b06ba1c2c1b1832705e6037c06984b1083606d40de819303760be415e85cd1f190be617d82ee85e7098c1358357051506d638987050e1e00349108b0f0ac606d463f82c7192d0aa615d90d08387128c24d8013064a0d3c0e1429f8946123c5d141ab801a0efc08a413980260aa403a8013035604e42438ad8835712742458ad48273004c5728075174504666098c01058a3072067c2a504d2010413480f3062609ec12e800d0026528439d80aa81933d847f2824d1b11020e1d6908480eb049403a80010026020ca3793e5137d020e03a8001001a004ca4c8a9680eb01d49f28075060206ac1af800d00261cec17a81d71d7101d608c80750192020c81488390fc600acabe800c81070004064815f001a020c4de40c98002004c4df8a930056003409c82f30236146414d915e80eb04640098125000200344df82f3019e0a7ca50866300b604e4009800106be1f743ef90d310a255ec064802b0af61c24086889d09be01d40e1839915010a7e00080130f662a5a092c00d0187147417a80c2823300040098a6b000226cc07dc00d0a3e020e17980c280430494016400d801a004c0418020801b03ec14f83bb0056007c2b5882701620464006429f81060a7c07d8b3301f60be45a586ed2902198c33f846316890be607d873f14a50a7e07d800d003e294a0a5c0130dd503ee07d81118a3a030a07dc11105f2000400689b101f60cbc0a540fb80020d7c00981d710922954acf88390fc620b44258367053200ac9f280fb14bd052e17c800113624f9452f4111853e1474ac688390fc60d9c19482f106be004c08880cb121640e4199411185f200044d8801302964f94088414b8a3a563441684a300020d7cae8814b14b21d0c1dc43bb8106294a006c3bb0026003455b43bb955a000451643b994a2000459943b796de0004535422b8e423ecc1268d7681d308ac07442e38b96104417143499b0234841648db28483388c7c382c91f7106b61208348804709040d6401b8036008a192c325004509de13b8022876b09048b143318662008a1d7c24111250eb612085908753))) (q (ReplayFast.packedGroup 6 0x39bc19d8cc4845f08bc1668e891b96333476f833b1ced08be6dc8e51045e394a0c8c2971de603740c88daf001a01643cf8db3050a366c1b085c50bf6572c6d48d810586363c10782331961037614b8253048a3ddc006805920320a2402995c101b90a26129829700b2406400682451eee0d842e295cb1f9a0b0c7f4820f01d6341a142c00d00a657041a4428183ae37ba139c27300020a7a11ec29b053d07c616682c305c107be0f782cf05823e120f7ce21058638520f3c22b059e199470640e18a0e08146e38247101203820d8c1b11afe0b046c641b1859e0b246bd418d831a0b241428cb6831b3dfc79c8ce10fda3e02049cfb31c3e0b247c1405d8f3e0164006809300ba19941238d991b5a0b3c283820f195e355c0cb82111b4d017602c80930f3e00346b287211a220b3c283820f04220172049c00d048a094c049413387260032067c00d00262b3c5188133034d024e7ba80cf1c220e847b894030f3e024c7b740cf8f3e3dbc1678f630127083c66f821104123dc40cb8f3680df359c1258dac80a303cc37980130b160144104809300de02740c681d7019e07bc76f418d81e60d4c00985a105021b2c24b406f80a20824009806f02fa03a618081f081271c240f3405181e60144384805a80a3162c07986f3002603a402881d7067a04641d2839c80a303cc37980e90ff215f42c5809d001a004c2d0817d01260dc40f8839d00a246f43ac87c7015a0a741688c391dfe00f426984c503623c02074c013031a05f407481f18026076c0f840e981e6004c0c6818b0f3e0bc41d691bd02da0a7407480610473004c549811114e907be020800d0472342c168809d1be5079e180801303b602fa0ecc58703b1078617394be8143028483f41df851e430414541578d761ae409b82ae8167055c17e80f30e121c3c0098025012a078412d823b178612e435d84d10d720c040ef8047044202cc16c95f9273e16341f441e19786055c17e80f309a21c3c04a8711074e0c040efc6b909a21aec25c815705fa03cc04a87110e121c3c009802518be55ac17386eb04d63a7c6198ee10d221a1c76d8ee528d6190416c415783c2424c0ef816d00560dbc1d4815683cb328463e8251189d055e384870f02ae00aa0f0c0250e121aec35c81df02da00ac3878137055e08f405f41df80560dbc384870f0e220c840098025025a12e435d86b90696077c3aa81e102fa1baa0f0c26b02ad077e0818101020a0bbc3f28505064506c6030848f151902d6824872b0c720aea058c0b1016a29c20d1c1e7047a0aa20aec31301e504be0668a77269a29c2095c6c1051103460688ba2822700141c840dd9f9a0b2472540c98026075a01ec0130ff203cc0eb83af27ad00c63ce80c90a0e00c4105838a806300c401e8d55049a3cd201ec0310fda141c3ce80dd049a00f47af40dd8a0e1e7401e8d848063141c3ce8f631b160784006820b007a0e2c7ec83d70bca03747f3836f1c623d0c02f81df0f4a00c43f4811306a9037601e8fd9001a3d0c35a82b8814b162c376810a80d34fa4034403380660824280850306620bb2019c2090065015e2ad85590aae15345f981a303622fda01ec79f04cd00d601e84bf097200d402b879f026212f401582bd075609b406981ef064a0034009860703ca156435e80dd03e61cec2328c9a807b12fc25c803500ae1e7c09884bd00560af4133800d180e31b41648c770e1231ea01ac035025e01dc17d8049007a0e141c0820f001a01ee0ae8327063e2f8c1678bfa807b079401a82fb0092096c01780d30256004c19280770ab6155c25f8503065601ec01680a5007a17c418481d6807b004c069803c86570c940ed803c85f70bec27a84ff07f20ff403b803506550bee03b832f006a004c069825b005e00f427a84ff07fa17ec17d4333a9021cea197c4f509fe0ff41fc8077006a004c195832e86630c3c587432f864a140c108906d03b50cae2fd85010a060d8445d80d7275203ca193c15d181a0b3c64f431f8c9a094c0ae8c07059e31da0f9cc0d193e0b24640412f89fe13d4097403d97ce30946118425007904be106820b07f900d601a87f904d900d60f284b9097e13fc27a831f09560c9c195804f04e20e7c1c485fb07fa0f141058085005a04bc04b802f03e600d40ed811883e707cc123824e86570c9c0f28557097a13fc2a684f508aa0e0402483fd0cae0b6201ec4b917ce308c6168c01011a00f2193c5570a9a09b41a78454863f13fc27a83f904260fda17dc4b92afd046608c827105f50466609800d00c603cc08c8c0106260b440208c2d0e1e309217dc25d0082309217cc0b1016a2a22171cc4d189e158a170cf09187e000a01bc3d7104a00dc3ae42738946123c5474225950247cc54942038b860b8a01dc249007507d65bc95bc8047008c06941bf8cb606fa059c1e70165062e1be8274811f162418f4019802a006400b808e82df2a342448a7e810f407c1ce40598316021c178839f001a0dbc3878059044a07d202cc7110e121c0c387818b010e0bc41c2801306de18140f286a306ca1a341879085097205bc02c84f709fa2cac03282af0656105410189828317062c0438225870a00543fe82f105ca0c4419f80f28317193404382f1073e00341b7860503160d94187845702de42120cbd4570cf100a667280b50051021e384870f073e) (q (ReplayFast.packedGroup 6 0x332c739807f009e528c20e867881733b7c3cf800d059e0b0c6f98ea500a60414426408998be0eb4849407f9d3234dc0758cca80fb0c4c1b4811280f326d400989bf001a026c08840438e1a003404d801314ee01e484c8529008501e6181801314ee1c3425c86ed0b16003404d810d18be1b2c03c8a31017a57a444380f50ac60ca40658153081e509a03cc00d01360d6c0a794bf002629dc08281df008754cc537403b936a007c505402d801a09946508c4f062631aa010c013002a0c9403f80b90042075c006802b0b5e036a010c015001a01fc01580b90b5e09943818711064a009403e802d009a018c80f8305004204b404d84c109aa13440218619079e40da010c00d002a01fc01580b90b5e00b4134806304ca1c44381901f004a00ec0878020807701fc0168063002a003401580b90b5e09943888703203e09a42fb86bd264217343508103043a4b6c0b9808509a60502016c03b04b20054006807f005602e42d782650e061c440698025043a011caf080a1060a02240168079025102262d787030e220094081810105d500ee015807f017216bc01d807da4ee033201dc0d304ea0054006807f005602e42d782650e220c9403e8f1f1fd23d9c6c785ed00761074044933a80fb08642d785f7004a003404d814f0be605dc17582e527ea40dc350830704fa06dc03e86bd0c82106401040b9805601fc0698325002a0034009863f0172517435387150af604b440b80e8817b02f40c781c8817b02f451841018bee140481e830681d3075c0c34021824e0082021cf1f00863f6a045c1d501b501fe00a800d1fea0c94045868d0bee005401586a30d7a2c3c15e810700fe00340098293011617dc01586a3064a004c34686bd161e0af408386eb00ff1c44012801302ae393c29581811fba080c2c6807e811700540e6406f83a201bc12482551ee9012e77f8f25048e3bc200eca7914c2012c518401582ca00740fc80130e761bb400a82db226101860068117023608e200ac01503f21c2c009870d0e761bb40b2818300562c3c9cb801d00c2085c05086170c5a0f3c39287090cfe03a42af8109033a4f9416e808b02020f9413b81db034237bc7628e5f1d9e51d476840e983f2004c0c1802b0e16005400e8061042e1c240b2873b0e4a19fc38686ed161e4e5c05087230c2e18b484b80e903160a1c17893e505ba478408083e707ca04ca074c01300562c3c39d86ed0e1a4e5c2b182f1028a110c21d80e90267004c0eb813304e608e414093111d89060e0fc80130e761c2c0b2801d01e60c4c02840a5a12e0292080c12d0306077c25c891502020f92062c1ab0312031204fc00d002607b200ec70903f200540b2801303de1cec00e809f29a907de1db8a97293229da050d01f014103562c680d483df07e403080130c5a185c8ff873a803b060c298801c83bf060c37b40a1814209d2045c58d0e76243404591c4834724f40d141838a6214a409640b7816e06a204fc107013e051c02a401d801a004c0ed801c81ab003400981d7185e30541668c20813f053c0a3826e802b004c0fc80150e75026e17a82f7136900d634085890402158a00ad1ff0e4e1c9400a81f70422059413680d304260adc384870d006a0bb401284fd0a160b9c0a383f9222a060c1d5403580c200948ff86170b1600540fc80130e1a0adc01a87270e4a1bb40fb826704b60354173809f0ac6026c0ef409f813e0a2a0f6ca7914ea549453b41e980261cea0f3c1b1146229e49cd8a74836300340c781b1159a40a482f9180836300341df871c82cb07e4009873b0e1200943808061215a0bfa00ac061001a084410683a106c20e2402c870b002a05343fe806b83da01ac12981ef0fa1053602c800d0a0e01740f340b783d202b2035c1b1076101860fc806b016e17e42fb8061026700044ca81158266033a030c061016e2c2c066406b816e018403585f70bea17ec2e2800d002604e40a681d502ca000e08a81f11cce0afc12b8002829b053c06692770d9608ba05bc139001a02dc17a807500c201ac2fc85f70bea17ec2e280130e7624343868285025a24548a684fd045e49dc0a680ff2a6626b2142c5f70bf62c2c137c00d0026075400e4233945e526451e422fa8ba1ef4174818a816f003409c89b505ee004c53b870d046629bc24e92092a6629d2030c30100c20bc400686212236004c1bb890d0e760bc400686b52986216c43187c1211e47fc860902914ee1304006801320520a341a0814f016d01861bb806b0bf217dc2fa85fb0b8a004c39d890d02721c34315835905e2004c117838300c201d453f8a93034e053cacf82ef10721f8ca0b802b00720af2117c4df212212140b2d45d06261ef40c5413980260f62035c06b054a004c39d821702c901ae09c835700d504e610b806b054a004c81682a50b8a004c486944680d70a942fc85f70bea17ec2e2800d002607541198217003a04b409c826f022a0414a2e87bd0626403c181879d00d608ba137c013054a00342fb85fb03aa085c00e812d0bf217d4137828501e6010448a831104f613ec1a2428580260a9400685f70bf6075410b801d025a17e42fb85c5122a00aca2e93d280d758e425a846700d509be76f82cd1cc504e61528233001a17ec2fb801303aa085c1378139052a1cea119c5c50b86009416c422f845e396473f8dc11d66) (ReplayFast.packedGroup 6 0x1c34384801500ba004c2c68a77004a014c3ac84db0a56042c02184410876591443b811f14dd014e0098a7714ea00a4029879b093e04348e38a6e80bb4f94007405783f2002c001800f00661c3438493e5028e28c40158a61002629dc0128a7903ce20ac9c384b90eb2136c295856914e202ec1d181532bd2023a029ca79002629dc53a802902ea04aa007c00b0066029c001802b03f21c34384800f00a2014c00f856b017a3e62029c0a7001a004c505811705ee576c0cf8ba70f0641a43138b950a520292027c9f70e7e2722026c00d019a305c0274019941a2dc460b8a78801700cc0058018807b0ca4145403780ea00041de4019801a000c17a807504da07e400a801303b608840228019022203fa019c00f0e16000c01e8275006604943858709002a0034005803709821ad40968e44806f000400989bf00ea28ec1ad814f03f21c343848a93261a00dc0ed8836807b002c01e404394f22984a15830d146100f6019870b000609d401581f90e1200540268a61136a00f4021812d0052391201ec05303f226d40098a770e1a1c240068a790d824a2c53a930d007a1bec4ca403d8e1a1c240fc801314ee00344da8a790d824a2c53a930d071a00f437d954c80a7000c0fc89b5005629840098a77001a28c40288a79013642ea028c00303f226d40158a61002629dc384800d008650a41c1404d800600ac0fc8013009a0edc4fb801f009f0acc55d404d80661c2c001827503d607e400680130096305c00482f7267a2e9c026870d0e124c3400981f9004a076c200404d8066012c00981f9001a305c004870b002a075407f833701521c9ca21404b83f2004c01d89c910ae282a019c70b000609d401581f90e021c34384800d00260434005803311fa137caa69099071a13ec01e8117007627244fb8a0b0e7e15ac50689d9297a281a01ec709212e07e4006801314ee26d404d816114dd00ce0068013000200cc1a0811b0002000c01589b300ea26b4260815f03d6003417a86b500d227040a786cb06b60bbc15382d52052423c3e24033800200cc08680378026000438480fb00ce0892019c1f900f100c60098a7516da2e9c06681b0805f0194157402980da003200cc0250026100439d400f83f207a2005c1f90271000e0198031000607e438587010e1a1c2400a800d01e6002c007818b005e00640f1804d04d60dc489c40198e121c34380870b03f200c401980150006002c007802f0f8e062c079800d01d20c3c01b80ad05a2015c26d8029001a0b440c58013009613140eb817905e2004c0e380cb06e2014401e87f9003203348978a75152605bc54681cf282d00de0b687bc805f1f1c0c5800d016e0aac0d480e901720b34014c1cb0559003e0fc80330062000c38587010e1a1c2400a800d0f3e00a4029807f005e00dc027816d001d013e07987cb020a2ffa01bc00d002609ac0ea800f875a550c0078204805f00a404483a880531e7c00a87090e1a1c2c0fc8003006200cc00587010026265401481d70b1a021a014c79f00ba0534178820f005218541268f4d1e663d3c7068cd9084a017c0308036805300a46ba400b805e07ac03b804f00ba002c63a404f81e6004c02783712272075a017c02f001a062c3e38063015a0b446228247187100ce0fc8003006603cc18883130e12015601c816d05c900e600981d500720154374403383f203cc01990e103d600c4385870d0e120054006806f00d6002c0f9406b80661c24870831906221c04386802500d6162c2b180a3034607ec0f0406b80660034384870b00624384037806b0f3e26540fc801521c21e7c00682f1041e0104066809f0532024c0c68faf1f46339c3f68f3e808300340098041013e01d407f81592a4a069a037c25d006700c40fc8709001a03cc189829d038100c600a87090e1607e4001807b00fa03143868701006600c4105817d01e6004c0ed83ad06a2050c18e954308ae0602018c031001a01bc16681f1059e074c08290270445015627e805480671634079800d00260274019896312160e6c11140338066021a062c1f900fa05f4079870100260c4413c827b23121cea03dc07b00fb000c0fc80c880f707e4385801300ae03ccb2b873b04f2014202bc00303f2004c0ed40418002002406280ce801f08dc01880e10586094c115400b8aae12e400681b30f3e115403b807b041e015c129824f001e31ca002cea1045a37aa001c00b0e12003400180050082025c1d4839d0275001600180f500161c04386804121c20c4c0c28c1506d20012001c00b020201f40014103829203ca03ec04121c208240fe4003820203d400587010e1a1c24006804118263054691807d0006085465e827901c636e2080c70b035e040400a87090e16002c006879f0206438469a8d3b1a5634c4161813f041e32940cb8d24820701040054101802a1c24385800b020201043cf8253001a43847468e9d1d2e3a4c161813f041e330c0cb8e6c82031c2c0d740f583f2002c128824b001a07ac38587010e12004c07a8343134e09ec19940f581e60c4c1a140e9862a03ca03fd56b0eb23772005c07f03f21c2c380870d0e12003476f8c27184a398c16882c71be63a940748d0b203e051405c800b01e6133c3a640e983f2057205cc1450eb21ef203fc70b0e021c3438480150f3e3b546138c251d9202e47598209041e)))) (q (q (ReplayFast.packedGroup 6 0xdea017c00d001209b4138820b073e007c16782c30002392c7e6800f820a0c5c0634009801e0004017820b0092084c6bc800901a600ca017c00f002e00046c7800d1a9e0b2c15f8d211b0204148138d3c803f00140008f792032091c7dc4017841e005c192837306ea007600280011d1600bc7344017841e005c0028001003e3a2c6fc8e69007e085410d8e9f1cf23b6c121801c805f090c74f401f80260ac200ec60f272a482a00bc01702e21ef400e820f02d6007c059804c803f05c40238166803b0bc40028001064a0dd41078e8b286207d200bc005000208541078151003d003e00280a7003a034c0078275042a005a011c00100e2003200bc01d064a003c000800d002e08fc0b580da802f008c00e802b214a005c5878711064a004c01781db02d606f42c6868d014e003c0128085006e4a94907820302ad00de0698001001a004c1cb8937054100be011801d01a6003c000802f008e0414091813109823b3477081951cd100be000936f0019008e00280a7003a034c0078275042a0074192800f000200347fa816b030d0076000800f000a029c09e8151001a0854011870f003a3fd4124816b1cd1008e00080a7001e00140a8813d042a00341b6837906421c3c7fa863f020a0c2c807401f81a609d200ec00500023bdc0068f79059a08547b3401980a63b82007c0a70416012400480d304260014000800f1ee63ddc3488f54801f082c0538049001e00261c08008801f082c00080191e82084c7d8860f00260c940698fb5001e0a0c3478dd31f5611a4259808501f10066105821300020914069800f00321a4434a900d01a60c94000801301ca3b846f08469096602140ed4019848a034c192808d00020034009901312021a4c85b900b01ca3b6c6ef816b08d2391c259875f07da00ba004c005000206447da81691af10016004800504b6096418080158042087a004c009000246640028325001200ac0068013019a07dc00480cd003a001411d83250056034c0128001001a004c00c8a790dd6053c1ab86c1003e064c94580150061006600480cd003a00340028325047600ac06980250002004c00c9429152a1bac0a783570045006600480cd003a001411d83250056034c0128001001a004c00c87a90dd6053c1ab8a690047007c0c9801585a6005200cc009019a00740068005064a026c009832d0546006200ec005064a0024015800d002626cca86803a8033001401580d304c200340ad95190ad211ec68e83b280130014015825b01a60c940008009025a15ec00c80b30e2a1bbca2e804c803300140048013064a096c12c8001001a0084113900f020a022a004c013000a0c940ea825b000200349b780230026001419281d5005608a4000800d05b60b7c87d8037003a37e40788009022e01cc00c4023800a0c9400981d504b60142007c05d202a404c3438fb0800b00e4011803906220c4c002800f04f2013c02a800d0026242c0eb816280ab02cc172404f800a082401c800f0626040a01cc0f3001f0a94002c0050e1e001402c800f009d001601c8004801f00e40078005800a03ca007c00f00aa00e4079405580b20c4c02b800100b21c3c0f287110632025c0cc85630ff244bc21b8039062600040068013015e08f40da403985fa0a42011c321000b0c6c000803900c60014664914e800b008c03180550072096c3cf831b06320c4c18880250002453c4ca8601016a0014178814b0081008e03180550072096c3cf831b06220094000811d04fe453c3008023016a0bc402040638072097c0314005800a0032031c06306260522031c0630072096c02a82090002037474f405b8002016a031c039232e000469e805586260c4402a80390026076c0eb825b06320c4c1888001001a071c14e827904810136000800d0026075407e40398002003418980810622013401c80fc809b0004189800d009a0202030cced058a32ea02ed0171f6a1a0c3488fb680af00040068c87189a0b1460740539db61a4474f40518002070a027c00102a9013606f863e80970004006801303ae06ea019cdaf0d2236a2017d0070d22401200fc55312b1005635c86bb055d003e04b83a8800b00140078df705823a9a007c2c3059e37a2005d205108d000e012863b0c0200ba000c003012a0004005800f27ca0142007c00f000200340098075018628ea005c00f0002002c1148003005607e400e800f0002000c015800d00ea08ca007c1f903d2002c0fc870100264f940a7835b238a0a1c0bf40018006002c01581f90e161c343848015001e03349f280130002007c00683b7031e484c5d380cd06b6076c19b92e3050e396c27e81c4801f0004001802b03f200340078033001201340278018806707e4001800b001e000412d802b0e161c343848015001a00cc025826f21320bc4288852900ae272408b805280af00cc00981d50002003402b856b0566165450195371061012e001870b03f2004c00781d5000200ac00a800d021a014c02b82b30095015e0008a0b01520cdc33f80d0801f4f9400740538002004c5678e81157500ce0008114801f0004001802b03f21c24006805d001215ac001802b000207e405e911c801700cc005800f00a6029c02b93e5000600ac0fc80bd213a002202ec10d0242136c0184057a7ca0332029c057001e002c001803304da00ac0fc870b0e02) (q (ReplayFast.packedGroup 5 0x3a2c6678e691d3e3b841a387970f4242dc3a580910e8237343438693083a0bcc772400b801e005c00c801500160024000800d186230cc00d92ab02f645b405582f1034a0b74287805b0a560104015401b805600046198005003e02fa007c303002e006400a80050002006c0698e8b1cd23b84118800e8037005c00c8015001600041ca87f902321bcc8a7843d08924f5c08e932100950066000826d073e09c407987f90de6453a00ac0170026075c0009199003209a40058009005a005c00c82690016004c0eb814300120004006801b030200540dc82db015e008c073806119a9006e00c8269001600240bc8020802b006400a802704d2002c00b801303ae050c9c08009000a060400d84bf240e064c351801d25ca1af4381857d0b820b7c01a8262803b15e4727802b0e0610ec71c401b802e006400a802704d2004c0eb802500360014000800d005642947e280d900790056013801900160024000800d1dae005401590a5003a08fa00ac01904d20054005402d82da0082013c01904d2002c013801582da0052013c027001500860108226804f0024000800d1fea00760bc949e8033005c9c087f901e61bcc0d6800b0602005c0058009000200340098e75047e13ec1879468802f001c19283950016002400b93210a56428a005c00b064a0e543aa8017000e002a00bc325000a000400680bf04e24dbc1b9801c80170014000801303b6002c00b826d04e202fa00bc0090002333c002800d1cd206ec73c805f03fe1e943cc800f0e1e02fa007c0090002333c06983471dc1002e00981db0002003462f812d0f7a0ea480d84c104da107473480fd03ba13547664009804e003c00b802101ae0024005816b01a609a400080188017002c06b8017000200ca005c001001a003c00b8ff5004e034c002802d1ece323478f8fe90c661c0c005402d804e034c0078001001a00b479782cb1c9500b6000800f002e00240138269005a3c1c01086911e5500b60008009004e09a400682cb1c46003c00b80210d22391a005c5ed000200340078017047e3fd401380d3001209a4022802b0e2238e405080c1083a10ec32a8e3b0015009e007800901ae005c000800d005e009c07983b50ff200b40cd86f301320e942be81ad05c60b2c6074027801e002406b8017004e007c38780d4804f003c00b8001004e0032019c58d274a0762017c00f0012005c0028001001a323c7b38f1f04963fa400f80278e1e3fd200fc7050139003e0048017000a0004136820b04e2009c004826d04e2082c1cf801f04260014000800d059e00bc0078691048e3dca007c00904e2082c136839f002e00040068e23001e) (ReplayFast.packedGroup 4 0x5b421c82f91b1d0026007801303ae0044066800d005607dc015800f0026075c00880cd03b6002400a82f1002e00645308031005229e42b3879b0c2604341948457293d006617a800c802f003c00981d703b60054178802b02860024012852b061a060200ac02b001e004c0ed80150602003c00981db03ae0044066809f0a56050c0058009004a00046c78cf3030203b40778042802b00ac007801303ae004406681db00160024000801701ee4e8c14b8014802f00ac0698011001e004c0ed93810016009400084b90a5615ec09b8017052e099c1b587e1211e46141d981bf05ae1c540ab8203066a11ec9c240178012000400ac3011b1e33cc0758f928023003c0098bf4801f002c00280011a7a3a2c0078303002204d473480d31dc208d400b87b0802300040058d3d0012333c0758e9f04ce002c0028001002202fc106870f0412287a007c00500023a2c0058d3d001a003c19280bf026a0914387837f03ea3b9c1678df8801f002c0008d3d0012333c079800f01c63732007c0090002333c0058d3d001e099c0758e9e801f00040698ee10012333c0028e8b001634f4734800f1dca005420e8741108e005e8509618802b00240008ccf001634f400992dd01da3b4a007c6371cf1002e00480050002004c00b8019002a002c079826901a6))) (q (ReplayFast.packedGroup 2 0x440a193810016001400082f1069a44e4103831d0196019400a80b1025e2ff414b819102a21c4c0014015800a0094000857d056a04f40418714801b049400480f30de6003c00981d702fa004406681db2702002c0028001001a29dc54b82f5282e1b043ee8801222e2a4c1d6852b085a04f438784db122a) (q (ReplayFast.packedGroup 1 0x75c9c08011019a0024079817d0de60034001809f075a14ac216813d0e1e136c48a816d087202c46c74003801e004c0eb81db001a002407986f302fa) (ReplayFast.packedGroup 0 0x3c003800f00160014000801303b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38749 : (runProg 6 (evenMask 217) (s38749,get4 s38749 0) p38749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6283 := (m.poolC false [15, 54] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h60 h64 h72 h78 h84 h87 h90 h91 h94 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z7818,(R u1 Z3 1)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z5011,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1889,(R Z6170 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2555 113),Z7192,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z4064,Z182,Z182⟩,⟨(R u87 Z1184 87),(R Z5160 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2052 56),Z6518,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),(R Z7325 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 (R u84 Z1447 84) 91),Z5456,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u107 Z2233 107),Z6872,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z7428,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨Z615,Z4592,Z615,Z615⟩,⟨Z1676,Z5731,Z1676,Z1676⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6991 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3452,Z7638,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R Z1038 u83 83) 84),Z5036,(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨Z1955,(R Z6256 u16 16),Z1955,Z1955⟩,⟨Z2628,Z7236,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),(R Z4124 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5214,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u56 (R u8 Z2068 8) 56),(R Z6700 u64 64),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u113 Z2921 113),(R Z7343 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,(R Z4425 u90 90),Z478,Z478⟩,⟨(R u126 (R u94 Z1549 94) 126),Z5482,(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6916 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3237,Z7464,Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4675,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1772,Z5768,Z1772,Z1772⟩,⟨Z2479,Z7024,Z2479,Z2479⟩,⟨Z3496,Z7669,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z5091 u78 78),Z1095,Z1095⟩,⟨Z1982,Z6326,Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z7281,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4168 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1310,Z5262,Z1310,Z1310⟩,⟨Z2155,(R Z6766 u16 16),Z2155,Z2155⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7375 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4450 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1604 91),(R Z5608 u90 90),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2308 45),Z6934,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3320,(R (R Z7511 u64 64) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z773,(R Z4920 u78 78),Z773,Z773⟩,⟨(R u107 Z1815 107),Z5818,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z7058 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,(R Z7696 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1129 94),(R Z5138 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2021,Z6434,Z2021,Z2021⟩,⟨(R Z2783 u120 120),(R Z7302 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z348 u72 72),Z4220,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1392 91),Z5291,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2212 43),Z6818,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,(R (R Z7394 u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z589,Z4536,Z589,Z589⟩,⟨Z1630,(R Z5638 u90 90),Z1630,Z1630⟩,⟨(R u109 Z2327 109),Z6964,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3375,Z7592,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4960,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R Z6026 u64 64),Z1863,Z1863⟩,⟨(R u49 Z2523 49),(R Z7169 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7757,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z7834,(R u1 Z7 1)⟩,⟨(R u84 Z1026 84),Z5015,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u45 Z1899 45),Z6194,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2574,(R Z7201 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z194,Z4082,Z194,Z194⟩,⟨(R u87 Z1194 87),(R Z5167 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2056 8),(R Z6532 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2846 56),(R Z7330 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4335,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1489 u30 30),Z5463,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2238 107),(R Z6885 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7434,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4618,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5738,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6996,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3458,Z7644,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z5050,Z1042,Z1042⟩,⟨Z1965,(R Z6281 u16 16),Z1965,Z1965⟩,⟨(R u84 Z2664 84),Z7244,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4140 u78 78) u90 90),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1260,Z5221,Z1260,Z1260⟩,⟨Z2080,Z6719,Z2080,Z2080⟩,⟨Z2942,(R (R Z7352 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4429 u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1572,Z5489,Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R Z6920 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3258,(R Z7478 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4706,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1778,Z5778,Z1778,Z1778⟩,⟨Z2483,(R Z7030 u64 64),Z2483,Z2483⟩,⟨Z3503,Z7675,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z5095 u78 78),Z1101,Z1101⟩,⟨Z1988,Z6342,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z7288,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4186 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1317,Z5269,Z1317,Z1317⟩,⟨Z2177,(R Z6774 u16 16),Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R Z7379 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4466 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1608,(R Z5612 u90 90),Z1608,Z1608⟩,⟨(R u45 Z2312 45),Z6940,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3327,Z7568,Z3327,Z3327⟩⟩,⟨⟨Z809,Z4927,Z809,Z809⟩,⟨(R u107 Z1828 107),Z5831,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),(R Z7065 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,(R Z7722 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1135 94),(R Z5142 u78 78),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2032,(R Z6446 u64 64),Z2032,Z2032⟩,⟨(R u56 Z2792 56),(R (R Z7306 u16 16) u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u8 Z360 8),Z4229,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u91 Z1409 91),Z5302,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2218 43),(R Z6828 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3124 45),Z7411,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z594,Z4558,Z594,Z594⟩,⟨(R (R Z1650 u16 16) u64 64),Z5709,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6970 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,Z7607,Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4981 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1874,Z6042,Z1874,Z1874⟩,⟨(R u49 Z2527 49),(R Z7177 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,(R Z7765 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7842 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1030 84),Z5022,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1924 109),(R Z6232 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),Z7223,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4096,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1198 87),(R Z5177 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2060,(R Z6626 u64 64),Z2060,Z2060⟩,⟨(R u56 Z2853 56),(R Z7335 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z466,Z4339,Z466,Z466⟩,⟨(R u94 Z1494 94),Z5467,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨Z2242,Z6904,Z2242,Z2242⟩,⟨(R u126 (R u94 Z3203 94) 126),Z7440,(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4632,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1752,Z5754,Z1752,Z1752⟩,⟨(R Z2456 u64 64),Z7012,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3464,Z7650,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1064 u23 23),(R Z5063 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1969,(R (R Z6290 u16 16) u64 64),Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z7253,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4150 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1278 u27 27),(R Z5239 u90 90),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6730 u64 64),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u60 Z2960 60),(R Z7357 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4434 u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1588,Z5502,Z1588,Z1588⟩,⟨(R u107 Z2277 107),(R Z6925 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3263,(R Z7488 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4908 u78 78) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,Z5791,Z1782,Z1782⟩,⟨(R u49 Z2491 49),(R Z7035 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3521,(R Z7681 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5116 u78 78) u90 90),Z1108,Z1108⟩,⟨Z1992,(R Z6350 u83 83),Z1992,Z1992⟩,⟨Z2744,(R (R Z7293 u16 16) u83 83),Z2744,Z2744⟩⟩,⟨⟨(R u8 Z309 8),(R Z4201 u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1327,Z5276,Z1327,Z1327⟩,⟨Z2197,Z6782,Z2197,Z2197⟩,⟨(R u60 Z3061 60),(R Z7386 u16 16),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4518,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u87 Z1612 87),(R Z5619 u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2316 109),(R Z6946 u83 83),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7574,Z3337,Z3337⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4932,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1841,Z5856,Z1841,Z1841⟩,⟨(R u113 Z2515 113),(R Z7081 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,(R Z7732 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3882,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1140,(R Z5149 u78 78),Z1140,Z1140⟩,⟨Z2043,Z6456,Z2043,Z2043⟩,⟨Z2804,(R (R Z7315 u16 16) u83 83),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z372 8),Z4236,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1413,(R Z5434 u90 90),Z1413,Z1413⟩,⟨(R u43 Z2224 43),Z6844,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7416,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z605,Z4566,Z605,Z605⟩,⟨(R u94 Z1655 94),Z5716,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u45 Z2338 45),Z6976,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3412,Z7623,Z3412,Z3412⟩⟩,⟨⟨(R Z906 u20 20),(R Z4985 u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1879,Z6064,Z1879,Z1879⟩,⟨(R u49 Z2531 49),(R Z7183 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3645,Z7804,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7851 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1034 84),Z5029,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1936 109),(R Z6244 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2603 113),Z7231,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4102,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1215 8),(R Z5209 u90 90),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2064 8),Z6677,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7339 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z472,Z4348,Z472,Z472⟩,⟨(R u94 Z1500 94),Z5474,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2246 43),Z6911,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3232 u64 64),Z7447,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4652,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z5761,Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),Z7018,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1070 87),(R Z5067 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1975,Z6302,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z7271 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z272,(R Z4158 u78 78),Z272,Z272⟩,⟨(R u91 Z1293 91),(R Z5246 u90 90),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6758,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2978 126),(R (R Z7361 u16 16) u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4442 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5601 u90 90),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2300 45),(R Z6929 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3306 126),(R Z7501 u83 83),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z758,(R Z4913 u78 78),Z758,Z758⟩,⟨(R u43 Z1793 43),Z5802,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2497 49),(R Z7053 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3553,(R Z7687 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨(R u94 Z1123 94),(R (R Z5120 u78 78) u90 90),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1996,Z6410,Z1996,Z1996⟩,⟨(R u126 Z2769 126),(R Z7297 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4212,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1333 u30 30),Z5280,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2203,Z6806,Z2203,Z2203⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7390 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z579,Z4528,Z579,Z579⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5631 u90 90),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2323 109),(R (R Z6958 u64 64) u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,Z7584,Z3352,Z3352⟩⟩,⟨⟨(R Z828 u72 72),Z4956,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1856,Z6005,Z1856,Z1856⟩,⟨(R u113 Z2519 113),(R Z7127 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,Z7750,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3886,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1177 87),(R Z5156 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2048,Z6488,Z2048,Z2048⟩,⟨Z2830,(R (R (R Z7319 u16 16) u64 64) u83 83),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4319 u90 90),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u60 Z1432 60),(R Z5438 u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2228 107),Z6863,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),Z7423,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z610,Z4571,Z610,Z610⟩,⟨(R u94 Z1665 94),Z5720,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2360 109),(R Z6981 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3436,(R Z7632 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R u84 Z922 84),Z5003,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1885,Z6089,Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3656,Z7813,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R Z7822 u64 64),(R u1 Z4 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z5012,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1890,(R Z6172 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2556 113),Z7196,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4070 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1188 87),(R Z5164 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2053 8),Z6526,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u56 Z2841 56),(R Z7326 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4330,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,Z5457,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z6873 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z7430,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨Z616,Z4596,Z616,Z616⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5732,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6993,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3454,Z7639,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),Z5037,(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1959,(R Z6266 u16 16),Z1959,Z1959⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7237 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4130 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1229 87),Z5215,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z6706 u64 64),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u113 Z2928 113),(R Z7348 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z484,(R Z4426 u90 90),Z484,Z484⟩,⟨(R u126 (R u94 Z1554 94) 126),Z5483,(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,⟨(R u43 Z2251 43),(R Z6917 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3239,(R Z7467 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4676,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1774,Z5769,Z1774,Z1774⟩,⟨Z2480,Z7025,Z2480,Z2480⟩,⟨Z3498,Z7671,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z5092 u78 78),Z1096,Z1096⟩,⟨Z1984,Z6328,Z1984,Z1984⟩,⟨(R u113 Z2719 113),(R Z7282 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4170 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1311,Z5263,Z1311,Z1311⟩,⟨Z2173,(R Z6767 u16 16),Z2173,Z2173⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7376 u16 16) u64 64),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4451 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1605 91),(R Z5609 u90 90),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2309 45),Z6935,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3321,(R Z7527 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z774,Z4922,Z774,Z774⟩,⟨(R u107 Z1818 107),Z5822,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),(R Z7061 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7708,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1130 94),(R Z5139 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2022,Z6438,Z2022,Z2022⟩,⟨Z2787,(R Z7303 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),Z4222,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1393 91),Z5292,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2213 43),Z6823,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3117 45),(R Z7395 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z590 u16 16),Z4552,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5642 u90 90),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2328 109),Z6966,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3380,Z7593,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4961,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,Z6034,Z1864,Z1864⟩,⟨(R u49 Z2524 49),(R Z7173 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R Z7758 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3679,(R Z7836 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z1027 84),Z5016,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u45 Z1905 45),Z6210,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2575,(R Z7203 u83 83),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z4084,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 (R Z1195 u83 83) 87),(R Z5171 u78 78),(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,⟨(R u56 Z2057 56),Z6554,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2847 56),(R (R Z7331 u16 16) u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R Z1490 u30 30),Z5464,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2239 107),(R Z6900 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7437,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨(R u45 Z625 45),Z4620,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5742,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6997,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3460,Z7646,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1050,(R Z5058 u78 78),Z1050,Z1050⟩,⟨Z1966,(R Z6283 u16 16),Z1966,Z1966⟩,⟨(R u84 Z2670 84),Z7246,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4146 u78 78),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1261,(R Z5236 u90 90),Z1261,Z1261⟩,⟨Z2086,Z6721,Z2086,Z2086⟩,⟨Z2946,(R Z7354 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R Z4430 u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1575,Z5493,Z1575,Z1575⟩,⟨(R u107 Z2272 107),(R Z6921 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3260,(R Z7482 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z724,Z4708,Z724,Z724⟩,⟨Z1779,Z5782,Z1779,Z1779⟩,⟨Z2484,Z7031,Z2484,Z2484⟩,⟨Z3505,(R Z7677 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R Z5096 u78 78),Z1102,Z1102⟩,⟨Z1989,Z6344,Z1989,Z1989⟩,⟨Z2731,(R Z7289 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z300,(R Z4187 u78 78),Z300,Z300⟩,⟨Z1321,Z5270,Z1321,Z1321⟩,⟨Z2178,(R Z6775 u16 16),Z2178,Z2178⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7381 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4468 u90 90),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5616 u90 90),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2313 109),Z6942,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7570,Z3328,Z3328⟩⟩,⟨⟨Z810,Z4928,Z810,Z810⟩,⟨(R u107 Z1830 107),Z5838,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),(R Z7066 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,Z7728,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1136 94),(R Z5143 u78 78),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2034,(R Z6448 u64 64),Z2034,Z2034⟩,⟨(R u56 Z2793 56),(R (R Z7307 u16 16) u83 83),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u8 Z365 8),Z4231,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u91 (R Z1410 u83 83) 91),Z5306,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u43 Z2221 43),Z6833,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3125 45),Z7412,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z602,Z4560,Z602,Z602⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5710,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2333 45),Z6971,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3395,Z7608,Z3395,Z3395⟩⟩,⟨⟨Z883,(R Z4982 u90 90),Z883,Z883⟩,⟨Z1875,(R Z6046 u83 83),Z1875,Z1875⟩,⟨(R u49 Z2528 49),(R Z7178 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,(R Z7767 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7845 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),Z5023,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1925 109),(R Z6234 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2590 49),Z7225,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4097,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R Z1199 u83 83) 87),(R Z5178 u78 78),(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,⟨(R u56 Z2061 56),(R Z6628 u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2856 56),(R Z7336 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z469,Z4341,Z469,Z469⟩,⟨(R u94 Z1497 94),Z5468,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2243 43),Z6905,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u94 Z3204 94) 126),Z7441,(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4645,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5755,Z1754,Z1754⟩,⟨(R Z2457 u16 16),Z7014,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,(R Z7651 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1065 u23 23),(R Z5064 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1970,(R (R Z6292 u16 16) u64 64),Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z7254,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4151 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1279,(R Z5240 u90 90),Z1279,Z1279⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6732 u16 16),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u60 Z2961 60),(R Z7358 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4436 u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5598 u90 90),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R Z2294 u124 124),(R Z6926 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u126 Z3293 126),(R Z7489 u83 83),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4910 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,Z5795,Z1784,Z1784⟩,⟨(R u49 Z2493 49),(R Z7036 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3522,Z7683,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z5117 u78 78) u90 90),Z1111,Z1111⟩,⟨Z1993,(R (R Z6398 u64 64) u83 83),Z1993,Z1993⟩,⟨(R u56 Z2750 56),(R Z7294 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4202 u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1328 u30 30),Z5277,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2199,Z6787,Z2199,Z2199⟩,⟨(R u60 Z3067 60),(R (R Z7387 u16 16) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨(R u87 Z1613 87),(R Z5624 u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2317 109),(R Z6947 u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7576,Z3339,Z3339⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4936,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1847,Z5954,Z1847,Z1847⟩,⟨(R u113 Z2516 113),(R Z7117 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3606,Z7742,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3883,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u94 Z1141 94),(R Z5150 u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2044,Z6466,Z2044,Z2044⟩,⟨Z2827,(R (R Z7316 u16 16) u83 83),Z2827,Z2827⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4252,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1425,(R Z5435 u90 90),Z1425,Z1425⟩,⟨(R u43 Z2225 43),(R Z6847 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7419,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z606,Z4568,Z606,Z606⟩,⟨(R u94 Z1662 94),Z5717,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 Z2356 109),Z6977,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3432,(R Z7626 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R Z907 u20 20),(R Z4986 u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1880,Z6074,Z1880,Z1880⟩,⟨(R u49 Z2532 49),(R Z7184 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3652,Z7805,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1035 84),Z5030,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1939,(R Z6248 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2604 113),Z7232,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4104,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u56 Z1216 56),Z5211,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 (R u8 Z2065 8) 56),Z6678,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7340 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z475,Z4365,Z475,Z475⟩,⟨(R u94 Z1501 94),Z5475,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u43 Z2247 43),Z6913,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3234 u64 64),Z7449,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4656,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,Z5762,Z1769,Z1769⟩,⟨Z2476,(R Z7021 u64 64),Z2476,Z2476⟩,⟨Z3491,Z7665,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1072 87),(R Z5068 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1976,Z6304,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R Z7277 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z283,(R Z4160 u78 78),Z283,Z283⟩,⟨(R u91 Z1296 91),Z5258,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6763 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7372 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4444 u90 90),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1601,(R Z5602 u90 90),Z1601,Z1601⟩,⟨(R u45 Z2301 45),(R Z6930 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7502 u83 83),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z761,(R Z4914 u78 78),Z761,Z761⟩,⟨(R u43 Z1801 43),Z5806,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2499 49),(R (R Z7054 u16 16) u83 83),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3555,Z7691,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u94 Z1126 94),(R (R Z5121 u78 78) u90 90),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2017,Z6412,Z2017,Z2017⟩,⟨(R u126 Z2777 126),(R Z7299 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z344,Z4214,Z344,Z344⟩,⟨(R u91 Z1387 91),Z5284,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2204,Z6808,Z2204,Z2204⟩,⟨(R u60 Z3076 60),(R (R Z7391 u16 16) u64 64),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4530,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5632 u90 90),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2324 109),Z6959,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4957,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1858,Z6006,Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R Z7136 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3615,(R Z7753 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z176,(R Z4050 u78 78),Z176,Z176⟩,⟨(R u87 Z1178 87),(R Z5157 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2049,(R Z6490 u64 64),Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R Z7320 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4320 u90 90),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5442 u90 90),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u107 Z2229 107),Z6869,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),Z7424,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z612,Z4572,Z612,Z612⟩,⟨(R u94 Z1666 94),Z5724,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6982,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3437,Z7633,Z3437,Z3437⟩⟩,⟨⟨(R u84 Z925 84),Z5004,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1886,Z6094,Z1886,Z1886⟩,⟨(R u113 Z2552 113),Z7189,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3660,(R Z7814 u64 64),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R Z7826 u64 64),(R u1 Z5 1)⟩,⟨(R (R Z960 u20 20) u27 27),Z5013,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u45 Z1892 45),Z6182,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),Z7198,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4072 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1189 87),(R Z5165 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2054,Z6528,Z2054,Z2054⟩,⟨(R u56 Z2843 56),(R Z7327 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1477,Z5458,Z1477,Z1477⟩,⟨(R u107 Z2236 107),(R Z6877 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z7432,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨Z617,Z4600,Z617,Z617⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5733,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6994,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3455,Z7641,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R Z1040 u83 83) 84),Z5042,(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨Z1962,(R Z6278 u16 16),Z1962,Z1962⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7238,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z244,(R Z4132 u78 78),Z244,Z244⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5216,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2076,(R Z6715 u16 16),Z2076,Z2076⟩,⟨(R u113 Z2934 113),(R Z7349 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,(R Z4427 u90 90),Z489,Z489⟩,⟨(R u126 (R u94 Z1560 94) 126),Z5487,(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6918 u16 16) u83 83),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3242,Z7470,Z3242,Z3242⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4690,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1775,Z5773,Z1775,Z1775⟩,⟨Z2481,(R Z7026 u64 64),Z2481,Z2481⟩,⟨Z3500,(R Z7672 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,(R Z5093 u78 78),Z1098,Z1098⟩,⟨Z1986,Z6334,Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z7285,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4172 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1315,Z5267,Z1315,Z1315⟩,⟨Z2175,(R Z6769 u16 16),Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R Z7377 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4452 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1606 87),(R Z5610 u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2310 45),Z6936,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3322,(R (R Z7530 u64 64) u83 83),Z3322,Z3322⟩⟩,⟨⟨Z775,(R Z4924 u90 90),Z775,Z775⟩,⟨(R u107 Z1819 107),Z5823,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R Z7062 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,(R Z7711 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1131,(R Z5140 u78 78),Z1131,Z1131⟩,⟨Z2025,Z6442,Z2025,Z2025⟩,⟨(R u56 Z2789 56),(R Z7304 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u8 Z356 8),Z4224,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 (R Z1407 u83 83) 91),Z5293,(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u43 Z2214 43),Z6825,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3119 45),(R (R Z7396 u16 16) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4554,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5646 u90 90),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2329,Z6967,Z2329,Z2329⟩,⟨Z3392,Z7595,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4965,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,Z6036,Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R Z7175 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,Z7759,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7839 u64 64),(R u1 Z9 1)⟩,⟨(R u84 Z1028 84),Z5020,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1913,Z6218,Z1913,Z1913⟩,⟨(R u49 Z2576 49),Z7215,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4088,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 (R Z1196 u83 83) 87),(R Z5172 u78 78),(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,⟨(R u8 Z2058 8),(R Z6566 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2850 56),(R Z7332 u16 16),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z459,Z4337,Z459,Z459⟩,⟨(R Z1491 u30 30),Z5465,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6901 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u94 Z3200 94) 126),Z7438,(R u126 (R u94 Z3200 94) 126),(R u126 (R u94 Z3200 94) 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4626,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1731,Z5746,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6999,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3462,Z7647,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1062,(R (R Z5060 u78 78) u90 90),Z1062,Z1062⟩,⟨Z1967,(R Z6286 u16 16),Z1967,Z1967⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7247 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z256,(R Z4148 u78 78),Z256,Z256⟩,⟨(R Z1275 u27 27),(R Z5237 u90 90),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R Z2096 u120 120),Z6725,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 Z2949 60),(R Z7355 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4431 u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1576,Z5494,Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R Z6922 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3261,Z7484,Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R Z4904 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,Z5789,Z1780,Z1780⟩,⟨Z2485,Z7032,Z2485,Z2485⟩,⟨Z3517,Z7678,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5097 u78 78),Z1105,Z1105⟩,⟨Z1990,(R Z6346 u64 64),Z1990,Z1990⟩,⟨Z2734,(R Z7291 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z302 8),(R Z4188 u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1322,Z5271,Z1322,Z1322⟩,⟨Z2179,(R Z6777 u16 16),Z2179,Z2179⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7382 u16 16) u64 64),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4514,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1610 91),(R Z5617 u90 90),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2314 109),Z6944,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7571,Z3333,Z3333⟩⟩,⟨⟨Z813,Z4929,Z813,Z813⟩,⟨Z1833,Z5842,Z1833,Z1833⟩,⟨(R u113 Z2512 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7729 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3880,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u94 Z1138 94),(R Z5147 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2038,Z6450,Z2038,Z2038⟩,⟨(R u56 Z2795 56),(R (R Z7308 u16 16) u83 83),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u8 Z366 8),Z4232,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u91 (R Z1411 u83 83) 91),(R Z5432 u90 90),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R u43 Z2222 43),(R Z6838 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7413,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z603,Z4562,Z603,Z603⟩,⟨(R u94 Z1653 94),Z5711,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 Z2334 45),Z6972,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3397,(R Z7611 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R Z904 u20 20),(R Z4983 u90 90),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1876,Z6050,Z1876,Z1876⟩,⟨(R u49 Z2529 49),(R Z7180 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3639,(R Z7768 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R Z7847 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z1032 84),Z5024,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1930 109),(R Z6236 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2591 49),Z7227,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 (R Z1200 u83 83) 87),(R Z5182 u78 78),(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,⟨(R u8 Z2062 8),Z6638,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2859 56),(R Z7337 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z470,Z4343,Z470,Z470⟩,⟨(R u94 Z1498 94),Z5472,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2244 43),Z6906,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3205 126),Z7442,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4647,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z5756,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7015 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,Z7661,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R Z5065 u78 78),Z1067,Z1067⟩,⟨Z1972,Z6298,Z1972,Z1972⟩,⟨(R u49 Z2693 49),Z7255,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4152 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1280 u27 27),(R Z5241 u90 90),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6742,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u60 Z2962 60),(R Z7359 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,(R Z4438 u90 90),Z512,Z512⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5599 u90 90),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2298 45),(R Z6927 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3294 126),(R Z7491 u83 83),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z752,(R Z4911 u78 78),Z752,Z752⟩,⟨(R u43 Z1789 43),Z5797,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2495 49),Z7047,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3525,(R Z7684 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5118 u78 78) u90 90),Z1114,Z1114⟩,⟨Z1994,Z6402,Z1994,Z1994⟩,⟨(R Z2759 u62 62),(R Z7295 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z341,(R Z4203 u90 90),Z341,Z341⟩,⟨(R Z1329 u30 30),Z5278,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2201,(R Z6792 u64 64),Z2201,Z2201⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7388 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z567,Z4522,Z567,Z567⟩,⟨Z1614,(R Z5625 u90 90),Z1614,Z1614⟩,⟨(R u109 Z2320 109),(R Z6949 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3341,(R Z7577 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z826 u78 78),(R Z4953 u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1850,Z5956,Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z7125,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3609,Z7744,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3884,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1144,(R Z5151 u78 78),Z1144,Z1144⟩,⟨Z2046,Z6478,Z2046,Z2046⟩,⟨(R u87 Z2828 87),(R (R Z7317 u16 16) u83 83),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4317 u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u60 Z1426 60),(R Z5436 u90 90),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2226 107),Z6857,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),Z7421,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z607,Z4569,Z607,Z607⟩,⟨(R u94 Z1663 94),Z5718,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2357 109),Z6978,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3433,Z7628,Z3433,Z3433⟩⟩,⟨⟨Z908,(R Z4990 u90 90),Z908,Z908⟩,⟨Z1882,Z6078,Z1882,Z1882⟩,⟨(R u113 Z2549 113),(R Z7185 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3653,Z7808,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R Z1036 u83 83) 84),Z5031,(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨Z1943,(R Z6250 u16 16),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7233,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5212,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 Z2066 56),Z6682,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7341 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z476,Z4366,Z476,Z476⟩,⟨Z1518,Z5476,Z1518,Z1518⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6914,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3235 u64 64),Z7451,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4672,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,Z5763,Z1770,Z1770⟩,⟨Z2477,Z7022,Z2477,Z2477⟩,⟨Z3493,(R Z7666 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1083 87),(R Z5072 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1979,Z6306,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z7278,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R Z4164 u78 78),Z292,Z292⟩,⟨(R Z1305 u90 90),Z5259,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7373 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4448 u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1602,(R Z5603 u90 90),Z1602,Z1602⟩,⟨(R u45 Z2306 45),(R (R Z6931 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3318,(R Z7508 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z764,(R Z4915 u78 78),Z764,Z764⟩,⟨(R u43 Z1802 43),Z5810,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2501 49),(R Z7055 u16 16),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3557,Z7693,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R (R Z5122 u78 78) u90 90),Z1127,Z1127⟩,⟨Z2018,Z6422,Z2018,Z2018⟩,⟨(R u126 Z2778 126),(R Z7300 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u87 Z345 87),Z4216,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1389 91),Z5285,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2205,Z6812,Z2205,Z2205⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7392 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4532,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5633 u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2325 109),Z6960,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R Z7587 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4958,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,Z6007,Z1859,Z1859⟩,⟨(R u113 Z2521 113),Z7158,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,Z7754,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4052 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1182 87),(R Z5158 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2050,(R Z6492 u64 64),Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R Z7321 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z406,Z4325,Z406,Z406⟩,⟨(R u91 (R u84 Z1444 84) 91),Z5454,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u107 Z2230 107),Z6870,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),Z7426,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z613,Z4586,Z613,Z613⟩,⟨(R u94 Z1667 94),Z5725,(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6988,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3439,Z7635,Z3439,Z3439⟩⟩,⟨⟨(R Z934 u90 90),Z5006,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1887,(R Z6098 u64 64),Z1887,Z1887⟩,⟨(R u113 Z2553 113),Z7190,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3661,(R Z7816 u64 64),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R Z7829 u64 64),(R u1 Z6 1)⟩,⟨(R (R Z962 u23 23) u27 27),Z5014,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u45 Z1898 45),Z6186,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2558 113),Z7200,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4080,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1190 87),(R Z5166 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2055 56),(R Z6530 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2844 56),(R Z7328 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4333,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,Z5459,Z1481,Z1481⟩,⟨(R u107 Z2237 107),(R Z6880 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3195 126),(R Z7433 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5737,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6995,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3456,(R Z7642 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1041 84),Z5046,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1964,(R Z6280 u16 16),Z1964,Z1964⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7242,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z247,(R (R Z4138 u78 78) u90 90),Z247,Z247⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨Z2077,Z6718,Z2077,Z2077⟩,⟨(R u113 Z2937 113),(R Z7351 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z500,(R Z4428 u90 90),Z500,Z500⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),Z5488,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u107 Z2269 107),(R Z6919 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3246,Z7477,Z3246,Z3246⟩⟩,⟨⟨(R Z696 u30 30),Z4692,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1776,Z5774,Z1776,Z1776⟩,⟨Z2482,Z7027,Z2482,Z2482⟩,⟨Z3501,Z7673,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R Z5094 u78 78),Z1099,Z1099⟩,⟨Z1987,Z6336,Z1987,Z1987⟩,⟨(R u113 Z2725 113),(R Z7286 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4185 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,Z5268,Z1316,Z1316⟩,⟨Z2176,(R Z6773 u16 16),Z2176,Z2176⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7378 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4465 u90 90),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u87 Z1607 87),(R Z5611 u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2311 45),Z6938,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩,⟨⟨Z776,Z4926,Z776,Z776⟩,⟨(R u107 Z1827 107),Z5827,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R Z7063 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3570,Z7721,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1132 94),(R Z5141 u78 78),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2026,Z6444,Z2026,Z2026⟩,⟨(R u56 Z2790 56),(R Z7305 u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u8 Z359 8),Z4228,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u91 (R Z1408 u83 83) 91),Z5298,(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R u43 Z2216 43),Z6827,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3121 45),(R (R Z7397 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z592,Z4556,Z592,Z592⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5708,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),Z6969,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,(R Z7596 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4980 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1869,(R Z6038 u16 16),Z1869,Z1869⟩,⟨(R u49 Z2526 49),(R Z7176 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,Z7764,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3682,(R Z7841 u64 64),(R u1 Z13 1)⟩,⟨(R u84 Z1029 84),Z5021,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1918 109),(R Z6230 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),Z7217,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4092,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 (R Z1197 u83 83) 87),(R Z5173 u78 78),(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z6568 u64 64),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2852 56),(R Z7333 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z465,Z4338,Z465,Z465⟩,⟨(R u94 Z1493 94),Z5466,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2241 107),Z6902,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z7439,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4628,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1742,Z5753,Z1742,Z1742⟩,⟨Z2435,(R Z7000 u64 64),Z2435,Z2435⟩,⟨Z3463,Z7648,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R Z1063 u23 23),(R Z5062 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1968,(R Z6288 u16 16),Z1968,Z1968⟩,⟨Z2681,Z7251,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z258 8),(R Z4149 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1276 u27 27),(R Z5238 u90 90),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6727,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u60 Z2950 60),(R Z7356 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4432 u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1582,Z5498,Z1582,Z1582⟩,⟨(R u107 Z2275 107),(R Z6924 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3262,(R Z7485 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z747 u16 16),(R Z4906 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,Z5790,Z1781,Z1781⟩,⟨(R u49 Z2490 49),(R Z7033 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,Z7680,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R Z5101 u78 78),Z1107,Z1107⟩,⟨Z1991,(R Z6348 u64 64),Z1991,Z1991⟩,⟨(R u56 Z2738 56),(R Z7292 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u8 Z304 8),Z4196,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1323,Z5272,Z1323,Z1323⟩,⟨Z2196,(R (R Z6778 u16 16) u64 64),Z2196,Z2196⟩,⟨(R u60 Z3056 60),(R Z7384 u16 16),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4516,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1611 91),(R Z5618 u90 90),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2315 109),(R Z6945 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7573,Z3335,Z3335⟩⟩,⟨⟨Z822,Z4931,Z822,Z822⟩,⟨Z1837,Z5846,Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z7071,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7730,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u94 Z1139 94),(R Z5148 u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2041,Z6454,Z2041,Z2041⟩,⟨Z2801,(R (R Z7310 u16 16) u83 83),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z369 8),Z4233,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 (R Z1412 u83 83) 91),(R Z5433 u90 90),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u43 Z2223 43),Z6842,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7415,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z604,Z4564,Z604,Z604⟩,⟨(R u94 Z1654 94),Z5712,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 Z2336 45),Z6975,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3399,Z7614,Z3399,Z3399⟩⟩,⟨⟨(R Z905 u20 20),(R Z4984 u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1877,Z6062,Z1877,Z1877⟩,⟨(R u49 Z2530 49),(R Z7182 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3641,Z7803,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z7850 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z1033 84),Z5028,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1931 109),(R Z6242 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),Z7228,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,(R Z5186 u78 78),Z1201,Z1201⟩,⟨(R u56 Z2063 56),Z6666,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7338 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z471,Z4344,Z471,Z471⟩,⟨(R u94 Z1499 94),Z5473,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6907,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3211,(R Z7443 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z660 109),Z4648,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,Z5760,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),Z7016,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,Z7662,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1068 u23 23),(R Z5066 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1973,Z6300,Z1973,Z1973⟩,⟨(R u49 Z2694 49),(R Z7256 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z267,(R Z4156 u78 78),Z267,Z267⟩,⟨(R u91 Z1292 91),(R Z5242 u90 90),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6752,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2966,(R Z7360 u16 16),Z2966,Z2966⟩⟩,⟨⟨(R u43 Z516 43),(R Z4440 u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1597 u23 23) u27 27),(R Z5600 u90 90),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u45 Z2299 45),(R Z6928 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3300,(R Z7497 u83 83),Z3300,Z3300⟩⟩,⟨⟨Z753,(R Z4912 u78 78),Z753,Z753⟩,⟨(R u43 Z1792 43),Z5801,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2496 49),(R Z7052 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3531,(R Z7686 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1119 u30 30),(R (R Z5119 u78 78) u90 90),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1995,Z6406,Z1995,Z1995⟩,⟨(R u126 Z2768 126),(R Z7296 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4204 u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1330 u30 30),Z5279,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2202,(R Z6800 u83 83),Z2202,Z2202⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7389 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z573,Z4524,Z573,Z573⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5626 u90 90),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2322 109),(R Z6955 u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4955,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z7126,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R Z7747 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3885,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1176 87),(R Z5152 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2047,Z6486,Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R (R Z7318 u16 16) u83 83),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4318 u90 90),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u60 Z1429 60),(R Z5437 u90 90),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2227 107),(R Z6862 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R Z7422 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z608,Z4570,Z608,Z608⟩,⟨(R u94 Z1664 94),Z5719,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6980,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3434,(R Z7629 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u84 Z921 84),Z5002,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1884,Z6082,Z1884,Z1884⟩,⟨(R u113 Z2550 113),(R Z7186 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3654,(R Z7811 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R Z1037 u83 83) 84),Z5035,(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨Z1950,(R Z6254 u16 16),Z1950,Z1950⟩,⟨(R Z2626 u83 83),Z7234,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4122 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5213,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u8 Z2067 8),Z6694,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u49 Z2902 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z477,Z4368,Z477,Z477⟩,⟨(R u94 Z1547 94),Z5480,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u43 Z2249 43),Z6915,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3236 u64 64),(R Z7452 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4673,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1771,Z5767,Z1771,Z1771⟩,⟨Z2478,Z7023,Z2478,Z2478⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,(R (R Z5089 u78 78) u90 90),Z1093,Z1093⟩,⟨Z1981,Z6308,Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z7280,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4166 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1309,Z5260,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6765 u16 16) u83 83),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,(R Z7374 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z530 43),(R Z4449 u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5607 u90 90),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2307 45),Z6933,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3319,(R Z7510 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z772,(R Z4916 u78 78),Z772,Z772⟩,⟨Z1807,Z5817,Z1807,Z1807⟩,⟨(R u49 Z2505 49),(R Z7056 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3559,Z7695,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R (R Z5126 u78 78) u90 90),Z1128,Z1128⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,⟨(R u126 Z2780 126),(R Z7301 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4218,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1390 91),Z5286,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2206,Z6814,Z2206,Z2206⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7393 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4534,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1625,(R Z5637 u90 90),Z1625,Z1625⟩,⟨(R u109 Z2326 109),Z6961,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,Z7590,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4959,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,Z6008,Z1862,Z1862⟩,⟨Z2522,(R Z7166 u64 64),Z2522,Z2522⟩,⟨Z3617,Z7755,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4056,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1183 87),(R Z5159 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2051,Z6510,Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R Z7322 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4326,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1445 91),Z5455,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2232 107),Z6871,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3185 126),Z7427,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z614,Z4588,Z614,Z614⟩,⟨Z1671,Z5726,Z1671,Z1671⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6990,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3451,Z7636,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5007,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1888,Z6118,Z1888,Z1888⟩,⟨(R u113 Z2554 113),Z7191,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3665,(R Z7817 u64 64),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38749 ok38749)
