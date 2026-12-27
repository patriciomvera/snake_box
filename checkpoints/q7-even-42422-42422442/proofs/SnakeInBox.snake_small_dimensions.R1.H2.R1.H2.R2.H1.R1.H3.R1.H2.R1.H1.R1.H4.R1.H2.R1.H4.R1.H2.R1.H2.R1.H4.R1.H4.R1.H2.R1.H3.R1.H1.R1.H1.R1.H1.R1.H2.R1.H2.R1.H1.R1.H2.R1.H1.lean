import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s13450 : Store4 := (node (node (node (node (node (lf 57349) (lf 8523358271) (lf 132507057856721) (lf 7822284270745919422504)) (node (lf 86871016292486) (lf 62127843434569) (lf 139104664527069) (lf 8855365006862502707272)) (node (lf 57727112241189) (lf 1728667) (lf 3424597) (lf 846770197829599244)) (node (lf 1450033) (lf 1908841) (lf 116560715481146) (lf 846773497975144484))) (node (node (lf 10000343173) (lf 12953575613) (lf 139104933028069) (lf 9372062976718496792620)) (node (lf 1237141) (lf 1744981) (lf 3252619) (lf 1044957718492545036)) (node (lf 11879653541) (lf 1843297) (lf 3195245) (lf 129751768203276)) (node (lf 131954281685160) (lf 7315742763) (lf 138554572243056) (lf 846773498377797674))) (node (node (lf 11208351879) (lf 1646665) (lf 17114783987) (lf 138552693194836)) (node (lf 12550627467) (lf 1777815) (lf 3227941) (lf 1728700)) (node (lf 128655344107691) (lf 1990891) (lf 3441021) (lf 1098981673104474132)) (node (lf 1581225) (lf 139104127590573) (lf 136350046027806) (lf 8707746005082144538672))) (node (node (lf 11476770955) (lf 7315431437) (lf 8389615731) (lf 9150539925943575281722)) (node (lf 10773348923201055662084) (lf 16711950553) (lf 3522869) (lf 107761266884616)) (node (lf 97318390292621) (lf 16443547845) (lf 102265856147496) (lf 11409817642)) (node (lf 9224218816401005428890) (lf 62129856946281) (lf 9150593953745941037086) (lf 13154877508)))) (node (node (node (lf 1138821) (lf 69823216705567) (lf 1085497268139327664) (lf 8855364989270316662824)) (node (lf 12013707411) (lf 7584096337) (lf 1139548161054703804) (lf 9372063005305799114848)) (node (lf 26940786647049) (lf 9224371956932425629850) (lf 3318163) (lf 846773496364531724)) (node (lf 11216124835161333661736) (lf 66527500509225) (lf 138550948364346) (lf 97867541135396))) (node (node (lf 11074117765) (lf 12953559217) (lf 1135043461982863588) (lf 136351925076026)) (node (lf 1319049) (lf 9003002018649834406084) (lf 3162383) (lf 1004393987374891044)) (node (lf 128104447385737) (lf 123709622460577) (lf 3482023) (lf 10738630676)) (node (lf 16241868979) (lf 16040943787) (lf 139654889193596) (lf 8707664936990316838954))) (node (node (lf 1188972292462395396) (lf 128106595147973) (lf 1693419988264583272) (lf 138553498501216)) (node (lf 10551960982613777399830) (lf 9076798002143725928598) (lf 3227943) (lf 76974940848136)) (node (lf 1417261) (lf 7047258181) (lf 3383707) (lf 129752305074196)) (node (lf 34638576115755) (lf 1957999) (lf 7822257243650597011486) (lf 129754184122416))) (node (node (lf 11476885643) (lf 131405666967695) (lf 16980599027) (lf 9371954898024021098554)) (node (lf 1026915284316102788) (lf 2040025) (lf 3359035) (lf 6493920523659648335884)) (node (lf 103915460059277) (lf 7449944167) (lf 1409068) (lf 855781796473192498)) (node (lf 139100906021037) (lf 62129722695761) (lf 94569274638376) (lf 15973449838)))) (node (node (node (lf 1204363) (lf 140200686117023) (lf 9224480056519836713138) (lf 9150593959243499175976)) (node (lf 14295408787) (lf 132506252353737) (lf 2089087) (lf 1004393985495842824)) (node (lf 97318121824421) (lf 794719) (lf 3490145) (lf 846774595876175884)) (node (lf 11216124835161333661736) (lf 136905372803301) (lf 123158187999296) (lf 129753378816036))) (node (node (lf 13221798021) (lf 1613893) (lf 1135043461982748884) (lf 131954281152576)) (node (lf 1269787) (lf 9003002017000365523092) (lf 3440925) (lf 14966620196)) (node (lf 15637749897) (lf 1013431976446263456) (lf 3424633) (lf 6494019607249497178132)) (node (lf 3422855189) (lf 7584194605) (lf 8264898036627138740254) (lf 8707746001783609655338))) (node (node (lf 13490004103) (lf 128107668906181) (lf 1693419988130267224) (lf 139654620758136)) (node (lf 8191210140627843072142) (lf 6510288969) (lf 3195179) (lf 6493992579054663139336)) (node (lf 24741897609229) (lf 6778560549) (lf 92369580261406) (lf 103365100175396)) (node (lf 103916399648939) (lf 140203907735783) (lf 9150449838557864919070) (lf 1062952878098710578))) (node (node (lf 9463480452) (lf 8191291231262545068174) (lf 17114816747) (lf 9372062984415078187066)) (node (lf 11275657350) (lf 1827037) (lf 3375425) (lf 738678309214519308)) (node (lf 97318390243469) (lf 16577798375) (lf 1572928) (lf 1098982773421408318)) (node (lf 1135012671898730668) (lf 13577312605488510992432) (lf 131952670539816) (lf 134153572876356)))) (node (node (node (lf 4630585349) (lf 1144019871287689374) (lf 8389566549) (lf 105564659515436)) (node (lf 1237139) (lf 696403) (lf 1148555360443547838) (lf 1004393985764278284)) (node (lf 97318121824393) (lf 1843423) (lf 3178857) (lf 12617613324)) (node (lf 132504104607913) (lf 9150634525732254580904) (lf 139650862661696) (lf 97867675353126))) (node (node (lf 2617368583) (lf 13893181639) (lf 1040503) (lf 123158724870216)) (node (lf 10671579283) (lf 1777875) (lf 3408159) (lf 14966718512)) (node (lf 1342130966025822218) (lf 1925349) (lf 3187075) (lf 96766955749396)) (node (lf 169332575715348) (lf 139104127639725) (lf 109961766567966) (lf 8707664940288851722288))) (node (node (lf 2885787659) (lf 8560262142083443769480) (lf 16712016089) (lf 8265042167208377647162)) (node (lf 123708011454623) (lf 14564368585) (lf 3211569) (lf 8560081958509419560968)) (node (lf 59926672416805) (lf 15638241445) (lf 131951999451166) (lf 103365234393126)) (node (lf 7010609527555859234970) (lf 1080995317913796814) (lf 8265096195010743402526) (lf 127555295051826))) (node (node (lf 11543879812) (lf 5436465225) (lf 208915598884980) (lf 8855446067257749012544)) (node (lf 15436406918) (lf 1810587) (lf 3522881) (lf 10738565132)) (node (lf 8707709976289488486564) (lf 16040911047) (lf 2031736) (lf 6494001601647080685604)) (node (lf 4362592315) (lf 132507192107185) (lf 7822257249148155150376) (lf 134156257230956))))) (node (node (node (node (lf 90117) (lf 69823350956063) (lf 132507057856689) (lf 8265006128515753967656)) (node (lf 113259295359110) (lf 62128917192783) (lf 139104664527037) (lf 8855446071655795523656)) (node (lf 26940786663433) (lf 2056395) (lf 3490133) (lf 7231889365801174908940)) (node (lf 62125695672361) (lf 66528037642313) (lf 123157785346106) (lf 8560081973902582349860))) (node (node (lf 11074084997) (lf 106115691421873) (lf 139104933028053) (lf 105565599039546)) (node (lf 1319063) (lf 64327135043605) (lf 3178761) (lf 14966423564)) (node (lf 97318121808009) (lf 1585320401457315920) (lf 3162479) (lf 134149814779916)) (node (lf 1466419) (lf 7449960491) (lf 139654083887216) (lf 7231916403891613597738))) (node (node (lf 13355835527) (lf 44535120437257) (lf 17114783975) (lf 139652204838996)) (node (lf 19059130388) (lf 1728711) (lf 3309861) (lf 1827004)) (node (lf 128654404575370) (lf 133056612319460) (lf 3506557) (lf 12617678868)) (node (lf 16711688361) (lf 1135039063399416036) (lf 138549069316126) (lf 114361021104176))) (node (node (lf 13624254603) (lf 1495254455284219972) (lf 8389615675) (lf 8855446063959214129210)) (node (lf 125905692565637) (lf 1843417) (lf 3359031) (lf 129751499767816)) (node (lf 103915460059301) (lf 16443547813) (lf 105564391079976) (lf 1062946279820984368)) (node (lf 9224227823600260169882) (lf 62129856946225) (lf 9150666011339979096094) (lf 13960183888)))) (node (node (node (lf 1204357) (lf 8523341855) (lf 16443662515) (lf 8265096200508301541416)) (node (lf 12013723795) (lf 62128917192777) (lf 1139548161054572732) (lf 9372063014101892137072)) (node (lf 57727649128485) (lf 15101305045) (lf 3375457) (lf 7231916387398939181068)) (node (lf 1369155862660481064) (lf 108807751488355205487820840) (lf 139650460008506) (lf 1062952877159186468))) (node (node (lf 13221601413) (lf 12953559201) (lf 1135043461982863572) (lf 138550948364346)) (node (lf 1777825) (lf 8117540287063797563540) (lf 3293455) (lf 1004399484933111844)) (node (lf 11879653513) (lf 1013431976714764496) (lf 3252619) (lf 846766899831537684)) (node (lf 16241811602) (lf 16846250155) (lf 92369580261406) (lf 97867943788586))) (node (node (lf 9740205152082650513412) (lf 114912455614601) (lf 1693419988264583256) (lf 139653010145376)) (node (lf 8191075032088930599054) (lf 1777753) (lf 3309863) (lf 81372987424776)) (node (lf 26941055131685) (lf 7047258149) (lf 3408255) (lf 134150351650836)) (node (lf 11585104751532957909018) (lf 69826572574799) (lf 9297996769550045495326) (lf 134152230699056))) (node (node (lf 13624500363) (lf 113813078204559) (lf 16980599019) (lf 9298239979323086733370)) (node (lf 125355601207428) (lf 1007691) (lf 3391803) (lf 846758103201513484)) (node (lf 130304812884139) (lf 7047274535) (lf 102266124582956) (lf 11946688562)) (node (lf 139101174472877) (lf 62129722695729) (lf 9150359772062875484200) (lf 16376103028)))) (node (node (node (lf 80273610948740) (lf 140200551866527) (lf 2007157) (lf 9298167911833444024360)) (node (lf 14295408773) (lf 123159329751240) (lf 14093884496544902398014) (lf 1004399483054063624)) (node (lf 11342766245) (lf 778319) (lf 3514795) (lf 8707664920497642422284)) (node (lf 106114751766697) (lf 136905372803273) (lf 131954281152576) (lf 134151425392676))) (node (node (lf 1105927) (lf 125908377182341) (lf 2023543) (lf 136352327729216)) (node (lf 253979) (lf 974937) (lf 3490077) (lf 1004399485067329574)) (node (lf 8560081976655523119240) (lf 876647) (lf 3449251) (lf 8707628896098669903892)) (node (lf 7852154917) (lf 110016824881924623630630956) (lf 9150341752166807830558) (lf 9003074050948594499626))) (node (node (lf 13490266249) (lf 128106595131529) (lf 16712130805) (lf 139654889193596)) (node (lf 8191210140077751713934) (lf 8120967257) (lf 3244331) (lf 8560027915313891016712)) (node (lf 59926403964965) (lf 15906709733) (lf 1294366) (lf 855774099891798052)) (node (lf 103916399583387) (lf 132507192058063) (lf 9298023791147809767454) (lf 1098981675117740082))) (node (node (lf 94567463469188) (lf 8781650092566125297806) (lf 17114816699) (lf 9372080998813587701818)) (node (lf 15436415143) (lf 1810643) (lf 3408193) (lf 765699906978791436)) (node (lf 103915460010125) (lf 15638257863) (lf 1736788) (lf 12751994942)) (node (lf 138551150198956) (lf 13577312605488242360368) (lf 136350717116456) (lf 127557308317776)))) (node (node (node (lf 2483134469) (lf 1581121) (lf 139104933028083) (lf 8855337969871575646252)) (node (lf 1302679) (lf 1745107) (lf 1148555359906676926) (lf 950367282910494732)) (node (lf 128104984289447) (lf 1827023) (lf 3228009) (lf 107761535320076)) (node (lf 105564995944616) (lf 9150666052579047833768) (lf 136353669906516) (lf 12617826342))) (node (node (lf 9597689991) (lf 13490512007) (lf 16712130803) (lf 123159530176596)) (node (lf 10671579275) (lf 1827033) (lf 3490079) (lf 14161428530)) (node (lf 102815948431499) (lf 1990885) (lf 3219847) (lf 846774596413046804)) (node (lf 169332575600660) (lf 139104396091621) (lf 116558836432926) (lf 97868346441776))) (node (node (lf 2885804043) (lf 647243) (lf 1121531563521933528) (lf 8855337977568157040698)) (node (lf 15101075617) (lf 16711885013) (lf 3244337) (lf 8707655911099364409352)) (node (lf 59926672416781) (lf 16443613413) (lf 138549069316126) (lf 11141382182)) (node (lf 9224227824150620029098) (lf 1144046262788374734) (lf 8855392005370522796062) (lf 129754318340146))) (node (node (lf 1216014781350232070) (lf 6510223439) (lf 208915598884972) (lf 9371954901322555981888)) (node (lf 1384489) (lf 2056415) (lf 3547567) (lf 846766899294666764)) (node (lf 8707709976289488486540) (lf 16040911015) (lf 2064508) (lf 8560036937906308562980)) (node (lf 35738356244511) (lf 132507192074449) (lf 8264979106917989695528) (lf 35738356244511))))) (node (node (node (node (lf 90119) (lf 4228341791) (lf 1085498367919587504) (lf 9371810772940340330536)) (node (lf 113260302033034) (lf 6510223433) (lf 139104664395965) (lf 8855446074954330406990)) (node (lf 57727649128487) (lf 1663131) (lf 3539285) (lf 9002776796880513089548)) (node (lf 62126769446953) (lf 66528037642281) (lf 131953878499386) (lf 96768029491236))) (node (node (lf 13221568645) (lf 12953575601) (lf 136905641205973) (lf 116560715481146)) (node (lf 1237129) (lf 12544308436063486623764) (lf 3227913) (lf 14161182740)) (node (lf 11342749833) (lf 193520556818520) (lf 3342703) (lf 12617629710)) (node (lf 483379) (lf 16040960235) (lf 138555109113976) (lf 9002803834970951778346))) (node (node (lf 11208417415) (lf 57729259970569) (lf 1144050661371822310) (lf 131956428636256)) (node (lf 19059130380) (lf 2023623) (lf 3326245) (lf 15839518828)) (node (lf 1053944578930204810) (lf 1876069) (lf 3539325) (lf 104463537258516)) (node (lf 2040001) (lf 1080994218402152620) (lf 139648580960286) (lf 8707908134668730171440))) (node (node (lf 11476787339) (lf 1695823) (lf 8523833403) (lf 9150593969139103825978)) (node (lf 94569275629700) (lf 16711885001) (lf 3424567) (lf 134149546344456)) (node (lf 95119232770189) (lf 15369543845) (lf 123156577386536) (lf 11812470832)) (node (lf 106115557187757) (lf 62129856913457) (lf 9298239963929923944478) (lf 15570796648)))) (node (node (node (lf 1138823) (lf 106115691405471) (lf 16577880243) (lf 9150539916047970631720)) (node (lf 1220629) (lf 123709085573321) (lf 1139548160517701820) (lf 9372081032898448162936)) (node (lf 57727112224777) (lf 16980386013) (lf 3408225) (lf 9002803818478277361676)) (node (lf 1369155863667154988) (lf 108807456308923179341512744) (lf 109964048269376) (lf 1098981674178215972))) (node (node (lf 11074183301) (lf 12953460897) (lf 1117027414004498644) (lf 116561118134336)) (node (lf 1777801) (lf 9003002018649834406036) (lf 3375389) (lf 1044957720103157796)) (node (lf 15637815465) (lf 1013431976714764448) (lf 3375481) (lf 90169885884436)) (node (lf 133053390676114) (lf 15772246187) (lf 6862945487022662680606) (lf 1062952877561839658))) (node (node (lf 1188989886728839174) (lf 128107132035269) (lf 13872496543863466164312) (lf 138554572243056)) (node (lf 8191210140627843104918) (lf 6510288981) (lf 3326247) (lf 10738532360)) (node (lf 26941055131661) (lf 7315693637) (lf 3441023) (lf 765702107344224292)) (node (lf 105016045559987) (lf 13503521126143666995278) (lf 9371783745845017919518) (lf 855787295239290930))) (node (node (lf 368653) (lf 131405532684431) (lf 16980598971) (lf 9372026955618059157562)) (node (lf 125355869642884) (lf 1007643) (lf 3506491) (lf 8707529812508821061644)) (node (lf 130303739125901) (lf 7449927719) (lf 131952938975276) (lf 134153036365940)) (node (lf 105565801365676) (lf 62129722499121) (lf 105564391079976) (lf 134153170223166)))) (node (node (node (lf 872488965) (lf 105565935583390) (lf 8389599349) (lf 9298275998224501112872)) (node (lf 116558232961156) (lf 131956429430990) (lf 14093884494345342271550) (lf 1044957718224109576)) (node (lf 92919941079177) (lf 1040479) (lf 3539297) (lf 97865930522636)) (node (lf 132503030833321) (lf 9150666052579048063144) (lf 136352327729216) (lf 8560081975002093977638))) (node (node (lf 1006706695) (lf 125357748953220) (lf 8523817079) (lf 138551351017536)) (node (lf 483355) (lf 729111) (lf 3522845) (lf 1044957720908464176)) (node (lf 1342104577746755594) (lf 1594336947366314084) (lf 3473785) (lf 93468420816916)) (node (lf 7852154901) (lf 139104396091627) (lf 102265185058846) (lf 129753781469226))) (node (node (lf 900812293645844612) (lf 128107132035209) (lf 16712130793) (lf 8265006138411358617658)) (node (lf 12953329823) (lf 8120901705) (lf 3326251) (lf 6494001586253917896712)) (node (lf 59926403964941) (lf 16443580645) (lf 102265185058846) (lf 1062939682751217700)) (node (lf 138001394393259) (lf 140203907735759) (lf 9371810767442782191646) (lf 12617924658))) (node (node (lf 11543879818) (lf 8781650092566125265038) (lf 16846250171) (lf 9150539929242110165056)) (node (lf 126455112851590) (lf 1810635) (lf 3473729) (lf 792721504743063564)) (node (lf 130303739076749) (lf 15638257831) (lf 1835104) (lf 15839002732)) (node (lf 138551351550124) (lf 132507192107241) (lf 138549740404776) (lf 129757942218856)))) (node (node (node (lf 4630814725) (lf 175926223028272) (lf 136905641320661) (lf 9150485875051465343020)) (node (lf 1237127) (lf 1990867) (lf 1148553160883421374) (lf 1004410478438940684)) (node (lf 15637749927) (lf 2089183) (lf 3309929) (lf 127552744914956)) (node (lf 1080969475564863656) (lf 9150666052578913616040) (lf 131956428636256) (lf 129753513033766))) (node (node (lf 11208302727) (lf 13893165191) (lf 17114800375) (lf 131955623329876)) (node (lf 12550660251) (lf 1777863) (lf 3178789) (lf 14966734898)) (node (lf 129205167038635) (lf 1925351) (lf 3391869) (lf 97866467393556)) (node (lf 4228276263) (lf 132507057823917) (lf 123155906297886) (lf 1062952877964492848))) (node (node (lf 9597722763) (lf 7315529797) (lf 2056315) (lf 8265069188806141919290)) (node (lf 123158188531870) (lf 1777877) (lf 3309873) (lf 96766150443016)) (node (lf 59926403915789) (lf 15906676933) (lf 139648580960286) (lf 792727003643379754)) (node (lf 9224227824150620029082) (lf 1144046262788341966) (lf 9298113863140357341214) (lf 134152364916786))) (node (node (lf 113810124955787) (lf 7583965263) (lf 208915598835820) (lf 9298276011418640646208)) (node (lf 26940786663461) (lf 1826971) (lf 3391821) (lf 90169349013516)) (node (lf 8707709974640019669132) (lf 16577781927) (lf 2080894) (lf 846770199440212004)) (node (lf 69823350956091) (lf 132507192074417) (lf 9150422822457658785832) (lf 69823350956091))))) (node (node (node (node (lf 1106053) (lf 8523341883) (lf 1085498367919390896) (lf 8855337967672552390696)) (node (lf 113260302033030) (lf 7583965257) (lf 1139548161054703836) (lf 9298167936022699835476)) (node (lf 57727112241161) (lf 2056347) (lf 3359067) (lf 93467883945996)) (node (lf 1369129474381414440) (lf 62129453998121) (lf 136351925076026) (lf 846774597486788644))) (node (node (lf 10000375941) (lf 12953575585) (lf 139104664461525) (lf 123157785346106)) (node (lf 1319061) (lf 134705007206549) (lf 3293449) (lf 14966489108)) (node (lf 15637749925) (lf 193520556818512) (lf 3457393) (lf 103364831641620)) (node (lf 12483715218) (lf 15906726059) (lf 139654620758136) (lf 96768432144426))) (node (node (lf 13356032135) (lf 57729796874249) (lf 2039929) (lf 136354475212896)) (node (lf 19059081228) (lf 2023575) (lf 3162407) (lf 16376291444)) (node (lf 128655344099466) (lf 7315726437) (lf 3359103) (lf 107762072190996)) (node (lf 2039977) (lf 1135037413930598572) (lf 7084387480700872769566) (lf 9003074054247129382960))) (node (node (lf 13624270987) (lf 61028331806735) (lf 17114833147) (lf 9298167921729048674362)) (node (lf 125355869667493) (lf 1777865) (lf 3506487) (lf 6272559594774731063308)) (node (lf 130303739125925) (lf 1892455) (lf 131952670539816) (lf 103366039699506)) (node (lf 139101174472891) (lf 62129856716849) (lf 9372026940224896368670) (lf 15839232108)))) (node (node (node (lf 1204359) (lf 140200686117051) (lf 16846315699) (lf 8855446054063609479208)) (node (lf 696341) (lf 132506252353743) (lf 1139544861982818492) (lf 1004392885984198664)) (node (lf 57727649128457) (lf 16980353237) (lf 3440993) (lf 96766418878476)) (node (lf 1369155863667154984) (lf 136905372803303) (lf 113262583201856) (lf 12617809956))) (node (node (lf 13221666949) (lf 869299194305052832) (lf 1135041812513980628) (lf 123158187999296)) (node (lf 972865490509791368) (lf 9002984002601856041108) (lf 3391773) (lf 14161313828)) (node (lf 128104984289417) (lf 1013431976714698912) (lf 3408249) (lf 91269397528596)) (node (lf 133053390676114) (lf 8389533805) (lf 7084306415907579953182) (lf 12617859114))) (node (node (lf 1188989886728839172) (lf 114912455598217) (lf 1693419988264484952) (lf 138555109113976)) (node (lf 8191210140627843104910) (lf 8120901717) (lf 3162411) (lf 6125057697579801018376)) (node (lf 59926672416811) (lf 7315693605) (lf 3506559) (lf 792723705108496420)) (node (lf 105016045559979) (lf 140203907735787) (lf 7822284265248361283614) (lf 882808893003563058))) (node (node (lf 94567463469188) (lf 8781650092566125297862) (lf 17114816755) (lf 9298276008120105762874)) (node (lf 1324114368224616454) (lf 12765696389844098957338) (lf 3350935) (lf 81373255860236)) (node (lf 103915728511141) (lf 16040927463) (lf 1523770) (lf 1540256)) (node (lf 138551351550138) (lf 62129454063665) (lf 123156577386536) (lf 129755526299716)))) (node (node (node (lf 2483101701) (lf 139650863194298) (lf 8121131093) (lf 102266124582956)) (node (lf 253975) (lf 131956429430984) (lf 1148555360443678942) (lf 950350790235832332)) (node (lf 128104447402149) (lf 778271) (lf 3228003) (lf 1098981672567603212)) (node (lf 132504104607917) (lf 8855486620552901755048) (lf 138551351017536) (lf 8707655927592038826022))) (node (node (lf 2617319431) (lf 125358554259588) (lf 991351) (lf 139650862661696)) (node (lf 3959676955) (lf 974871) (lf 3359007) (lf 14161412144)) (node (lf 1342130966965354539) (lf 1892581) (lf 3506553) (lf 8707655917696434176020)) (node (lf 7852040213) (lf 132507057873069) (lf 105563719991326) (lf 134151828045866))) (node (node (lf 1006739467) (lf 8560262138234951729288) (lf 16712114409) (lf 7600959380553625829434)) (node (lf 15100813471) (lf 15101272277) (lf 3178801) (lf 8560036922513145774088)) (node (lf 26941055082509) (lf 15638241477) (lf 105563719991326) (lf 11007164452)) (node (lf 105015911276715) (lf 1144046262788374758) (lf 7822347315643144585246) (lf 104465550524466))) (node (node (lf 94567463469188) (lf 1712209) (lf 2072701) (lf 9298113881832055013440)) (node (lf 126455112851590) (lf 2056413) (lf 3506497) (lf 1062937482385784844)) (node (lf 6936768500368374268044) (lf 16577847527) (lf 1966192) (lf 16375873652)) (node (lf 1564735) (lf 132507192107217) (lf 139649252048936) (lf 134155988795496)))) (node (node (node (lf 9463472261) (lf 21475369022) (lf 139104664576213) (lf 9150666019036560490540)) (node (lf 10671546515) (lf 1728659) (lf 9408965512754617893054) (lf 1044951121422778380)) (node (lf 128104447402121) (lf 1826975) (lf 3342697) (lf 9003074034455920082956)) (node (lf 131953275011240) (lf 7449976939) (lf 139653010145376) (lf 134151559610406))) (node (node (lf 10134610055) (lf 1035941177416278150) (lf 16712130791) (lf 136353669906516)) (node (lf 12550627475) (lf 2023641) (lf 3195173) (lf 1540179)) (node (lf 102266125508746) (lf 1990887) (lf 3416479) (lf 1062952876085444628)) (node (lf 1396180759832051734) (lf 139104396091565) (lf 131951999451166) (lf 12617908272))) (node (node (lf 10403029131) (lf 7315529741) (lf 8523849851) (lf 8855364999165921312826)) (node (lf 3020234789) (lf 15101272265) (lf 3506485) (lf 12617580552)) (node (lf 97318390292645) (lf 15906676901) (lf 1376296) (lf 1062942981286101034)) (node (lf 9224227824150619963546) (lf 1974385) (lf 9371900839435329765406) (lf 12752224318))) (node (node (lf 113810124955783) (lf 53331750412361) (lf 139105067245757) (lf 8265069196502723313736)) (node (lf 22542605918217) (lf 2056403) (lf 3391829) (lf 91268860657676)) (node (lf 8707709976289488437388) (lf 15503777959) (lf 105565599039546) (lf 93469494558756)) (node (lf 4362592287) (lf 132507191877809) (lf 9297996775047603634216) (lf 4362592287))))))
set_option maxRecDepth 524288 in
private def p13450 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9415544fb811a0aba251c30b06550d461a884a286230c44443449382061b4a152c1070bd50a6614c82a4864f0c441934315862a124a270c4fb09c1129629584a4897f14ec25f451f8a6614c227ec53f09f90bbe2a482ee89d3152427444ef89de1492284c4ef0a3d12ae28484aa894f142425345078a72148a254c53909510bbe28382ee862f025c064c31701910c8e18883228117102c04581aa9193026c0664495862a125242ec31d10b90cbe18c832e865b0c64196432b86320caa158c29b05610aae14d82aa855f0a6c1574271863609c2198c319066109ce18d827284df0c6c1374275863609d224fc31d093d125e18e849689370c7424d40d1863e0342065c31f0195033618f80cc819f0c7c0674499863a126224ec31d0939231e23388a081a70c7c06948c585ca230e1c9845a91830cfc1ca43b5876a223a280c4190a0122fe20c84b0901302cc40445018532140245ec359072d140623c808f0a012246448844c864b0c4419248bb886e112a231c46310c5131e18c80d7098d22e621a845f082a14f423c44b589f612d22a3c44f0a5a152418a8547092522de18c885c916b14dc22748b388ca0c541038439092522c62328207070522be1d2888e8c370e141c4861a91130b6c44444b1811e12c2456c08f018522ae0da80c291530764060881e855b0a6c18782ac8fff0c5c10587fe8a27029c39c45038a26140a453c30d114b0c6406b82e30659104622d841110c1228e17680c291130a6c444489f85320b3c0478417054914a6188889e8a4f14a4293443f887e0e3c22d48a1863a10f424c48898846222244fc877110d14f6225852f8a5e14f244ec891089521be18a886e9137107c1a1485b85a6200420b885a8a87023c20b84b08a5f14fc29744b38966144c2a1489988c6225e20a8478911b0c74446489585ee0be40ee489384d20212448c4ff0a5d218e18882d310c513ae29f84ea89c71524271488f8882110c1a142b785da0ada156c2dd05590a4618c829105be0caa27cc4fb09f12236233849890130c5c1058808911710542254805886e2012443c2d30649203e0fc821e8707069440742d585aa0e0c227487383ce21ca235c3b508d6121a106c31f0419202622f88870ffd0836106880891130c3c156484585362112272c53309c910ee21f843b0685221e2a782b690db117c436487388da122a436c20110da21ca442c1b30ead21e618e8211019a0c1c24c44b790f212da441c47108de0d0a208c29d08de1042440c29b05590aa614d82a88a23144c288484b874a0fd442540898112069a43ec0b5018521861c8886081ef0dbc1a980f6884306943ea441b887a0c7420d842108ce21f2258c299096121fe23184788f9b06943e6487d892e21ee1e783d1068521e62a4850a90e30c644384877843e144428984f690eb15242a34873862a10e41008492856f0c5421c820b0925080e10182b690e30b6c185832c90df124c436c5470a9213c410f44b9816e118c18b8097034a08140e584eb0a7e12e40644869887221a2432c31910c921ae11c82588a8314fc29e45018a821404152481588f2205440045018a66140240bc299059a0a9440b880090d30c5422f8857092614f429f854a856f0c5422f88570a7a14fc25c854b01920adc249486788e610f418e820f09312196170885c89630a9428085330962030a431c479064a205640a853c90c310f418e838f068611c41e7849690bf106c21083428977144c25d44af8a7e12ba42ec30d0659216e22585378a22144c29b485983fe200c10f84b70a9213c242bc45f08f1215605988030186214e25b85490959131e04d880889470074070437f8096131c29c84a286fb0dfc1be82c8808f0dfc0234851804e01da427c06100dd21361a9839490970d4c1e2407980d20c2203ac075001201e2411c37b0752208c07c4849874e0502194c36108510af615e82bf0651211e02d8138908b0c2c156484380ca050a420c007010120fe20581aa907b120c0fa482f897e20bc0c4483b85b20b2207bc3f5072d011e02380f68a3714ac28d40bf818202fc009483989a6128440e483786820f5a41ac4c70a72135c0c3448f9052063a244c48905ee123a419c36f072d14861b7839487670ecc0c4882f0a4105ce014817301c920c602080f4905f14ec26c482d8a72131a264c03106ca03aa250c4a1099109b6021826d06f208fa415c1891053131c29c84d689a314ec2684827874e050a412c03106ca08d2267c539099d208e0068142904300c41b280e8898314ac2604517875a01ac0a241ad8112102c0e881ac866b128428b8334903f0ea40a1481d807203ba40dc549096d021e1ae8486810b021400680868c3b166c20c85a48bd700dc1cec36b01dd0e1e2f583870c390ca618c8329092e0c0c137439b873a0cdc1cd46d3820a03f436948138636204a128c06102c201ba124c25104920b2240cc3a907b1205e28684ff8a7e13fa40ac53f0a19204e11c8274902307140e085b287bb0ea40a343db87ba0cf41ed454f8976144c2a7480f816a072a406c3ad0611076e0e98069028907660ed830703b1202e1b483a30799200e18b80b310050ee61dc83c10685202605e80cc900f07e4402c1a5037d06e60d281b8900707fc3ff480186220b3419247ff812e0322031c05f00c60c223fec339005a03b23fdc0890355) (ReplayFast.packedGroup 6 0x223416282bf03b202a412b436188ce031c19c81c1045e223422182c5058e0afc24d88c706b60d8424688d705ea0be42fc80a904ae0f041ec829704e207640bc817f00c2210403841d9818e223422084670936231c03a83f9070e076430b8700884f237443d88b08377110447184270911057e04380c7111a110c22084670936057c03a83b902f212341d4806105f2051c0ee81ab001601c20afc15f033f0c3c282415f818e021c0af888d08861104233849b0a0a067c0dd848887830f541498408833f0e941dc819e8377231c240842d02fe0ce40cfc3f90fb1021e2fd80c7111a110c22082bf08ce1bac46e8087078206ec0cf83b9032612241b083630fca031c244841308ce123418682f9111a110421988c70c3607743fd856b0aee0e142cd81010e5a023c31f459b8b36023c397456b8ace15ac047873f0e8e0984377456b8c1a15ac305461b818e057c37d43f9835606a400881430ffd0e1e2f4861b070e187a0cfc6eb0782067c0ddc467111a031c19c815f0882126c1fc8197091a12241b081bb0ffe10343e8871104c21f3a1e0c4670dd6031c0af83c1091a01d40b087ff0df710343ea43c1878201d20cfc1c1033d06ee47581ba8dd7031c446844108ce126c463888f074a1234244830f085917ee4468443038203ca2b5c2d30512237a0e4c3f5109906ee0ec861683470d7c074415f818e068c2828895037607240af81970ad5057e282830f0392057c06381a3112a06ec4468441118e15ac1df817911c612222b5c1a50ad507260e081c9018e1f7a0e4c5fb018e057c0e487ae8bf7031c0d18505112a0c34187888d08661bec2fd86ea8df7031c0d18505112a231c2c346eb918e223422180c711621f922fcc0d50199057e06381a30a0a2254186830f111a110c220843308ce126c463815f03821bac45886fb0bf21f9237dc1a50b0917e648981a50bf11bae30b83dd077e0184244887b06c605fa0afc0c70346141444a830f08ce126c30b815f07ba00240088095045a1c9a0ddc1bb0a09160606d88b6837705240638075037608bc0e080a700da1bac0d881b50df61c5c270c36301cd06ee0a481a5061a0c3c45781a309c2031c446844308660704233849b118e24241fc8489082616042b080df0375242645887e50bf716142fcc3850bf6216c2fc48b191ba0e52457c1a30292138448a48a980520392282c0c7111a0afc233849b118e22c42468087115d13860638467093622a40ee4427874a0d7c44740c78456031a043c30f084e021c15441bb913e023c28284e103751d2e0d9874a910b1e1437e815b0f2114de0e487608a2f145c1d481db0611113e29b844e8c2f0ea40a040c7818e24240d2888d057e22dc0f38626818f221448b89090c2e223416981eb045224343b283250eae14340d88157018d221648b82d3121222342198773064a06f4287875b0a3e044c442844a8c2f079c0f589190c2d1de608387789233069448448b585a60e1445a8324922f079c4848915918e244e0d286289223048c072490f80220252486c2c7057e0394011802d015d242e15480949213079c206876a8533105c14c490786be039a013c027012922761bd889c86e30dc42224905861e0eec213848692070174038490180c201c247fc29311fb1024134840491f708843b748f9805a00c415540f981f2110c1bd849e8a9b0b4c2a6832483b307640ee80c1028523de16b830b065910360d4840f081a12623ffc2f705f2077a24ac20b092a1ffa47ac02700560aaa479c88f0939238601488e091e30cec0d448ef871a142426248ed817a033a3a8c34108591c9e39381b10ea1027e05c809f0199205e20c881691d706ac00881428373105c44f808f03711476253851c91d309a414a40c7895e031a29fc2cf0a7d150e1df848c89cf0b3c2a144df89be139c05b48d7861a22c644684670882122c46b848c912322c4275854b11651b4e369832d100b0afc16088788da70be417b82110da61c26108849885330b3c448829889bf025c26f44e78976139a231c41508c5137e10288048373137c0dc453d882a14f2380c8e90e021c243d047018296055c380470982a21c22474c78111d21df23d6c14b02b21eb23dec1530f7923a60a686fa91cf0d8c07648e5840e082c2da437386e60dc416448e386c610b246ec35511b923861af817501d9237e22585378a6e0c8a46cc0090285226602d8134865f0a3c197416d82da209a281c06111b1137e28184de8a7b14f444c44d189a21362400c8010a1a12bc06148dd86a612222a7c0610285153629d850a892b153c24a44e5875a01ac0a142b789ce139425d854d056d236e01480ec91b30ce40a148d786b610b246ac3a50685234e23981dc846b0d7411a407d817601f406547ff81661ffa468c0b30191233e11f82c8919b0b3c45f48cb88e6127a23cc4af0a8211e2061c0b301850ed6288832685df0eec1da425b84b60bba44ec04101f1221e2338317887a125a18ac439062902de10280b7062d21d61d283c4903f00ac11a46d3858e03322f5c2130a9311cc24c453f913e105c44e453b903621d415bc2b70ffd128e16b84a28a73104c4404533817a034a22fc065103d0c5622f831488f3228c23c443186c208d2215c431067610aa298c82f01c114ae1bd80f88a4b0d5c11a452380620d961b280ec804b119c24b40218042)) (q (ReplayFast.packedGroup 6 0x20a2a1c1eb0a8514ce06e809b0a65104621e84108f4302f4184478d887a17aa3c5c30f061112ce25988568f0f108c16b4781903623421edc26907b50ade1b182b68efb20b4267881d0666211a3a0c0ef0bf60e2a24fc0f30d52127a33ec3bf06450b5e47b80a705ad19de14f87fb081e0c2202fc05f00e1019e03380828b6b07fc0fc85b48ceb1d3c3ae81510de9187630e84170ae5195e33b867d083219d22b5c56b0f5a1ef43d0456b8f021e2c0a7877c83bf083c04340bf817e077a136c2e9087a026c18f80d70ad60bcc17b82f905920c5c13680ca81eb035c07a450b8156028c164401b869e057400d404d88ca081c0d2804d1165123621c82010cad0c8e23681e90919096e13d832304b6142a205c18909b6128434043319072211a16cc3a1108d03d6171833081170e6c1aa808b08160e541b982d90859011602380f5008a0b2239dc25311dd1cae006800900a9135626a872b0f1a06d43c344d589aa1cec0d9874089ab06dc0d887d28273133426a80ef000a04e2477c357073123ae10880868ee7036c2b541bf887206fa29bc7730a6e1daa394c72903621daa3a1c78f0e8606c43ea48e38dbe09143f048df801e004404148dd80122372028c007001e025402848dd80ca1e0a227c2d3089d095e26480eb06b2095a194c415065114f621b85bd0b8614f42da487981aa026c21e887891af008c45ac35901d5008616e80930041226e18789051136121a446c0351117005402547cf868e0dac12383e907190eae0048082828b0eac0a24273853e1aea137c3d5110d08f61378273047a0202217c42f0f9e10a2440c10b00350c4e1d5814084b70c4c12d42df861e119c243405380a60b7a437c00b001207440b18145068206ba427c16710b9210e187842310e5200e1d388428a7b0b4c29e477b8a1e147c45d41fb83fe07ea028c2e700a10eb61d6877a8f0705ec4468176853f0a7c14e81aa888b0ddc222475b8efe1e440aa86fc8d9b1e0c24c46698eae03f43ad465790de195c10f465f82ba1d8a2a3c4df0cd113be27784cc886b10d42a3465b805a039207fc6cd0eae03fc3ad465789e612bc45144b7896e200a31fc1030c7d0a2e16983250a1e10dc28f888a85070d741ad82a884ff0a0c145827f0cbd0a0e32b82830cb5211647a807084c7086c131432985a6237a175c2ab06522202131c1ef0edd08ee23d82eb04c5027604e823a8d0f0594427432f882a105c343432b870a112216bc2d710890af61ea828f065e0af419548af90f6125a44bc14b0f1d0dfe152803706fd127e221849e86fb0df407a46bd80760202353c6b10d4e06c435e42b7805a03aa0dfc2b7041606fa369c0f101e601141be443185ae211421886d28ef701ac0a3423b84761dea447c205041619a2292c24d0a4922361af80ea91070e9c1e1487786720d0421442bb85760c22435c33b06820f0a42ec35f01d9077e09d81de90830d8c075483b844e1dba3a8c46709190ede1db83428b9b0ce43a84021804202ba297c52f089107ee10081fb0b991ec62a088968f47001c004808085bf0b7c146886a88fb0ebc23e4677882a105c33b470d828a0ce407644eb8e1a0a8c374445188a2056c0a687b088a31f040aa87a2809f00ec00f8054809b152c27581ca80030134000804e88931124159845080a3027402880ae905311040d54825886e22d240ac419102920060a683c085df0a2417747bd82961ef2101c0b3040507261b781c88bf3026c2fc410180c204023ecc02312211d1e032813e841b026c10646d385ae1d1a2c0c2e30b01036606c86d285db0b3c17647d1811e20023cac0db11ed083606a820c8f07110c220888310f6126a3bdc29b10750bb645f82ed0a011b662a088568daf03ac249c0c70db2124c3bd81090dad1b6606386d90f0603fc3ca47cf85b60aaa3bcc08f10a91d1e18582aa8e7f0b8c42e46058c0a082c2d74693827e0504004873e82db01840b643f980720fe2347c68f0d25068e01481a28e7f0ce4074472f80c204fa393c3590e2f00a4074471186ea03ca35ac15d0d891ab608f85f68d2b130c2538048867b0cf41e24059829a0162347c68f0d2a0424356468f82161a3a355c25500a91a4e3558693021a1ad2359c3a102711a3e087868e8d530dec0794691808203c20fec1fd0d661a4c07f86aa83fb07f407e81030d1d07f634881090d5107ee0fd81fd0b891c0601e80f48df700f407846eb89a206322fbc03d06ea03d22f9c5ab0bde17dc2a685f28413188c2db82090c6d18fe01b863e8dab0c6c18e83da8da30e8c09c46cf87ca0da41c64681807218fe1b680ee8c3f0c6c18e83f507b5186e1d18426873b00e41ce461780ca0f72306c4a509b5182e1c685fb8a121332213c05b084e061a2cdc37b106115ae171832c8a0b005c070448186d2141202cc059090114161a588ef0037006c070424f849e2092240c3a30316109e268813887f3062c41480ee8783016409c4361803e240a177c27b050a1a020ecc3a5078506ee16d830f08460aa207cc04101f1067e43b832482bf0e9c1af8167078904060b2802900ed031e063810b020a043c36740c78782043408086d4810f119c06386eb0672231c24d888d0882110c043819f0382109c0dd815f06c2122c24483b905de0d740ec4387870e1efa1e0c7790da10e1e3c781570e31076606381c1045e) (q (ReplayFast.packedGroup 6 0x75c10e80e70ad617a43c787bf01fa1e6a10ec179021a05ea0c2c00f0132233a03fc28100fe1de415080cb0b7d03d605980f480ff01fc14040f5915a02dc258407f8ef2086c15080cb00fe071c07a855b038e21940d083f080ff032c217843d0436034c24b83c903ee071c07a807f043903d60c285aa81970ba421e831d013609b406b80f5114a0a3417982f90592032c125838304d50a062ba82cd064a145427c8281118e07dc10f4281850215ea1f8c08f0a250b8e0c285648503023c40b427f84fe198c13f865904fe0a0432e407f875e13cc27a85410a4e11f417183f080fb01f403f80128977084c299448b920205e222ec84708b9103e03a871885eb0bd4181848a837b06f436643bb81560c5a1dac5df10da1772159c3b509ed07e62868324833f07e40cf880f056a0acc25d84f085c7104c1c081a2858705fc0bb8283110509ae17180d7013602ba033c04305860c241358066846b0c7c0d581a7053e103c3d0410d805222d2037c6df0f1e04343f2402780de009a0f0c46d10e60be40f0402f877606ec21d802f118a08d232fc71f036a1c4a1cec48f0739189623681e08583091416045fd8f7e17e62fc87ae895701ec25584dc88d31ebc44b87be862711b418940e991b203a220fc30f08d2107c24545f9829a1c622f0c29b0f1517263348764812b003c00380948b6b0b742da41578b921bc43aa81570ded17263a7865f0de901a603480ca8b6b0c3c291880711650ac618782b08a7b1cc40ad86e68a5f1e94382815b0f651406280814d02aa1cda280c6e9029e1bb2154c8070551052e0a581570e0d05460a8878480df0044005806e82a31e9c0a8870e89d31f240ae870e89ab002448744878dfa1e140a6877e85f70d8c46d42f185e20bec24344d1830222140ac81570e411276433820f072a148422188ca804b009445b44998076021404180bb0bf111c619f883688df0cec075409f813e069c29b445d8bf20be4452442f887a02ac24c442184521dba1d5c1c50bf90e0e46f83aa8447088c0434141828613940a080c106110dfe3ae87bc86ab018c428433d85ca10f446142ff84561d9217bc21311a5019601d826900ca020a165c34b021a0382163c33706790b060838263802a0dfa0ffc5bd0ef218ea0c5c14f05b213440c541cb845a1dba0dec46f08e221ec47940b7895a0ad43c0401d803a14c2055c1bd060e034c2a28849015602dc23181c50b8102de22e80b6837b034c0de81c505ee1dcc18385450bc20bdc3b983070a8a119c239853c837b212425c80aa835314bc43f40d388e6119c23780ab03de06a421040ab88e602ac31180d305ee1dcc0de40d39092071406984730c5106f6239862681a7105422e8862819f0d5c1aa82a8816f081405b83828157119c239821b03de098c05580a708e611bc0d480cf08ce0bdc0e3842f0e85033e174843d08de11c417f831d08b6028c26a40ab9092119c239821b03de02ac150841901a502ae0de826301562124233847308de117417b80a7043e033c27884f30cc213a42578541016a072c455887e837b02ac424845d043e1ec427940d388561faa067c2dd05d502ae0fb846708e6086c0f7846f03521f3405540cd8136035c06640ab83ee0c1c16080ab0136034a055c47308de06a4233821b03de02ac0de87d4815702ac0ff82c1019e07dc2338473043607bc23782f7058e029c17542c7887a1402067c47308de06a40fb8467043607bc18380cd019e0b1c24e889d0ece06f43ac42c188e616d20ffc1ff058211cc2aa42c183ee0c1c464884908e6117406b82c1102a189a160c4730c4902ae0fb830705820b2c05580cc8a03127444e879a859711cc42481ff05ba0b2c22e85010b9110be2648363085d135622b83730e02135246ac02d11692126233857a89db1324155426388e6119c13140b7816e13b20b5c16b10911c2e082839c8e030d641a14115822a1c02379c4a709ba061a340c36f053a0d4c46a44ef806a012a15dc2b905750db61b6868109de0f321ebc33706720f5a135c31b058609ac18444eb89d61c2a33ac6f30ce9234e05e88d28f5b017413487ac91e30ffc47448dd80ba2372440c1630d25215e0ab888085b3053c16c470d90de1c320d1c43d10ad05d60ba81a2837f025c0df48ed812e0322378c15902b61bc23a5c1b1036a1e4a396c74b0e591d1e3a388ec8a0b0d3c28248ed819e02ec09f48c18676230233ec30d0cf9009615f80248a6714cc476487d908e08ba2a2c2110bf112d643e84b50a8a21fa3c8c7910e4205443da48ef8f5e1efc0a787e691af13cc10f48d18252235a459c30f05510ede1de83b690af0b8422d485384c21c62386c16303a21c32400c3a110010eae04a80070755211e11388fa901b23c4075480791f2239a064c0b30186214c06444e3901a078a25dc4e3100d02de25d80b6907302cc45f4299811e0a6240ec227010d206e48384e109111f360fc87cc857b0af41ea82f7062d08f611e80848fa70d5c40f45fb86d60e342fd881c8c17141c1e643b185ba0aa21b2c10706d609141a682a50762182a018c03102920d923a0c1250292008c072403986d600e43a0474d890621dc1e346f38e9a1bcc0a586f08e9b055c0a6874c8ec71d7c37c8765029a1d823afc14900e91d763af815b02aa1d723afc75f029a1d8a3dec6f50dee053c37947ad8082) (ReplayFast.packedGroup 6 0x134c3cd851b071a0d9c08a4073803e1a1c3d787bf0fce0a5c1498265051a1c9403982d90fca101426983d309420454109407387be04a403983fb007a08643f44073803e1aaa014c7e70fca0d1c3df83eb0052017403981650f5e0e84154879b0f5a1fa420286cf06d20a5428c82650c150aa61b5838d0a1204e2150c8ff052d062e014829707be062c34387ae851b008c01d88fd02520152143c36f025222f2140c149046109f6190829704be1f8a09bc7e30fce102412e813684d70d7440f41378fa61f8209ac455008904be3f387af074203ec0a4812f024604643f2817d0f360d841b583310e49001641684cf113204d409b8725000a0ccc1d180ef0fd2166c3cd426982da05d423442198f360e7c1b642138e161e6a0dfc2691031068e2ce82e30b21051e13e82870cfd035e08280fd02061f940d1878e819b08140664079874e0eb403c8146809b01342ba40cb85ba023e29182a8809b01340478581038a1e540a48075085618740368722811f023c02680cb01a702cc062c06d018a14ec25640cb809a00bc06980d70196219206bc14903ea052403a806d0e31034e026826b01a6052401781f50cae10ac3b6802f01ae17442e982ed0b9d034e47b802f0197035c2ab408f8c9608640e2879501a615ca029c1cb0f7d013604781c50ad2023c029804d037e223c10982b3111e151c0658280842707ac06641bf811e0134029864b03ca082c066c83b0fbd023e0668053809a023c2c0805281eb03d43c1405380a615a20ddc29b0375014e10c8053016614ec3c384ad115a15ca029c219016600bc2ca8439112214ec10981bf0afe14b4256867d1156164c224832b07960b541c085630b1e014c2c6408f809a0ad404781c5009a1e542b480db0ae602cc150876f03ca139c14642a181660a82047c04d056a0714026808f0569034e12485a6811f036c02680b30f2a15cc215808f01a6139c3b6868d0c42079425a8670856b086401788090c690a8620c84b311590a764488588851b2244337404d809a0a3414e82a10b790ace34488910cc90a863258891041a189a14ec04d019a0a362c0826b805e229c2db421b805e18c2026c04d0ad1034e20c84170d19013602680d304d6192a069c0d3009a08342de40d3809a0336017862e809b034c026845d0b8a086c47280db112203342e5421b91ca224406585ca819b224406683150ae6152c20c86d8819b21c4314404d805e0134058c5c711221752026c217005e03340588637009a188a0d1c8d10dbd034e10080d3005e068c2db4219805e18da0d1c4c703ee035c01786350c6e18cc18a854b034621c431640d381a608060f281ff81b61dba069c0d3033f00bc2db40d3898e07dc01785970b32032e20a886880d301a429b402f851a07fc25b802f0aa5019e16e86d2805f00bc1468201043100be146819f051a15f414e821b01a612ec0ff850f0a3e143427f802f05a6019c44f857280cf11cc05e809b063e0a6c16e830f00ce0c2416480cb0866110422587fb0a710a760ff850f0a3e00bc16988bb082a15ea148c75703661daa147c0cf07290a36069857484f70ee4191426d91820dc2069c02f01a615cc124c4370a7d08fe11482fe8477041c3e74231802e0b2a10fc34b10ad0866294802e840700ac29241ff862200ba045c4570115078e1ad874c81a7034c47b41bb80c6211207ac8f902ed034e06b88590aa500be0178578819711cc06980f505ed01fe2d188910b0900be03f80cb005e06ec2b982d70846104c0ff81e3040615ea0f1c2d7084a107421181e283ff0b5c251828f06160a4447b829b0632114c053850b0862001c11f8379077615f20f1c2b5087a02ac45741bb805e06ec06588590b7e078c3c385c283c7078c23b82b483c7087c2e184a304ee10bc0fb82e103c6235a0ddc859019601fc2dd402f819608c40ff823b043e06ec21181c709920b6c21f830f08d6222410d802f014e226c1788303060e11b433b821903f61dc43a981b30ed108ee03f857283ff032c118807f03fe08ec444808d10a908ee13685c5043f06ec444842305b60a6c18e843d110e0b7c22d81c70142092407b41ff83fe09ec42c85df0402087a0ffc8c703ee07fc11d821f8bb60a24159821e84770a3431e4231819601fc11888590b7a08ec15a83bb085e0f3c1e881f7054108c603f80cb053a216411842b58aba21b42ad42318b7a0ba42ac82310ab50a8610f84f70a220c9416885b9067a1074212834283f3030c06484af056a07e211dc3b5077610bc1ea81f70476175a14ec63d0c7616ec146c289096e0c9a13dc8590bb1032e13d88a704f601fc06b88710c82032c436864285032244333427b84f601fc140826d0ae50a0613d886d0af509ee13d8575033f067c2b7427b8f1a15f2136c889011a123211dc21f04f60aca118c289064e14340f1c4af09fa150423e8413075e11ec11d88a3046213ea03fc1e300fd09ae4488582842710e424a407f80fe15f20d1c08f0345078e047848c8347106423c407f80fe15e207ac1e909c9034e10980bd03c501fe1508281019601fc06981a3082610bc0fb80f50aa5075e00f872b00e1034e10d80d3062e0f4415e818505d2071c0eb406987ba185c034418585d210f418e839308ae2184208829d030a069a125c0a90edd075e10d80d3062e10bc354839108ae0fd41fe8411039a)))) (q (q (ReplayFast.packedGroup 6 0x9343f080190095013e1f380548093090412684ef00321f82022c167100500f61ba884d06a60e5c17283a50d02187c21d80448073217c17a403385de1a0c13c868480530a240a3401f86960a4a00ec00b034d00560b383a701d100160d586248003000400e81130fce001400e801502ca1c641308212802b20843f082610029007600e81c1003a03ec3c787e700521efc0ac8001003e14ac019803d00721b7a00fc029005e1f9c3df87e907c618c43f380290f7e1fa41f1801d01f61e3c0ac802f0002101408f86df105e141200ec78f0fce00a43df81590002007c2f4817f003a1efc35487e907c617c200ec7e70f7e0d3c0ac86a90fd20f8c017801c803f007c3c7401d880a101c101801d0fc1007e3df81090216007a014c78f000a000402780290092064c41140498fce001401482870e32000408c86df01f6019402440298002046c3f287e70fd20f8406b8029032601ba06bc00102361f943f387e907c203ec002802f00ca19e40b0871902ba1204120827c80cb00bc0ca807500ca1862027c1cb009d01be03a806582ba1c62027c02f0bda000438886fb00dd00163f38001000a013c03287bf07d61f9408b871080cb013c00283df0002072c08881a0809f00143d787e700021e3c0a982bd0f7e05e41f587e5023a17a408486ad0dbd0126024804e800b00040028113000a03ec15a87e70f5e00bc000878f02a60d3c01487bf01ae01943f440d78312136c26b84c1099e0382032c0fb00ca013e44e87248053064c0cc856c800b1ebc01787e700020af43df88ef000a166c39282d9009e133c3f284d70312043c1274005857a1f9c3d787bf11de00a41d0802f0d7e1fa402787e5068e0da406b860f0766062426d84d70a360cd42838005071a118440580b505a2096a06bc7bf0d861b04000810f0dbe00f405280ad06f9013e388800080530af447787bf01ae1ebc01787e7000204340278028821b1f9c41087e104c2103a06bc7e70f5e00043c78153057a1efc0bc85e90212042c36f86ad0fc9013e2cd87250dd60b62014c21d0809007e3f285f70dbd006e1ba88b0800705240a14001800607040004003805e1e6c3f3800101f600a43f280030f7e0fac00d871902b618640bf8125005e0b3436f401b849600a43f280030f36000407d86df026604043f387bf07d600bc47782cc8007000409580010dbe0484001871900521f94017879b0fce000407d878f02ba006c30c84c5032a05f4284804904761c943f1804f0fd20f8410d4003805200bc3f380010006048c00f82510f1e1ebc0a9812f0c31000e001817100e9000e36f87e50f3603ec3c780d707c20fa43f487e3050e23c43d780030e49035e10d819500e901963df802f0fce1ebc47783a1084d00a601780650f7e1f9c014871902b6000430c812702fd00a603287bf0fce000406b83ed0fc6049c10187e10f7e00bc3f3800101f61e3c0ac802906a1035e09387e70f7e03ec3c780d702621b7a06bc34f02b200bc1494065825a0002024c01b0986129c12f80490fc5000e0a9800280ab123c31f404f837e185a024c88d04820a5a01cc0170d2a1412001c77d097a1412000c2bd0f36000c00087e50f7e04143f383eb0acd005638c85030e2d000615e879b00061efc3f380d700021b7c00a85f107da0f8c3f181150fd1005600086df0fce1efc16b800301ae17a40bf80150fc609540eb401587da183c00a825300a900561f682850c0d000600187bf01ae1f9c16b802f007200043f180150fd20acc12687e1021a214a000c0d705ae00bc1f6829503221fa426d82b3094a090400040398fce1efc16b80d7005e1e3c2828029897e13640c3401587c60a52001c7bf0fce0f7c0018447002a1f94204840506d60d1c082803907161c9428c882d099e013c024806500521ebc4008718809f0a9436f40158f7e1f9c017839305ae035c2f480150dbe013c1fd813711a205fa00ac0d705ae0f7c14a87e907f61f8c0c884db0982141412e82130f1d000e1ef87bf0fce000c3f28409080a0dac0828015009200a438c815b0bd205ec03283f90e4901263df81050fce00bc3c781590bd205e4032872510561c2a00ac3df00061f943df810505521b7c01b87e7005e04e438c801502b6064402484da82731efc3f281050fce0d1c1b5840907be062c120838d020214243d788ef0271062e3df87e50fce062c1508724831704140c542a98dbe1f9c1a387bf005e1e3c0ac8293802e14c2001c7bf0fce00bc16a80030dbe013c1b783fb0e761f8c02ac25d0fc1013e3f387bf05ae17a41ef802f080e1fa412a840b0e4a0154027802302fd000e16b85e907be00dc14a87e90322136c26b84c1094a133c282878f05520904149804b0e32000c0b286b30f5d0b5e0a4815b02b21c64393878e85ab035c3df42cd90560a92165c0e701ca0ce446c416182c201d215ec1cb056b00bc2b842b386b220ca09cc3a102710aa61b7835907310a56415863e826b0dd422c8134837f0ffc44981bf07b60ddc2f5429384821294445428d845a1082143c3a90431093e12586de843305842a7421389921f8202ac03b00a9045612a811480931294024412984ca0f3208ac3fb050d0386368800301c101ce36f87e111c600641a484ef0a3a1b3a014c7bf003e1f9c12787e1069a1a1c3d788ef00e6090412a80290fca1c941f582d90bf6) (q (ReplayFast.packedGroup 6 0x1fc43fc864501fa09741f940898866020e42d857280af079410788670382020c0cb81bd045e15241de8021814e015c44a88290016022401040838382020c048864d05161912048c8250ae90226420807a810717bc14585f480e32114161405b912a1ffc41f813b001601c4010835b00b501f626482b710820aac005883f112900ae16e889500560abc04987fb10d60082015c07d046600ac02d407d80e200841ae805a80f70b7426483b1055e2254049846f0ff500a613a80290fe6043c3e1405b82ee05fc09e83c280b3016402d807b09be01640e285a480f718ac02cc07b08c6016425c807b838a0a2c3144059838a0162034c0690fa215ca039c1c50bc501a60e28573002609242e0405b8026170a02cc0130b81013e174841b087a09bc027845a80770dcc249401380260ad2010c48b02fd004e02c80130a8a0c1c108849b07aa1c2421980d5100a026c06880f900d202ec05c82f911d608340398083038206f401d80af00b6025414180cf004203fc2ff402186420ca4000827704521022009c06900b201ec124857301aa026c2a282f9004221e447582dd0422034405d80b90602083418f832100fa004c0e0849900860b242198443051e0224194844f0cd60e142ff408984ee096413f407b80d20164039c87900e501a606a809b00b208442a280b9060e0c1417c820d046a01a424d406f847e014a02cc20d01aa070402c806f00f60b4c188850d0a1e13fc28f889f0ae622ec18782dd08260ab4044809100b60a4203dc1c500e70834314406f80b20834039806f05a622e43154073841a01640e2862880b3016410680d50ede08840f58747013d0166039820d08c60162039c1c500b901be145867280cb0a2c329405d9122169a02dc2b7099200b44854059853a16a202bc2bf08820baa02ac2d30622104c3bd403385a622e2014c0290065013e1c78184809711d4271404983ce0782022c4d109d22212020c1510296121a01ec14903e100e6383815d0efd00de39b87c105461f1a01ac14d0f69009615a8019006e006415a831900720c3423381e703d608ac1118035065a009415c85170ec500e615a87950856036c30e8776806f0884217403583d615a200fc1fb04110066190804c802f07a42b44015805e15fa000c1cb0dbe00bc00087bf002a0f7c00f80170212043c3c787e502ea0fd420087190fd21f8c00c8725008a1ebc2fc83a30dd60f0200cc3df005e00d402b826700f612a426b806d0319005e00f8019002e1a443924017803e00541ef87bf0dbe00bc00080370fd200e40c784db09ae130425284a9007a1f9403980410f1e005c11884ef009e01ba020c167104100f601a800106a610043f18267009601ec120824300ae1f8440f8718806f00d41ef802f00020fdc1fa87e30fca091c01e804a803f01543f48019006e010407d801507be1efc36f802f000201243f28369003e00bc1d18059031e1c6426b805d0a0e04a40414055806e227400c403781f600541ef87bf00321b7c01780010e4a04743f280370fd201cc0c784db09821294089878f002e087c2778719009f0904135403d894e13740c740378e4a1efc08e87e500020fdc3f1824701f60f7c017818f09b61294277801702261e3a00ac019006e1a4401b87bf0dbe00543f2810f003200bc00087250d521fa41f28073031e0d7426d84c10072013c00040398f7e00043d7803900b205d438c4037803200dc00a87e50f7e22743f483e50aed007e3d78803008a052400f878e806f1efc36f80150fca043c00c8725006e1fa403987bf021e00bc1f2818f09b61304000835d007a013e1d3815f078a0a043c7403d822600e201bc6df0e4a005400c837b00020e943df80350fca043c01783d904ca00dc0b688230e32052402b84ab030d00de3df802f00021ebc02d807b0952135c06b8186802b006436186c100020dd41a9801501f604d41ca401580320dd436f8037002a00f44188049823a006201ec7bf0fd21f8c1f3800106a60dd43928267023a18244098396802b0dd400a8725023a20c200ac0370fd200041a983750f7e00bc08e83970092129c26e8187029200540ba83c5074e00e63df802f0f5e11a430d40378002047401e40198dbe00043cd8019006e066420187e5020e157a01bc01907be1e6c36f802f0f7e040c01b80550fd100de3cd86df00321efc01c87e506d6040c1ef8037005e00041ce872501c203a201cc103005e00041fa84010fd2013c3f14019839607043cd86df005e00043df810300721fa431f804f099613343f184a70a1200643f283e5052a01941a2835d11c61b3a00cc7bf020600dc00c4065829201d400ac015000100e63cd81c100721b7c3df8103006e00bc00080650fca038447487e307de091c0c8860d009503a641a80ee81c3052422f80d788d223842fc40658f7e040c01b802f00020d4c07b824100ca1bcc025c0011116012c38c801702ea1e3a01cc6df0f7e040c01780010e4a035c3f2835300721fa431f804f099620b43f184a709ae01240c3839702920b1a00ac5fd002a0e1a06bc7bf0dbe040c01780010e16132c41684a709ae061c134806f82921b7c38c8387111a2084471403980020e9439287bf0dbe0d4c0e480f706de01bc1ec83a5047209c401c81d880df040c01780010092129c26e81870292212a032c001029221d200cc2970482) (ReplayFast.packedGroup 6 0x1e743fa82c10fdd01c603880c50095031e1b286fe818b056c34f869b06ca1a5a038c15b0d321a741b286a0801b024c00480710136029401a870f001a026c01880a50e1e114404c8127022603ec04980230db61e5c3e2824504c500d605e815b006902f6383814f0e4102be11580a5013602a637c877502b61d9204dc0990136070c04e407f85f201fc2418099015e071c215407f80fe024c00480a9014a08ac1bf407f818a0be405780a50b9a01fc05e802501ba0dfa062c1c7013102f605e80528153074c0384027804e02a2061c1d30095025e0ea8096804f0c3c01340bf85d2116a05dc00503dd02ce00282b4814f09cc35781b30d8d028e01d80a7007d00ee01d87890fba06dc39e4073805e180a034c02f0ca9012e02580a280ab1c5437781b50e45014639c87bb036a1f2a019c04d0026156401985a310121682019c21b016600cc00280c50436013403488890d160154156403384360134034808d006601440fc80c3040a082c257866d0a1a210c188868a80a3013400985588067086c026808d002601442f385e5006601ca05cc889011a23b205bc1490625023e0a4808e800b00142b440b582920b2a057c149019502b60a488a88157052441340278292009a054c14906a902960a482fa814705240a040a182921cba04fc1490cb502760a4883c813705240f140998292138204bc149028902560a484e481270524473409182922172045c1490b6902260a487d8810f0524483408582921ff2041c14901d902060b7856880ff05240ed407d82c615a203dc14901cd01e60a480e480ef05240cd407582920672038c149027d019e0a483c680cb052403b405f829207ca02dc14903e9014e0a481ec80a3025c064820b0b45011e002881b006f012411481e7000a15a402d8821120e039c072865b09c21a4c158833b001615cc0d78047006e014c028865f036a0534297405b83ce08ac02d80050ad205ac0ab405b8456016a01cc7910eb6054c01c405b800a016a02ec005070e15a202dc6750ad1011e02d852f008e0a8c29e405b829e055427540598d92056c36e40538f721c4c0a687a880a314043994049800a01d2023c4510e05010e21e8216807f1d5c3b581b30eed00ee3a5872c805300142fe8568803b1ca43ab4019805e16ba008c1690a9d003e35886b50d4500360aa87a6800f00744064005838200342c0800d0032071400680d9000a02d4012800701b61e54210822f0ae607dc0dc861500222042002c00d0642001c00285ff009a001c002800d01b216b405983ab0f2a23342b9400d83820014003800d001e0eac01481c50c2100a60f58013038a03342d9400f800e00142b085650026137c2a8400d800a001c02c81c10bdd001e0e28007030200340f58052800f001c007800500ba161a00dc0130099003e00681eb000a001c2c0800f009a07ac1df80550911003e00780d510f9003e007801b08ca01fc1c2804d05a6081c21a401b8b3e20942d1400f8b06162c2a68554800f00340438225103a03ec002873f000e119c18e81eb05360c3c16e81bb0ea201e407a400d801a003c11680250edd004645f80b71159003e006802501b621f2006c28d000a00340078221002210bc0264011844203ec11f804d0156103424f86490c4e191c20a81a5035204143cc400f907608bc0548000801b0164002c28d001a11b40028543061e19f4003c0690ae900160e281c1000a00340ef820d0b0217ca002c20d03ca070400288dd001a01940e287a30d221af4021803f010a0c6c0ef8581000e089c00d839b001e004200dc2e700a2027412b841f06e2124a008c6bd0f460e6c14b8493047a210417a40078b02077c0038070801f0f5c36b400785360b7402d82c904da124a002c1c5001a003c11381df0382001436a86a908e20f5c2228521000e10b414d82dd061e0c8c1dc83790592029405084ed0925001e0e0800d03be0f5c2908471088a1aa436a81e509120ee41bc803b01020122002c00d03821604007822703ca001c03e807105ba0c3c20f80f5061e23d4422805f00220012003c581003603cc37d80f1008e0cdc19f800701d61a3c014829b00cd00a6003857300a202542168237052e00a403d407d801e0034113807d061e0c8c040c1670b91003e0e2800e80770a7c0d5800b013203ac16480ad0925003e0e0800d08da0794007889503ba0c0417e807d05ba016c369822f083e028c054803b04f5003e00681c10b02079414f800f045e02a4053807100b60ab40fe808b092501f6006858100e315cc1248070801b0804006407b8dca1b8415186ca80cb23740404021867606aa007c0f301e20cfc00781aa801b0834006804d001a071401085c50b86008402bc0330b810086010880900571534327402180ca1942006c057041e1524220844303ca219c0e0800d032e08bc1db8020801b07940e0820f0a92015c15f81cb00b611cc006802a80af015c433807180d2191a02dc2dd00fa01ea006c00d001202fa015c07100b600aa02bc20d00ae15cc16781c1010601a42d888390c25020e107847303ca152421982c5057e070424f80570ae602240cb81bd045e02a404182990712031c07182570c710226107854910ce10ac2b982cf01120cbc04887f7070a1912048c20f0a9210cc239849b0792127c4338381093a0d641ab81c9089a14d4293879f0f26))) (q (ReplayFast.packedGroup 5 0x21dc0084019845600fc00a822b0452001408080a8802b006403e8015010a017402d4015803201f402c801b03a200b400a8050803700640e8810100a900660e880a2802f1aec35781b10d49005609080b4802700940ff400b80621efa003c00700160d8c0e3807b0165002e059875f000e071c0e2807700da071402d4007838a001c02d80b2800f071c00c8007002e002c05a801a800f005446381c7003200dc01280070046009c009801e804f1fb43eb81b50e89008e046802f009900560e38019006e008c00a88d5008602fa00ac1c70032008c44080070036020402881c7002a00dc0128034803705cc00d402382e6005c0e681cf0037021c04f802a803300540e38037004611b400b80a70032037c358801b039a073c01d8075004e010200dc023002e006406f8015038e00dc2178033030601dc3c240198046071c01b802500e6018c217801b003200bc3e886050172180200dc42f0035018e0e680a2806b00d410a4023838e00dc02980b2802700bc009867b040e01a200ac2e90046071c01b8014809b013400d801f03f202c202ec00301161352023c03700b900e60608063061201ac01c40318302134401680bd0e421c64006803100fe01c438d808306b21c743a08113018e1b22016c18102b605343f387b5001a1fe403c802d10de011a03cc15b00621fbc041807906b21fd43a081130dc60b043ce4071805a01c203fc079013e01c6437805480af08ac02d402b80ae00aa036c4830089019e36286b902b21ac200ac02f0029017e05080b7039e0744061405d80be02ea02bc05502aa1fe4023c7db036a1d22015c7ab0e6a06d43db40158b32011c017801300ae00ac00a819f0b2e1f4410580b90ae50056023801500ae004c00281e701a6156a015c047002a015c009805d03ce00ac2ad405d808e00bc009819f0a9a165202bc04700ba071402380131012015a02ec0131012067a00ac891008e005400981c50aaa15342c340478922013201ac013034500a601a822b051a01240148035045601741d3800506be011c033405d806a08b4024805c807f074401f4035800a012401a40478382011a01ac06d0df100861d38034801701e403d800b0041013e027846880b302ac004884e809f23bc47085fc806b000c002402388ce228420d8411062e10f422d83f509120734027400d815e016c04d80a501260024011809900fe044c093847f090a003401a87c9014a026c04980090046026403f8113024e11fc242800d006a1c3c0aa87a7014a024c0048023013201fc04d8113024e11fc242800d006a1ae435b8095061100d601a870d00e201643714071806200d40e780710e42) (q (ReplayFast.packedGroup 3 0xe0068019000608a400a4003803207540e98095001e024c1b1800900060d040038429085a121415d808e801f025400c81d503a6003400d8485000e0aec00780610432173447a8064801f006400d8007090a02540ea81d303a2003c2f085cd0006135435380170071006e008805a8033014c008c229001b006c00c809d0036003400880448037006400d40118032004400dc01500a5004600d80070b9a004200dc01b0032007c01e81d100ae003400e401f85360034241848500ce017a00dc29b001a018404b801900b606b4153848300a6073c0e9806700950066014800700320704023401980320034022801903ce) (ReplayFast.packedGroup 2 0x15a8007045a00040028049001900060e08005002602b4002800301120002001c003000a002c04880090042013a005c00300160012000c003000100360018386800f1dbc001c00304560ad2001c0030ec2001c37c82b5000a053403740078ebe02ca001c0b300060044029809d0029)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13450 : (runProg 6 (evenMask 217) (s13450,get4 s13450 0) p13450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h30 h64 h72 h76 h78 h87 h90 h91 h92 h102 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3993 u8 8) u23 23) u72 72) u87 87)
  have u81 := (R (R (R (R Z3994 u8 8) u23 23) u72 72) u87 87)
  have u33 := (R (R (R (R Z3995 u8 8) u23 23) u72 72) u87 87)
  have u97 := (R (R (R (R Z3996 u8 8) u23 23) u72 72) u87 87)
  have u14 := (R (R (R (R (R Z4754 u8 8) u23 23) u72 72) u78 78) u87 87)
  have u27 := (R (R (R (R (R Z4814 u8 8) u23 23) u72 72) u87 87) u91 91)
  have u38 := (R (R (R (R (R Z4818 u8 8) u23 23) u72 72) u87 87) u102 102)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s13450 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1579 27),Z2878,Z5376⟩,⟨(R (R Z347 u72 72) u87 87),Z2055,Z3201,Z5798⟩,⟨Z993,(R u109 Z2324 109),Z3710,(R Z6962 u30 30)⟩,⟨Z1201,Z2628,(R (R Z4853 u8 8) u72 72),(R Z7425 u30 30)⟩⟩,⟨⟨(R u65 Z63 65),(R u92 Z1652 92),Z2983,Z5507⟩,⟨(R u92 (R u76 Z594 76) 92),Z2155,Z3322,Z6084⟩,⟨(R u92 Z1026 92),Z2435,Z3811,(R (R Z7033 u64 64) u128 128)⟩,⟨(R (R Z1252 u72 72) u87 87),(R u49 Z2688 49),(R (R Z4899 u8 8) u72 72),(R Z7569 u30 30)⟩⟩,⟨⟨(R u65 Z126 65),Z1837,(R u107 Z3037 107),(R (R Z5575 u23 23) u87 87)⟩,⟨(R u109 Z664 109),(R u107 Z2230 107),Z3491,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1090 u81 81) u87 87),(R u113 Z2515 113),Z3876,(R Z7263 u30 30)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z2778,(R (R Z5232 u23 23) u87 87),Z7669⟩⟩,⟨⟨(R u65 Z226 65),(R u38 Z1962 38),(R u45 Z3111 45),Z5740⟩,⟨(R Z906 u17 17),(R u107 Z2274 107),Z3570,(R (R Z6868 u64 64) u128 128)⟩,⟨Z1124,(R u113 Z2556 113),(R (R Z4788 u8 8) u72 72),(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z1517,Z2841,Z5304,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1588,(R Z2892 u128 128),Z5399⟩,⟨(R u65 Z440 65),(R u38 Z2063 38),(R Z3206 u128 128),Z5867⟩,⟨Z1001,(R u109 Z2328 109),Z3756,(R Z6973 u30 30)⟩,⟨(R Z1223 u23 23),Z2648,(R (R Z4857 u8 8) u72 72),(R (R Z7443 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1662 92),(R Z2994 u90 90),(R (R Z5539 u23 23) u87 87)⟩,⟨(R u92 (R u76 Z608 76) 92),Z2202,Z3382,Z6296⟩,⟨Z1031,Z2479,Z3830,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u91 91),(R u113 Z2720 113),(R (R Z4903 u8 8) u72 72),Z7584⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z1866,(R (R Z3074 u28 28) u64 64),(R (R Z5579 u23 23) u87 87)⟩,⟨(R Z747 u16 16),(R u107 Z2241 107),Z3501,(R (R Z6730 u64 64) u128 128)⟩,⟨Z1095,(R u49 Z2525 49),Z3881,(R (R Z7289 u64 64) u128 128)⟩,⟨Z1477,Z2787,Z5262,(R (R Z7684 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z2032,(R u109 Z3137 109),Z5746⟩,⟨(R Z932 u81 81),(R u107 (R u76 Z2278 76) 107),Z3589,Z6905⟩,⟨Z1129,(R u49 Z2576 49),(R (R (R (R Z4799 u8 8) u23 23) u72 72) u87 87),(R Z7345 u16 16)⟩,⟨Z1554,Z2852,(R (R Z5313 u23 23) u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1608,Z2942,Z5409⟩,⟨(R u76 Z489 76),Z2092,Z3211,Z5976⟩,⟨Z1016,(R u45 (R u43 Z2383 43) 45),Z3762,(R Z6983 u30 30)⟩,⟨(R Z1227 u8 8),Z2665,(R (R Z4863 u8 8) u72 72),(R (R Z7485 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),Z1731,(R Z2998 u90 90),(R (R Z5547 u23 23) u87 87)⟩,⟨Z618,Z2206,Z3454,(R (R Z6348 u64 64) u128 128)⟩,⟨(R u92 Z1035 92),(R Z2486 u128 128),Z3860,Z7215⟩,⟨(R u26 Z1315 26),(R u38 Z2750 38),Z5203,Z7614⟩⟩,⟨⟨(R u76 Z176 76),Z1877,(R (R Z3078 u28 28) u64 64),(R (R Z5585 u23 23) u87 87)⟩,⟨Z775,(R u43 Z2247 43),Z3519,Z6781⟩,⟨Z1101,(R u49 Z2532 49),(R (R Z4768 u8 8) u72 72),(R (R Z7298 u16 16) u30 30)⟩,⟨Z1497,Z2818,Z5274,(R Z7701 u30 30)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z2044,(R u109 Z3145 109),Z5751⟩,⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R u109 Z2313 109),Z3614,(R Z6917 u16 16)⟩,⟨Z1133,(R u113 Z2603 113),(R (R (R (R Z4816 u8 8) u23 23) u72 72) u87 87),(R Z7375 u16 16)⟩,⟨(R Z1569 u78 78),(R Z2862 u64 64),(R (R Z5336 u23 23) u87 87),(R (R Z7832 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1621 u91 91),(R u26 Z2965 26),(R (R Z5421 u23 23) u87 87)⟩,⟨(R u107 (R u76 Z542 76) 107),(R u45 (R u43 Z2103 43) 45),(R Z3260 u128 128),Z6048⟩,⟨Z1021,(R u109 (R u107 Z2409 107) 109),Z3793,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨Z1245,Z2678,(R (R Z4867 u8 8) u72 72),(R (R Z7521 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z100 1),(R u107 Z1815 107),(R u43 (R u27 Z3018 27) 43),(R (R Z5554 u23 23) u87 87)⟩,⟨(R u109 Z657 109),(R u107 Z2226 107),Z3462,(R (R Z6492 u64 64) u128 128)⟩,⟨(R (R Z1065 u17 17) u23 23),(R u113 Z2507 113),Z3866,(R (R Z7237 u64 64) u128 128)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z2769,(R (R Z5226 u23 23) u87 87),Z7639⟩⟩,⟨⟨(R u1 Z200 1),Z1888,(R u92 Z3098 92),Z5720⟩,⟨Z813,(R u107 Z2270 107),Z3546,Z6824⟩,⟨Z1108,(R u113 Z2552 113),(R (R Z4780 u8 8) u72 72),(R (R Z7311 u16 16) u30 30)⟩,⟨Z1513,(R Z2836 u87 87),Z5298,(R (R Z7726 u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R u38 Z2050 38),(R (R (R Z3181 u30 30) u46 46) u64 64),Z5779⟩,⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R u109 Z2317 109),Z3619,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨Z1143,(R u113 Z2613 113),(R (R (R (R Z4823 u8 8) u23 23) u72 72) u87 87),Z7399⟩,⟨(R u27 Z1573 27),Z2870,Z5367,(R (R Z7851 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1582,Z2879,Z5377⟩,⟨(R (R Z349 u72 72) u87 87),Z2057,Z3202,Z5807⟩,⟨Z995,(R u109 Z2325 109),Z3713,Z6964⟩,⟨Z1214,Z2645,(R (R Z4854 u8 8) u72 72),Z7429⟩⟩,⟨⟨(R u65 Z64 65),Z1653,Z2984,(R (R Z5532 u23 23) u87 87)⟩,⟨(R u92 (R u76 Z597 76) 92),Z2175,Z3351,(R (R Z6100 u64 64) u128 128)⟩,⟨Z1027,(R (R Z2457 u16 16) u46 46),Z3818,(R (R Z7036 u64 64) u128 128)⟩,⟨Z1254,(R u49 Z2694 49),(R (R Z4900 u8 8) u72 72),Z7571⟩⟩,⟨⟨(R u65 Z127 65),Z1850,(R u107 Z3042 107),(R (R Z5576 u23 23) u87 87)⟩,⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R u107 Z2232 107),Z3495,(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1091 u81 81) u87 87),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3878,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨(R u92 Z1457 92),(R Z2781 u102 102),(R (R Z5233 u23 23) u87 87),(R (R Z7677 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u38 Z1964 38) u46 46),(R u45 Z3115 45),Z5743⟩,⟨Z928,(R u107 (R u76 Z2275 76) 107),Z3572,(R (R Z6880 u64 64) u128 128)⟩,⟨Z1126,(R u113 Z2557 113),(R (R Z4789 u8 8) u72 72),(R Z7339 u16 16)⟩,⟨Z1518,Z2844,Z5307,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1591 27),(R u113 Z2928 113),Z5403⟩,⟨(R u65 Z446 65),Z2066,(R Z3207 u128 128),Z5870⟩,⟨Z1002,(R u109 Z2356 109),Z3758,Z6975⟩,⟨(R (R Z1224 u8 8) u23 23),Z2650,(R (R Z4858 u8 8) u72 72),(R Z7457 u30 30)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1663 92),(R Z2995 u90 90),(R (R Z5540 u23 23) u87 87)⟩,⟨(R u92 (R u76 Z610 76) 92),Z2203,Z3388,Z6304⟩,⟨(R u92 Z1032 92),(R Z2482 u128 128),Z3854,(R Z7193 u30 30)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),(R u113 Z2725 113),(R (R Z5194 u23 23) u87 87),(R (R Z7587 u64 64) u128 128)⟩⟩,⟨⟨(R Z164 u8 8),Z1870,(R (R Z3075 u28 28) u64 64),(R (R Z5580 u23 23) u87 87)⟩,⟨Z772,Z2242,Z3505,(R (R Z6763 u64 64) u128 128)⟩,⟨Z1096,(R u49 Z2526 49),Z3882,(R (R Z7292 u64 64) u128 128)⟩,⟨(R Z1489 u30 30),Z2795,Z5266,(R (R Z7687 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z2035,(R u109 Z3139 109),Z5748⟩,⟨(R (R Z933 u81 81) u90 90),(R u45 Z2309 45),Z3591,(R Z6908 u30 30)⟩,⟨Z1130,(R u49 Z2579 49),(R (R Z4802 u8 8) u72 72),(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨Z1560,Z2853,Z5324,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1614,Z2946,Z5410⟩,⟨(R u76 Z500 76),(R (R Z2097 u72 72) u102 102),(R Z3234 u64 64),Z5984⟩,⟨(R u92 Z1017 92),(R u45 (R u43 Z2393 43) 45),Z3763,Z6988⟩,⟨Z1238,Z2671,(R (R Z4864 u8 8) u72 72),(R (R Z7488 u64 64) u128 128)⟩⟩,⟨⟨Z88,Z1777,Z2999,(R (R Z5548 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u43 Z2213 43),Z3456,Z6356⟩,⟨Z1038,(R u49 Z2495 49),Z3861,Z7223⟩,⟨(R u26 Z1316 26),Z2756,Z5205,Z7628⟩⟩,⟨⟨(R u76 Z187 76),Z1879,(R u92 Z3082 92),(R (R Z5586 u23 23) u87 87)⟩,⟨Z776,(R u43 Z2248 43),Z3521,Z6788⟩,⟨Z1102,(R u113 Z2549 113),(R (R (R (R Z4770 u8 8) u23 23) u72 72) u87 87),(R Z7299 u16 16)⟩,⟨Z1500,Z2819,Z5275,(R Z7703 u30 30)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z2046,(R u109 Z3147 109),Z5752⟩,⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R u109 Z2314 109),Z3615,(R Z6919 u16 16)⟩,⟨Z1138,(R u113 Z2604 113),(R (R (R (R Z4820 u8 8) u23 23) u72 72) u87 87),(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1570 u78 78) u90 90),(R Z2865 u64 64),(R (R Z5337 u23 23) u87 87),(R (R Z7836 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1625,Z2973,Z5477⟩,⟨(R u107 (R u76 Z545 76) 107),(R u109 (R u107 Z2129 107) 109),(R Z3261 u128 128),Z6074⟩,⟨Z1022,(R u109 (R u107 Z2419 107) 109),Z3795,(R (R Z7021 u64 64) u128 128)⟩,⟨(R (R Z1248 u72 72) u87 87),Z2679,(R (R Z4891 u8 8) u72 72),(R (R (R Z7538 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z115 65),(R u107 Z1819 107),(R u107 Z3028 107),(R (R Z5572 u23 23) u87 87)⟩,⟨(R u109 Z659 109),(R u107 Z2227 107),Z3465,(R (R Z6530 u64 64) u128 128)⟩,⟨Z1076,(R u113 Z2508 113),Z3868,(R Z7239 u30 30)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z2771,(R (R Z5229 u23 23) u87 87),(R (R Z7642 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R u45 (R u38 Z1892 38) 45),(R Z3099 u128 128),Z5721⟩,⟨(R u76 Z822 76),(R u107 Z2271 107),Z3547,Z6825⟩,⟨Z1111,(R u113 Z2553 113),(R (R Z4782 u8 8) u72 72),(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨Z1514,(R Z2837 u87 87),Z5299,(R (R Z7729 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u38 Z2051 38),(R (R (R Z3182 u30 30) u46 46) u64 64),Z5782⟩,⟨Z989,(R u109 Z2320 109),Z3620,(R Z6937 u30 30)⟩,⟨Z1145,(R u113 Z2614 113),(R (R (R (R Z4824 u8 8) u23 23) u72 72) u87 87),Z7406⟩,⟨Z1575,Z2872,Z5368,Z1575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u27 Z1584 27),(R Z2888 u128 128),Z5381⟩,⟨(R (R Z350 u72 72) u87 87),(R u38 Z2060 38),Z3203,Z5843⟩,⟨Z996,(R u109 Z2326 109),Z3715,Z6969⟩,⟨Z1219,Z2646,(R (R Z4855 u8 8) u72 72),(R (R Z7433 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1656 92),Z2986,(R (R Z5536 u23 23) u87 87)⟩,⟨(R u92 (R u76 Z599 76) 92),(R Z2178 u46 46),Z3353,(R (R Z6230 u64 64) u128 128)⟩,⟨(R u92 Z1029 92),(R (R (R Z2458 u16 16) u46 46) u64 64),Z3825,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨(R u27 (R u26 Z1255 26) 27),(R u113 Z2708 113),(R (R Z4901 u8 8) u72 72),Z7576⟩⟩,⟨⟨(R u65 Z128 65),Z1853,(R Z3047 u91 91),(R (R Z5577 u23 23) u87 87)⟩,⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R u107 Z2238 107),Z3496,(R (R Z6700 u64 64) u128 128)⟩,⟨(R Z1093 u81 81),Z2522,Z3879,(R (R Z7271 u64 64) u128 128)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z2783 u102 102),(R (R Z5234 u23 23) u87 87),Z7678⟩⟩,⟨⟨(R u65 Z232 65),Z1996,(R u45 Z3121 45),Z5744⟩,⟨(R (R Z930 u81 81) u90 90),(R u107 Z2276 107),Z3575,(R (R Z6883 u64 64) u128 128)⟩,⟨Z1127,(R u113 Z2558 113),(R (R Z4794 u8 8) u72 72),(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨Z1547,Z2847,Z5308,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1601,(R u113 Z2934 113),Z5405⟩,⟨Z459,Z2080,(R Z3208 u128 128),Z5872⟩,⟨Z1005,(R u109 Z2358 109),Z3759,Z6980⟩,⟨(R (R Z1225 u8 8) u23 23),Z2651,(R (R Z4859 u8 8) u72 72),(R Z7459 u30 30)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1668 92),(R Z2996 u90 90),(R (R Z5545 u23 23) u87 87)⟩,⟨(R u92 (R u76 Z611 76) 92),Z2204,Z3451,Z6332⟩,⟨(R u92 Z1033 92),(R Z2484 u128 128),Z3858,(R (R Z7201 u64 64) u128 128)⟩,⟨(R (R Z1305 u81 81) u90 90),(R u113 Z2726 113),Z5197,(R Z7601 u30 30)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z1875,(R Z3076 u28 28),(R (R Z5582 u23 23) u87 87)⟩,⟨Z773,(R u43 Z2243 43),Z3506,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨Z1098,(R u49 Z2528 49),Z3883,(R Z7294 u16 16)⟩,⟨Z1493,(R Z2810 u23 23),Z5267,(R Z7697 u30 30)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z2041,(R u109 Z3141 109),Z5749⟩,⟨(R (R Z934 u81 81) u90 90),(R u45 Z2311 45),Z3595,Z6913⟩,⟨Z1131,(R u49 Z2588 49),(R (R Z4809 u8 8) u72 72),(R (R Z7368 u16 16) u30 30)⟩,⟨(R (R Z1566 u78 78) u90 90),Z2856,(R (R Z5330 u23 23) u87 87),(R (R Z7817 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1619 u87 87) u91 91),(R u26 Z2959 26),Z5415⟩,⟨(R (R Z510 u78 78) u90 90),(R (R Z2099 u72 72) u102 102),(R Z3236 u64 64),Z6012⟩,⟨Z1018,(R u45 (R u43 Z2394 43) 45),Z3764,(R (R Z6991 u64 64) u128 128)⟩,⟨Z1240,Z2676,(R (R Z4865 u8 8) u72 72),Z7507⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1780 u97 97) u102 102),(R u43 Z3005 43),(R (R Z5549 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u43 Z2214 43),Z3458,Z6476⟩,⟨(R (R Z1063 u17 17) u23 23),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3862,(R (R Z7226 u64 64) u128 128)⟩,⟨(R u26 Z1317 26),Z2762,(R (R Z5224 u23 23) u87 87),(R (R Z7629 u64 64) u128 128)⟩⟩,⟨⟨(R Z190 u72 72),Z1882,(R u92 Z3087 92),Z5712⟩,⟨(R u76 Z809 76),(R u43 Z2250 43),Z3525,Z6794⟩,⟨Z1105,(R u113 Z2550 113),(R (R Z4773 u8 8) u72 72),(R Z7303 u16 16)⟩,⟨Z1501,Z2821,Z5276,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z2047,(R u109 Z3151 109),Z5776⟩,⟨(R (R Z985 u81 81) u87 87),(R u109 Z2315 109),Z3617,(R Z6920 u16 16)⟩,⟨Z1140,(R u113 Z2605 113),(R (R (R (R Z4821 u8 8) u23 23) u72 72) u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1571 u78 78) u90 90),Z2867,(R (R Z5338 u23 23) u87 87),(R (R Z7845 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1647 u28 28) u30 30) u64 64),Z2975,Z5478⟩,⟨(R u107 (R u76 Z547 76) 107),(R u109 (R u107 Z2140 107) 109),(R Z3262 u128 128),Z6076⟩,⟨(R u92 Z1024 92),(R u109 (R u107 Z2420 107) 109),Z3799,(R (R Z7030 u64 64) u128 128)⟩,⟨(R Z1249 u87 87),Z2680,(R (R Z4894 u8 8) u72 72),(R (R Z7563 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z117 65),(R u107 Z1828 107),(R u107 Z3031 107),(R (R Z5573 u23 23) u87 87)⟩,⟨(R u109 Z660 109),(R u107 Z2228 107),Z3488,(R (R Z6532 u64 64) u128 128)⟩,⟨Z1077,(R u113 Z2511 113),Z3874,(R (R Z7247 u64 64) u128 128)⟩,⟨(R u27 Z1371 27),Z2773,(R (R Z5230 u23 23) u87 87),(R Z7656 u30 30)⟩⟩,⟨⟨(R u65 Z221 65),(R u38 Z1955 38),Z3105,Z5733⟩,⟨(R (R Z827 u72 72) u78 78),(R u107 (R u76 Z2272 76) 107),Z3550,(R (R Z6828 u64 64) u128 128)⟩,⟨Z1114,(R u113 Z2554 113),(R (R Z4783 u8 8) u72 72),(R Z7320 u16 16)⟩,⟨Z1515,(R Z2838 u87 87),Z5301,(R (R Z7732 u64 64) u128 128)⟩⟩,⟨⟨Z341,(R u38 Z2052 38),(R (R (R Z3184 u30 30) u46 46) u64 64),Z5786⟩,⟨Z990,(R u109 Z2321 109),Z3672,(R (R Z6945 u64 64) u128 128)⟩,⟨Z1146,(R u113 Z2616 113),(R (R (R (R Z4825 u8 8) u23 23) u72 72) u87 87),(R Z7414 u30 30)⟩,⟨Z1576,Z2873,Z5370,Z1576⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z1585 27),(R Z2890 u128 128),Z5386⟩,⟨(R (R Z351 u72 72) u87 87),(R u38 Z2061 38),(R Z3205 u128 128),Z5855⟩,⟨Z999,(R u109 Z2327 109),Z3733,(R (R Z6970 u64 64) u128 128)⟩,⟨(R (R Z1222 u8 8) u23 23),Z2647,(R (R Z4856 u8 8) u72 72),(R Z7435 u30 30)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1657 92),Z2989,(R (R Z5537 u23 23) u87 87)⟩,⟨(R u92 (R u76 Z603 76) 92),Z2200,Z3357,(R (R Z6232 u64 64) u128 128)⟩,⟨(R u92 Z1030 92),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3829,(R (R Z7179 u16 16) u30 30)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u91 91),(R u113 Z2714 113),(R (R Z4902 u8 8) u72 72),(R (R Z7577 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),Z1856,Z3052,(R (R Z5578 u23 23) u87 87)⟩,⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R u107 Z2240 107),Z3498,(R (R Z6710 u64 64) u128 128)⟩,⟨(R (R Z1094 u81 81) u87 87),(R u49 Z2523 49),Z3880,(R (R Z7277 u64 64) u128 128)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z2785 u102 102),Z5258,Z7683⟩⟩,⟨⟨(R u65 Z233 65),Z2006,(R u109 Z3134 109),Z5745⟩,⟨(R (R Z931 u81 81) u90 90),(R u107 (R u76 Z2277 76) 107),Z3578,Z6904⟩,⟨Z1128,Z2575,(R (R Z4795 u8 8) u72 72),(R (R Z7344 u16 16) u30 30)⟩,⟨Z1549,Z2850,Z5309,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1602,(R u113 Z2937 113),Z5408⟩,⟨(R u26 (R u14 Z478 14) 26),Z2083,(R Z3210 u128 128),Z5972⟩,⟨Z1008,(R u109 Z2361 109),Z3760,(R (R Z6981 u64 64) u128 128)⟩,⟨(R (R Z1226 u8 8) u23 23),Z2659,(R (R Z4861 u8 8) u72 72),(R (R (R Z7460 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1675 u128 128),(R Z2997 u90 90),(R (R Z5546 u23 23) u87 87)⟩,⟨(R u76 Z613 76),Z2205,Z3452,(R (R Z6346 u64 64) u128 128)⟩,⟨Z1034,(R Z2485 u128 128),Z3859,(R (R Z7214 u64 64) u128 128)⟩,⟨(R (R Z1306 u81 81) u91 91),(R u38 Z2748 38),Z5198,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z1876,(R (R Z3077 u28 28) u64 64),(R (R Z5584 u23 23) u87 87)⟩,⟨Z774,(R u43 Z2245 43),Z3517,Z6779⟩,⟨Z1099,(R u49 Z2529 49),Z3885,(R Z7295 u16 16)⟩,⟨Z1494,Z2815,Z5271,(R Z7698 u30 30)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z2043,(R u109 Z3143 109),Z5750⟩,⟨(R (R Z959 u17 17) u23 23),(R (R u45 Z2312 45) u46 46),Z3613,(R (R Z6916 u64 64) u128 128)⟩,⟨Z1132,(R u113 Z2602 113),(R (R (R (R Z4815 u8 8) u23 23) u72 72) u87 87),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨(R (R Z1568 u78 78) u90 90),Z2859,(R (R Z5335 u23 23) u87 87),(R (R Z7829 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1620 u87 87) u91 91),(R u26 Z2962 26),(R (R Z5420 u23 23) u87 87)⟩,⟨(R u43 (R u27 Z531 27) 43),(R (R Z2101 u72 72) u102 102),(R Z3258 u128 128),Z6046⟩,⟨Z1019,(R u45 (R u43 Z2395 43) 45),Z3769,(R Z7007 u30 30)⟩,⟨Z1242,Z2677,(R (R Z4866 u8 8) u72 72),Z7508⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1782 u97 97) u102 102),(R u43 (R u27 Z3009 27) 43),(R (R Z5550 u23 23) u87 87)⟩,⟨(R u45 Z634 45),(R u43 Z2224 43),Z3460,(R (R Z6490 u64 64) u128 128)⟩,⟨(R (R Z1064 u17 17) u23 23),(R u113 Z2506 113),Z3863,Z7234⟩,⟨(R u26 Z1327 26),Z2764,(R (R Z5225 u23 23) u87 87),(R (R Z7632 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z1887,(R u92 Z3093 92),Z5718⟩,⟨(R u76 Z810 76),(R u107 Z2269 107),Z3545,Z6801⟩,⟨Z1107,(R u113 Z2551 113),(R (R Z4774 u8 8) u72 72),(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨Z1503,(R Z2835 u87 87),Z5292,(R (R Z7711 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z2049,Z3158,Z5777⟩,⟨(R (R Z986 u81 81) u91 91),(R u109 Z2316 109),Z3618,(R Z6928 u16 16)⟩,⟨Z1142,(R u113 Z2612 113),(R (R (R (R Z4822 u8 8) u23 23) u72 72) u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨Z1572,Z2869,(R (R Z5339 u23 23) u87 87),(R (R Z7848 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z2978,Z5503⟩,⟨(R u107 Z551 107),(R u109 (R u107 Z2141 107) 109),Z3263,Z6082⟩,⟨Z1025,(R u109 (R u107 Z2421 107) 109),Z3800,Z7032⟩,⟨(R (R Z1250 u72 72) u87 87),(R u49 Z2682 49),(R (R Z4897 u8 8) u72 72),(R (R Z7566 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1833 u97 97),(R u107 Z3033 107),(R (R Z5574 u23 23) u87 87)⟩,⟨(R u109 Z663 109),(R u107 Z2229 107),Z3489,(R (R (R Z6597 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1089 u81 81) u87 87),(R u113 Z2512 113),Z3875,(R Z7261 u30 30)⟩,⟨(R (R u27 Z1383 27) u28 28),Z2775,(R (R Z5231 u23 23) u87 87),(R (R (R Z7659 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R u38 Z1959 38),(R u45 Z3108 45),Z5734⟩,⟨(R u26 Z894 26),(R u107 Z2273 107),Z3569,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨Z1122,(R u113 Z2555 113),(R (R (R (R Z4785 u8 8) u23 23) u72 72) u87 87),(R Z7328 u16 16)⟩,⟨Z1516,Z2840,Z5302,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩⟩,⟨⟨Z344,Z2054,Z3191,Z5797⟩,⟨Z992,(R u109 Z2323 109),Z3708,(R (R Z6958 u64 64) u128 128)⟩,⟨Z1147,(R u113 Z2617 113),(R (R Z4849 u8 8) u72 72),(R (R Z7422 u64 64) u128 128)⟩,⟨(R u27 Z1578 27),Z2876,Z5371,(R u27 Z1578 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13450 ok13450)
