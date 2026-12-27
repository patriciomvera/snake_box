import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s22143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870335869190202) (lf 57349) (lf 57349)) (node (lf 15637749897) (lf 7822203208151649861676) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 7231970430594467725324) (lf 57729259970569) (lf 57729259970569)) (lf 16443547861)) (node (node (lf 900812294652502148) (lf 5100797968) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34637904994347) (lf 9150539919346505515054) (lf 34637904994347) (lf 34637904994347)) (node (lf 64327135043605) (lf 747687708834709540) (lf 64327135043605) (lf 64327135043605)) (lf 3391773)) (node (node (lf 5704491029) (lf 954849988058529820) (lf 5704491029) (lf 5704491029)) (node (lf 102266796662930) (lf 954876377143345230) (lf 102266796662930) (lf 102266796662930)) (node (lf 12986944728738600517712) (lf 6936768495413189017636) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457353)) (node (node (lf 855771350710796430) (lf 7600833264370896437278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026797) (lf 8560081958509419560968) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315742763) (lf 9002866889763781591090) (lf 7315742763) (lf 7315742763)) (lf 4295254032))) (node (node (node (lf 1089541) (lf 13087014988) (lf 1089541) (lf 1089541)) (node (lf 1053944579064430763) (lf 9150422824656682041388) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8560262142083443753096) (lf 792721504877281294) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16712130805)) (node (node (lf 42334217707533) (lf 774702701744455704) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 100062001201206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2023641) (lf 882796797167697958) (lf 2023641) (lf 2023641)) (lf 3211559)) (node (node (lf 12282175639) (lf 94564442800156) (lf 12282175639) (lf 12282175639)) (node (lf 1387172460931350548) (lf 116010423418930) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 7047258181) (lf 6494019617145101828134) (lf 7047258181) (lf 7047258181)) (lf 3490133)) (node (node (lf 125355869667493) (lf 9150422816960100646942) (lf 125355869667493) (lf 125355869667493)) (node (lf 35738356211759) (lf 9002947931467330224136) (lf 35738356211759) (lf 35738356211759)) (lf 15906726061) (lf 107212585041944))) (node (node (node (lf 13221601413) (lf 102258473926672) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 7822347323339725979692) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 8781496933888400261134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577847487)) (node (node (lf 81605370723237347941498886) (lf 7379472332187444281368) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 954865381221695546) (lf 131404458746023) (lf 131404458746023)) (node (lf 8120901657) (lf 882802294725836848) (lf 8120901657) (lf 8120901657)) (lf 3244337)) (node (node (lf 14563942553) (lf 1116992771199516700) (lf 14563942553) (lf 14563942553)) (node (lf 105015642841255) (lf 8707493781512778776584) (lf 105015642841255) (lf 105015642841255)) (node (lf 7449944167) (lf 9003056034351061729318) (lf 7449944167) (lf 7449944167)) (lf 3178857)) (node (node (lf 1035927981531660455) (lf 6862963506918730334248) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12819226783) (lf 801728703997820940) (lf 12819226783) (lf 12819226783)) (lf 16040714415) (lf 900827138461597726))) (node (node (node (lf 13356032135) (lf 92365419511824) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 900815587818078254) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412305) (lf 8560027921910960783380) (lf 53331750412305) (lf 53331750412305)) (lf 3178761)) (node (node (lf 10035389073414974177288) (lf 927825091357048856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11215908654132681342992) (lf 6443073600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1810635) (lf 1062952876890751036) (lf 1810635) (lf 1810635)) (lf 3195197)) (node (node (lf 10478164998020038606860) (lf 116553870311452) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94902964506261946789871642) (lf 936836692550746120) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 13282128667113555558440) (lf 8781451916583824146480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375481)) (node (node (lf 97318121824421) (lf 7600896320263237877800) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 6936723446222775697420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 130857723101360) (lf 954870334929666092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5100797987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 7379517379178834346028) (lf 58827026571307) (lf 58827026571307)) (node (lf 99135754527527676485877768) (lf 8781496932788888633356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7986896951)) (node (node (lf 9597722763) (lf 136347495432208) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 837769591349788726) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470204565) (lf 846766900637040676) (lf 134704470204565) (lf 134704470204565)) (lf 3522845)) (node (node (lf 116558434312338) (lf 783718697226534940) (lf 116558434312338) (lf 116558434312338)) (node (lf 4094058533) (lf 950356287525617672) (lf 4094058533) (lf 4094058533)) (node (lf 1892581) (lf 7010564478907416199204) (lf 1892581) (lf 1892581)) (lf 3457357)) (node (node (lf 1319064) (lf 6715398556030482104350) (lf 1319064) (lf 1319064)) (node (lf 33539064438813) (lf 7010609499510527197192) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040943819) (lf 7674728343549600366652) (lf 16040943819) (lf 16040943819)) (lf 116561319460880))) (node (node (node (lf 4630585349) (lf 1117005970372755534) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 954857684640202796) (lf 1417261) (lf 1417261)) (node (lf 1053955576127045770) (lf 1044923084010487822) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712016089)) (node (node (lf 81000834017453136196747268) (lf 83567984214040) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403519221931) (lf 9150512902146787754038) (lf 131403519221931) (lf 131403519221931)) (node (lf 1630359) (lf 1098969579281874982) (lf 1630359) (lf 1630359)) (lf 3457321)) (node (node (lf 1253401) (lf 95661806960668) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 950362886474530852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7315693605) (lf 7010555472807673069606) (lf 7315693605) (lf 7315693605)) (lf 3318163)) (node (node (lf 1368103) (lf 954849988058808350) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 720657313635139596) (lf 34638576148511) (lf 34638576148511)) (lf 1957999) (lf 107214597963804))) (node (node (node (lf 7231862348606289805445) (lf 116553869918224) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 9150539918246993887276) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967695) (lf 792721505279934484) (lf 131405666967695) (lf 131405666967695)) (lf 16510730430)) (node (node (lf 927837190347636870) (lf 774702705234247704) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959233624260750) (lf 927843784262795322) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885001) (lf 1098975076840013872) (lf 16711885001) (lf 16711885001)) (lf 3424565)) (node (node (lf 3959660571) (lf 109955995140124) (lf 3959660571) (lf 3959660571)) (node (lf 16711606425) (lf 7674485120582419595272) (lf 16711606425) (lf 16711606425)) (node (lf 16577798375) (lf 8560081977201117233194) (lf 16577798375) (lf 16577798375)) (lf 3342697)) (node (node (lf 1384489) (lf 7600833269868454576168) (lf 1384489) (lf 1384489)) (node (lf 4362592305) (lf 1044923083876270092) (lf 4362592305) (lf 4362592305)) (lf 16040960209) (lf 107212987695134))) (node (node (node (lf 40133852274697) (lf 94564442800144) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577741) (lf 95663954591790) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 8707628896098669903892) (lf 53331750363153) (lf 53331750363153)) (lf 3293453)) (node (node (lf 3422724115) (lf 7822320290746845429784) (lf 3422724115) (lf 3422724115)) (node (lf 11879702701) (lf 1117005965339246656) (lf 11879702701) (lf 11879702701)) (node (lf 120960373571738) (lf 1062953976402378814) (lf 120960373571738) (lf 120960373571738)) (lf 3440961)) (node (node (lf 10551960965571011592206) (lf 113256140750876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105016045559979) (lf 7674584199774221926408) (lf 105016045559979) (lf 105016045559979)) (node (lf 16712016103) (lf 7674692308155511570480) (lf 16712016103) (lf 16712016103)) (lf 3473785)) (node (node (lf 11879653543) (lf 92364077531176) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276495052932) (lf 6936741460621285212172) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7852679219) (lf 107214061174830)))) (node (node (node (node (lf 1597573) (lf 13087014976) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622626) (lf 819749696624312364) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668906181) (lf 8707718963693170966540) (lf 128107668906181) (lf 128107668906181)) (lf 16712130743)) (node (node (lf 11476787339) (lf 116553870311440) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 100060658925622) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 1044925284241702948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473695)) (node (node (lf 2080579607) (lf 927833887449874460) (lf 2080579607) (lf 2080579607)) (node (lf 7852154917) (lf 950362884863918092) (lf 7852154917) (lf 7852154917)) (node (lf 1925351) (lf 7010609514903689986084) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 417827) (lf 783713203023888414) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 8707709954294892953608) (lf 4094009373) (lf 4094009373)) (node (lf 1941613) (lf 8707800054874742849596) (lf 1941613) (lf 1941613)) (lf 878288798956634136))) (node (node (node (lf 4630683653) (lf 83564762955792) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 7600959372857044434988) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 6936723447322287325198) (lf 44535388872717) (lf 44535388872717)) (lf 16443613405)) (node (node (lf 11543879818) (lf 6346391613663047041048) (lf 11543879818) (lf 11543879818)) (node (lf 105015240155279) (lf 102259682181178) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510288981) (lf 855777398426681386) (lf 6510288981) (lf 6510288981)) (lf 3309867)) (node (node (lf 1261056275853246472) (lf 95663954444316) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819292339) (lf 1044951123838697520) (lf 12819292339) (lf 12819292339)) (node (lf 16443580645) (lf 8560090982201348735014) (lf 16443580645) (lf 16443580645)) (lf 3473761)) (node (node (lf 88858040197222780681601030) (lf 954849988058906654) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309471) (lf 6936642381429482881036) (lf 105015911309471) (lf 105015911309471)) (lf 1958123) (lf 113262784528412))) (node (node (node (lf 2617368583) (lf 86865713807376) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 819750796135940142) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416623758) (lf 882793497827508244) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3187075)) (node (node (lf 26939175854093) (lf 837753097870065688) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622121) (lf 1116994970223116346) (lf 35737416622121) (lf 35737416622121)) (node (lf 1007709) (lf 936846589766008882) (lf 1007709) (lf 1007709)) (lf 3408183)) (node (node (lf 12550660251) (lf 6442975260) (lf 12550660251) (lf 12550660251)) (node (lf 16644489368) (lf 8707529810309797806088) (lf 16644489368) (lf 16644489368)) (node (lf 16040911015) (lf 7010609518202224869418) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 26940786663433) (lf 783718698434543656) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 6272631652368769122316) (lf 581699) (lf 581699)) (lf 16040730801) (lf 107213658783784))) (node (node (node (lf 79791760605869319544422404) (lf 1116988373152940048) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 7822320302841473335342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 696403) (lf 8560081965106489327636) (lf 696403) (lf 696403)) (lf 3490065)) (node (node (lf 12013707411) (lf 7822347312344609701912) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 954873077803089992) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 6567788577942053109796) (lf 6510321693) (lf 6510321693)) (lf 3178821)) (node (node (lf 86441664369572064459407374) (lf 136347495694364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 7674593206973476683784) (lf 105015911211163) (lf 105015911211163)) (node (lf 15638241449) (lf 9002857881465015205936) (lf 15638241449) (lf 15638241449)) (lf 3383707)) (node (node (lf 11879653541) (lf 1116985074618204200) (lf 11879653541) (lf 11879653541)) (node (lf 15503794375) (lf 6567833600744187363340) (lf 15503794375) (lf 15503794375)) (lf 1108019665060905138) (lf 107214598045750)))) (node (node (node (node (lf 1204363) (lf 109964249792584) (lf 1204363) (lf 1204363)) (node (lf 96218878664843) (lf 837764093791649836) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769540) (lf 720657313769357326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781943)) (node (node (lf 1155085) (lf 1117005965339246608) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 7822320307239519846454) (lf 61026049810447) (lf 61026049810447)) (node (lf 581655) (lf 792724804620124198) (lf 581655) (lf 581655)) (lf 3195173)) (node (node (lf 3691175943) (lf 819749693805658140) (lf 3691175943) (lf 3691175943)) (node (lf 7852236821) (lf 116009215361044) (lf 7852236821) (lf 7852236821)) (node (lf 1089999768121016514) (lf 8707709969688055742500) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375445)) (node (node (lf 125905692598437) (lf 819742000042917918) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 7674728314962298044424) (lf 1564735) (lf 1564735)) (node (lf 13429720636300764741676) (lf 8707908142365311565886) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 107212584779800))) (node (node (node (lf 11074084997) (lf 1116976278524854288) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 927836086473424940) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947084) (lf 7231970431693979353102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16376496348)) (node (node (lf 25840603766799) (lf 6420241640352802766872) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105904783) (lf 1116994970222854202) (lf 105015105904783) (lf 105015105904783)) (node (lf 6510288969) (lf 1098971778305130538) (lf 6510288969) (lf 6510288969)) (lf 3506479)) (node (node (lf 10805780629) (lf 900819985864507420) (lf 10805780629) (lf 10805780629)) (node (lf 12819292311) (lf 6493884492663606050824) (lf 12819292311) (lf 12819292311)) (node (lf 15906676901) (lf 8560136018197622521894) (lf 15906676901) (lf 15906676901)) (lf 3162467)) (node (node (lf 88859811120685952352403462) (lf 9150539910550412492830) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819325087) (lf 738678309214519308) (lf 12819325087) (lf 12819325087)) (lf 16040911055) (lf 878296495940796446))) (node (node (node (lf 13355786375) (lf 783718697226534928) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 837765193303277614) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 1098966279941685268) (lf 53331750412365) (lf 53331750412365)) (lf 3293443)) (node (node (lf 26939175837705) (lf 7822257240352062128152) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 109957605818432) (lf 35737416572945) (lf 35737416572945)) (node (lf 614427) (lf 1098976176351641650) (lf 614427) (lf 614427)) (lf 3391803)) (node (node (lf 33537050976269) (lf 954873077803057180) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 792721504474628104) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 8707746001783609655338) (lf 1908841) (lf 1908841)) (lf 3342703)) (node (node (lf 57727649128485) (lf 9150404808059149271080) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 8560027917512914272268) (lf 1613893) (lf 1613893)) (lf 15638077617) (lf 107213926957100))) (node (node (node (lf 756688309476966532) (lf 102258876825616) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709974640019669132) (lf 1116988373153185838) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 7231970434992514236436) (lf 1728707) (lf 1728707)) (lf 3408153)) (node (node (lf 1946361877) (lf 86865713807388) (lf 1946361877) (lf 1946361877)) (node (lf 63225610002451) (lf 954876376337989708) (lf 63225610002451) (lf 63225610002451)) (node (lf 1810645) (lf 6494019616045590200356) (lf 1810645) (lf 1810645)) (lf 3342661)) (node (node (lf 720663361889681550) (lf 6715389548831227346974) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 846779546229620890) (lf 7674611221371986198536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15638012073) (lf 7010609522600271380530) (lf 15638012073) (lf 15638012073)) (lf 107213926793232)) (node (node (lf 15637749925) (lf 783720897457799212) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 8707655913298387664908) (lf 1646665) (lf 1646665)) (lf 16712114419) (lf 1116999922186387510))))) (node (node (node (node (node (lf 155653) (lf 107214866743354) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 783720899605282860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874249) (lf 7674692288364302270476) (lf 57729796874249) (lf 57729796874249)) (lf 1117027414004498644)) (node (node (lf 1006739467) (lf 113254932676624) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 1116988373153349678) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632900) (lf 765702107344224292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3440925)) (node (node (lf 117108257235077) (lf 86867861291036) (lf 117108257235077) (lf 117108257235077)) (node (lf 133053390700723) (lf 9150539936938691559502) (lf 133053390700723) (lf 133053390700723)) (node (lf 843877) (lf 8560081973902582349860) (lf 843877) (lf 843877)) (lf 3539273)) (node (node (lf 10805821592) (lf 7822194193255813709854) (lf 10805821592) (lf 10805821592)) (node (lf 35738222026781) (lf 8707655911099364409352) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449960491) (lf 8560145037491505184828) (lf 7449960491) (lf 7449960491)) (lf 4496818192))) (node (node (node (lf 872488965) (lf 136352529055820) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438154) (lf 900814488306450476) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5302231115) (lf 801728704132038670) (lf 5302231115) (lf 5302231115)) (lf 16712130793)) (node (node (lf 42333143932933) (lf 783709901133414424) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318524510375) (lf 1116992771199696950) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777815) (lf 936839992696242214) (lf 1777815) (lf 1777815)) (lf 3227943)) (node (node (lf 10671546515) (lf 1116987273641295900) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 116011094507580) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 6936741474914936373286) (lf 7047258149) (lf 7047258149)) (lf 3539285)) (node (node (lf 1026915284316102788) (lf 900806791725056030) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35738356211743) (lf 720654015100207116) (lf 35738356211743) (lf 35738356211743)) (lf 1941733) (lf 1116999920173121560))) (node (node (node (lf 11074183301) (lf 4295196688) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 927836087681400876) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 738678309751390228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2015470)) (node (node (lf 113811198828687) (lf 774702703892070424) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 102261024456762) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564368585) (lf 936845490254381104) (lf 14564368585) (lf 14564368585)) (lf 3195187)) (node (node (lf 14563877001) (lf 102258876825628) (lf 14563877001) (lf 14563877001)) (node (lf 9076653868811560468630) (lf 720654014831771656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 6567833617236861780010) (lf 7047274535) (lf 7047274535)) (lf 3211625)) (node (node (lf 1035923583082487942) (lf 774711499179786280) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 860289795624386718) (lf 846764700271607820) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040943791) (lf 107212987531294))) (node (node (node (lf 7305658333200028598407) (lf 783720896249823248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 95662612414510) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 6494001592850987663380) (lf 53331750395977) (lf 53331750395977)) (lf 3293449)) (node (node (lf 10035389090457605750796) (lf 954846689523925016) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11215908654132681310224) (lf 136347495530560) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810587) (lf 1071960076145508412) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 6443073564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665770) (lf 6125057697579801018376) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108807751456828358694338600) (lf 9002812845468741419056) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408249)) (node (node (lf 11342766245) (lf 837761896110571560) (lf 11342766245) (lf 11342766245)) (node (lf 117111478853765) (lf 7010510422517748121612) (lf 117111478853765) (lf 117111478853765)) (lf 130857454665904) (lf 107213927219244)))) (node (node (node (node (lf 1106053) (lf 5100822592) (lf 1106053) (lf 1106053)) (node (lf 32438747488267) (lf 819749695282135084) (lf 32438747488267) (lf 32438747488267)) (node (lf 128106595147973) (lf 9002857861673805905932) (lf 128106595147973) (lf 128106595147973)) (lf 16712130803)) (node (node (lf 10403029131) (lf 954873077803057168) (lf 10403029131) (lf 10403029131)) (node (lf 61027123601455) (lf 837769592691966006) (lf 61027123601455) (lf 61027123601455)) (node (lf 9003002018649834406084) (lf 855774099891798052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3359007)) (node (node (lf 116558232961156) (lf 837761893560287260) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094058517) (lf 950362884595482632) (lf 4094058517) (lf 4094058517)) (node (lf 1925349) (lf 7674647265562168016932) (lf 1925349) (lf 1925349)) (lf 3490125)) (node (node (lf 303139) (lf 6862972508620426952734) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 7231970428395444469768) (lf 4362575917) (lf 4362575917)) (node (lf 16040943787) (lf 8707746011679214305340) (lf 16040943787) (lf 16040943787)) (lf 13087014928))) (node (node (node (lf 2483134469) (lf 116561319559252) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 94564442964012) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 1062937482520002574) (lf 59928551710789) (lf 59928551710789)) (lf 1121531563521933528)) (node (node (lf 94567463469188) (lf 927825091356753944) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155303) (lf 954863183003811894) (lf 105015240155303) (lf 105015240155303)) (node (lf 2023575) (lf 792727003643379754) (lf 2023575) (lf 2023575)) (lf 3162411)) (node (node (lf 1261021641035644936) (lf 95662612267036) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 1062965521542905892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852564549) (lf 7674638259462424887334) (lf 7852564549) (lf 7852564549)) (lf 3375457)) (node (node (lf 30239724216359) (lf 86867861569566) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576082975) (lf 6051198665889813790732) (lf 34638576082975) (lf 34638576082975)) (lf 1648378493627318318) (lf 107214866432028))) (node (node (node (lf 1105927) (lf 6442680336) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 1116987273641721900) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 801728704534691860) (lf 131405532717199) (lf 131405532717199)) (lf 16510730430)) (node (node (lf 927837191354310794) (lf 9150359763266782461976) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1450033) (lf 9150512904345811009594) (lf 1450033) (lf 1450033)) (node (lf 14564270233) (lf 846774597218435122) (lf 14564270233) (lf 14564270233)) (lf 3506485)) (node (node (lf 3959676955) (lf 5100797980) (lf 3959676955) (lf 3959676955)) (node (lf 16711491737) (lf 720657313366704136) (lf 16711491737) (lf 16711491737)) (node (lf 15638257863) (lf 8707655929791062081578) (lf 15638257863) (lf 15638257863)) (lf 3178861)) (node (node (lf 26940786663461) (lf 7822194198753371848744) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575921) (lf 1062937482385784844) (lf 4362575921) (lf 4362575921)) (lf 16040960177) (lf 1116999920575774750))) (node (node (node (lf 40134926016521) (lf 1116987273641295888) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 1116988373153087534) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 6567833605142233874452) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293455)) (node (node (lf 82814444134824463330082835) (lf 900803494800850968) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702697) (lf 116554675683392) (lf 11879702697) (lf 11879702697)) (node (lf 1810525) (lf 1071961175657136190) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 10551960982613777399830) (lf 1117005965339246620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399648939) (lf 8560027915313891016712) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904835915945) (lf 8560136023695180660784) (lf 136904835915945) (lf 136904835915945)) (lf 3187075)) (node (node (lf 128104984289447) (lf 927833887450071080) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 7231889365801174908940) (lf 5302198343) (lf 5302198343)) (lf 16577896691) (lf 107214061436974)))) (node (node (node (node (lf 1138823) (lf 136352529055808) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 7674728317161321299980) (lf 128106595131529) (lf 128106595131529)) (lf 2023667)) (node (node (lf 13624270987) (lf 6443073552) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 954863182198341686) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 1062939682751217700) (lf 729159) (lf 729159)) (lf 3490079)) (node (node (lf 3691192343) (lf 92365419511836) (lf 3691192343) (lf 3691192343)) (node (lf 7852154901) (lf 950363984375562252) (lf 7852154901) (lf 7852154901)) (node (lf 1990887) (lf 7231970443788607258660) (lf 1990887) (lf 1990887)) (lf 3490127)) (node (node (lf 1351717) (lf 6863008537417445982238) (lf 1351717) (lf 1351717)) (node (lf 11658630518499585654812) (lf 8781496930589865377800) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 59930564993069) (lf 8707908141265799938108) (lf 59930564993069) (lf 59930564993069)) (lf 878296495538143256))) (node (node (node (lf 4630814725) (lf 783709901133381648) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 7822320301741961707564) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162573) (lf 6936741461720796839950) (lf 59928820162573) (lf 59928820162573)) (lf 16443613373)) (node (node (lf 94567463469188) (lf 7822131139562495524888) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015105904807) (lf 927843783054721082) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973385289) (lf 882798996190953514) (lf 5973385289) (lf 5973385289)) (lf 3326251)) (node (node (lf 10268893333) (lf 1116988373152940060) (lf 10268893333) (lf 10268893333)) (node (lf 12282388647) (lf 5460866824533992112136) (lf 12282388647) (lf 12282388647)) (node (lf 15638241477) (lf 7010609516003201613862) (lf 15638241477) (lf 15638241477)) (lf 3490145)) (node (node (lf 88859811120685952419553314) (lf 1116979577060163614) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819325111) (lf 7231790286609372577804) (lf 12819325111) (lf 12819325111)) (lf 16040943823) (lf 116561319460892))) (node (node (node (lf 9597689991) (lf 86867861291024) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 9150404811357684154414) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071970524325265550) (lf 936836693356052500) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3195139)) (node (node (lf 26939175854089) (lf 7379535382582227583000) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189333009) (lf 109956263641152) (lf 26941189333009) (lf 26941189333009)) (node (lf 761883) (lf 1044932980823097394) (lf 761883) (lf 761883)) (lf 3424567)) (node (node (lf 12550627475) (lf 136347495432220) (lf 12550627475) (lf 12550627475)) (node (lf 136351657033880) (lf 738678308946083848) (lf 136351657033880) (lf 136351657033880)) (node (lf 16577781927) (lf 8560136020396645777450) (lf 16577781927) (lf 16577781927)) (lf 3342701)) (node (node (lf 57727649128487) (lf 783718699239850024) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 6493992581253686394892) (lf 1614019) (lf 1614019)) (lf 15906709713) (lf 878297596391964716))) (node (node (node (lf 92919001325703) (lf 100059853537296) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488486564) (lf 900815589428756526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 942163) (lf 8707655917696434176020) (lf 942163) (lf 942163)) (lf 3522833)) (node (node (lf 7748434236364146507923) (lf 954846690329395224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 9150512912042392404040) (lf 3959873587) (lf 3959873587)) (node (lf 6241820749) (lf 6936723459416915230756) (lf 6241820749) (lf 6241820749)) (lf 3195205)) (node (node (lf 105014166282395) (lf 6346436652957855711262) (lf 105014166282395) (lf 105014166282395)) (node (lf 855787295844221098) (lf 8560036922513145774088) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904835899561) (lf 8707718983484380266544) (lf 136904835899561) (lf 136904835899561)) (lf 107212584452112)) (node (node (lf 97318121808009) (lf 954855486422417448) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 6936768482219049484300) (lf 13490512007) (lf 13490512007)) (lf 2007157) (lf 927848737836482614)))) (node (node (node (node (lf 1597579) (lf 1117002671837872200) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 7600896322462261133356) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560226109437932765320) (lf 738678309348737038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2039929)) (node (node (lf 42332338626571) (lf 116554675683344) (lf 42332338626571) (lf 42332338626571)) (node (lf 61027123585063) (lf 900819987475267638) (lf 61027123585063) (lf 61027123585063)) (node (lf 974871) (lf 801732003874881574) (lf 974871) (lf 974871)) (lf 3227941)) (node (node (lf 10268893331) (lf 94562295316508) (lf 10268893331) (lf 10268893331)) (node (lf 7852040213) (lf 950356288330924052) (lf 7852040213) (lf 7852040213)) (node (lf 1876069) (lf 8781496945983028166692) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 125905424130181) (lf 9150404802561591132190) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356244535) (lf 8560226073697495678984) (lf 35738356244535) (lf 35738356244535)) (lf 13429720636300764741676) (lf 107212584878104))) (node (node (node (lf 13221568645) (lf 86863432089616) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 954857684640301100) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 7674692289463813898254) (lf 61028331806735) (lf 61028331806735)) (lf 16376496316)) (node (node (lf 43432789811215) (lf 6715389545532692463640) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458746027) (lf 7822320309438543102010) (lf 131404458746027) (lf 131404458746027)) (node (lf 8120967257) (lf 801737501433020464) (lf 8120967257) (lf 8120967257)) (lf 3522863)) (node (node (lf 10268876937) (lf 100060658843676) (lf 10268876937) (lf 10268876937)) (node (lf 16577454263) (lf 6936606350433440595976) (lf 16577454263) (lf 16577454263)) (node (lf 16443547845) (lf 8707709970787567370278) (lf 16443547845) (lf 16443547845)) (lf 3195235)) (node (node (lf 96218610196615) (lf 1116979577060327454) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015642808479) (lf 747685508469276684) (lf 105015642808479) (lf 105015642808479)) (lf 16040911023) (lf 878297595452440606))) (node (node (node (lf 11208351879) (lf 92363272028176) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 7600896323561772761134) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 6125057704176870785044) (lf 44535523155985) (lf 44535523155985)) (lf 3318163)) (node (node (lf 44531361882121) (lf 837753100017549336) (lf 44531361882121) (lf 44531361882121)) (node (lf 91880723694654925561987088) (lf 1117002666804314176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1007643) (lf 855787294031331388) (lf 1007643) (lf 1007643)) (lf 3440955)) (node (node (lf 10478020865789331144716) (lf 109957605818396) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638710399019) (lf 801728703729385480) (lf 34638710399019) (lf 34638710399019)) (node (lf 66527500738633) (lf 8707908131370195288106) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)) (node (node (lf 57727112224777) (lf 837761893963087912) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 8707601870102859120652) (lf 46734412161093) (lf 46734412161093)) (lf 130857723298000) (lf 94563100622883))) (node (node (node (lf 900803497552822404) (lf 102261024309264) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 7822347324439237607470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1990867) (lf 7674692292762348781588) (lf 1990867) (lf 1990867)) (lf 3424537)) (node (node (lf 46731190542357) (lf 900806791724777500) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031319406406267060242) (lf 116554675683404) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 794719) (lf 6936741473815424745508) (lf 794719) (lf 794719)) (lf 3293511)) (node (node (lf 855771900802187414) (lf 774706001621647390) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 855786745484361882) (lf 8707628889501600137224) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9150634525732254580904) (lf 7674692309255023198258) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 107214061027344)) (node (node (lf 128104447385737) (lf 7379481350381815316524) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852101) (lf 6936777489418304241676) (lf 48933703852101) (lf 48933703852101)) (lf 16443662549) (lf 107214866481210))))) (node (node (node (node (node (lf 90119) (lf 1116999922454822970) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 9150368781461153497132) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 8560136003903971360780) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2023543)) (node (node (lf 2885787659) (lf 116553870213136) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 837769590544482358) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762089264516544363790356) (lf 792723705108496420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3473693)) (node (node (lf 83572884127876) (lf 1116979577059786780) (lf 83572884127876) (lf 83572884127876)) (node (lf 133053122240658) (lf 1117009263874277460) (lf 133053122240658) (lf 133053122240658)) (node (lf 876647) (lf 8707655926492527198244) (lf 876647) (lf 876647)) (lf 3391821)) (node (node (lf 1319070) (lf 774706003769131038) (lf 1319070) (lf 1319070)) (node (lf 4094124077) (lf 6936777487219280986120) (lf 4094124077) (lf 4094124077)) (node (lf 16040960235) (lf 8707718990081450033212) (lf 16040960235) (lf 16040960235)) (lf 13086752784))) (node (node (node (lf 1409359877) (lf 954876383787122766) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204810) (lf 94563100786732) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15772278987) (lf 846764700405825550) (lf 15772278987) (lf 15772278987)) (lf 16712114409)) (node (node (lf 42334217805837) (lf 83567178907672) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155307) (lf 7822347328837284118582) (lf 105015240155307) (lf 105015240155307)) (node (lf 2023635) (lf 1062940782262845478) (lf 2023635) (lf 2023635)) (lf 3309863)) (node (node (lf 10671546503) (lf 819750793317302300) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 116011228725310) (lf 34638307680295) (lf 34638307680295)) (node (lf 7852630117) (lf 8707628905994274553894) (lf 7852630117) (lf 7852630117)) (lf 3473751)) (node (node (lf 125355601207428) (lf 86866519392286) (lf 125355601207428) (lf 125355601207428)) (node (lf 35738356146207) (lf 6567680478356856487948) (lf 35738356146207) (lf 35738356146207)) (lf 15906676909) (lf 107212987154460))) (node (node (node (lf 13221666949) (lf 109955994845200) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350157) (lf 9150512896649229615148) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967755) (lf 747685509006147604) (lf 131405666967755) (lf 131405666967755)) (lf 2015422)) (node (node (lf 783713206178758790) (lf 7600833261072361553944) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 1116994970222952506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711885013) (lf 1044931881311469616) (lf 16711885013) (lf 16711885013)) (lf 3375413)) (node (node (lf 7969714099905612644488) (lf 102261024309276) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282306713) (lf 6567680476157833232392) (lf 12282306713) (lf 12282306713)) (node (lf 7449927719) (lf 6936768498711723900970) (lf 7449927719) (lf 7449927719)) (lf 3228009)) (node (node (lf 1035927981128999046) (lf 7379472340983537303592) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356260913) (lf 882793497290637324) (lf 35738356260913) (lf 35738356260913)) (lf 16040714415) (lf 927848736225869854))) (node (node (node (lf 1122313) (lf 94562295316496) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 927837185984954414) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388905489) (lf 8560036929110215540756) (lf 44535388905489) (lf 44535388905489)) (lf 3178765)) (node (node (lf 10035389090457605750792) (lf 83569326686232) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 954876376337989696) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728715) (lf 1098981673909780540) (lf 1728715) (lf 1728715)) (lf 3375425)) (node (node (lf 10478164998020038557708) (lf 136347495530524) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94905178124558541550665754) (lf 6493992579054663139336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196222757367775272) (lf 7010609521500759752752) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424633)) (node (node (lf 92919941079177) (lf 9150422822457658785832) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276696404162) (lf 8707610877302113878028) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 129757943038128) (lf 1116999921515298860)))) (node (node (node (node (lf 1138821) (lf 13086851136) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 7600878308063751618604) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595147913) (lf 7231979437793722482700) (lf 128106595147913) (lf 128106595147913)) (lf 2040055)) (node (node (lf 11476770955) (lf 109957605818384) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 9150422830154240180278) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117540287063797563540) (lf 882795697656070180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3408159)) (node (node (lf 116558434312324) (lf 92363272028188) (lf 116558434312324) (lf 116558434312324)) (node (lf 7852236851) (lf 950349690724188172) (lf 7852236851) (lf 7852236851)) (node (lf 1990885) (lf 8560090981101837107236) (lf 1990885) (lf 1990885)) (lf 3359055)) (node (node (lf 319523) (lf 783713200876404766) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 7674692286165279014920) (lf 4362575901) (lf 4362575901)) (node (lf 15772246187) (lf 8781532987974186729532) (lf 15772246187) (lf 15772246187)) (lf 136352529055760))) (node (node (node (lf 4630618117) (lf 1117009268907638868) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 1116987273641459756) (lf 33538393350187) (lf 33538393350187)) (node (lf 42336231399437) (lf 6936714440123032567822) (lf 42336231399437) (lf 42336231399437)) (lf 8255332411)) (node (node (lf 9463480452) (lf 83569326391320) (lf 9463480452) (lf 9463480452)) (node (lf 97318524477583) (lf 9150539923744552026166) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108004269683425430) (lf 801734202898137130) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195179)) (node (node (lf 1261056275853262868) (lf 927837185984806940) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512780695877238806) (lf 950362887279837232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778560549) (lf 8560081975002093977638) (lf 6778560549) (lf 6778560549)) (lf 3408225)) (node (node (lf 30239724199943) (lf 1116979577060065310) (lf 30239724199943) (lf 30239724199943)) (node (lf 34638307647519) (lf 6124985642184786214924) (lf 34638307647519) (lf 34638307647519)) (lf 13503516619794991923246) (lf 13086752796))) (node (node (node (lf 1006706695) (lf 136347495137296) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 6863008546213539004462) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 846764700808478740) (lf 131405532684431) (lf 131405532684431)) (lf 8120967233)) (node (node (lf 927837191354310790) (lf 6863008534118911098904) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622125) (lf 954865382027067450) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711884953) (lf 855781796473192498) (lf 16711884953) (lf 16711884953)) (lf 3522869)) (node (node (lf 10671579283) (lf 113254932676636) (lf 10671579283) (lf 10671579283)) (node (lf 12215189656) (lf 6936642379230459625480) (lf 12215189656) (lf 12215189656)) (node (lf 15638257831) (lf 7010564482205951082538) (lf 15638257831) (lf 15638257831)) (lf 3195245)) (node (node (lf 22542605918217) (lf 774711501327269928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 1071944681640542220) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040927441) (lf 878296496611885096))) (node (node (node (lf 40134926082057) (lf 95661806960656) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 900815588086579246) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 6936768486617095995412) (lf 14027448521) (lf 14027448521)) (lf 3375377)) (node (node (lf 10134659219) (lf 954846689524023320) (lf 10134659219) (lf 10134659219)) (node (lf 11879686313) (lf 1117009263874179136) (lf 11879686313) (lf 11879686313)) (node (lf 6510321749) (lf 1099008062188847212) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 10551960982613777399822) (lf 116554675683356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 103916399583387) (lf 6494001586253917896712) (lf 103916399583387) (lf 103916399583387)) (node (lf 16712016101) (lf 8707709976285125509168) (lf 16712016101) (lf 16712016101)) (lf 3219847)) (node (node (lf 15637749927) (lf 954855485616947240) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 8560054939110678544396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443662515) (lf 1116999921649516590)))) (node (node (node (node (lf 1204359) (lf 109964249628744) (lf 1204359) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 837764092986343468) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 8707745985290935238668) (lf 128107132035209) (lf 128107132035209)) (lf 2023655)) (node (node (lf 11476885643) (lf 136347495530512) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743823) (lf 100062001102902) (lf 34637770743823) (lf 34637770743823)) (node (lf 974937) (lf 1098968479770247204) (lf 974937) (lf 974937)) (lf 3522847)) (node (node (lf 3691175955) (lf 1116985074618007580) (lf 3691175955) (lf 3691175955)) (node (lf 4093943829) (lf 950367282910494732) (lf 4093943829) (lf 4093943829)) (node (lf 1990891) (lf 7674692301558441803812) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 88255274378863047984037892) (lf 819741997895434270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685107373) (lf 7674701293364533772296) (lf 12685107373) (lf 12685107373)) (node (lf 1639370194860933196) (lf 8781713131959281877052) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 878297595049787416))) (node (node (node (lf 9463472261) (lf 83567178874896) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 900814489917128748) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 6936768483318561112078) (lf 59928551661581) (lf 59928551661581)) (lf 16443482301)) (node (node (lf 11543879812) (lf 711652310450946072) (lf 11543879812) (lf 11543879812)) (node (lf 96218744414351) (lf 954865381221597242) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901717) (lf 1044928582776586282) (lf 8120901717) (lf 8120901717)) (lf 3359023)) (node (node (lf 10805780631) (lf 837769590141796380) (lf 10805780631) (lf 10805780631)) (node (lf 16577388723) (lf 720652915320127496) (lf 16577388723) (lf 16577388723)) (node (lf 15638241445) (lf 7231970444888118886438) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 7822347315643144585246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 8559955859918876213260) (lf 105015911243935) (lf 105015911243935)) (lf 16040943791) (lf 13087014940))) (node (node (node (lf 10134560903) (lf 1116979577059786768) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511147) (lf 837765192497971246) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 1062937482922655764) (lf 1712209) (lf 1712209)) (lf 3219847)) (node (node (lf 44531361898505) (lf 837753098675372056) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622097) (lf 927851479636181056) (lf 35737416622097) (lf 35737416622097)) (node (lf 778267) (lf 1062947379332612146) (lf 778267) (lf 778267)) (lf 3506487)) (node (node (lf 12550627467) (lf 109956263641116) (lf 12550627467) (lf 12550627467)) (node (lf 136351657033880) (lf 747685508200841224) (lf 136351657033880) (lf 136351657033880)) (node (lf 15503777959) (lf 8707709972986590625834) (lf 15503777959) (lf 15503777959)) (lf 3162479)) (node (node (lf 57727112241161) (lf 783718700582027304) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 6567779557548658819084) (lf 1630403) (lf 1630403)) (lf 15906709681) (lf 878301994438541356))) (node (node (node (lf 110511187370119) (lf 100062001020944) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 954858784151928878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 679955) (lf 9002803822876323872788) (lf 679955) (lf 679955)) (lf 3358995)) (node (node (lf 1220629) (lf 9150539907251877609496) (lf 1220629) (lf 1220629)) (node (lf 7717969971) (lf 954873078608461896) (lf 7717969971) (lf 7717969971)) (node (lf 6241820701) (lf 8560036937906308562980) (lf 6241820701) (lf 6241820701)) (lf 3227973)) (node (node (lf 105014166282383) (lf 756691603112132638) (lf 105014166282383) (lf 105014166282383)) (node (lf 855787295844221082) (lf 6494019600652427411464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16712016073) (lf 8707746005082144538672) (lf 16712016073) (lf 16712016073)) (lf 13086457872)) (node (node (lf 128104984289445) (lf 1116985074618466344) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 7231916387398939181068) (lf 15503843527) (lf 15503843527)) (lf 8121131093) (lf 954870335600754742)))) (node (node (node (node (lf 1597587) (lf 113262784528460) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 7822257251347178405932) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 747685508603494414) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8121131113)) (node (node (lf 24740957921293) (lf 1117009263874179088) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 9150485880549023481910) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038938879508502) (lf 846768000148668454) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326245)) (node (node (lf 10671562903) (lf 94563100622876) (lf 10671562903) (lf 10671562903)) (node (lf 1387172460931465252) (lf 116009483894820) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 7315726437) (lf 8707908128071660404772) (lf 7315726437) (lf 7315726437)) (lf 3424597)) (node (node (lf 125905692565637) (lf 837756396404949022) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356244527) (lf 8707800026287440527368) (lf 35738356244527) (lf 35738356244527)) (lf 1639370194458083372) (lf 927848735823216664))) (node (node (node (lf 10000375941) (lf 92361661317136) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 94564443062316) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 8560136005003482988558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16376365244)) (node (node (lf 43433863553039) (lf 6862963498122637312024) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384971407) (lf 900822186498523194) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288921) (lf 846773497706807344) (lf 6510288921) (lf 6510288921)) (lf 3178801)) (node (node (lf 14563877013) (lf 927841584031383580) (lf 14563877013) (lf 14563877013)) (node (lf 12282290327) (lf 7010393326728413020168) (lf 12282290327) (lf 12282290327)) (node (lf 16443547813) (lf 8781496947082539794470) (lf 16443547813) (lf 16443547813)) (lf 3309923)) (node (node (lf 127005875364007) (lf 6420241649148895789096) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 765699906978791436) (lf 12819292335) (lf 12819292335)) (lf 1958095) (lf 878304192522305566))) (node (node (node (lf 13355835527) (lf 92364077334544) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 837765194645454894) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 6493992585651732906004) (lf 53331750412361) (lf 53331750412361)) (lf 3350935)) (node (node (lf 44533509398541) (lf 900803493190172696) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215908654132681343016) (lf 113254932774976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 104576584825608356753915930) (lf 882808891795603516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506491)) (node (node (lf 10478164980977407000588) (lf 1117002666804314140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 33539064487979) (lf 846764700003172360) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500509225) (lf 6936777509209513541680) (lf 66527500509225) (lf 66527500509225)) (lf 3178869)) (node (node (lf 57727649128457) (lf 7379535391378320605224) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 6272640659568023879692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857723297968) (lf 94563100811308))) (node (node (node (lf 900812293645844612) (lf 1116994970222805008) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 927837187193028654) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 8560136008302017871892) (lf 1728659) (lf 1728659)) (lf 3522841)) (node (node (lf 5704458261) (lf 86866519113756) (lf 5704458261) (lf 5704458261)) (node (lf 133602945163411) (lf 1117009263874179148) (lf 133602945163411) (lf 133602945163411)) (node (lf 778319) (lf 8707628904894762926116) (lf 778319) (lf 778319)) (lf 3408201)) (node (node (lf 855771900802187406) (lf 7379472335485979164702) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548349) (lf 6936768480020026228744) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 7231979458684443410482) (lf 1925227) (lf 1925227)) (lf 107214597963792)) (node (node (lf 11879653513) (lf 783720898263105580) (lf 11879653513) (lf 11879653513)) (node (lf 57729796874309) (lf 8707664920497642422284) (lf 57729796874309) (lf 57729796874309)) (lf 16712114405) (lf 107214866579514))))) (node (node (node (node (node (lf 548871) (lf 109964249595968) (lf 548871) (lf 548871)) (node (lf 25841543503883) (lf 819749694476828716) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135164195684672269221896) (lf 8707709956493916209164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8121147447)) (node (node (lf 2885804043) (lf 6442975248) (lf 2885804043) (lf 2885804043)) (node (lf 26941189316623) (lf 7379535399074901999670) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 801730904363253796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3490077)) (node (node (lf 954846693886673028) (lf 774711497837576220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133053390676114) (lf 950336496316022792) (lf 133053390676114) (lf 133053390676114)) (node (lf 106994141370981130044981282) (lf 9002803831672416895012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440973)) (node (node (lf 10805821592) (lf 9150359766565317345310) (lf 10805821592) (lf 10805821592)) (node (lf 4094124061) (lf 7674647250169005228040) (lf 4094124061) (lf 4094124061)) (node (lf 15906726059) (lf 8781505966376422457404) (lf 15906726059) (lf 15906726059)) (lf 13086851088))) (node (node (node (lf 2483101701) (lf 113262784675918) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422538) (lf 927836086473326636) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15772246155) (lf 936836692953399310) (lf 15772246155) (lf 15772246155)) (lf 16712114393)) (node (node (lf 81000834017446539126980612) (lf 900803493189877784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 927841585239539766) (lf 97318524510351) (lf 97318524510351)) (node (lf 2023623) (lf 1071947981517602854) (lf 2023623) (lf 2023623)) (lf 3326247)) (node (node (lf 12282224791) (lf 837765192095219740) (lf 12282224791) (lf 12282224791)) (node (lf 11437260579116744491030) (lf 950356289404665892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7315693637) (lf 6936768496512700645414) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 125355869642884) (lf 927828389891932190) (lf 125355869642884) (lf 125355869642884)) (node (lf 34638576148527) (lf 6936615359831718608908) (lf 34638576148527) (lf 34638576148527)) (lf 1941677) (lf 107213926793244))) (node (node (node (lf 13221798021) (lf 113254932381712) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 954857685445673004) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858300559) (lf 765699907515662356) (lf 114912858300559) (lf 114912858300559)) (lf 1949886)) (node (node (lf 927828394254614662) (lf 7822194189957278826520) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8781505959783715651726) (lf 7822347331036307374138) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368537) (lf 1062946279820984368) (lf 14564368537) (lf 14564368537)) (lf 3391797)) (node (node (lf 2080612379) (lf 1116994970222805020) (lf 2080612379) (lf 2080612379)) (node (lf 16711606441) (lf 6936615357632695353352) (lf 16711606441) (lf 16711606441)) (node (lf 16040927463) (lf 7231916403891613597738) (lf 16040927463) (lf 16040927463)) (lf 3309929)) (node (node (lf 1035927981531652230) (lf 774711499985092648) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4362592317) (lf 936836692819181580) (lf 4362592317) (lf 4362592317)) (lf 16040960233) (lf 954870333990141982))) (node (node (node (lf 22541666230281) (lf 94563100622864) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915728511117) (lf 954858784151830574) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395921) (lf 8707610881700160389140) (lf 53331750395921) (lf 53331750395921)) (lf 3244301)) (node (node (lf 10035389090457605734408) (lf 1116976278525181976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524526761) (lf 113256140750912) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728667) (lf 1044939577892864062) (lf 1728667) (lf 1728667)) (lf 3408193)) (node (node (lf 1302559) (lf 954876376337989660) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 6936714436824497684488) (lf 105016045559987) (lf 105016045559987)) (node (lf 13282196222757233557544) (lf 7231970450385677025328) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3449251)) (node (node (lf 128104447402149) (lf 900812289283194920) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 6494019602851450667020) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1990771) (lf 878304193596047406)))) (node (node (node (node (lf 1204357) (lf 113262784528448) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035269) (lf 8560145011103226118156) (lf 128107132035269) (lf 128107132035269)) (lf 16712130791)) (node (node (lf 13624254603) (lf 1117002666804314128) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743847) (lf 900819985864589366) (lf 34637770743847) (lf 34637770743847)) (node (lf 9003002018649834406036) (lf 936838893184614436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3440927)) (node (node (lf 1237015) (lf 92364077334556) (lf 1237015) (lf 1237015)) (node (lf 3422855189) (lf 950350790235832332) (lf 3422855189) (lf 3422855189)) (node (lf 1876163) (lf 8707664933691781955620) (lf 1876163) (lf 1876163)) (lf 3440975)) (node (node (lf 352291) (lf 7822203200455068467230) (lf 352291) (lf 352291)) (node (lf 35738221912093) (lf 8560136001704948105224) (lf 35738221912093) (lf 35738221912093)) (node (lf 1071986469458493610) (lf 8560226102284798001212) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 107212584484888))) (node (node (node (lf 2483200005) (lf 136352529055840) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 900814488574951468) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 6494001589552452780046) (lf 59928820162629) (lf 59928820162629)) (lf 8255266875)) (node (node (lf 94567463469188) (lf 1116976278524887064) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403519221927) (lf 1116992771199860790) (lf 131403519221927) (lf 131403519221927)) (node (lf 1777753) (lf 846770199171924010) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 1261056275853262856) (lf 954858784151683100) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512784544503480342) (lf 950367285326413872) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15906709733) (lf 8707655927592038826022) (lf 15906709733) (lf 15906709733)) (lf 3440993)) (node (node (lf 56628540203047) (lf 7822320294045380313118) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309487) (lf 6493920523659648335884) (lf 105015911309487) (lf 105015911309487)) (lf 1648378493627121710) (lf 13086851100))) (node (node (node (lf 2617319431) (lf 756691601501437968) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 819750793988456494) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656582) (lf 855771900063236116) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3162371)) (node (node (lf 9346855575561) (lf 819738701508034584) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 9150539925943575281722) (lf 26941189365777) (lf 26941189365777)) (node (lf 761931) (lf 882803394237464626) (lf 761931) (lf 761931)) (lf 3359031)) (node (node (lf 10671579275) (lf 116553870213148) (lf 10671579275) (lf 10671579275)) (node (lf 16644489384) (lf 7674512142180183867400) (lf 16644489384) (lf 16644489384)) (node (lf 16040911047) (lf 8707664936990316838954) (lf 16040911047) (lf 16040911047)) (lf 3244397)) (node (node (lf 57727112241189) (lf 9150359772062875484200) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 1098966279404814348) (lf 565315) (lf 565315)) (lf 16040927409) (lf 107213658521640))) (node (node (node (lf 79791760605864921497911300) (lf 95663954444304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 7600959373956556062766) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027440328) (lf 7231916391796985692180) (lf 14027440328) (lf 14027440328)) (lf 3457297)) (node (node (lf 10403094675) (lf 83569326784536) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409704) (lf 136347495694400) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510321741) (lf 6494001601647080685604) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 1117009263874179100) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276715) (lf 6936723444023752441864) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638241481) (lf 8781496952580097933360) (lf 15638241481) (lf 15638241481)) (lf 3416479)) (node (node (lf 128104447402121) (lf 92365419708456) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 8707628891700623392780) (lf 13893181639) (lf 13893181639)) (lf 16577880243) (lf 878304194132918326)))) (node (node (node (node (lf 1597575) (lf 927851487487967304) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 7379535393577343860780) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906121) (lf 8707908114877520871436) (lf 128107668906121) (lf 128107668906121)) (lf 2023607)) (node (node (lf 13624500363) (lf 954876376337989648) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 1116992771199598646) (lf 61027123585067) (lf 61027123585067)) (node (lf 729111) (lf 765703206855852070) (lf 729111) (lf 729111)) (lf 3178789)) (node (node (lf 3691241495) (lf 783720896249823260) (lf 3691241495) (lf 3691241495)) (node (lf 7852236837) (lf 1044951121422778380) (lf 7852236837) (lf 7852236837)) (node (lf 1990851) (lf 8560136017098110894116) (lf 1990851) (lf 1990851)) (lf 3244369)) (node (node (lf 95119098552453) (lf 7822239229252087496734) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685099180) (lf 8707718961494147710984) (lf 12685099180) (lf 12685099180)) (node (lf 1639370194860933164) (lf 8707746012778725933118) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 878301993096364056))) (node (node (node (lf 10000343173) (lf 927825091356721168) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 9150485875051465343020) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 7010609502809062080526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906611389)) (node (node (lf 1171471) (lf 6346436649659320827928) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 102261024358458) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385241) (lf 1062942981286101034) (lf 5973385241) (lf 5973385241)) (lf 3440943)) (node (node (lf 10268893321) (lf 100059853537308) (lf 10268893321) (lf 10268893321)) (node (lf 12819292327) (lf 6272523563778688778248) (lf 12819292327) (lf 12819292327)) (node (lf 15906676933) (lf 7674692302657953431590) (lf 15906676933) (lf 15906676933)) (lf 3539297)) (node (node (lf 88859811120682653817520134) (lf 954849988864278558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325103) (lf 8707529812508821061644) (lf 12819325103) (lf 12819325103)) (lf 1958119) (lf 136352529055772))) (node (node (node (lf 11208302727) (lf 774711497837576208) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 7379535394676855488558) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 1071944682177413140) (lf 44535523156041) (lf 44535523156041)) (lf 3252619)) (node (node (lf 44533509398543) (lf 7600896311467144855576) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 954873077803057216) (lf 35737416605713) (lf 35737416605713)) (node (lf 1007691) (lf 1071954578587369522) (lf 1007691) (lf 1007691)) (lf 3359035)) (node (node (lf 837756402512576650) (lf 927851479636181020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16644374680) (lf 765699906710355976) (lf 16644374680) (lf 16644374680)) (node (lf 9076870068535266164902) (lf 8781496949281563050026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211631)) (node (node (lf 26940786647049) (lf 819747495453573160) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 6936714439023520940044) (lf 1663171) (lf 1663171)) (lf 15906513073) (lf 878304193461829676))) (node (node (node (lf 110512261243017) (lf 1116992771199516688) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486540) (lf 95663954690094) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 7674647256766074994708) (lf 1745107) (lf 1745107)) (lf 3375385)) (node (node (lf 46730922074131) (lf 756691601501437980) (lf 46730922074131) (lf 46730922074131)) (node (lf 7718002739) (lf 9150539933640156676168) (lf 7718002739) (lf 7718002739)) (node (lf 6241755165) (lf 9002758795676143108132) (lf 6241755165) (lf 6241755165)) (lf 3293509)) (node (node (lf 105014032031887) (lf 6420241643651337650206) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844155546) (lf 6936741458422261956616) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16712016041) (lf 8707908134668730171440) (lf 16712016041) (lf 16712016041)) (lf 107212987154448)) (node (node (lf 11342749833) (lf 6715398563727063498796) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 8560081960708442816524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13724918087124272316500) (lf 107214598307894)))) (node (node (node (node (lf 873778601320824964) (lf 116561319460940) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 837765199746654346) (lf 837764095133827116) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8560262142083443769480) (lf 765699907113009166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13872496543863466164312)) (node (node (lf 42333143965709) (lf 136347495694352) (lf 42333143965709) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 954863182198439990) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1777863) (lf 855775199403425830) (lf 1777863) (lf 1777863)) (lf 3162407)) (node (node (lf 10268893319) (lf 954857684640038940) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460931465236) (lf 116009618112550) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 7852597349) (lf 9003056033251550101540) (lf 7852597349) (lf 7852597349)) (lf 3473749)) (node (node (lf 94569275629700) (lf 837756398552432670) (lf 94569275629700) (lf 94569275629700)) (node (lf 35738356244511) (lf 8781587002582412951560) (lf 35738356244511) (lf 35738356244511)) (lf 1941739) (lf 954870333587488792))) (node (node (node (lf 11074117765) (lf 95660598853648) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 1116987273641558060) (lf 33538393350181) (lf 33538393350181)) (node (lf 100948774286038799349235726) (lf 8707709957593427836942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15839494332)) (node (node (lf 43433863667727) (lf 774702703086764056) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 9150485882748046737466) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901705) (lf 855780696961564720) (lf 8120901705) (lf 8120901705)) (lf 3211569)) (node (node (lf 10805780617) (lf 100062001020956) (lf 10805780617) (lf 10805780617)) (node (lf 16577388711) (lf 7674476113383164837896) (lf 16577388711) (lf 16577388711)) (node (lf 15369543845) (lf 8707718977986822127654) (lf 15369543845) (lf 15369543845)) (lf 3342691)) (node (node (lf 819750800968704134) (lf 6715389554328785485864) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819292319) (lf 792721504743063564) (lf 12819292319) (lf 12819292319)) (lf 1958063) (lf 107212987432990))) (node (node (node (lf 11208417415) (lf 927833887449874448) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059277) (lf 9150422825756193669166) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523123217) (lf 7674584206371291693076) (lf 44535523123217) (lf 44535523123217)) (lf 3514795)) (node (node (lf 44533509398537) (lf 83567984508952) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215841098488869093392) (lf 116553870311488) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810643) (lf 1044938478381236284) (lf 1810643) (lf 1810643)) (lf 3178813)) (node (node (lf 10478164998020038606868) (lf 113254932774940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638576115755) (lf 855771899257929736) (lf 34638576115755) (lf 34638576115755)) (node (lf 13282196222757368004648) (lf 8707664940288851722288) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3252619)) (node (node (lf 10920940892388331929608) (lf 837761894768394280) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 97926681115941660810297348) (lf 6494001588452941152268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1071986469257216176) (lf 107213927055404))) (node (node (node (lf 900812294652502150) (lf 109955995140112) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189349415) (lf 954858784957300782) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 8707908119275567382548) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 1946329093) (lf 927828389891653660) (lf 1946329093) (lf 1946329093)) (node (lf 133603213598867) (lf 136347495694412) (lf 133603213598867) (lf 133603213598867)) (node (lf 778271) (lf 6567833613938326896676) (lf 778271) (lf 778271)) (lf 3424585)) (node (node (lf 855771900802154638) (lf 774706002426953758) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362575931) (lf 7674638242969750470664) (lf 4362575931) (lf 4362575931)) (node (lf 7449976939) (lf 8707718984583891894322) (lf 7449976939) (lf 7449976939)) (lf 107214866432016)) (node (node (lf 15637815465) (lf 7600842279266732589100) (lf 15637815465) (lf 15637815465)) (node (lf 44535120437257) (lf 7010609501709550452748) (lf 44535120437257) (lf 44535120437257)) (lf 16712114389) (lf 927848738104918074))))))
set_option maxRecDepth 524288 in
private def p22143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b840018b9f0106069c285851b0a7214fc29e8225173a2e645d082470afe0f3c2f48b8d0a0e0da439d8b950caa0c9435081b28107083c5c381b916fe00fc0218b3f169e09241228313173a2e343198ba080071b8411481e316e20e4c1078b870392162c11182bd05762d245ca8051064a06c434f86a10ca2195437887410ca61b0c39d8003034e008401f804700862cfc5cc8b4f01060f3c0748008800707e45cd81e316e2150c1078b870392146c29c853f0a7a2e745cc8ba1079e17a42af850705f617d42c9800307c11b8611481b916fe003404681a7167e14e41248b9c872706e41c981e316d5153e2448b98872709f40dc8b7f03c607e45b88289050e2e7c5a4858b0122088c12e85e4843b0f5402e844d0a9e0fda107c20f169e010c10e81a70a1a367c078839284231604108421d841e2d3c0e481b9043a2de40f181f9078a2dc45b58b9b06460d042a18d9f0d5617b43288ba10e82147c2af861b16c204e41a84341845206e47098b7e85032de45bf8b6b05020d045ca43c596f208a40e481b91c2a2dfa10ec20f169e03c4021821d07260c0210ec259171a08a40788043039206e45bf836f043a2e541e286e10a2e007c02581e303f22dc45cd82850a8606d470fc2dd1bdf1a7c3b586bc8dc303c40218d9f07270d14082420f839206e45bf820f16f237bc114825904b62e3459f815906322e840f18b711c3e0dbc5ca8285078a0b7435f86550dc20e4a70fc5ed171a06e45bf830306622e541e289429bdf37bc285850d0a7a2e8418c8b8d06d60c1c00c82249bdf069c006800f1bde38661838515044937be0d3875d007e2cfc0dc8b7f06de0dac5ca8b8d02b20f1448d475d807e2cfc00681b916fe09141248b8d173a0dac705420f83722dfc70c820f0bef08bc1188b3f173a00fc154c539034d083e15483231c3207e45cd82050372078c5b5820f0a1a14e429f819b1bde0c145ce8b99003210d40578b3e841f38745d0851f03722dfc0d3800f007e011c1828b3f1732179c10784810d5619443ae861d0bed387629e85ed034e003c1824e19840a07240dc822903c607e45b58b9b1c322e742c0851d0422386e35586510e96370270cc22903722dfc136826f171a2cfc10786ab0ca21af41e582dc9c2f0f2c1c942a9840a07240dc8b7f055208a470ac1e303f22dc45b58b9b0a8606cc35086550d5a384e1078211167e16041378b9c855308140e481b916fe078c0fc8b7116d62e6c2a181b30d421954356820f167e00fc0d38539173a16041188210841f0214117820e83730aa40dc4e118d42383e3b686ac9c0f07841518e0f034614242858e069c1f002c00681c30a22088a332ce090cc938361e980470a7e0f9a705c587044938263b586aa9c0f070c333c01304450aa6132826104c6094c5ce8b8d167e2de41548667173214fc0f881a49c0b1d4439486689bf337b410a4df38ebe1bd2333c263167e00b41328b9d086a149c1e78261171a094c5bc82a9010a16040c7822903e20694286853d1742166c3a5874f0ca2195c35586f5042a0f841ac835d09022e1c6f98b4e855302142c0818f0452003c010804700862e645a783cf0a4e10d40ac80a90cca199c32886570d561bd410a83e106b20d742408b8717420a9e2f68306837307c47018b991bf206840218b4f007e2cfc010800f001a0f3c285850d0a3614d429c853d17362e745d0843509020f8437886f50ca2195c34f87390e9e06e45bc8581047a166a0dcc22304fa0aa415382a3173e2d245b8857f0a8201440c68507037217a41918305170d380e023853f034538063a78dfb8ebe1a6a5b4c30f16d237ec0d381a116fe07e40f187db173537fe2c68097044937ee6fd8b4f03e206840cf850b0a7a00345d0822506260c645c3836b171937f629e85ed060e003c0d34dfb808637e60f8819e9be703c418347dd81220b2c2ac81a70a1614e411182bd0bbd1f6e6f98b710ab20b2c0e9854304fa1f6c3ee800f004200fc0238043167e219c5cc8b4f0a4237dc5bc82bd0bc537de0428df50ca21a7c35581b3041e0c8c179835906022e1a6fac6650de202a408083e09be72dc416589fd16d60a1c1448b49173e37c6048858b044537be28d8539173a16041088ded8b321aac3b5874a90cf2cfc5a480d110cd37ae0c78051052206d26f4c7710d15033629b86388197032c00980cc9bcf17b43014de5809e150c0da4de3812e13a2380c75b0e012dae5b88b7f04fe2de2210c1d303962daa208c08d04ae02aa205c411081612b20a7c14f003d106e210849f083512261e984890a760fa26f0c58909d1377e21284e89bbb1cb42b3c76f0e3515962b385030ac9376e38e87670d053766278815d0a02375e340876f0e5937561c683cc9ba7108c21b4dd1991a07c46604713977207c45df465f8cbe1c4a6e7c217072a0dda228c3ef08a1373630b864b057a0dda6e5cb7d16de0a145c44dc98b16089a6e3c68b0ee219da1b2c149070e0d926e2c58d09d1370e1b68095044937062c085969b7f048c0a681809b7b0b0c0e34dbb9b7625141c089209b770e0c1c78a1e9b7313fc0a38daa9b6f05440bd4db5873636ce179832a9b63129c2508daf80ee10726d6c2f306fe0c7a6d5c3a31b53045c0b54da789de119c21b4da58116023c2744da38a16368602181a69b3f03c41824d9d831606526cdc03d0159) (ReplayFast.packedGroup 6 0x1a0c0af4b3f8c1a15a428c85b10c85274e2fc85fd0a31219e39a86928fbb375c0af47db8ede1a023afc68b0ee21b923aec1471b721d4e0af868b0ee219fa3a2c11d1b6d1cfe25e8500832b00cc0ca473b898204ba2a9c5550aa612b2355c6170c89193e2aa864e8bef17dc19f84ad0aaa1aaa2fbc1c1069e183c2fb46f780ae070a370c03d01651b7e04680ac8d870f2416e42e185c21afc3b6874d0b2d1a6e299840b0af5084634d875f0e9e165a0cdc18b06be08dc10840b583361a62058c0b1001a02d2333c5510b16199c0e345838b060a64043821283d70ab42a681eb03391abe043829104251ab60ba83c28d5701840e1459b8afe166a351c5050b311a7e00580c48cd31ca437b465d8a9e1a5a32bc03d0209195611483968ca70f3c24083de8ca315fc2cb464f80c207122fbc5550959122602284888bd317b46cf452b8ebe1d12288c6af05f637aa1f4c64f00110f1615a805b044614440e3434185160b7217bc65300110b6e3af874e850300fc0d3425d879e14ac24083e0841f0f4c1f441b980c212b20d9c59705ba066c3a641b1807e09ac0cf40038b02063c04284350005067602d81c283371db435f40838a7a0682001cded042500061a0800106b2000c0d8822903360694007819d1742020c153825d04da2e1c5bc835d17190676001819b034a010c5a7803f167e008400781b104520e4c5cc83cf068200041ac81b90a560c4c18c8b87171a0c0412c826d05022de45ce820f010a10d41098e091be9066e0d8822900060d04000853903362de40ce8b3f04d62e341ae8655170d06760d88229000614e40cd8b7903722e7429e8ba1041e067428d850907262e641e78341005a021421a85990e961d3c32886570d561bd410983e104fa2dac23f848103862d3c00a810a8363000c0dc8b7f0342067c29c803f173a0f1416d4003800607241a0800106b206e45bf81e303f22dc45cd8543036214f40d3800f004200fc0238043054e2cfc5cc8b4f170e0f3c290830b171a06cc5bc8b6b045e1b0a0d9c34100020d6429e81a7001e0a9c5c38043169e00fc59f8047001a06e45bf82250b0e2e7412485f6836307e45cd8003068200045d081b3170e17a45c6865506322de40d88b4e836707e45cd851f03c62dc42a1800303920d0400081b905ee0bcc1898b4f0086069c29c853f173a2e641e781b116f22dac2c081b30a0e1a843b6873a8363368c021834100020d64112808d0dc206c22f4c003068200041ac839680070d0400081b90452000c5bc85e9170e078c0fc8b6b173619545c6826b04da2cfc5ce80850b02147432dce1b042519561ac835b172a0cc418183010bda03c45d08319169d17a60018b7904520d0400082f306ba2e34135826d167e2e74042858116f207240dc81e303f22dc45b58b9b0a8606cc70882128bbf19743a9454f8ed61a7a1a0c18d16e2078c0c78b790682066c29c825d03410d060c88b87031e2de4114875d033d066e04182db03362e82000c1b916fe00041a082290342067c29c803f173a0f161248b3e868300040dc8b7f078a14e40d081a504da09bc12e800f00862e3459f8b79169e0c64185815917422e1c2f6830505020d0435586510dbe385a1e2c00107262e641e78b9d01062e84292820f05b6066c5bc83c5034a008401f8043167e2d3c04284351bea382410a43c58002020c5d082db03362de41078b9d0a4a0e4c5cc81b90a1a0f1459f826b171a0c3418c8b87169e37046cf874b050219443558340878b021421a8df88727011c29f81a485b7020c5d08b9d03722dfc70181a1033e2e642848535001600fc0218b9b167e2d3c21a886706261f6c2ef8b87066636f2107c08317422e740dc8b7f0afa15fc2c08b9f16f2066c701819f1732003401f8223167e0af421a886683372e740dc8b7f04b2096c5c68b3f061a0c645c38b4f008603c40d2850d0a6a14fc6cf830717362e641998331042e10d45b8819b1729020e5ce81b916fe14f40d081a5001e0044010803f008e010c59f8b99169e10d4041857d0afe16045cf8b7904b22e341858b870bda0a9c182851906de085c1998547172a2dc45cd819b83a60a144e94083973a149c21a83cf0a7a06e42cc874f0ea2195c32d86f50cd20f8423f8101015202145bc8259171a0c2c5c38de70c4a1792000c19b0002000e12e8002800f1a7c328874b0b2d000e0fc81b90bc900060cd800303f22e6c0f18b710a860e4c1078b8703922de41e2834105ea1ab432a86a1036a001c0008b9d0a3a020a000c1e316e207e45cd854303920e4c0cd8b7906821ab432a86a1036a001c00086ab0ca2083c5c38197000606e45bf826d04de2e3459f830b061a2d3c5d0854f0de2148416d83e108fe2d8409c810c85b71b7c35e8e17071a027c16d419b800607e45cd81e316e2150c1c9820f170e07242f4800f004200fc023819b00862cfc5cc8b4f079e14841858313171a2e843518b790d8737dc21a863317391a8e31985f797322cfc5ce843516d117a600181f91736078c5b885430726083c5c381a70a3614e429f853d173a2e645d083cf0bd2020c5bc81b10b27023405542fb8cae1a8a0d8c1a70a7e2e6429c8b9d03722dfc59f84350fba219a041c2110b021acc283865d0e7d000e0dc8b7f0452000c2fb8b78800708a40fc8b9b03c62dc42a18393041e2e1c0e481b916fe)) (q (ReplayFast.packedGroup 6 0x1dbc3408e3880d73994516832d0f9a28ac50a814909e225ec25d84ff0fb221940358a230562289c2308df913f10ac62de83ef08da190c3238451089e185c1e18425056238bc2b785e293f313fc2048a070c2e19141cc83bd02da02fc4fc4e65869e394e1df86aa9c6f11c42424e2b813e0582710c0fb16d1271e3ed86e69177271c1e64677826219b2247c4f71c6d0cb619681471cb2399472988bb11920444715868b0ee219dc33f8e21095e12dc52384770bfe28f427b848e9c5736e45bf8a109c4338ac0968a4701ea27de2628e2091771f341968e591cca394c5bf838d09e239a426288bb01f2040446348bb89fe1d7445d89f7120d394e1968e651cb239b42668e53071a39bc1a48a109cdf1d7427b8a3c969313d45a44e6d9cb20cb473287cd06921334734c4f1028e13fc1c68e691cda36ac3ae868b01ea04043b88e210dca397c7228a009cdb1f543068ded0c8639ae3158e570b8e0d9c31d4e6989e217fc1c68e690eba04043f0c7e11b3d39a63ea8d9e9ccf04040af49778bfe25dc2388a289ccb0cb43ec8e59028e13fc3e68ded16fe0e641db8a0713f2045c6d481ab0d161a3c3b887670cee1b4c1978327092a0bc471f88bf1cc7133472b46598d1e385c197400980121ca432c4e61822204b2716c47709f238b272fc3b71b9927de1cc83a51b9a27da247c4f90c7a123c1be80f502bd39765bf8409140d157651280b1013e119c5e3440989fe397a035c4bb09fe15740358e2308d21cac39787710ece1a2c37f8409093205a40b580b91cb9397e6948da91cbb27e472dc3991b9939665bf834e9a5313fc1d68da8967f0fbc70847218e6a1c82339c6ef0ce504c63b8870c825704c424b812a865b2cfc4c28d291bda0cb41d9834c865b2cfc4c28d291bda0cb41b38b3f130a34a426687b91caf18346cf8e558c5617c44df4d299a5225ea729c0f502023884523486385b20b444314e2188ee3882728c3b91bd9393e23084f109f6108c725866d0cde1dc43ad870d0e6210fc24985009c9b11c425a81010bea13d42434e4b813e116c0714e4585a20e841e64b3f87721aac1dc8ded069d183e30785690c55270e256862b0aea0fda4bcc551038125de2f985ff138628a2196c32d12f6261459f818316fe25ec722897912f61f343dc83b712ee0b440d5864d130e18343218d9f0b6e18ec0e085cb193139166f68d298c9a261a59fc7b90c9a261c30684cd0c86367c722432d87722cfc6f683550772392c0a88b3f14220cb41bb811d030202441e28e4d0f9a21a416c8d291405392e19683b91bda2cfc3268355077237b40a88b3f14260ddc08e818101220f1472687cd10d60b646948a04865b0ee46f68a2b145a05441dc8375167e281c17887cd0976392c30388bf022638fc33b87710d9e0cb40d589f91b9b16fc3234b3f8c2e373459f4e4b87721d140a88377023a06040488a07078a392c726c2bd0c8d392e43287cd13f20bbc16981ab1a4e04e4631815901622f7a1d8c189076134a617783a11a5138862ff8e209a5306ac6944e49896e38aa723cd3b08662f82722c63b1c87171c3154e4180b606fa71fc0f902591aee37786ba9c7b11b42284df192e604b26e6c3b302a238f41bb8dcd1be138f60938e3b82a2060271cc149070e03e40af4e37813e05724e7c5fb0a31273608084f50bea2d224e1c101090d1f364e187cd139e19344e64e358ace1d8a36cc76f0db138ce23883db090538c63b886ce8b87170c717c6130c2a1462716c4c7091d1bb637786ec8e231d6c3884e2b81f604b2714c6071b650d9617983649b6f0ee46db4e278b3e18e2712c5350341388e25c84690a01388627c848e8d2b1bbc34a4e1b8d1e0cac70bc7670da53856397867b8ece19ea709c60f0c161462708c5bd089d1f363e689c2973b13ec0a585010e561dc408883ab173937e62808b9f973e1a2a2f8c47b0be12cfe1dc864a939711dc24749c9822e2de24e3c6eb10ce05b2245c4770915271639a8732938303c418049bd82920e0c0af49738fb619e2483c14702221d4c0b548b79b8e04b242bc11116f11f36483897310ae183445b87710e1a02044de86430c1a1f342d485bd139213f405e89c50c5615d44e049c589fa13244e0c9cd138a11a41f5844281030f042df864880ff01fc0058080916f183442b890712e627043e686e50e5622dc31589c7073219124e3c3cd06fa18343e686430b8e18ea45bc4cd098a132445b89cb139a271427d84ed08d21cfa4e0c2d51bf226f41e08648937f15b459f490790ae241c45b811109fe18343e686450c860e644e0868b0ee21b943958df9137e18f41be83cc937f13ac4e689c708ce1cfa483c8570c1a19143218399069226fc08b890713821a2c3b886e5079a37e616a85bf1379270627f8b7902de270405c80bb137a27241db85c50c95367e3068d9e8f9b18343e68d9f8bf217f46cf4df781f62d262388b489bdb18343224907871a241a6cfc643174316c42db8518973f1dc43954b9d8d1605aa5b4c4b708e22da25cdc73317331cd43754b9588e212dc08880fd025a19dc33c87710ede1a2c38d816b09a6121a5c3c58704450ec61d881271b6d06f60de834296ff0ecc3554b7989fe0e7c0a5816a96e3027c0348b348dfb1c6c3b786fc96d71d9c38e4b69890e04b438d876f0cf12d3e38d876f0d192d26243871d0ece) (q (ReplayFast.packedGroup 6 0x289450a8a2d09da12c472685670e5a140423388649bf3119c2804df78e221cc26f3cde708e137d671b8de78ace1cb42804de5893210fa50ac34b00d528061d4814b117922fe26c816880d728ac6f28a15117e246c4328a2b0cf21cb438287db00d628a427c84f1097a289404f84fb02ca13641be84390b2218fa035ca2b123606246f3806b140228b2035c91b117e03ec0c4806b0e5e19e46f3c4550ab9379643284671449376602083e680d722fc25b806a9b770ee43224dab8c8a190c1cc85a902de11046d4c7110d212da607e8b68973b136421b4b998e721d0a5cac0190209112e6f0844b085104be089812e967f02240594b238e5637a40b44a458e121c7a51fc1a904051a2e27983db0d1638da51bc3d90919288e29d83e6943b367405a82e49433108c21f4a1789b210fa50ac8bf01f2246a500c8bf123603ec27688bf097a140439685670bea11c2091c12301e527e66fd8d9c9393164431d49c7801219d2483c53307cd1dc6023876f8a7e069a3b6c5bd0c851dae37e8642887b108c21e467989e222ea035c67b00d622fc1a386788ecf01141f34765822639223adc4f511761cbc3acc67b1c9101ae035891a806f00dc01d848c80b301642564755879e37d227fc4ff120d1d3627a8df689f713ec6ec4749897a2e7239ec4ff17291cd62a085aa800708f400146ef88da2cfa357c4fb1c45065629681948ca3147432844fd831a1aba210c1d10841121e0ea8de482db13fc0b641b5831a06d2109c18f042508560c7821487bb0f3c1ee43df879e0f7a1f0c3cf07c110fe27e843e88e311c4243448388e2120a0b8c4ff02e105a627f816882df13fc0b7444389fa110a21ec4fd0879110627e84408d9b1bbc36646718e6a19c2343c7350d0d0bde3b682f68de71db437946998eda1a6239cc76d0e991c263ad87088cdf1d6c33746a98eb61aa2394c7670ec91b263b386c88e0b1dbc38246c78ede1b1a075c77101d51b5e3b886d68d6b1dc435a46e38dc61d62392c6e30e911be637186f887db1ca41f6466b8e5219aa331c7290cc5141e3b5850687d31dac1f446fb8ed61d52283c7390a0d19d639e8506893b1c9424e43ed8df60fb2075c67501d5196e11d8581031e196a4bbc543036f06340db48bd822e05ae27f816a917712f4280c4fb0a0122e61b782210a2a087c00c830690c713fc6d5425d806209722c1c18f0b051f5e29e8de687cb0f4c1f240f388fa03ca248c4770921123623b848c88530f5c21443e787a60f9a1fbc3d507ed1cfe30985f08e67094c70346798cf204b238dc4c90e1715d431546fd8c0217ec5d046f58b3e38ba040c60d010119e60898a0685b7166416d86f482571c6c3b7867902551b3e39a870a8d171bf420246819c6a187a26fcdb712f510b608e8db6880f13fc088816a865b13d407d89bc85631f34196806b09be12bc15884cd098a132434084a10c8616f42df8ded073213c4203814907061ccc729868b0d9e01b42168a011482260c22e8b9c8e670ac426f84cd06991bfe3b386fe890b11c407d89bd1bb61212340ca35143e291c34088c889bf01ac158860d1bda0cb43e684df0e660e0c39f8e5303060e5c5918339066212b41ea8e568e7f0cb415887cd00d6137c1a647339bda1f5c72b83310699137e30686430b7e37b43998383072e1cfc26f83490785137e08e84ad09be18fc2e5886316591cfe1ea89f88e671f5c4fc47278a32274c305862a8e3b168c39946938d262e641e6470d97360f32381c9bd138e0f32367ca33146225f427a80fb09fa241a345c8b9118a22c4168867d89fa1c72203c5bd117a285c50e8a1b00da03ec1f58a190256115c1ed867d080e1bbc38146898dde1a22340c06d085b13d407d812b12e626f2158c06b065a1f3421686810562287c6dd81490e4e287a158c4fb0c9a1f945108987056205241c1839f130e1c346e683bd142636ac345886b0ee20b6436747338b3e1462386c70d140a1a2c16887710d9f1b941e64681865a01ac3e68e5309ba1a0450f8dbb14962844501839b0c0e06ac72286e50ee21b3c17983288d030cb403584dd1ca61f34278864d1442284c502814907063914373876f0d020584435809f147d10b63e6832d00d610b450f8dbb02923994393c985073e1c9c32186050c2e28444e481170da71a3c3b386d31b691c9e27f85bf0b7a280c52182d10e3b02fc45d45e388ae28f226ec3c11b9910b6216864d146d10b6326842d02920e0c38e861709e213ec509839b09ba261c6d4868b0ee21cac39344dd8bc6191c27884fb0782137437587350e661c9e711886a8bc716fc2de84dd1736178a38ec4fb0c8a190c1cc85bf0b7a178c39587330ee21cd434586eb09ba394c326870d930e281452280bf02d9178e25c84f109f61934280845d148913763268a051c8a284a216c64d144101ae51587cd065a01ac6fc88bf09e213ec50a81490c1a190c2d485bd144e137426284c91452288c22e83eb0e7e10b439584d70ee21c3421e44dd8c1a190c2df8ded097a285438e85e3078510b607d8471097a13c427d873f1bb21cac39687710ede1c9c38d84dd090a10b4512471d8c2212f42788e3901f21a04341876f0ece19e438e812b12ee01b43158575144537e603587d9065a27e6266860d1b3e190c31585c7072e18ea2aec55d10c9178e2788e53140e15be0898e3f0cf2) (ReplayFast.packedGroup 6 0x15ce62583111885136e2d485590bb90d8e1db864486c30d8c26d83608ad715ac2b9474d896e1d32775c0910b163baa057c00b002602ba232c88715c2119456c45b58b7616d428c4f138a9a078429a81a30016070a243c18d090d3c4601f81a29e1f0cdc786c54d03813c2e298857a880f052c20346ff897e1bfa782c53503f600e40d141ef83de3c12784c13903053c1e2a681c48007149c0014f058a9a015c0e242138b02084a532ca65017621b2781c54d03853c0606882e49dff070c00b85189dfb013c77a4efb8aa2070a77cc04f036d3bde028829d1deb15140da4ef381223722516c4b1145921762b087250d4d126e22c885c865315440ce43278652126c1934ef181220ad41114eef804e3672776c5291dda38042cc4eed805636726f7c0511bdd3bae15e82229bdf150c14382df1bde06d2351c5030d453ba61f5845d087d25ee26284f90bfe122a247c45b12f511c62388ddb091d12a6254840d02893b9e02d8eba9cdf124c24c8501173e05aa677cbf31a02093c6b643e78442089c046827a807700ec299841307cd2db612d8e6e96cb1fdc3d087b51c4220aa29bc5370a7618ea37fc4630dfd2d8e5b281d903a607745b14b6596ca076c0e78b6c96cb33bc5b2469f8d3e02b2772c00f015939762c58e5c9dc716f423785e49dbb3b8c76e8be9046e2f5a76ec23d1db93b8e6038d19046a3552119c2330472092c67e423397de08cc5ed4ee1839e074c68040b3803600440594edf82ae13a26f3c4b11bcd0436258810c81cf027c07343218bea0c8276ec24f19f53b6e01f819e9ce739cc3464ed985e6288276bce0702d1033627c8601019a122a76acdd702c11fbe3f78ba08643393408087230d9a0c82769cdff0b16370c2744ed18b160882677c1d519dd3b3e4a382f312813b360f9819e9d272b441798aae8da3052c74983a90da13b2e0898df1897a37c2764c01902153b1e6d28ead0155273625a89cc8d0317d43404dbd8a72068236cc03d02151b4636886d906c105962a88dbc82b7056c26981649d8b13e42d186010c710416082848c9d871104267c4cf0a01302e605861d18090fbe2bc83ee9d8302240564ebf8e8e1582248c04309213af6021804709193aee0e386150aa2192a75cc6fd1d56178275bc6450c8e16c47174e7f9cfe1cb275ac48b1d6a272a2f7c3030bde191275ac04502093ace00580ac9d63154c0e3463d8c7e3aac31e4eaf96b210046604ead807a01042464eab8dea1daa74ac4f9091909be01f826e9997022406445c38c8a170c32349c98a1a0c0a37fc3db07d613b437f417d82a205f2433c4e31b9d145628a86028dab1b5474a830f0616322236acc4b19960c546434123829a048a0b8c3a9022e3a4c0a586d510ce05c227dc21704ed057625884f10d1a37a43ed85670e56057471b84310a0110e625884f508ce027c28084fb0e5a13643828567087227242384ea98bea3934080838705e61c82753c241049e31ca752c56100de198c3a349f985ca14a44fc86c09be303e42788df11c713a8e0468ea1806a02b274fc42308813a762d3863e9d333a4c74c8a009ba70664717415382a60c123ecc09f17511c1e2df85dc8dff374c3ec87070dfe18742024681896a1a042384e2189ea044c7104e9b8b4e18ea749c1171d253a6643386d49d2f02fc61a4e95989a0c246214e93875238a2390c721063d3a462d3827a9d173a2c7498e911a8a092c5f34e938456090411f8be89d2308cc11a8bf29d173a2c6808bd3047233e2745ce8b17a2091467d4e8f8456090c11f8d549d1b08cc11b8d6c9d1708bc1168bd69d13010c743c53d034d3a162d38272916f044445b84068a97152c2a484ac9d0713b42384e818a7a180a73fc705087114be298852e9cef0bcc43a4ce59cee339273cc5a7015d39de73b830d1cf109be29c826f034d39ee089812c99cb339473d8cd89cfb0f6c71b4e7b8612325273cc317190d39de665831119111c8639086ca9c1f383c35f441f97462d0c06c8c2087df0fbc236841e9ceb051c33f8de9117a34a41cc8dcd10d939ce3ed8160821b2e7c5164109821a003c0844e7188ce027c27d4419899215d420c49c98be627225a7c16b169e11c2737c03f01550f1604883c48a5f14bc31d4e6d81fa04b272ec08d044529161eb84e8946316f45184a2d89da1402515c3ad017205ba513c14b144b0eac0b648bf817622fc220497b8176038237cc6f90d39246e303861e8abb190c32285a9073215742214865828e05aa1fbc3f709591f662798dd3148a120a2aec7150d2a05b226fc67f1bd204c4216cde502d110266f4816c80d701ac3ec8a2b10ca102427c891b0562281c07a855d0dfa190c25586f50c7e0e5c26f842d0cfe25ec6f481471cb9157643287d9081228ac27c86390dea190c2e4855c940f13e426389cb0dfa190c25586f5028a08040fe85dc881301ac09c8a2b0fb201ac432891b05620d2c51684bb09e213e4263848d139614ec37e86430c8e1bd471786170c7e281c1cb83690772163c4bd8425028e2894513840908b2381a734c5a307cd137e48d84f106fa0e5c72284de9c930fbc2274e45828e057a37ac5a30de938d625084ab0289388e1f5843c9b7b016c6de4e07973e1402609c60d0c8528a604f8c128ae715cc28c455d8aba246a432c91b056228ac4328a28942b14fc10748659236)))) (q (q (ReplayFast.packedGroup 6 0x153420e4ed7828e12ec2788ed69f230ee40a886450c8e12ac77581809ef712641974f238a96131c3014ee788fa11dc0854103898e040c7914ebb8bda0c0a4e7c4f91d8a273c31c46899c9a0404391868902b508fe11f8f7a824b3aec773812503013e3e22a810c9f1b16f46094f8b807233be29a81a4847f3e2c677823f0482301a677cf8b17f2092c6774f8b849a093c1218bf29ef73e2c7bd8bd304a233ba7bdc2471ef53e2e6828bdb048a34627c4c3af06a13e1e17485b50bb9392e07c84fe8eab108c22d80bd088219de33b8e4a8d4b13e431c466188ce381c23a435f88c23dfc221826d8e563b0a10fc00f00160c1428981c4809b011c66083cf007e2efc01c8b5900863124010800b03220c4c074830b199232f429e821f1956021433081a1045209b466385810eaa38241f48215009a013c1af8c21193232fc15fc337057d198601f8bbf008631241858cbd0626332429e821f195602140238cc100722d6401081c903f2078c7c38cc51932198437884010a42013c17bc07101fa0f7a10fc043189203a40c88047198200fc5df803916b200840068259034207240fc81e3198a326420085210a86013c04d8f89036a0c9413e8cbf06d2087a04dc3cf0d421a9437982f70cc60f7404d806e9c33003c006836b04b238627c4c1c903f225dc6624f87808e33041e7803916b2010c6248021032203a41f481e3009e32623aac527086a1d527c2c0230a3a10d47c1c40107b90afe15f81e3037d3db62c682229ecb052c1cf816c9d8705bc0b684971ec9285e0988de91ed9110e3488ec30e22124c22148bf817637a40988a17073219242d488be9d0712c47414df5896637d2722c4cb1c893cb62c68f2c9387183c4e1447189ea11c2763c4771d8d1d5601687549f0312e423480bb07d6133a7bfc461142d3da605f8f689efb16fc6094f7b84922f5a7bcc47d08f60c127bbc60d0c5615dc1a64f73817e3dca7bacdf7087d2cbe59784e8942f04c46f480bb02de05b424c8a169ee70e940b7434389460d0a1d5c3ab1509291623c8a449ee311ec30141bb83763ba27b7c6f30e853db605d88bf917e3dae24c8442944b052c512474989de1d22267c6911bd21c4439584cf087d3da632186450b520e64761816d09a613642808df708813d9e23084ef0a021cac6f48131085937e62778df89ecb134c280442d884602ec2164ec38d2237a4388872b1d85289605c8a249ec70eb40a388bc95670e1c5594f61870e29527afcec50dfa2e8639f8ba09ebb0e2403541bd875e06f27adcec51d6d3d661ed88209eaf093c663473d8bea1cf2526c3a314991a9e37186a69447123451189ca9eab010c0cf48d991b223527a9c117074605ba7a4c4cb02063d227a8c5a7072d3bf60a380f9116d14de0e88efc841f14dc1074f4f866e1912702c38f1c09196608b83ad1a5206ac32c4f4d88b202fc74f42f185e20c7a702c4f7014a0582053c0a71c0a16627a5c3bd0c8929361d28a4c89070f6c2418e229d5b3ab40564f4987c600dc7568ebd0091388e22b8e228eaf1bcc3ab440988121b9226fc0bb0846137c0b04b4992120b6441f4a19896a17d40a38101071a2d2238fc4591431120e38f848294fb0f6c241c4b509e6120a1f7c5bd0b7e29f203bc07707dd192e30b83b30c953d1e74683c30c893d1605f855c9b13362421a8c029e871294321443d8b5210f27a0c617077a192a79fc6170c853c9e7938e8c9e7b18044e54f3b874a0e8c528471f8e221c7a79cc3a5073e297279bc03f1d7d10de26b8436942b011c50a4f358b92190a46cc3db11b10f9629b83e49e67010c0d24f3181120312797c1bf0382017c2a94f2d812e089a483c40f120d111e22384e89e2314f41318f109e5714ec020820e9e53185c3244ebf8a7a06921e8c3d11d7d101e1d5840688a311b42284ee39dc61772793c6f50c7d145628585149e4b02e40b64f23806e05126e3c00b001a03126d4cda9087d1cee1cf8111080e371c39d4f21877a1aaa78fcd051456352a0d3c2250a16069a776c3d508f212b26accd5908b2255a6acc45708c625a26a3cd47049208bc6ac4d479aea08f46a34ee9823e018a5d5cbb71756090c5d743f387e6018a766c053006a01f2746c5bf0c8539f6265814500ee0d3a3d9c7b3003d1ea63d4801e9c8b047c03a81449c7f0ed40be44518b821142715c6170c260c126fac4f31cf937be1278eec9bcf074c6f746d185e61b4267ac4f71c552e060898e3e8d1712cc34544a989da379a24fc49f095128ae1158e8c88eb045c515412f898204ba1f6c4f11c8903ae23a80ea87a30f441f64b6d811a2db20cac0391d99062e0c581948ccf0adc333444b896213b46fa409389d2024c2254b7388463ba25b1c47907aa133430684ac88432d8c5c0842119ea075c5b9462188f20f54313862109593c762bc85dc9e33064c76e824d04650dc61b884e89cff0f9c1394daf89960f4c1ea85791b5d2d3e27a8b4e903b11e41ea88178c2e3c6240ac4550832205422c8463102d205640e845d102938462778459084639fc5164d2d87ae0f547084d038022005c03c4b8196c62e0468181cd1a5910661e983d508313b562768ed514593c6e266847907aa184478cc1210959057e1c3814902bd38e633c8dd71c713c5e07e80f90f650436086816a969f04040a38b4e9e2b0e3408084f50eb9) (q (ReplayFast.packedGroup 6 0x225c4488039166a011c5e282290f1214e46d08ba9090236f40e4863705f6037c5e385c90ba62f345e485410c3a0ed231bc5f3092318dc248489b91362ef41158bb8913709041178c82912f225c122822f195d225e5e1822d1779224611482a90f112216424878919562efc44282390c6e32f2445cf6f0ac922165df8235190a08e465e8633045214e46d08c490552332424880471982120417d809d01422582424c22901611e26114875901621d5a3acc759049208f46554759996e08bc6634757977e2f2c1188bbc8cb70e7c0a5865a8df31be40c546a98d5237d2248c04709211d460c48185023a38ea27fc4f501f60e7c1c184fe8e670e7c3498a008e33022473c47178c1a3952371c38f059a0f32359c0fb1c6d011627c89f70bfe25ec31c80451cd11aa638c81311c4515ae315856b069910b604f842d0cda123a34dc013015910e604f815b06fa10e233bc4f909d1137e0a3809f08b6137a338c249172119961d28f248cb703f445b45899bc215aa214c5890851193e33886ea8c531d6434146238a7a3cca2fbc5211f0517b60a883b906ed17566a98d39052230f22d9c4230cee10fa0f7c5a703dd16be2318a2c8b5b38bc746459b87460e7c546459983fa0512183c47b060d165608e81788ac72efc0678b58823f158c08f8993073a262208fc39b0742262a02cc11f00b1158e1cf8a4c8a3f08f467c451194aa26341d48a4e8a07048408e83c289fb37842228428888f05dc223449f96fe3b44321446b93fe27ec50189fd0877388c25c84ef067d105e20b8e8f1456351220bcd011a3208c467d41f583ea3892209c5b31c91104627a8e6687ff0e34278875c876b009428f840109020f7c7b7856286bb050409a84ac86b7009c77c865d1b390d564f189e50c9a276a0cac26103290cf6797833d0bed0bee17d888486a71bd42e58642852b054414a42fb85f6226c3c4864d113a1834321876d1b3e16a444b871b1122116444584b91c460cfe6fb850085f7226c2788848852b0ed46e7421f877e37b20f7c3950c7d077e34988bc806f00dc511412b81fa04aa0e2c127031205ea0cdc2dd0d820bec77b40c187063d72054c51109f9018615a854d0339013621783ff07b9012e76e81df009a02a4030804b03de03040e2854d0c4a18a40cd831b19b20ccc20841c5838a321c199834e838b03042a6831b06ae0d3c090833319b214c40e2857a83df012c64d81ef0c4a32a4054831b190107be0548c81163e07bc1ab834f02420c6c65485310bda3c8c2bd41ef86ae0d3c09081c58996127c256419b88220ccc64340c196420ccc7bc404b8152310c6258c450666012c06040619dba077c02680a9038a310c62280610183175462a406183d6306458c854d052a14a406081c300ae01845a584ad004e18a42ec869b18a631441ff80d5085e0f746f98717067e173c62b40c180960cdc62785291632153414a827d05460abc6238c57046e066c35985df018218941888c5881832c642ec869b18a63144217859a809707ac60c854d03de07047838b4b04fa0a8c157804b188e315c2ec823718a6035421d80c0838b3b740ef804d015207142a6821f042a14c42bd83531e0e39141aa43538b9e0cdc324433f887611aa14ac4a3067a104210fc625042b0c3c1898c94838b013476e81df01520c3c64040a9838a0854622830b0151085629a82150152312c199821f0349085639981c5052a311c1ae81eb1832021c2ea8c550b9e17642c0823b18ae314c10a82990876196c35985030dc616b214ac30b038b14d414a81c519390a5613081a0838b15342e781c503823c3c79441c58a6a0ba40d041598b020852054c535015218940d0826104ca18ea054c34f0a6a071464d8331193e06941c981a1004200fc650822904a609841328bbb192e32746528159086a02142c0835b0152199410a41c58a6a15340f585d50e660cf419b83330af632b46668b21184633541fc85cf0bb20a542c0869b19ae3344667843b085e00c429385af0eae0f72026cedd19320cfc0e28333009a32ea0e2c54d0a6a071400581a4809b14d402681a4867f312464283530c4a0cfa208c64f038a017c25643539892321464c8edd06a60ccc1878cba86a731242a681c506a639142bd8531067f0c6c66441df9dba1284255862303be0cfc20b814506a5077e31184ab09423b740ef814506ad0fee1ff842f07ba097633487510b29077e76e8c99188a16642e78edd0a92188c64c85d5194a329c2bf827d08263284018852700ca18142ac85d905d2328c782842f190210442cd87cd0e961d3c0ef86fb1be61aa42d783dd04ba1da422f83fb0c3e21aa208c24f046e2eec2088c968b3331142cc85cf194d16663118549082632842ea8ca50a4e00c417785d50bb208a46528ca30afe10bc2cc874f1be60f7412e83f91e1632a276ec1ff03da3262209c4131f411ac625c8ada8cd7004c006807c8b070cec3118201069d08ce76e823304a208ec5e84417867e07ba208c0350821050e0a1841700fd03060438583018219ac3584fa7817e045c0b74fa58b7a3e8e71786429f4314cc2bd4f9f89de119c45d4f9d80a6332a095c12b1be910b60988de9028e10b26d4c0bf074a05b47378da88127024c3214f9b86620c0273bce7710f5376629d8dd89f3310942294f97802a00640644f9581de055a7c9c64f038a) (ReplayFast.packedGroup 6 0x1b34178837a81d7292c52385f50a3628442f78a1f1da20bcc6a68d7f1b023704740853b0e9e34246be8dfb031501c602a86450c2e37b4035864d1426373450283a100e217bc5108ed906fe0e5c6bc40719bda1f947ad8a490c8e16f46e686450c2e284c30984ab12463c544c381511f2238ec1bd8f97060901560358071073201541a283310766394c79f80eb0fca292c4658a21130e12f432d8f5f149103ae32688c90fc626147af873d148d0156038806b00aa0d44075864d0286284a0f9c2d508c206561e68b9b1459050e3f2806b1246050c4c383ff1e2a03d45248185140d050e035838d0fca0e641dc8a211db2050c0a48a4902e3104433f87db1c621b5c373832706c209fc1e640eb80e201ac02a8a4b0fc6284407583b9143e050c52385f51242393408087230d9a36b20a1c397026f13e431e40eb942201ac1cc898512420e340a381df05aa21a2038c34b068e01c43c98c130c1a367c46185a90b7a3ddc38d88c5098a230446386a902022282038c34706963e340388a43141a304c30681130aee03ac38d862b147228c42628463148203f41ed844a80e3304c2d4807081ef116433c40718c1a01c43ea8d9f1eee1c6c50584c51412283c07e86a880e3044c03880eb8be603ac07b84ed16d103de2ff87e081d71f8c6cf40718c1a3ddc38d8071015702ac22e85e2815728d422c8a2e80e313142578071146a02ac5194071898a12bc0898071147a28ec055c0fd145a385473d40719c461c3c098867b0e5604b4038807d89de140202ac0551efa0162038c0f501fa27dc52340598fa6280c609860d1b3e16a42de89fd0e3627fc22c846a80ab01545018a050c9a01aa02ac05500d619341de83c1076e1f8c5088985143e0bac2df8e8d06fe05c437a86d1016e177410281ed0589015603583bd07820edc509898714423a3408b86050da62de2018c367060500960188025047a08c411d88910b2208a402a863719ba174c65e405583e601545e287131c05015614081b10a7e3742025c5410ac21d042a78293090d00c6012823d04622244114840d0062012c02a8059177e19ac662405983e207d40d88bc880ab00a42938581190a32442ec83fb191d012e018840d004a08f41188891045201c458e8c8517722d4c64881fd006a01540a182ef01d6012c03f807d00ae04dc02c404b8aea18740254031881a009411e8231112208a401883f9080202ac038c0710362067c01c8b3480e307c403840ab990a2ee45a981fd015501be263848a80631034012823d046222440378031190a06c45df403180de103407b81b1004a103403780f7040e09f4293823d0b0216441148789033e06545e78043166a2ea401886f10a9e1bec2438bbb055e1cd45e642f983aa160a103c22905dd063e19b897881ef2244012823d10922ee2037c025112201bc01480f7031e07f45a9418f83e203de1188c8500e307dc5ac406f804a08c4448806f0a86081c0f8889100de150c07b406f804a08c4448807100de063c103cc8503c632620c7c1f1112201c403780f783d23202038c1c900e2009411e8891045237ac07b818f03c207ce0588bb8831f02c45dd40f7804a08c444240718a4e2172037c1c900de160c012823d04622244114807101ee08a46428bbf184200e459f406f8392009411e85810462063c4488229040e0a44149806f00e2221407bc1f31772306c075c035167d01c61148b53166a2d0c01f8b3e80df149c1e7804f0ca61d043a187470a9e141c1f486f30cc63be4239804d0bee0f7c038806f02260be4304842b096e03dc071866d0cde04c4075844109aa0f4424e46538a4e1582206c025046208ec44885910c6e32f40f8840c8b07150c200852709232174243440d8b22224431b8491007e08a40cf40258ede32cc293840d1122320c2c882290f1219a40fb81f103f22d5c3ac8cb5004a1d5c32985828cd332e429383f9033e068400780430072143429a8c4716ae32d401886f10a9e19a2329c743188e00fc44b40318062194a3b7c8911906149602382290edd10364488c830a4a07c420648978de6226a206c5251122320c114840d03ea32d2206c891190608a47aa840d16ae224464182291c0632cc6238edb177a3e14378854f033e003c04181a119721434334c313195a0c141918333192e06de027854303aa06da292c8911906164411487590eae00fc0cf82291122320c2c887590eae00fc7438cb90a4a10345ab88971b4214d429f8cb5196619a444dc02908020f7c23f810b00321b8244bc891190610345ab8c47004a383465940258452224464185910eb21d5c01f8e871972149401286698cd21d1c2c1466b8a6a0a022c1c1c903c607e464b8cb50a8610042b04025804a08a44488c830b221d643ab803f1d0e32e42928653080207e465a440d9122320c164c1f7045200e40cf41378b9e0b2202ac055026e01e2025c5cf081a012c25681a90593160c16440ab806a19ac0554891846e093c4248bbc8f1308a4041853d05021e240f887588f1307c43ab449189222f0c5de823b179518de6418c930476322230ec1fd02760d5a2e9c1f11c0512462488cb704723382248c251047a32ba1dac2290f1221244428897113614e44488da1008e00e41da822f188e32cc5ab80d90c6632e4240849105f50ed64248885112e1e241da8633179d0ed642488851136))) (q (ReplayFast.packedGroup 6 0x2b4086410f8b4e177207bc0bd0f7501c607b812f025a19343da810f00e205241c187f70f420e6c6d787d10f160b641e686e70fb633d4410407180e204a41d4810510550ea620481130fed01c626584c30c9a1ed43fb87a100e220aa087c3a90c9a1ed430b87a1021e130c41584ff1ca61f22087c4c102920f4c77686cd021e1f24204839f116e20ac07a8e94875311e41ea84cb102d03de097812d01ee1bec41787b702920e0c1d4882d0f1a118476a809f10450ea641784c308be0f4c3db84f109f2123424580f50be626f434186c91b5a0ea43fc445f898604161e98011003a13e408243a988f20f542638816825f04b407b86fb025e0ea4326881909ba1ed43f583eb0c9a1e2c22f82d5017a16cc41043ff898e3a521dec45708460fac395873702621bb4711843f051a0f321d4c82f103612e422e87b70706052427885010e5a1f6c0b08823013e1e32097c12d01ee1bec09786fb025a193440c87c907d620842118457075202fc3f58f211d321fda1d4c7c90df60ffc21f412f905e1f2c40d84b902961174411842309de01f46d4872b0fda37a479088630ff104b6097812d01ee3992097c7bf02961e1407b88130df6204425d8f67101904b63c2881101ee204c37d846109760ea40978daf100e14043958de9026204b43f88a010f7e13743f480bd16e62032097c3a90df611841e983d50f3222ec097872b00ca01a409888070af21074250880d08463a3432187e90b5202f422043a989e21eb2097c7990df6118407b881311761cac397867b025e1fc4096c6170df622fc72987be81ef03dc40886fb0e26118409683d312f60ef43cf84ed0f1e0524080838707510ef637d871308c203dc1de8e390f59133e1f5845d099d1c4e07b87848da31cac03e43a98fba28b2136c05504673c64119412d81ee1bec368878504da04b43df426d9022118426683d307aa0ea413688070aea107440687ad00ca10b2368c0f71e361fc229fce0710c912161e98484877b0ef43da84f50e450ef627884ed0e41043605d853e81ef1b4408680f7077a1e82368c10d01ee184609687a0890b25ec3e3410d890a04341dec3d508f2133440b860d06b23d1a086c0f7090a1e440a5839f0df60f4c40a897b0f3e12c4086860d1bda045c7b48797077a1e52242c0f707a604b43c7897b102a0e0c0a4879f145a1cb43ed879b19ea1dca096c11d16c503de07b812d021e125c08987130e6a1fdc3688611099220ac40c84f51eb2121239ac0f7025a044c389810f0e6a0cb43ed872d102a28b239ac60d1dda131472987f4825b04b4390812d1be21c8a096c4b708fe10243da8815145a1cbc33d8f17025903de07b87350e4613fc3da473590ae37a439587350e42205433c473582960e7c0888815021901f622c807c81ef1bec1e9897b0f8e1e9419687db0f921f0c39680f68e470f4c4bd882a8e430f4c008801d0036005c4bd87b28e27004400e801b002e087c3d44611898a184477646fb8df61ec2387c2d507991bee40786fb0f3a0f4c41384bd0c9a13c4414897b102a209445d80fb0e5a1cbc3ed867b137a39ec3ff8b7f0fe51bee413880f07a61ec437d88290e1e1fcc5b1897b023a209478a87c48e1f1bec78d88288df7193440746f1898e123236dc15114891b4e0fd8f8a8da31844366c1271dd919ae2bf85290b2e380477745878b0e3bc2334c4e30c7d19862788e388cb713e4713848b07a614620d3c25906d6069a329c0dd05c918f60fb8ebe8c6f034459a462981123acc6654621814a028441f46098b4e01522fbc9c9034917be5b381d119e5178e0898db28ba728fc193442d88b610b22c1c0fd1cc114fe04f8ba28a773af4743451b89ee027c0a38e7310c5137e0ba80ca88d717d423544d58db62dac6fa44ad9bae33d224ecdc506f509b605d8f811efe09b2239c0891b3511ae726838702021c82215c4ef0cc1103627881471c0e34a2204c62906590ffe38a86951ec90ce601485f685e316c42c742b18956397c7c88151077238ec323837b0b7a3e5c715418f875a3e9a095c1690e5602ae24b850080db0f343af8db880b3349c61a82911a890156178805500b20ac403584cd0692304c6f6860d0f9a3a340c7860d1d1a1db460987a71242246448b8d9f03560b4448e862b0e3635642e685cf1a5501661788ded0732304c30680550f9a01b4312806b05621db42ba8e8d0b8e016431d86a505a20df4490891f01560652036c05505e2304c6f6860d0f9a0ffc204846b16fe394c19c806b00b21db4206862b095e131403688c9118a22c40558f6880db11cc055842b1ed225f44c1897f00da04aa239ca1f130a196c523446b80aa0d32215c98113fe28e43a48a1a815702ac51884631471103660985b70b6217f42fc86210a310ffe02a82f118261834264862b07fe16c42db841913a510261de834c87ff1834264862b0bfa06842fc8c130f9a3a342d885b70ba23bfc2108d031b3d0fee25e8b8087d304f409984ac838307044bc86150c850f7e00d801d02ae29121e8cdbd010618ea178c2f100aa01ac158864d12410ede20483cc85e30154158892283eb16042198dee828713dc26f40eb896e196a038c76512e60cb202ac055039201ac03886450c2e28446e68a0307421f8c7ad8a470dea3adc6f68a4b0c26191c2fa80eb124204041c68f151c9a261439181511f22) (q (ReplayFast.packedGroup 6 0x42e00a800b0215142e263823684570094285822b198d142e0128cb6845708ac649417d8a1605f464982411795142e6428f57177d08d628582348a3f02540bc423789f21dc411b448b891608bc11e8c7289172ebc1188bb6846f14ec2454235846a08dc127851e846f2f4c11b8be68a97152c2bd4765801a3b223afc08d0dc11d6607e87548eaf14f4140475587b6118c2254217842e01523a9c111097a09ea398c0191dc919b66cf84c88873119c51681010e5a1f6c21c41699f3e044459140ab8cda19bc6f48731015605a211ac50b1a0a352c11a8bf88d9f027c34386cf173a33d23a8c52705b60f722cdc38d06fe251a110c59b13360e6c4d041558446025c110815509d10eae3ac87568377047c0dd83ab074e0eb44ce43ab87562652385c4f91e791326264860d0e1510461c681010822376c6fa437587720dd2224c2bd00a6112406443dd8a4e00b41ee40c9812203223a4c74901ae037c5a1474996b2035461047418a46076c6ce41bf866e06fa2f8c5f90be11cf6080815c8e6f29a44c88a7f14a23c544984735804a2f2c65b823519251c8611880d30506021c70782de8987130c36d471382921d4c51246fb8292273223ec47d16dd1bde08080f911c51bb60068b94802f0f5400e80170b7a114a371c0fd129d1b6e27886ae8aa702e41db405f8aa6017a23ec47d1a710b0e07c82c28da30a4414c8d3c84e309c474580548d9b09cc20b80548bc72e0424a85e28d872df40ea8d6a88fb076c679430788fa0c1a359c28d05bd19ce2bf82108cb30a14361463d84b2015230cc0131b910b062a882c1038d07960f286f68c233dbc2b045b383f233ba29bc2890a6d164623d84770a621894301427584ea01522a0c03d1dcd14fe15c84de8a2308b46034239847214445f3823b17e51446128823d1a8908e65fc8d4b047235b2285c50b048209241178cfc8a17142c5ed822b17dd142e118824317a113fe12082491655005e00b801b018913ee258842a896712cc71944ed82ea0612261cb9f1449113e2538641089d0d6e2a2835a893f3cfc1e1448f8c2e0f0a242c18b033e362a23ccc091a36093c6ca437582a20dd222fc43b0fda1fac32687e888773e3400e442d8a3a15043288b990ac106ee08f851082db09640b6407380e606ea20ec4b70d65106630b849e809b149c026435f81760d7a019c52d0065021e1188086834f38640d34031866200c2209c42508250f860f68f0e876300e431e4097812e3db21a0cd2d00390b3e16a82cf00d50ca600e89c28587130445b4295897a39820dec619037900ce01983e0837304fc101405f838e017c0dc427b89e214fa11fc23f04f6015212ec3c90681084e1618328833f14a46ce40878506021c109417d848609245dc416d8342067c285800d044904b623785e0821f14a477741078a4e09741f040e59abe34141878c7281c30af4779407b8fea19345568d9f1826183454f85a90b7a1c6c552845908762a62038c0bf074a05b200ec0e10f5a0384038807b003a1bec408880d0976108c22c807d0e5604c407280bf1cbe1fa2072cde51dad0386038807b003a2dfc72f864d0f6a1fdc3f58f3b028e181c43186590d1a37a43e885670dca1b8c3f183950b4e3a7431d84f9104217cc4158b6514fa36bc40c407180e2200c03887fb0c9a007203dc07100f60394401407b81ca041c070801d076203dc41585f516c90046008801700f6006c0568799101a1eb43c28b71100d04362558dba820f038409680e500e2200a072c0e501c103de27c86da81cf1d440be40e5803a01c400d80170c9a1fec0a884dd077236ec25580c90301038600e87c90c9a1efa050c14702d9007600e80a1021a01c440187c9102203841d987f70e463c543da40e19bda043200ec0a1021a1844050810d025206243da81290f16004400e801b0e4611fc07d8107104202b43ec40c78972388c09886d08143043422f80170036031c14a80710df60f4c1ea841908de13242ba841d00ca028405d80f70f7a12143e184610022006c05687a5013e28b470887370b2219cc07382cb01c21ee416b87be81c30e5427d40a188c202843e1848509de12c43d28501013e1cdc33980e081430f4c4bd8461085a28b4050872b0e6e1ebc50b86730b520384072809d0596043c3ef442d8e4210b440f40a1885a1184516872b0e6e285c33985a9091e039405082cb021e1e9a20cc461083211e405d8185184d11e61e9801100361f0c24287c107b602b451487a488bf0434728829500e21bec3fe808118261fec3f385a90f560b543aa43af899210721d4c2d51c9d0a563c386fb00e21dfc3c282950eee1164277842307a625ec17d8a2d0e561cb46f487db0eea051c6dc8e051b521df43bc877b075e219c0f7429580e239443bf40f7817603da097c60d06c504360388805025e1f2c14a80b70df61e3405e87ed1c7e04340c44295825e1f2c3c6810d0f4620bc37d846100e2201400d80170752032436d82950f6e208c27c87e50cf2027c727882d0e5a03ec70887db048e056a1d4c071100a04bc3e5810d03120ee40be412f8f1a04343d1882f0df6118405d81110f6e051c5918678821b1bec00d8017025e031c3e58185021904ae278814708c202ec2218a17025504363db878d0022006c0868822825f01c4402812d823a054400d80170772060472f80c8821b) (ReplayFast.packedGroup 6 0xf4c3b3840b023a1622345c68b064d1626729860d1b76270432184c508ee18ac75a873f069a05342c4468b83560d2c4f9424d88c20932265c1470292268203bc4cb00ed17b605288928b43093c5e1456d85da0152264c2d905aa27521d4c0bd0751102616883bb87061c0a139c6250c7509461288054838b0eec0e24003800613d42b68101071a16842f684b10d16051c78a83ed0cfe37a413986171e421db426484090e2601c444c427384e621da345c4b10202268442a81491ce226ca2f6c5a1071a0404001856d09ea26ec44f8ad11e2a1c4c5578f21150516861c681010006168472f8b7f0bda051c78a83ed10ee294c3c3867e8bdb000c2b685a110aa10e44d945c1872a3a6a2d0c0030ada26ec78a8b7f155d15b6001838d1ca615b415884dd07ee10242d0817110ee10e455145a1800621f421c8ac48563039c6dd816d09ba16f41588f970aeb0e54715837482e30bcc0b8456d9ca60e340808003155e15b45688e9307ca05c426e8a828adb227c073816d016e16a426e8a8305aa0e841e686e50dce1ad43ed82a102b6081404e85ed072a292a0b8c149071a05c22aec15f0cfe147e71886d70ab9132656889a1158a297c0a3876d159611fe21184591b51112e2de8e3c882336e41d186928813297c4388a7907fb0524233809f1da90fae1f584570d150fde11d8a8d0742297a1f2caaf07362b421c9c877073621f21bdc37b05aa0b5c502437b90e20b3443542c385da1d4a139ce71154508ee1ce839b14a508d632185a11c5d05b61dc864682370ee40a8837a8007000c60985bd003a16dc266860d023600540b641b19b92038428f401586920074266860d0aea18944df871708f60054180411b8006304c2de801d06961334306811b02db367c315411b982637b42de801d0ada18942e385cf0e2e0d9c1b7811b034208ea08dc2730dee09da00ac01502360fda07dc2731e6e09da012c23504e9000e6f6847f021200945bf83bf03060d1c19b833102020e346228c4b189a304c2de801d072e169c62a800318860c446cf8c58800705b40d8839304c2311c5d48c51189209fc0014025804a03ec1c6834d182616f400e8d9f0aee304c3068f77099212bc23f810909ea0b0c08083e5072e169c17685e508aa112c28085c10e5a0cb63ed815e8587236c47588ef0292104207dc38d069a304c07d85f30bfa17e43a68e2102921fba07dc0fb096e15dc60985bd0b5211fc084860d09ea13241f283970b4e0bb42f28455065a1984280875b0e5a044c2b382c2865b03ec1fe832d081219fc089813115422a6c7118aa687fb2af456486a915850f962df85bd18fa18ec1f285a70b963cd463c805518da31ec1fe82cd14e629bc22c8a6c804b11fc084860d1b76060c0808025071a3132012cc131bda0da41b3839500aa009462a86330b7a00742db873f0e39133e05f84cf00e1005e1eb801685870b0c544473b87ce1b32399c8531e2a21d2173c2e700a91576193827f06c1107621180bf0aba12646d544078d262de2161c4f5119a2a1c1ed841c80cf019c203864f058623d454089b90efe37a4395873316090b0e203873b0c9e101c033864d14fe26dc0a383a505851d4e2d285710bc91cee32688f28c9f394c1a8440780ce2bb4533864f1352101c471814709822dfc54983ad0dc622da203c8e31352299c55a84071bd21cac5758733831e3e7c17d464f95d6193c5bf83508c9f2ad47298791152501a632780e280cf13742df82fb0f3a397c790878f00ce2c144dc8221031e119c3a9406780f6193441589b7159a0e0c39d8f470e66019c03486f5059627cc78e8af48f1f1e3c479479d85f6238c57589a9031e119c72d875282c305241c1816081cf0ee4073479b9c46063a03dc07b15551e6655d80c7158d028e05189c68d37002c34d479784ae02c23cac00d044d1e4e36b83648f233b2c3c7c8f50c9a238a03dc07b15251a361588dba843f1a343ed821e8f13114c00e47879bd219923bfc111074a21923becf910bd90ca6397867b07f5094604e815a843f02741c88160831f087c4d8818f15bd087e57d821f06522bf210fcadf15f6087c54f825112c10ca63268ade821b04346db42518646063c4d8881f04a22bf43be8ac11d9623b408e84cd0c1a395c6cf8f8d060e0c0400a83288efb063c72889b0831f2bec0c7864d15f9063e3be88ed103e18343bf8ded1f1a398c7468af9066229d40c78a9e8eff2bec306881f18263e343368e8d0b522be45788a75017e1174221477d95f6207c3268afd0cda2bc457d864d15fa18340888c131f1a3a342d48af914ea02fc22e84431ee51be616a83b684a3193457d424d817a10fa125c24b049a345c1288bd8849b09341278c048497305c68e824b1b2500ce37c80328def00fc67746e38dee1b8c452423380aa0f44119477b93a618ea3bccba11f4508b61168e8500a91dde18d8d628eeb2f5467f82491a1d1dce063846311e22b1c3308966882f00fc154c2a91d0e18ea123c04f0a863a9211dc055045b105c3b9823b045a091c67e423b9a0a08ec67c4773882e3a3c1268f1e847308e402a44f38b5226bc06389b4896713cc25945c191b2234a2dac9e113c6277c06389dc8a23170400e85b4848b118c13d423984721dcc122822f0a2109163b98d55048a2fba3b9c247049208c45f4476f850e348a33bc4770ced))))) (q (q (q (ReplayFast.packedGroup 6 0x2af21cac0550772191c6dd85bd077e15d2197c39506e906b616a82d110c104660d6811883bf000c19781df0c9a01c43d088db07e61a2c1de806687e7000c74c88ce83bf000c5bf81de865f000c32683f31169046608c832e87f7156c4e343f789ea1132051c55b0145099e133805487e701c432743e580e20d421f1c2490ca50f7e02080ac8477139411d405d857a01721eec25f0ebd0f660138740857f10d41ee404d8c1617c2014c0290099016e02d82be877b286400143bb8082241a1d4c46d08250e4e326800280e3186c038437b8b6e16c42de801d0a310d5660985b10b6e3e3400e89d28137008c04d424d8c9a39d2025c1d50095066e143819a8477138427e423586823ae2110c41f0ac6034c31b41df8c360d420a2cda51d5901b608b8e1b1b7101a63028db4806f184c7a3400380e200dc0018b0500d22b441c1806d105e1a2c55783e5028a0f3416a8a8309ba26ec28d8afe828b052437387db19ea2bfa01bc06900e2000c2788037159e0bec0c783830292027c2338cf50cfe1a143ed8de90cde1cb4357850115ee125c5bc89b909ba2a0416a874d01c62c0c05b844a806f13c403484f300e2077c1aa803710fa166c0a284c709f2272c75d81230e16201426e8f5b1ebe3aac11086430dd638bc4e283a90d5e2afa0a2c06900e200dc2cd887d06aa077c0a284dd0443297c1fb870e828b03d437387db02b6027c5624037844201c41aa81df047613cc26384f9028a12341ec803702920e0c2788235013e33d423386cf0d0a1b74384843706c908d6110807106aa077c11d84dd09e6131c27c8145091a0f4c03489cb1d761c2c01b811d046a1dac253860514f2288c1268f5b1ebe38bc08186ad1f310936179838309e201c416a83cd0dca1bac71886d70262271419583650d5e126426b824d15e508d626e8123098e13e424683d313961c2c7ad8f5f1d56190c1d48e2e844301c41aa81df047613740a2806909e6131c27c89cb1d76048c24683d30e1600dc1c184f114a63d6c7af8eab05aa190c71783a904422a720a2c4f101ea26f434186c903be13740a2838300e20eec6d6837b0be6169c35241459d8a01c41aa81df0476137401b84f101ea26f43ed872d0d5e01a44e087f914a62a7409b8f5f08120e5c11a89d905da3c7201bc4f309f20e0c1aa81df023a131c278806900e21e3443b83931eb604dc26e83971d8a21c42d383fb0d4a03d475d86fd0246190c2538e2f112a0ea44478037028a0ef40ba8f9911310ea6263848d023a11dc73e83e302ea05cc2748427003e01d41f9834f03d2133a1aace5303bd088638686ae83bf01c403484cb030a13c4279859b0b1208841d4880513422a3443e81df0eba0b6407a8a0706a90ea603480710b1213cc27c8185098e3d1c25583df02063d6c32083a901ea05142468e7d069e080473485990bb90ea603485891e8e01c427984f907be184c7ad86411d8a185426584c709e226f433f86831bd21b24325899b0752196a325c4a710c63d9443b80b7017638bc7cc8aa88b1313cc2aec4c7103a1a2a27bc0b90df1133e1f085dc881313c420443a98be636b210fc4b9099d01b6038889e80d32dfc1d4818500e213cc03484c709f2397c76281ef046e0dec76384f709e20154036899b10ee294c0a3821f0cc901b61c78e5f002e01b404e8bbf17860d4c75b83690e6901b603888550b1201b227bc0690aba01c41d48aaf113e26ec1d1814703be397c16a8a82875301a407bc3b901ee3d6a034c07100062c1417d8069155a000c0c780710c963c842de8a8107522c0a034c00300e22c140c782fb071a146c4dc809f08ce039c05b84f715020e8416a8069079913de0018071031e0bec1c6851b09ba26e2279c00300e2019c27b84f31e42005c345c6170c8616dc2d88b7f026e175e7a889ce86a70d4c2eb8340877b12e41de807c8bc70e5402a423b89ba08ea2c4c877074621522aec071105e0df409b44f79ca613ce0388350892b0f541eb878887f70bcc1ce83830aba0eea1bbc49d0a3102061d181de80e30dcc001808107f60d241bb807107f6063c2788b7f1bda3e341c68399003a392c381437789e601c61fd89b7028e3e347908377160229fc38a869500e10fee24a83fb099a18346f68c131f1a3d1c2d885b7003a274c73544f3831e1f1c6098f8d0cda13ca1fdc3fb028e063c278860d1bda304c7c68e8d073216a42d885b7003a274c3368f77071a392c4748713095e133c47843fb831e265c45984bd07f619ec3978f8d00fa26d224ac9b7155636e4348871106ed113627b818e86ef1c8c6098f8d0cda16a4580879b15e90dce2ff84c50c1a304c72186a482a70dcc0a98376877f3e5c6df4081800639442c4808087770e6c1e683bb0dca13443c9408185f637b41df807b010213c40c7809f08ce1ad40b0867f0fb638c43968501092e12546da40818bc637b41df807b0732020417d8acd089a29fc1c682f3079a1b94718868a8bc70bec2f184f1031e027c35a81610fb61cb43578f9f11d21e7c33646b590021ad22f1cded077e01ec1cc8acd089a23cc1c183cd0dca1ba4718867b0bc5113616a808114fd017602e844d01911d3605e8e4e86530ca445d45e38736178a389ca7b018e29c2381cf8d182616a43b9866d11d11ad67c68c130b5219b43cc45898c1a11dc26284f90bfe27dc4bd80cd0c56) (q (ReplayFast.packedGroup 6 0x10d429382da8667007406c8bc30a7e3ada170c5351e6611b4706857b0a2618ec146ce8107fe0d5a13bc1f90079076e59d80dd000103460ed8b3b01a22d1a11cc277047107763388b3a83b7034c06c8ba683af177401e803f03f2043e75f863a810f07740e88d3880ff1004216407996ee2e440438b4680af354c5c78d930e4230f201ec10f039200f40eb80571a4e3b846b585e1082a076c03f405783ae015c11f8035007a043c0e4807903b704fc65e41d7807a2df401e86cd1a02043c0e68d2703b635ac1c181c9047e0234056800b1e523c1a01ec03d109208fa01ec6cd047e0234750810f007a346c0eb8b92807b17841ce810f042208fc36685dd077600f468c8b671a2630b42bf852701a60a341c18d1107920b8201ec23f0bba043c10881c90d9a02340eb80ad001600f47838b4d06660c3c5c2439d821e08440e486cd00c21772108c5ef03ae072c5b7410f847e043c1088b7d073700d436f86cc84bb09746994211821e1b3411f808d04223a845c94211821e1b3411f808d073608a40568021006a01045b38b91090a15fc2948210873701542c9803516ce090c5c8438385660f8216fcd35076e34ca143c3d50f11043e2ee823f021e17820d9c0df01a630ea087c1b30162013c1dd86cd045202d46808d6f004e121434b854f1dee3bd461a829b1aca0e6c65e40b584520e9c1ce810f1882346c14382df004e02d4242410f8a6e1a842a786990d7a043c1c18c2c874f365468c8537004e1974242439d84520e746898d1b0a4e15fc0038536873b08a43668027090a1a5c34c854f0d7e14dc32c8d870736338a1cac39519e506ce0d980b0872b349c1218d3a836708a41ca839d0366349c6798d3b1a7a30c408780b5070506ce11483bb0d9a0e9c13e82b3077a340468c8d131a3634442bf8527079206ca1dec27d004e0ef424286990d7e0fbc16fc0d305bd0fbe6b683e58cd635ba1decc39186a310461b83b7831602d412e43a78d9a15340e1800b0dbd0e7611486cd00c2349c6798d3b1a7a043c34c86bf04ba34cc64e839b857202340ba869e872b08a40f68cf31a7619ac69e43938c220ce20b2c0e116fe05921c7c13f03110e362078e0c8707034c3594251952a29a40d589ee83bf12dc2c141b59252210c0ccc0bd129905860cc8161124e0e6c4924199928624a41d3893682c30e741d08934828b20cc05f8836825304a453280b9017e220a094c851134e02f44c640bb8176211c05f883e817702e405d892c823f3cb427440a599c21684644406f898e1dc429d806e80e3000c04e80a5110101b623b814480cf19ec5c04033939a2baa00bcce3052632ba001c0330c2e000c3268b7f0c8a0e341cc806d0066005c00184c1025201c477e87c9133e1a2c0a489cd00cd01b67298033802e04a41f2401787260e340ef803300da0d1430b8f4b0c2e05845bf80170eda1a2c08f83bd13e60b4453f411f9e72051c1de8b010cfa29fa036c06d006501ee6a98d83051e34e2036c00302c21f245bf868b133e1bec4db4033806601ec08f800310ea181c1d1806d1cbe39da08fc161023d050e0cc8054823f3cec001887510de1ccc303841100da0bec1668e7709f207ba03dc16110a600ce0198f2100f600cc1c686171e7e19141cc811f028e077c1db83450991047e05c80bb07dd01ee0198251071a05844cf81610292000c4e689b70f921a2a019c251071a077c0da8033023e1fdc1de807b098e03342d681370b3e0e5c10d82f1084a2a840a18aa6823f0e3428d80031d322b0a019c147071a05840c283c3023e336c1cb8229006613dc52841b58006058412881df00e2267c4cc87c91d5226dc26380cd1d6e04dc7a383c3072e190471786f50436163c21281b5069d094672f825083df07bc02a42d98ab236c2128c38d16fe058412882d905aa280c39b84f903dd09460b0838f070605841288999028e3cec2a94251800605840c281df08220e843e483cd0dce1f6c2b38e4d136e13e450381ef01ea09421c7c991082229421c1c0711cb1058626e8160836b13e42d382e90c7203342fd8f870a2204b62bc812c82c30e4c0b041ad836a1a9c2d54171826e0bea0b0c16103be05c416c82290d1a394c0d642d9859a0b5c43741ad84520e5c1c780b1035a2f0c09c8bb117e608a41cb838f000602c40d681ff03e2302c5eb8ebb061e2fea0d6c09d0bd905c60388e6482c30e4c72983950066294443a82d515160e740a48383079a1b9c3ed8cf5154100ce001860700aa0e342d3816108be21bc52e82f31d5205241cd8a7f0d4a1bf42f981711baa0b2c26482d9046a177422a85590af229cc25f861f0ec21d8c3b48e310fb61b1c380832b19ea0c7424c8033080905c60a486e70fb633d453b41618b4e0e34001860707420fcc0b082cb035a0b543c58e7708d60bec35286fd0be617742ac8579111a12fc30f851f0ec105861d085a7071a000c1e686e51c621b5c0b0878b1cee11ac193836105f606ac14986a50dfa218475d82ed1ac105861d0838d079a1b9c3ed81490b4e33d420482ed02c20e840b8818e82c307241c686a50be63aec1e686e70d8e1f6c37286d705e60d946af831d09a218bc0b0441383560c9a204c071069d05866f7816087e70e842d3800300e2200c43d82d51baa1b9c37485670e52393456686a50be61bf41a782ed0bba15642bc891b097e) (ReplayFast.packedGroup 6 0x1f3c42d813713d210e44f6407b9a4e34ec1ca807b19e5029e2f083bb10920e9a047c57f053606b203dc02713f101c611f8041016900f62e68b9280771b0c0e981d1171d00d6190818e800300d4000803b04ee2dba01dc001006a043c00b8d271a7600b40018047007e34d45f080d9086a2202000c035002e000401d8039021d00ee01d81d303a209cc5c7403b96fa07541398d6a800300d400b8277005a0a04000803b03a607445858b8f0a6a17345ae8189026a05042a583f9081e077201dcb2d1ada2df45f981d51ad614d42e68d6f0afe32f40c481350282152c1fc840f00e200f43a88d66800300b4001803b03b60744000807b110100ee01680031ada2df46b48bf301b610cc4404035802e08fc366808d006a10146934035802e08fc366808d1d4208441998d00802f005c01a825307a100d631d803506aa18fc21684f9099500d600b8035014e190c323863f1e7e0a9427082910006023c227803b15ba2a44531888115c206ac2308d368523029c31d8355057e023c01dc03b0bb5029e2e7838e811f17641c7403b883e00ec1fa8e4700f6073468c843317ad01ee5c884331675005e01a826d011e005c31d86691d3a0d5427c842d0fae000c1bc89ed10b627bc4f483fd13b5005e01a826d0c760ec401a826d0c7614f404782e90466029c00b85cf0ba20d0475b807b09da3272147c5b90ef501ee14884ed051e075403d429199be07545ae40a7811e0ba4114803504da18ec11983b1014d08ce334863b08be04dc1aa87d708320de40018a5514ce29a443683fd14c5029e1ea85cf0ba217541198d3b17c2348c2048b6f1a6e147401180850b0210cc053423383aa0a42047c233006b1e5c01a8f110c7500d626080350ba2173c2d482ef068216c42de85b70ef6026474e863b09f217cc79582e1011e10b400189ed0d1227c2170c47d083610b400182e0871f11f4047c38f092d012e5348003126100d626484c105de133c2ec82290c7617fc795804b006a121405683f1011e163a267c4c904e6176a265c00313da27bc4f4843910b5132679f834e89830ba405844818aa213021fac3f517190a3e5bb828f17110e4e2a1840107250fd668a81cd1a6d01fe6ca8d3b05363612025c47d00fe012c6c58d8d0cd62e2a025c47d031614b434e85df09020fd46c9840100950fd61fa8dc11aad13064bc81c300262dfc6e444bf8a3a148c68c4497991232740e78cde85232d1c1488b7689032e445c98651171d01fe68c8d1b1a2e2d9c03f8d1287e318ec2fe849507e21dea218cc0917c20a4c5f44017890213b400b441f883e36442188c0688fb125c23e446b987e2e9c1278c2c853b34446c2824f17fd09e613c846b049e365414e8c3e814b13b40524497892e073c0ea8b66809736546c98d191aaa2e4469d852300950a665bb8b9305322d1a24bcd17171e073469c4017802e3272240c497090234f41478d56892f35446c382931a6512367a18f290c92128479744859d9a11b47ce448185360a5c69143f58afe165c32885291a2d0ebe22983af08dd0fc6709855707e20fd423744318862362a235cd1b053a30b2226cbe1049e33ca13ccc09053a2e9a136c27904d9112e68a824f1805107e6c48433085e3002204cd3716de035461843d587aa34f4691829918610f561ea86d1052631021eacd57053a30ca1c1c03f16da02c40568d45045202242c080a91869075e15d85c2805b075c01685b10b7a16dc00e877a866707345be42819e6e18ea0ebc3331ada00b42df85bd0c76007437e82bf05020e0c79b8a1503ad0e0e72c840885030afc2de801d0dfa17cc2df8d6d0392112c29e8a150fae0dec6b38d5d0bce0f3c2938191070635ac21a8bf307aa0a046a282290b0237043a585070a86078c69343838b7a16a42e685791ad2107c2178382889735b4366823f1a02397479585290452359c0c5869d0bbe1c942ce8597085e14146b485cd1ad615841fc846e886f035461a4411811a3a8410143ff882218ea199c63b06aa0cca07dcebf0f2a03ea199c02d0b7a18fc27585bf07fe16a420c85e508aa0ccc16a89511296254c0da894d09760cfe19f8e9e87ff0ffc2df802c885b2454486864d12251096063896a883f25244a9894b129e120c4a64419926624a4326893088231b3407d83d087ff00b42e683ff0aee16c42de834106661044366823903f600fc76080d6882314bc717838d01ae07ec751823e88131b342c5873a880b3a8410843ff87fe2d2416a82d11079076e0d981da87ff24a448682d310850fce6bd8d15061e31ea1f7c12918490f5612d8e5c877b106433343b7803a3bac6e9838d819636ec0704283850630cc13f8c3085070a0c3b741b381be036460140d783662e3406b8b4685c327a44f689e713e2120c4f541d79ace10d45f9403d886a10cc6b3838d1ad100b601e81d705c235b46b7857f0bc217742bb838d1ace14d43128f330dee35c4636802d17e50b862ee85e103ae35b401e82e1071a359c37b8bf3086a1ebc32181370c760e763098e8087070a344b242e1807a07e42ee42bf92ca252c146c64d12c506b62a281ac83af17740eb803d04ef0ec431d41078c460a32016c435005a120408341d784e609dc01e853503ae08e42f082e108de0fe420781dd057e0cce42688430c9a212a15fc33301a1077659d8b91172607745c582bf0afe))) (q (ReplayFast.packedGroup 6 0x1ec768877d00ae3a5c427407b8452126c0534059800200442e585c900ca0d042de85bf0b0a14e47178eb700b20e3426f809903a1016600880010a720dec23d85c90b9601942df85850b4e074402c80b502a901860308055010e025c03d809509d202d62df85c90682168c3188eb711722e82056c5a70345029e6b48c3b1b1e379c69b40a588f6008c322409d8b8a00740eb4099993a32f413f8cae811f2bbc0018970803700e40d240118002006c0084087970e397c705401b80a2169c323801b07ae0a1c15c8b8680ff003c180407b96522cb41208b1080cb019403d8d6903662e3203dc0db01ba2df2032cbf303662cea01fc5a7055100ee01d803f1a4d011e2d38dbc807f00ec0438b6e80230004032801100e200fc2d3864300aa1bd4023801d08be030c0c283b480e312540384047808e10c4117807a807f00fc38c407b9a460a246ab407995b2115c573407180a20002032c01100b60002030c5a70001016e016827080af015416782cd10b5014637a8642808f349c6a282931add0106000802d8b4e02c200bc5a705dd00461a98001802e16fc2de8011000215440168003008e05940208e5301ce18640e34047808e004400081e30d99011e0088001002e16fc24083fe808306141f74017802200042ee8017047208fc0f385350081005e00080110bba07b400b800100221774297804180c2125475b8f3f05663c3200bc0110bba000436681e70ded004600881e900010046000801105461204020800100220a8c17740118002004413681e1002e0abc2a881c30016043a00bc00100ae0ba4008826d03c2014400b8047033a144c720863b0cd2017408783491b8e0624093805b02f5011e13685db00ca000431d8ebf0016011c0e185130aaa017431383af09ca0cf202ecebf008e041a00bc0570002004413681e105d2005c01c81e50a12069200bc05705d20044136805d002e08ca02ec2990465015e000801104da078402b853d0c75015e0d0826c80a300040f5849500a20004008826d03c20ba4781800b19dd0146008826d0a6a000478982ab0b8501061748001004f190c30b81c0802300040f4801100020abc2a8869b0385005e5bb80171725004600081e90021005e14b808e802302c4174869b000206fc2464001802e186c0088d3b004e349c0168003000207240288239047e2f84124805d1a7201041f18f0105ca34dc61880d916de327422484ed04ba34f2020c51d0081014602b805d00a2000202ec0010aee005a020c6c10d7e14ac39c85650abe0fe402e86a2802f009c0008041002e07dc11f40178082000400b805183ee014200bc027000201040fd80168083004469d80271a4e00b4001800103922dbc02082031a72064c02b8be101b2092417286c11be63e1469a83d300e1015e01380010082080c01f80111a762dbc69381c916da348c3908ec118610106013800100ae010202ec4351c1a34d202bc01116de009c693802d000600040e481f919e601ec1ca80d301be30c464e8d3709da17341dd82df1a7900f625c8244806b0dbc7cd402389d20dc404a8dc88023009c01e823f000207dc02b8027000200f411c85dd0b16179422a823f005a008c02e834b068e004423680350006221c41a887309e20ca2008c189047217742c585e5005a000c2378011051d01760008027007a015c011823f005a08e42ee858b0bca064c02e846d003a01c401ac03501a101c60018889064205c202ec0271dc500d615e83b6804708fc5f980230696062465e402396fa008c6b58d6d0a3a17940c9802d0006072477183f908da091c00e809f15c604dc01a4057804e00f4000804183f208fa01ec0270002072401e805100ba08a412d81f7007e00b40018ec1007e010402c8071026a015a038cd6d0706150c6b5405d807a105c028c02700021044366403d800207e401e404196fa2ddc13f82dd0d7a38247608078807b009c00b802700020724058803d008201446b680a701be17346c84051804e1b3402e8051057a1a6c2de80c880bb000401380b1007a010402885cd01ae10dc6b44051804e0004058803d04521b3404681c9015a01c41f28d0080831b3404685790aee02640168003039221fc44388890c7e02b427c804111020bec37f83db1106359c2de8070807b000401380b104521b340468571005a000c0e48b7d17222c2c5b3852900a200f403f85e10b160af402e8b5d031206141ae81751b96117c717407f8a5217341dd8b93171619cc0c5403d968e035c0cd803c80a3072450e8021015900ae200888b0671009e0138d3b00020bb402a81dd03e21132013c1db00020bac17681dd03fe009c6c98c0700563bac03f805503a2188404e892a805707c461f8c0705da015417581c91a3212fc01581fd1722033c0e8824704f2100c2e88d90804f000417681ff03ba009c0f88050811f02945c440519dd601540e4847903fa023a013c1dd0002076c0f882ed00aa072412584bf03fa02d402885d1089603542018247004e008c5eb405188d6014423c82790afe06b20ffc1dd000207c413641dd80020bb405841db83fe000203fc07f09da33820e8c86d000620fa06ac0d51806033c61d40d581b603545d340a589da2d72047c0b5009e023c052829c816b2d9c1278b3a80b30a0c02c4017873608fa000c017005a000405a41359c3e121a05ac00313de) (q (ReplayFast.packedGroup 6 0x786134805483bb08a46e141db84a601520ebc25700a9073610d80548387095402a41c1843201520dfc229044906ee114822283670e2c1e64065874201920d7c39f080d06b614282f883532514179893e82473b3c0138e92822b0c3c091824f022903ee2c5815a803b007407d4067803a019a067c01d019d014600e8050834b00741bb41a3803a1dea0d0c01d1741067600e866c8337007475b418b803a1c7209bc01d026d05ee00e8e6282eb007438b4173803a273a0b8c01d1f4905b600e8f5e82cb00747934163803a1bd20afc01d1c5d056e00e8518803f007400f414f934a000c47e4135846208f459c41279abe2ff41178d4e824b122c63441238eea357c1208bfc82373a9c5d54119964e13fc586411584862fc2089cd2104922f72087cd4717d5043600e856a815b061439a403d87321aac0dd401d803a0f5c28b850f0dde0dec3238f3f073202b40868003004e1fc440688070f7e045c01e410d88761edc32687ac820f0f2c000410599fe341c1898c5c8183044c73640b18182000c05840ff95c2000c4b140fb9ca62dfc79080af026e16c42eb40e79572037e001894681bb0e441c2838b128503364ba800311ed03264e8800312110306486837f121502c61c389da81472134013889e813312d42fa810108e101fe07d8e7e80eb01fc2fb406b93ea009c48a40539cde10f201fc5af1bba12ca013c05301ee026401f8053098e01ac01384f100061fec55c80750976140439684f9026e1f6c382837d1562027c67a815b09b203d451b8da680a701ac05181510772039c5bf8e5f1b7605b409286130b7a0dec1df830506ea046c0648f9100a6095412c834f0ae2080a051c09900d6009c0018ab9156a04042fa80750951026604c80a30b7a05b2051c0990772397c6dd83bf1c560cbc3464099804e000c43c407588ce2ac2035ce51002a00fa031c5c100a9009e0358359007e000c0608477098e13e472980cd06e6009c26e85a71d3a1a941be85f30bf63aec1bd86470c860e64302806d00ea38bc2be80990752018c25d8a9715c629ac57482f3013e02f45e081751749018e03580c109f23a741be80270292037c01f80c106b213e47298373004e13740358e9d06fa169c35285f3098e03342fd837b0c8e0e64321860508ee01d4717857d01323d241d484a71d7613c40018a9115ba0bcc230850100c61cb407a832c8133000c04c814901be13c40018ae3152220244058a6315a602c4179872b0e5a1cbc71886d70fb61ca4195832702320d941b0815f123604540d7862d041603fc1fd4075803a0d042238494804f0d640608e5306e600fc26380cd09f211dc03584f1000613742d38e9d0d4a0df42f985fb1d760dec32386430732129c30288810f0a2224439886d1c5e12ec17980271e920ea4441845900c603d4244831f0d8a1b1c71887630826187c16c885a80c70e6408e81231cfa05d40b9850109d21cac2138e31003e0c9c03a81a900c5009e01f80c1098e033403585a70d4a17ec1bd86430006394c1b984dd0c8e1e14717857d111212ec43688730f021e0c27c8e9d0be62204302839906fa11dc08e84f1004e028c07a8a23020605cc1a78ddf05da11bc11a40a385e6052418f86c50d961b1c71886d70d0e1d8c195832702320d941b081630c3e04540d7862d0416028a060c14906b200fc00180c1002a0e1c06e8aed031e12ec06fc4ad1bf103761c38149000610e44e68ae281830d6401f8e53002a000c44482fb1d5221ca00ac4cd06aa18347c680150c5501c635484db07d501ae1ac839701820002033c11d02f23ba40a7403f8c9e06247298067021a00fa033c60d0312043406e403f80ce01ac22a803f08ce01c426284f90bfe04141a68e270c1e15dc1618726807f000c01f8ecb10e50376001805b09e220d4468815f0d061f6c5b5872d0db6237438d85f30bfe3a0c4714067897a000c33c86610e5e019c542406b800601ac1cb80db8722000200ac5690029035e277847e81ab075412340d1839a0d6a067c6330b46167c3bc40c38956140c32240b5927624e4063893c81670e646e681608163220436d8ad2815f127c32340ad8f6a000c40840a7952a000c49f409989761ac2043c46115b901ee4d58003120501e6234846715a501c61fb800311be2a440c78ab1096e15ba032c69308e901862148ede80b703d44fb86e2808f052c4a140419352000c480403f90f2000c420403b90a2000c41d402d9346000c47d402790fe000c4224011828e2672005c21519b20c6c6434001801600040138011055a169c177802703d20042013c0110076002c0168213004d00b6000802d0016004415a803b0002011c138403b8022002c000803b00b6169c2c340178c2e3d3a005c0010016019401f8016801700fc000859f0b4e168c0328011001602cc05781c30aa23e8a005c00b007f00042d380b100020d4c00080610002169c02a806500220ef4020400b80020194008800b03861544038400b8b4e002c009803f170e09c2032c5bf00e1018624a805080b301e4231845915a901060f18e8a8077078c008c041000200442e5803b04e216fc030405788b6119c573403b800214e401d8039015a07dc01dc001002217241a085bd0b7e171c2e5858500ca00ec02c820304e2015c1c68eeb0b4a38ba02bc0110b7e21642de885f10c200042e485c70b96) (ReplayFast.packedGroup 6 0x3412282250c6a035403f802b18e634bc0c68009034e0da46af8d73064a03a4119400980120352015c0d5005600260048b7f041500ae0428225048a08d400680210072020c0e480450c6601bc0f181f90c6a035403f8525034e0da4027802b0249013e58d8c6f18c631c424e82f904fa06ea015c225048a08d400680210072020c0e480450c6601bc0f181f90c6a035403f802b0136013a015c003010a09143198225046a0034010803901060724022806f03c607e431a80d500fe096c292809b165e10d4146802a813714f40a540858a7a08941228235001a008401c808303920114319806f03c607e431a80d500fe2e0c09a808502962dd203fc52500fe069c1b4810f0226092404d8b33167a0f242c68191012d044e5cb815516a1043e292807f06d2043c08980d904ba06b414281bf090e153c35e83c905c506fe0aa8c7e835b319c0aac3c9024b1b8c02d823703ba0d42089cc11182a2f9460b85210802150c1428490821f0924087849d02aa09f40898c0f17c60be46064113849206b40928113176506b60898bb483231b8c2ee85bb02e5049613e824905f22eb4089c5dd0b760f240b986e2821f092458b8b15161e06b458940d5810607e43198235001a084400481bf0bb9026e58384e8810b2c24274404f966213a2004c08303f2078c31981c9046a00e40108525048a01fc12d80d51a8e002411e81130a4e10d46a4839316e900263198525048a096c6a383cf0322020c0fc81e3039208d401c8021044a04946a58b831a5e35dc07480850802013c2a185210466002404d82f5090e082433a407f80fe0924117825f01b22dea03fc07f17de2d0460a8be5182e09fc20085210a86124203fc2310226043c5f68b3705f2090c03f41dd89420d0a0a5c58d0426052c04b406f810614f41a582471ee2020c0fc8633008a08d431a84e9001a179411d85dc808b18cc122804502a219540c1836d0755011602284e300de091428a81dd02a209860c283aa84bf08bc6a38d5b1a4a01fc5bd42338106072411a80390a4a091412d8b831aea34bc6bb804f12ee1484200809a808b09140418625069605442ee8233008905460a886548467139c271836d046509765cb8d971b3201fc69f40fb8a8e03ea12dc52517ea2fe4293823500722ce41128baf0042020c0e481f903c62fdc5ef8401009e094c3a187470de6198c17b42598006244c326891484af2a5401389368497221c0138842843f111421441df8a62152a0e8cde90e561a44388807d09261c7a0d9c34d0aee0d42024c34f06a204ec101401f8092007a075c0eb183506be0c2800a820b04140c3c18718d60c4463a4187861e1dda005c00b0ae631620bdc8f7003a2432060c8bb1c2a03020a5c15f06c5020604082c6828b253400e88fe825f00744a840eb98320c3c61140df860e2c7458c830f1641035e429801d110d02de71a835080cb33dc62d831319e101160c383aa803b0114032812f01be052c00e83490c9a185c00189330eda25ac06b8964803b011403286170c8604bc3268003016e22bc07585b7003a25ba05bc04506b2195406f812f0296000c30483551f1a067435280b701d62564497821f12cd02de00188a31156087c453406582ce01141ac80df078604bc03280031bda02da06fcf7d1e42037a097c065025e3c84053412f808a0e7c025800306fa052c27b884a81030cdc1624045808a2dfc0404045810201140bd80df80ca000c05380b78c9a2502040c045002a01a612580030c9a251a022c069049619340348065008a3df47908a8c808b01a40b380af007a16a42de80b7033a020406f804511ae234c06388d481bf296452d80c714ad0116088806906fa0b441e686e50dd237a433d80451ee6077c56340b78c9a01a406f4081815e16f42d48ded033a0f0c1a385b480d302045bf806881030194001864d16fe25046098f8d033a16a405a4069814e01960328003010201a44b88e990bc62512034c08100ca045c1918167000619342f1894714021a3c70b80691e8d020630680650646059c2f18f4680cb0df412b864d022e0e8c191816703a206bc0d980810dca1bac2698de9138a3d4c05b8145025e01947bf86af04b2096c3068f4684b7297c55f845115950966001817b12ba24cc228896a82f737b41b3817a825f051412b83a303a206cc3728de91ea6045c1be81af0c9a04bc00a887c825f000c4268f8d025e02ea0a2c257074607440d986e506fa0c8c0a280651efe000c1a88f8d1efa24b20a2c257074607440d986e51bd23d4c374867b0c9a000c0a2829503be03d417d89f71099051641c8f8d1efa05120e8c2570c9a0b5c001884d05ae0b347be81d084af095c72f865484af000c02582cd06fa0194425425582be1912129c51d0a8607542b041bf8b1606fa127cab70497000c4a24229893a0552093c58b037503566a18127047a2fc203fc5210802035202ac07f00a901be114806e848f08a4285424584521d5a0aac22902a908de1148236848708a4167424184521a32041c229010508fe1148f90812f08a404b423584523a1a119c2291da508961148e8884473a4402a421b84520f1210cc2290dc108561148666842708a46ff4211845237f2105c2291c3907fe1148da283fb099402a4197832e01520fdc26100a907ae135805483d3096c02a41e784be01520f2c26300a9)))) (q (q (ReplayFast.packedGroup 6 0x178c00f858b016e18f430481c3068a06e41018303027606bc31a80df011a16fc113401380fe142400485e3003e0adc6e48013002e071a03fc0090bc6007c2c5809d04aa372400980951df601fc1604095816e00242f1801f013a030c2c5825500e6069431e81c301ae02541e181b101db06e41a740958012178c00f809d1b923cb404a86771ca601fc04d40d781ae00242f1801f013a372479680950cee1d9400c80730c7a070c04b806481af00242f1801f013a372405b81a50c7a18240e186350292023204dc0b7034a0df4066817b003a051c4f889cd13d901fe1a280b680e7007c2c580b70012178c03f8073068a15c404e83c304a901ce03f800900e6007c2a38067016e069431e85e3069e185c79086451b920cc43b281ae80ff00240398609031a02dc0d285e3003e038408e8e53069e060415d8dc90032025c39f857101f501ce00f858b0012178c31a853102be01fa033c01f0b1600243048172803f02dc03981a50012178c323801f093e035c09c8f3f069e08041f086430c26129c25585710af203b431a809b0c0605340bb810300cd03b603980f5016e069400485e30c8e007c24f80d70ab20e6432186051e7e1824102837d0c721a9427580ed000605bc34080e7024601141b084d512c903b605b81a500421a040c840738012178c323801f01ae02dc0d28f3f069e08047968643094e18240e18e350d5a114c096401f9e7e00242f186430c260c0c25384ab0c8e18240e181cd0572057c07685dd0012070405b81a50c7a18240f385310a660d3c0c68073040203cc00f40ed8c8e0ae41e08f3f016e00240f381c301da04ec0b540ed8c8e0f0478440b7801202dc72980ed06aa0432076c64f016d035e00486090386177205bc0090bc6035c37681091f2a13e400485e30c121a9405b8601039a03b206bc0d701e20cc419a864481e300242f18ebb021a0d4206bc009030618f400580d706aa0d4206bc0090c12060c2f1863d01be070c0058635011a3cfc7908dc8816f047c6e48f42812f38ac7cd86448013195404b8009021e195431a836901ae1912004c0f1016e002432a83691bda2dfc3228647042a1854309858b02b614c402440f18caa02dc00486331092049408a811901e1045608a811a816f195404bc3691bda025c31e8369016e07fc0be8dcd037502de04b863d0592049c1b48b7f016e1912093c0970c7a08fc0c2409796fe025c1b48dec812f05e42f1836906a2025c0938049027204ec10d874507ba05aa04bc127021e025a093c36b047e06ba04bc09706da0da433b8765024e191a0bcc3691bda0d3c1b486470c8a162c2b8815e821b18240d28ded0c1a0da4609858b01c20aec0c6822707860064180873f021a128c0c481788087010c2d941bf83e203e20dec15512da19344a741b381ce0e241c0895280b301640018d58835b0d4c31d41a7834a0d340d28189034e0d5432a860903f606b400583311bd906b60d281ab821217fc35241a781f2178a0d2c4cd002906362718638830f110c51341758bf618040ad416b844205aa097c12f00f50196082818700ca074c0ba4187830e07640e5818c8333263c00e8a668323253c0138aea831b319469883131a8105f637682470ec905d668f8c61062634320a8c1830455052623b8f70808f00ac128802702a1004602381490021011e02388f8813718d4298807f094a37140af407f8c86026c07d8f2d00fd05be00181550c9a25b206bc4a501ad02366d2808d04e905ae01d801d01490576001801d120a193403d415592de000c5764151926e06ac494411395c6000c4b240f19cbe18d406b40ef81de31dc18a8d0a81df0c2c1848c5e8133051c04c40ad909203bc07c81f10caa090405640ef90921954120826081230244044802481db057c04dc09d0c85023604a8de28103026c0468f210caa0d3c17386331d1a1c1c2a486130a6207e40ad81cd010209d204dc6330bf217f4312810f0135023607681390bc6089431980ef0bc60204046821881db178c11286330c6a042423b85ff0c0217ec1a88f8901da195c0788151038903c678480ef821e05f2076c0ef01da03c40de81a48103043c31985bf0bba18940878113069e11cc0404113821e17740f68473058904064f78003122503e6087820681af0da41b5836d04510296421824b10a221cc08088891d3221e405282fb026e0df406b85e3030a09341f680f501f2035426382471c5a1c2c319811306d2066a052c24b10a2040444488731d3221e408b8843028e17d425a89cd169e0df41c88399075a19144368613014904064398ded110e0e641b982fb1086092c0808851028e045c0b5815d1101044606a88791086221c1258851022237c406a4153878e000202bc05701fd052e270813585e2057c321412586d61952015c02b13dd01e603c84648227212439a410f85d616fc7a08f7d069d03a61b386548107020c2c58585045902ee09480030175035641a80031061034e0018f60814b085c0a9409b8a221772042c42308b20e9405f81d102de3b0c24c8f7481070f9c11640159bda0d540ba8c130c1a18ac2e3863b06ce0cc400a81b280470aec011407f8c260292037cad50006255a027c1991251011656d800312b900e63a48cc3184e034c5b0402b804e2432010c953004e2bba004c08303f2078c0378633008a072411a80390042) (q (ReplayFast.packedGroup 6 0x3d8c4eb40579e42019c2df8dcd13ae27b40288399022e3e3c00f404d94d2009c494401598460c2c60c40098012005201ac05708ce021a004c60d012e190c2d885b70c8a3944266835500c601cc0c1800903160ed402682ff0069025e04980dd001d024e3048355001502464a5802701fd0236001895a807f00fc18c8754801300240d6408b8012054a041c00901050206004820e80ff0024111407b8012041a02ac00900a901d6004837880e700240d14071801208e2036c0090cd1019e004813680cb00240b2406180121b5202fc0090a5d01760048ce480b7002431f404f801209b2025c0090459012656c8027129100e6001802715cd00ce4ed8003121500c64ce838711f100be00480831e7d007e2df810f0bc1007600480da800300241bf8000802f002407783f28023000c01380d30022005c00e8387133900767378f44802f000c559400f80120002005c63b0013002c00486090a72019c0cd40098012005c005800f0da60674771400f80123e3460985a9001e000c00e801f025e05140ce802d018e053a00fc00f0006002460985a91f1a069400b8e53033a0dcc1aa80150c7212bc275801f12d2256c07f896d115a03f4038401f816a007c4b3895712be1d64455401f803e063c454895508ba030200fcd59018e256406088a6801f002460985a91f1a0694007819d06e6016c00f8027129a2524063894a803f005c5738ad901fe01c4575400f8012304c2d48ded073216c42db8f8d0c360df4019800f00f6007c725817307ed003e017800b03d600240d28f7d1f1a37b41cc8c130b5200cc0c18017001e032c1108850801f13c41be8e4b11c204ac06a4009805e005c00485dd0b52008c2de85e3001e057401e80310067254447c814506be210a018c02f002e00242f284550bba16a401185bd0bc6003c0ae8031002216c42db817306fa00cc01785e30022005c2ee85a90bca115425d84f106fa14044e6872b00822b940c7819902623d32018c0e715de26b45748a6b017e061a007c017001217742d885b702e600bc2f185bd004616a42f284551ca600c4001816f00d20584007803912e1003e00181610016064c1be864d0bea24c44b481a9014e212c18e80bd001d00c6005819306fa008412b80a50136013c0b0894d129e250c2fa82f3063a003e3628e3102623dac714400d8c9a093a004c00b0a6a00bc00481490062145430185e30c6a17ac0b8864303f216cc00d800d001e394c03040318012002c0fc85fb00ba002a004c00b0a6a00bc018819b0012178c31c814b0b7e0dec0d083c305fa025a018c02f0bc6002c29a80091ca618e40a581a103f201d2017c0090159005e00581bf03f5002e039803100160094729802f1e1218740ae80170c2e190c79082670c1200242e785d10eda04a40658ba3183a2d0c6158c1f1836309c61481d503e900be018807300160094729815d0c2e19141988f210eda061409480cb01d500962b6801a8017002c03980090c12009402480810d4a00ba024c00b00e6002430480250092022c6cd404980e6178c005803100960d4409c80090c12009402f80490c8e123c2ca80911b35012602f861500e6002c0048609004a150402484f90d4a37840ba40498c26002c039803100960d4409e81330036002430480250a82042c758807f0091017e03985e3001600c40258351027204f4099801b0012182401285410c8619141f4805f078601242ca85790439012e00586171e7e1914198804b02da0422025c07300121824012800b0aba00be3b28d9a801700240398609004a00c41be800b0006057426e8e530bc605841a88731012e00bc32680a312ca048c49982d508ce041431a8cbb032a05040368154805f01cc018800b02ba178c0048609004a394c39880970036072400184dd1096012c4a281a905aa33fc6a18c6b01ca00bc294820d0b2e38040cf403980060df432680a3126607cc4b5400b80ca00240398609004a00c40058141027e061472982570042092c00d85e30072026c4a8894b1286253c05984bb05e617d46fc803f0e56252471885790ba500e627c806c801701cc2f18073013a029403280090c1200940188039023a095c0108e7d0e62025c00585f30c6a3764378809b12a2252c4a7803f129100e606f800900e618240128731012e002c31a808d1d42055c71a84e9012600e4321409d801201cc30480251e42394c04e869b1e61027630b86450662394c79080eb0eda04a2032c00900e61824012803106a2062430b8f2116fe394c79f80df0c8a019404681111d421cc434d8157018a13a401cc21f0071026e013824f012b3aa4575407f8ae20dea039c009015a058c322806781d2033a018c031034a0dcc084403180ce00c46f681a500121954728836702a2060c319800a80cf0024304803104ea37b40d2818900ce0d9c1aa800b0dda366a033c609034a06ac0d28ded03120024304803104ea01941aa863880cb18d400587311f3500c6018856d034d00c60048c130b9602b2011c10f0e0d007e57781a511c9006e1a681a5069d004e0fb801a801302dc0d280090bc618f40e1801f00e6004c011811d1ca603b4070817f057606c2011c01300fe1424033850d00e600242f1801f016e069431e81c3012a026c210834f027e04ec30b8f210c8a3cb401880650c6a037c0114095802601fc28680730012) (ReplayFast.packedGroup 5 0x2c946458ceb067a14a40688c9e807701841988c8b062a313a012cc9119ce0c241988cd2803732c46418331061232b2002c51d064637043a5874f0a9e38246fd8159000a006c01283d919160cdc640402596aa0cdc5af401b836e25dc0e78b52800f0c8c65f8331066e32ec64c830b06120c346248c851992010c0f4826f076233146558cc716b2160428e8007036d004e007838b00f6009400d81c90ada050c0cb80130b66078c5ac8cc51932150c01d81e904de32ac66385810a3a165c054874f184214ac044825307be3aba01dc00f0716006c2b6807b004a065c004801f0c9a2efc30480670102331c07f843519810096007838b00f600946428317062a0c246648c490bd232ea01bc221000500a6293842f05b600a2019c0f903c1000e004801f0006221c01e803b014a12ec421814709e2185c790876d110200cc44140038006212c0048036807b092c001884b0002067401bc64d003d00ce0b3861700fa1164395813116fe190c01e8052805b03e40ed40278c1201b2010c4e100b5007e00f802d003e000c01082b11209008604780210066009c00f80031266019c2de81131e7e05544a084b108562132010c027003e000c499808f004202140894021803e000c48282b1005a007e444808f003e119c089401f804e29ac01089ad12a6023c01f801f0972130c2068036807f044c4a98021135a051c04784f1004e29ac05c80ab007e05a404f88e701c60b4c03b802a807f009c5358021135a02e40478953006604ac0898e4f03a20a2c050403781ce2dfc54b403392d6000c57440279cbe009c0d9800e804f397c006c6090b7e3c8432184dd00ca008c01b861509c2017c0ad81cd02690006000803300120082000c067001e0004013861b003e003401f81bc801b000432680908003394c00680a700ce000404a8950801b007c0228003006600341dc804901ee191c12080630b5216f42f9896912da120c07f4049808a1934019400d808a003401940458562011201cc039129901164a18027049d00ce001803312e23944000824e8067000c00f80010012039c1dc864712ca16a42de8424805b166c007401f80ae25240198049005a002402284bb00b22a3c08b806b14c216fc6e680510732007c22a827a80d700cc4a48049005a016454781471ec6019c569873d15ad01667908a6100662524024802d0c2e051c3b68ad300de016420e40578066193400480448067023456c402b805600cc0648f7d04b100ce01980cd0056000c4878101010a09647c68910806700ac080800f0c9a01ac0498e51070200ca015c9e900ce27b4080802b12ea24340a3805713a2003c058873d16fe))) (q (ReplayFast.packedGroup 4 0x7dc00b82f306162adc2548ab4802f2e9406c8b448027019c005839d0c850006006801b00ce18240058023002e004c017807f01063cac32180af0bc21284000804d007210542bc80030c521a6c05e8f930056011c1698c2e802f0814006801b059615b400180170c8e190c79f80af0732181412b8047009a00e40488423017a0a7c35c86b70cbe385c7bd843e802f00340338609001617446e48019054e1d9400b402380ce1824005804b009e15b439884c90ba20a9c36c801680371824010876d0b7a1bbc30b8647000200341e140138046020c2ee4007897612d44b64005801e00141bf8009003e061432682b1049d001600480130d56001c009800f071601ec19d8331000a32ec1858309061a31246428cc9076200dc00d860900e1006e00982b9004d001600983310676003c1bf838b0116043c00d802500760014013c0670eca0ecc6e48642804b003c1c5856d06fe00b4013807500d1006e2b6800f003607f466a830b061a31543118cec8037003c304801b1925001e009800f06fe0e2c045807b000e15b40f2803303ae00146748c930662006e1848cd4800b043c2b6832306ae048400d85810076187409e8005004a17642e7803d066e0cec198805d0b2200fc5a98c8f03be00a42058c8c807f0c242948b5b1936034466b403d96be) (q (ReplayFast.packedGroup 3 0x1e43778034801b2bac07f80991355002e25d85010e5a159c726818f00822a4c2158a66800f253c4a8894b126e24a427d88f88003003c06e80010036001401a800280030014006801b0c12016c2758067003e0084005800f000214f40cd839900260bc40af8011070e25344a8894b000e06d4304800b0a7a0084178815f0c8616a402d84eb067d00460078ab70022250a009c6090016000403387d7001a006c00780131b9203843b28017006202ec0c28014802f0034304800103b62db40098067001614f42d8805501c216a4102819b07321f5c00d85f3001e394c02680390122095c0018423017a110438a86bb0542) (ReplayFast.packedGroup 0 0x24000801f000a0ac40018e5f16fe019c003801d07ee07bc270800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22143 : (runProg 6 (evenMask 217) (s22143,get4 s22143 0) p22143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h16 h26 h64 h72 h78 h81 h90 h92 h96 h102 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4532,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1035 92),Z5425,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1853,Z7002,Z1853,Z1853⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z193 u72 72),(R (R (R Z4860 u72 72) u96 96) u102 102),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1150,Z5574,Z1150,Z1150⟩,⟨Z2175,(R Z7293 u16 16),Z2175,Z2175⟩,Z3452⟩,⟨⟨(R u26 Z478 26),(R Z5067 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5838 u112 112),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R Z2457 u16 16),Z7425,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3656⟩,⟨⟨(R Z776 u111 111),Z5215,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1521,Z6824,Z1521,Z1521⟩,⟨(R u49 Z2688 49),Z7710,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4009 u72 72) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4632 u102 102) u112 112),Z35,Z35⟩,⟨(R Z1090 u81 81),Z5461,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1889,(R Z7056 u16 16),Z1889,Z1889⟩,(R u92 Z3082 92)⟩,⟨⟨Z263,(R Z4906 u78 78),Z263,Z263⟩,⟨Z1172,(R (R Z5682 u102 102) u112 112),Z1172,Z1172⟩,⟨(R u107 Z2229 107),(R Z7313 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3500⟩,⟨⟨(R u107 Z548 107),(R (R Z5097 u78 78) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z6250 u16 16),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u49 Z2525 49),Z7489,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3713⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5265,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1577,Z6872,Z1577,Z1577⟩,(R u126 Z2769 126),(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4757 u72 72) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z5488,Z1107,Z1107⟩,⟨Z2020,Z7142,Z2020,Z2020⟩,(R u127 Z3255 127)⟩,⟨⟨Z323,Z4957,Z323,Z323⟩,⟨Z1192,(R Z5726 u102 102),Z1192,Z1192⟩,⟨(R u43 Z2252 43),(R Z7336 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3547⟩,⟨⟨(R u92 Z610 92),(R Z5135 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1397,Z6727,Z1397,Z1397⟩,⟨(R u49 Z2576 49),Z7559,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩,⟨⟨(R Z984 u81 81),Z5316,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u127 Z1618 127),(R Z6921 u16 16),(R u127 Z1618 127),(R u127 Z1618 127)⟩,(R u120 Z2823 120),Z4220⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4794 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R Z5542 u96 96),Z1132,Z1132⟩,⟨Z2058,Z7197,Z2058,Z2058⟩,Z3351⟩,⟨⟨(R Z375 u16 16),(R Z5014 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1225 u56 56),(R (R (R Z5763 u96 96) u102 102) u112 112),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z2315 109),(R Z7366 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3599⟩,⟨⟨(R Z695 u16 16),(R (R Z5166 u78 78) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1487,(R Z6773 u16 16),Z1487,Z1487⟩,⟨(R Z2651 u56 56),Z7640,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3858⟩,⟨⟨Z1016,Z5366,Z1016,Z1016⟩,⟨Z1756,Z6950,Z1756,Z1756⟩,(R (R u120 Z2890 120) u128 128),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4557 u96 96) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z5445,Z1046,Z1046⟩,⟨Z1862,Z7006,Z1862,Z1862⟩,(R u43 Z3015 43)⟩,⟨⟨(R u65 Z221 65),(R (R Z4865 u72 72) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,(R Z5655 u102 102),Z1155,Z1155⟩,⟨Z2201,(R Z7298 u16 16),Z2201,Z2201⟩,Z3458⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5074 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1312 26),Z5982,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u113 Z2506 113),Z7436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩,⟨⟨(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),Z5223,(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1527,Z6848,Z1527,Z1527⟩,⟨(R u113 Z2719 113),Z7776,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4664,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z5467 u96 96),Z1095,Z1095⟩,⟨(R Z1939 u102 102),(R Z7063 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u92 Z3098 92)⟩,⟨⟨Z272,(R (R Z4913 u78 78) u102 102),Z272,Z272⟩,⟨Z1178,Z5690,Z1178,Z1178⟩,⟨(R u107 Z2239 107),(R Z7318 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3512⟩,⟨⟨Z565,(R (R Z5105 u78 78) u96 96),Z565,Z565⟩,⟨(R Z1382 u28 28),Z6314,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2529 49),Z7504,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3756⟩,⟨⟨Z936,(R Z5271 u96 96),Z936,Z936⟩,⟨Z1584,(R Z6901 u16 16),Z1584,Z1584⟩,Z2787,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4762 u72 72) u78 78),Z87,Z87⟩,⟨Z1111,Z5496,Z1111,Z1111⟩,⟨Z2032,(R Z7176 u16 16),Z2032,Z2032⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R Z349 u72 72),(R Z4961 u112 112),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1200,(R Z5733 u112 112),Z1200,Z1200⟩,⟨(R u107 Z2276 107),(R Z7341 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3566⟩,⟨⟨(R u45 Z628 45),(R (R Z5148 u78 78) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1449 92),Z6742,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u113 Z2603 113),Z7573,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3800⟩,⟨⟨Z989,Z5320,Z989,Z989⟩,⟨(R u64 Z1634 64),(R Z6927 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u120 Z2869 120),(R Z4236 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R Z4808 u72 72) u112 112),Z159,Z159⟩,⟨Z1137,(R (R Z5546 u96 96) u112 112),Z1137,Z1137⟩,⟨Z2067,Z7223,Z2067,Z2067⟩,Z3378⟩,⟨⟨(R u1 Z414 1),Z5023,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1231 120),(R Z5771 u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7373 u16 16),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3616⟩,⟨⟨(R Z746 u16 16),(R (R Z5173 u78 78) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1494,Z6787,Z1494,Z1494⟩,⟨(R u120 Z2659 120),Z7654,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3862⟩,⟨⟨(R u92 Z1020 92),(R (R Z5374 u96 96) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1782 u102 102),Z6962,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u49 Z2902 49),(R Z4384 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4572 u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,(R Z5449 u112 112),Z1064,Z1064⟩,⟨Z1877,Z7012,Z1877,Z1877⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z232 65),(R (R Z4877 u72 72) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,(R (R Z5664 u96 96) u102 102),Z1160,Z1160⟩,⟨Z2206,(R Z7302 u16 16),Z2206,Z2206⟩,Z3464⟩,⟨⟨(R u43 Z519 43),(R Z5081 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1316 26),Z6066,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u113 Z2511 113),Z7453,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5230 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1536 26),Z6852,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨Z2734,Z7783,Z2734,Z2734⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4733 u72 72) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,Z5474,Z1099,Z1099⟩,⟨Z1956,Z7086,Z1956,Z1956⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4922,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1182,(R (R Z5709 u96 96) u102 102),Z1182,Z1182⟩,⟨(R u43 Z2243 43),(R Z7324 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3524⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5110 u78 78) u112 112),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),Z6474,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u113 Z2550 113),Z7517,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩,⟨⟨Z957,(R Z5286 u102 102),Z957,Z957⟩,⟨Z1610,Z6908,Z1610,Z1610⟩,(R u127 (R u120 Z2815 120) 127),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4774 u72 72) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,(R Z5527 u112 112),Z1115,Z1115⟩,⟨(R Z2047 u111 111),(R Z7181 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3318⟩,⟨⟨Z356,(R Z5002 u96 96),Z356,Z356⟩,⟨Z1206,(R Z5744 u112 112),Z1206,Z1206⟩,⟨(R u45 Z2300 45),(R Z7347 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3574⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),Z6760,(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R u113 Z2614 113),Z7597,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3816⟩,⟨⟨Z995,(R Z5330 u96 96),Z995,Z995⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6933,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u120 Z2876 120),(R Z4296 u112 112)⟩⟩,⟨⟨⟨Z165,(R Z4823 u72 72),Z165,Z165⟩,⟨Z1142,Z5553,Z1142,Z1142⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7233,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3397⟩,⟨⟨(R u65 Z440 65),Z5036,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R Z5790 u102 102),Z1254,Z1254⟩,⟨(R u45 Z2333 45),Z7400,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3632⟩,⟨⟨Z750,(R (R Z5184 u78 78) u112 112),Z750,Z750⟩,⟨Z1506,Z6800,Z1506,Z1506⟩,⟨(R u120 Z2667 120),Z7658,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3881⟩,⟨⟨(R u92 Z1026 92),(R Z5379 u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u107 Z1818 107),Z6971,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2942 u125 125),(R Z4476 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4604 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1071,(R Z5456 u102 102),Z1071,Z1071⟩,⟨Z1884,(R Z7037 u16 16),Z1884,Z1884⟩,(R u107 Z3045 107)⟩,⟨⟨Z247,(R Z4886 u72 72),Z247,Z247⟩,⟨Z1164,Z5674,Z1164,Z1164⟩,⟨(R u43 Z2223 43),(R Z7308 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3489⟩,⟨⟨(R u43 Z532 43),(R Z5090 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u26 Z1326 26),(R Z6170 u16 16),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7457,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3707⟩,⟨⟨Z922,(R Z5253 u112 112),Z922,Z922⟩,⟨Z1572,Z6863,Z1572,Z1572⟩,⟨(R Z2757 u56 56),Z7808,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4748 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z5481 u102 102),Z1103,Z1103⟩,⟨Z1967,Z7138,Z1967,Z1967⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z308,Z4952,Z308,Z308⟩,⟨Z1188,(R Z5714 u96 96),Z1188,Z1188⟩,⟨(R u43 Z2247 43),(R Z7330 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3542⟩,⟨⟨(R u92 Z603 92),(R Z5129 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1392 92),Z6719,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u113 Z2555 113),Z7534,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3765⟩,⟨⟨Z962,Z5300,Z962,Z962⟩,⟨(R u127 Z1614 127),(R Z6917 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u120 Z2819 120),Z4196⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4785 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,(R Z5534 u102 102),Z1126,Z1126⟩,⟨Z2051,(R Z7186 u16 16),Z2051,Z2051⟩,Z3325⟩,⟨⟨Z365,Z5006,Z365,Z365⟩,⟨Z1218,(R (R Z5756 u96 96) u112 112),Z1218,Z1218⟩,⟨(R u45 Z2310 45),(R Z7351 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3591⟩,⟨⟨Z688,(R Z5159 u78 78),Z688,Z688⟩,⟨Z1466,(R Z6767 u16 16),Z1466,Z1466⟩,⟨Z2628,Z7614,Z2628,Z2628⟩,Z3825⟩,⟨⟨Z1002,Z5360,Z1002,Z1002⟩,⟨Z1731,Z6941,Z1731,Z1731⟩,(R u120 Z2885 120),(R Z4332 u96 96)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4849 u72 72) u96 96),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1146,(R Z5563 u102 102),Z1146,Z1146⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7258,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3433⟩,⟨⟨(R u26 Z471 26),(R (R Z5063 u78 78) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1270,(R Z5817 u102 102),Z1270,Z1270⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7411,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3641⟩,⟨⟨(R Z772 u111 111),Z5210,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1517 u125 125),Z6812,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u120 Z2673 120),Z7697,(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u92 Z1030 92),(R Z5421 u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1837,Z6978,Z1837,Z1837⟩,(R u126 Z2973 126),Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4536 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z5426 u112 112),Z1038,Z1038⟩,⟨Z1856,Z7003,Z1856,Z1856⟩,(R Z2996 u90 90)⟩,⟨⟨(R u1 Z195 1),(R (R Z4861 u72 72) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1151,(R Z5578 u112 112),Z1151,Z1151⟩,⟨Z2176,(R Z7294 u16 16),Z2176,Z2176⟩,Z3454⟩,⟨⟨Z500,(R (R Z5068 u78 78) u112 112),Z500,Z500⟩,⟨(R (R Z1302 u81 81) u90 90),Z5840,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u49 Z2490 49),Z7429,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3660⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z5216,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1522,Z6825,Z1522,Z1522⟩,⟨(R u49 Z2694 49),Z7771,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R Z4011 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4640 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1091 u81 81),(R Z5464 u96 96),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u45 Z1892 45),(R Z7057 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u92 Z3087 92)⟩,⟨⟨Z265,(R Z4907 u78 78),Z265,Z265⟩,⟨Z1175,(R Z5684 u102 102),Z1175,Z1175⟩,⟨(R u107 Z2230 107),(R Z7314 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3501⟩,⟨⟨(R u107 Z551 107),(R Z5099 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,(R Z6258 u16 16),Z1360,Z1360⟩,⟨(R u49 Z2526 49),Z7492,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3715⟩,⟨⟨(R Z932 u81 81),(R Z5268 u96 96),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1578,(R Z6885 u16 16),Z1578,Z1578⟩,(R u126 (R u120 Z2771 120) 126),Z4112⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5489 u112 112),Z1108,Z1108⟩,⟨Z2021,(R Z7173 u16 16),Z2021,Z2021⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z346,(R Z4958 u102 102),Z346,Z346⟩,⟨Z1193,(R (R Z5727 u102 102) u112 112),Z1193,Z1193⟩,⟨(R u107 Z2270 107),(R Z7337 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3555⟩,⟨⟨(R u92 Z611 92),(R (R Z5138 u78 78) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1412,(R Z6732 u16 16),Z1412,Z1412⟩,⟨(R u49 Z2579 49),Z7567,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3794⟩,⟨⟨(R Z985 u81 81),(R Z5317 u96 96),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1619 u96 96),(R Z6923 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u127 Z2828 127),(R Z4224 u102 102)⟩⟩,⟨⟨⟨Z139,(R Z4799 u72 72),Z139,Z139⟩,⟨Z1133,(R (R Z5543 u96 96) u102 102),Z1133,Z1133⟩,⟨Z2060,Z7203,Z2060,Z2060⟩,Z3357⟩,⟨⟨(R Z377 u16 16),(R Z5015 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1226 u56 56),(R (R Z5765 u96 96) u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z2317 109),(R Z7367 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3613⟩,⟨⟨Z696,(R (R (R Z5167 u78 78) u102 102) u112 112),Z696,Z696⟩,⟨Z1488,Z6779,Z1488,Z1488⟩,⟨Z2652,Z7641,Z2652,Z2652⟩,Z3859⟩,⟨⟨(R u92 Z1017 92),(R Z5368 u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1772,Z6951,Z1772,Z1772⟩,(R (R u120 Z2891 120) u128 128),(R Z4352 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4559 u96 96) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,(R Z5446 u102 102),Z1056,Z1056⟩,⟨Z1866,Z7007,Z1866,Z1866⟩,(R u107 Z3028 107)⟩,⟨⟨(R u65 Z225 65),(R Z4870 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1157,(R Z5658 u112 112),Z1157,Z1157⟩,⟨Z2202,(R Z7299 u16 16),Z2202,Z2202⟩,Z3460⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5077 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1313 26),Z5994,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u113 Z2507 113),Z7438,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5224,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1530 26),Z6849,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2720 113),Z7778,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4676 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R (R Z5468 u96 96) u112 112),Z1096,Z1096⟩,⟨Z1949,(R Z7064 u16 16),Z1949,Z1949⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4914 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1179,(R Z5693 u112 112),Z1179,Z1179⟩,⟨(R u107 Z2240 107),(R Z7320 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3517⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5107 u78 78) u102 102),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),Z6334,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2530 49),Z7506,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3758⟩,⟨⟨Z941,(R (R Z5272 u96 96) u112 112),Z941,Z941⟩,⟨Z1586,Z6902,Z1586,Z1586⟩,(R (R Z2809 u56 56) u63 63),(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4763 u72 72) u78 78) u112 112),Z88,Z88⟩,⟨Z1112,(R Z5500 u112 112),Z1112,Z1112⟩,⟨Z2038,(R Z7177 u16 16),Z2038,Z2038⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R Z350 u72 72),Z4963,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1201,Z5735,Z1201,Z1201⟩,⟨(R u107 Z2277 107),(R Z7344 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3569⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5149 u78 78) u96 96) u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1459 92),(R Z6748 u16 16),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u113 Z2604 113),Z7574,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3810⟩,⟨⟨Z990,Z5321,Z990,Z990⟩,⟨(R u64 Z1640 64),(R Z6928 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u120 Z2870 120),Z4244⟩⟩,⟨⟨⟨Z160,(R Z4810 u72 72),Z160,Z160⟩,⟨Z1138,(R Z5548 u96 96),Z1138,Z1138⟩,⟨(R Z2072 u56 56),Z7227,(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z3388⟩,⟨⟨Z429,(R Z5024 u112 112),Z429,Z429⟩,⟨(R u120 Z1234 120),(R (R Z5774 u96 96) u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2329,(R Z7374 u16 16),Z2329,Z2329⟩,Z3618⟩,⟨⟨(R Z747 u16 16),(R Z5175 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1497,Z6788,Z1497,Z1497⟩,⟨Z2663,Z7655,Z2663,Z2663⟩,Z3866⟩,⟨⟨Z1022,(R Z5375 u96 96),Z1022,Z1022⟩,⟨(R u43 Z1789 43),Z6964,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2921 113),(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4580 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,Z5451,Z1065,Z1065⟩,⟨Z1879,Z7016,Z1879,Z1879⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4878 u72 72) u102 102) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R Z5666 u96 96),Z1161,Z1161⟩,⟨(R u43 Z2212 43),(R Z7303 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3465⟩,⟨⟨(R u43 Z522 43),(R (R Z5083 u78 78) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1317 26),Z6070,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u113 Z2512 113),Z7454,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3686⟩,⟨⟨Z883,Z5247,Z883,Z883⟩,⟨(R Z1543 u62 62),Z6853,(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨Z2744,Z7787,Z2744,Z2744⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4737 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,Z5475,Z1100,Z1100⟩,⟨Z1959,Z7098,Z1959,Z1959⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4931,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1185,(R Z5710 u96 96),Z1185,Z1185⟩,⟨(R u43 Z2244 43),(R Z7325 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3525⟩,⟨⟨(R u92 Z594 92),(R Z5112 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1388 92),Z6714,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u113 Z2551 113),Z7531,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩,⟨⟨Z958,(R Z5289 u102 102),Z958,Z958⟩,⟨(R u127 Z1611 127),Z6910,(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u120 Z2816 120),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4779 u72 72) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z5529,Z1122,Z1122⟩,⟨(R Z2048 u111 111),(R Z7182 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3319⟩,⟨⟨Z359,Z5003,Z359,Z359⟩,⟨Z1207,(R (R Z5753 u96 96) u102 102),Z1207,Z1207⟩,⟨(R u45 Z2301 45),(R Z7348 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3575⟩,⟨⟨(R u109 Z663 109),(R (R Z5154 u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R Z6764 u16 16),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u113 Z2616 113),Z7600,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3817⟩,⟨⟨Z996,(R Z5332 u102 102),Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6934,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2878 120),Z4316⟩⟩,⟨⟨⟨Z175,(R (R Z4839 u72 72) u96 96),Z175,Z175⟩,⟨Z1143,(R Z5554 u112 112),Z1143,Z1143⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7234,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3399⟩,⟨⟨Z455,(R Z5042 u112 112),Z455,Z455⟩,⟨(R u26 Z1255 26),Z5799,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 Z2334 45),Z7402,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3633⟩,⟨⟨Z753,Z5193,Z753,Z753⟩,⟨(R Z1514 u125 125),Z6801,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨Z2669,Z7663,Z2669,Z2669⟩,(R Z3976 u72 72)⟩,⟨⟨Z1027,(R Z5403 u112 112),Z1027,Z1027⟩,⟨(R u107 Z1819 107),Z6973,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2946,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4612,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,Z5457,Z1072,Z1072⟩,⟨Z1886,(R Z7053 u16 16),Z1886,Z1886⟩,Z3052⟩,⟨⟨Z251,(R (R Z4889 u72 72) u112 112),Z251,Z251⟩,⟨Z1166,(R Z5675 u112 112),Z1166,Z1166⟩,⟨(R u43 Z2224 43),(R Z7309 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3491⟩,⟨⟨(R u107 Z542 107),(R (R Z5092 u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1327 26),Z6186,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2522,Z7458,Z2522,Z2522⟩,Z3708⟩,⟨⟨Z925,Z5255,Z925,Z925⟩,⟨Z1573,Z6869,Z1573,Z1573⟩,(R Z2759 u62 62),(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4751 u72 72) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,(R Z5482 u102 102),Z1104,Z1104⟩,⟨Z2006,Z7139,Z2006,Z2006⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z309,Z4954,Z309,Z309⟩,⟨Z1189,Z5719,Z1189,Z1189⟩,⟨(R u43 Z2248 43),(R Z7332 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3543⟩,⟨⟨(R u92 Z605 92),(R (R Z5130 u78 78) u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1393 92),Z6722,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u113 Z2556 113),Z7535,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3767⟩,⟨⟨Z968,(R Z5304 u112 112),Z968,Z968⟩,⟨Z1615,(R Z6918 u16 16),Z1615,Z1615⟩,(R u120 Z2820 120),Z4200⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4789 u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5535,Z1127,Z1127⟩,⟨Z2053,Z7188,Z2053,Z2053⟩,Z3326⟩,⟨⟨Z366,(R Z5007 u112 112),Z366,Z366⟩,⟨Z1222,(R Z5758 u96 96),Z1222,Z1222⟩,⟨(R u45 Z2311 45),(R Z7362 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3593⟩,⟨⟨(R Z692 u16 16),(R (R Z5160 u78 78) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1468,(R Z6768 u16 16),Z1468,Z1468⟩,⟨Z2642,Z7623,Z2642,Z2642⟩,Z3830⟩,⟨⟨Z1005,(R Z5363 u96 96),Z1005,Z1005⟩,⟨Z1742,Z6942,Z1742,Z1742⟩,(R (R u120 Z2887 120) u128 128),(R Z4337 u102 102)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4854 u72 72) u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1147,Z5566,Z1147,Z1147⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7259,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3434⟩,⟨⟨Z472,(R Z5064 u78 78),Z472,Z472⟩,⟨Z1280,(R (R Z5823 u102 102) u112 112),Z1280,Z1280⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7414,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3649⟩,⟨⟨(R Z773 u111 111),(R Z5212 u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1518 u125 125),Z6814,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨Z2678,Z7699,Z2678,Z2678⟩,(R Z3996 u72 72)⟩,⟨⟨Z1031,Z5422,Z1031,Z1031⟩,⟨Z1848,Z6983,Z1848,Z1848⟩,(R u126 Z2978 126),(R Z4516 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4544,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z5428,Z1042,Z1042⟩,⟨Z1858,Z7004,Z1858,Z1858⟩,Z2999⟩,⟨⟨(R u1 Z200 1),(R (R Z4862 u72 72) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1153,(R Z5653 u96 96),Z1153,Z1153⟩,⟨Z2177,(R Z7295 u16 16),Z2177,Z2177⟩,Z3455⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5070 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5854 u112 112),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u49 Z2495 49),Z7430,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3672⟩,⟨⟨(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R Z5217 u112 112),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u26 Z1524 26),Z6830,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2708 113),Z7772,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4012 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1093 u81 81),(R (R Z5465 u96 96) u102 102),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u109 Z1930 109),(R Z7059 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u92 Z3093 92)⟩,⟨⟨Z267,(R (R Z4911 u78 78) u96 96),Z267,Z267⟩,⟨Z1176,Z5687,Z1176,Z1176⟩,⟨(R u107 Z2233 107),(R Z7316 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3505⟩,⟨⟨(R u107 Z556 107),(R Z5103 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,(R Z6262 u16 16),Z1371,Z1371⟩,⟨(R u49 Z2527 49),Z7497,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3721⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z5269 u96 96) u102 102),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1580,Z6890,Z1580,Z1580⟩,(R u120 Z2773 120),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4759 u72 72) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z5491,Z1109,Z1109⟩,⟨Z2025,(R Z7174 u16 16),Z2025,Z2025⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z347 u72 72),Z4959,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1197,(R Z5729 u102 102),Z1197,Z1197⟩,⟨(R u107 Z2271 107),(R Z7338 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3563⟩,⟨⟨Z613,(R (R Z5143 u78 78) u112 112),Z613,Z613⟩,⟨(R u92 Z1447 92),Z6737,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u49 Z2588 49),Z7569,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3795⟩,⟨⟨(R Z986 u81 81),Z5318,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1627,(R Z6925 u16 16),Z1627,Z1627⟩,(R u127 Z2833 127),Z4228⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u72 72) u96 96),Z141,Z141⟩,⟨Z1134,(R Z5544 u96 96),Z1134,Z1134⟩,⟨Z2062,Z7210,Z2062,Z2062⟩,Z3372⟩,⟨⟨(R Z378 u16 16),(R (R Z5016 u96 96) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1227 u56 56),(R Z5768 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z2322 109),(R Z7368 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3614⟩,⟨⟨(R Z697 u16 16),(R (R Z5169 u78 78) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1489,Z6781,Z1489,Z1489⟩,⟨(R Z2653 u56 56),Z7652,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3860⟩,⟨⟨Z1018,Z5370,Z1018,Z1018⟩,⟨(R Z1778 u102 102),Z6955,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R (R u120 Z2892 120) u128 128),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4560 u96 96) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,Z5447,Z1057,Z1057⟩,⟨Z1873,Z7009,Z1873,Z1873⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z4871 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,Z5660,Z1158,Z1158⟩,⟨Z2203,(R Z7300 u16 16),Z2203,Z2203⟩,Z3462⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5078 u78 78) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1314 26),Z6042,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u113 Z2508 113),Z7439,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5225 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1531 26),Z6850,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u113 Z2726 113),Z7779,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1097,(R Z5470 u96 96),Z1097,Z1097⟩,⟨Z1950,Z7073,Z1950,Z1950⟩,(R u45 Z3124 45)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4916 u78 78) u112 112),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1180,Z5695,Z1180,Z1180⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7321 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3519⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5108 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),Z6458,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2532 49),Z7507,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩,⟨⟨Z953,(R Z5274 u96 96),Z953,Z953⟩,⟨Z1589,Z6903,Z1589,Z1589⟩,(R Z2810 u56 56),(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4765 u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z5521,Z1113,Z1113⟩,⟨Z2041,(R Z7179 u16 16),Z2041,Z2041⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z351 u72 72),Z4991,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1203,(R Z5738 u112 112),Z1203,Z1203⟩,⟨(R u107 Z2278 107),(R Z7345 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3570⟩,⟨⟨(R u109 Z657 109),(R (R Z5150 u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),Z6755,(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R u113 Z2605 113),Z7580,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3811⟩,⟨⟨Z992,(R Z5322 u112 112),Z992,Z992⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6929 u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u120 Z2872 120),Z4256⟩⟩,⟨⟨⟨Z161,(R (R Z4816 u72 72) u96 96),Z161,Z161⟩,⟨Z1139,(R Z5551 u102 102),Z1139,Z1139⟩,⟨(R u120 Z2081 120),Z7229,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3392⟩,⟨⟨(R u65 Z434 65),(R Z5030 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1240 120),(R Z5776 u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u45 Z2330 45),(R Z7393 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨(R Z748 u16 16),(R (R Z5178 u78 78) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,Z6794,Z1500,Z1500⟩,⟨(R u120 Z2665 120),Z7656,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3868⟩,⟨⟨(R u92 Z1024 92),(R Z5376 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1807,Z6966,Z1807,Z1807⟩,(R u113 Z2928 113),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4592 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1067,(R Z5454 u96 96),Z1067,Z1067⟩,⟨Z1882,Z7018,Z1882,Z1882⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z4880 u72 72) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1162,(R (R Z5667 u96 96) u112 112),Z1162,Z1162⟩,⟨(R u43 Z2213 43),(R Z7305 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3467⟩,⟨⟨(R u43 Z528 43),(R Z5085 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u26 Z1324 26),Z6074,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u113 Z2515 113),Z7455,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩,⟨⟨Z906,(R Z5248 u96 96),Z906,Z906⟩,⟨(R u126 Z1554 126),Z6857,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R (R Z2755 u56 56) u62 62),Z7791,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4741 u72 72) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R Z5476 u112 112),Z1101,Z1101⟩,⟨Z1962,Z7109,Z1962,Z1962⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4932 u112 112),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1186,(R Z5711 u96 96),Z1186,Z1186⟩,⟨(R u43 Z2245 43),(R Z7327 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3536⟩,⟨⟨(R u92 Z597 92),(R Z5127 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1390 92),(R Z6715 u16 16),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u113 Z2552 113),Z7532,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩,⟨⟨Z959,Z5292,Z959,Z959⟩,⟨Z1612,Z6912,Z1612,Z1612⟩,(R u120 Z2817 120),(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4781 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1123,(R Z5532 u96 96),Z1123,Z1123⟩,⟨Z2049,(R Z7184 u16 16),Z2049,Z2049⟩,Z3320⟩,⟨⟨Z360,(R Z5004 u102 102),Z360,Z360⟩,⟨Z1209,(R Z5754 u96 96),Z1209,Z1209⟩,⟨(R u45 Z2305 45),(R Z7349 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3578⟩,⟨⟨(R u109 Z664 109),(R (R Z5157 u78 78) u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z6765 u16 16),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u113 Z2617 113),Z7601,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3818⟩,⟨⟨Z999,(R Z5335 u112 112),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6935,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2879 120),Z4324⟩⟩,⟨⟨⟨Z176,(R (R Z4844 u72 72) u112 112),Z176,Z176⟩,⟨Z1144,(R Z5560 u102 102),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7236,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3401⟩,⟨⟨Z459,Z5044,Z459,Z459⟩,⟨(R u26 Z1258 26),(R Z5802 u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u45 Z2336 45),Z7406,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩,⟨⟨Z758,(R Z5198 u96 96),Z758,Z758⟩,⟨(R Z1515 u125 125),Z6806,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u120 Z2671 120),Z7669,(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨Z1028,(R Z5409 u112 112),Z1028,Z1028⟩,⟨(R u107 Z1827 107),Z6975,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u26 Z2962 26),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4624 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5458,Z1076,Z1076⟩,⟨Z1887,(R Z7054 u16 16),Z1887,Z1887⟩,(R u64 Z3063 64)⟩,⟨⟨Z261,(R Z4891 u72 72),Z261,Z261⟩,⟨Z1167,Z5677,Z1167,Z1167⟩,⟨(R u43 Z2225 43),(R Z7311 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3496⟩,⟨⟨(R u107 Z545 107),(R (R Z5094 u78 78) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u26 Z1329 26) u28 28),(R Z6234 u16 16),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u49 Z2523 49),Z7479,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩,⟨⟨Z928,(R Z5258 u96 96),Z928,Z928⟩,⟨Z1574,Z6870,Z1574,Z1574⟩,(R (R Z2760 u56 56) u62 62),Z4096⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4752 u72 72) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z5483 u102 102) u112 112),Z1105,Z1105⟩,⟨Z2017,Z7140,Z2017,Z2017⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z310,Z4955,Z310,Z310⟩,⟨Z1190,(R Z5720 u112 112),Z1190,Z1190⟩,⟨(R u43 Z2249 43),(R Z7334 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3545⟩,⟨⟨(R u92 Z607 92),(R Z5131 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1394 92),Z6723,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2557 113),Z7536,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩,⟨⟨Z980,Z5313,Z980,Z980⟩,⟨(R u127 Z1616 127),(R Z6919 u16 16),(R u127 Z1616 127),(R u127 Z1616 127)⟩,(R u127 (R u120 Z2821 120) 127),Z4212⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4791 u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R Z5537 u112 112),Z1128,Z1128⟩,⟨Z2054,Z7190,Z2054,Z2054⟩,Z3328⟩,⟨⟨Z369,(R Z5012 u96 96),Z369,Z369⟩,⟨(R Z1223 u56 56),(R (R Z5761 u96 96) u102 102),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u45 Z2312 45),(R Z7363 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3595⟩,⟨⟨(R Z693 u16 16),(R Z5162 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1471,(R Z6770 u16 16),Z1471,Z1471⟩,⟨Z2648,Z7634,Z2648,Z2648⟩,Z3842⟩,⟨⟨Z1008,Z5364,Z1008,Z1008⟩,⟨Z1754,Z6946,Z1754,Z1754⟩,(R (R u120 Z2888 120) u128 128),(R Z4339 u102 102)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4856 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,(R Z5567 u112 112),Z1148,Z1148⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7260,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3439⟩,⟨⟨(R u26 Z475 26),(R (R Z5065 u78 78) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1296,(R Z5825 u102 102),Z1296,Z1296⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7419,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3653⟩,⟨⟨(R Z774 u111 111),Z5213,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1519,Z6820,Z1519,Z1519⟩,⟨Z2681,Z7705,Z2681,Z2681⟩,(R Z4004 u72 72)⟩,⟨⟨(R u92 Z1032 92),(R Z5423 u102 102),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1849,Z6988,Z1849,Z1849⟩,(R u126 Z2983 126),(R Z4524 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4556 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1045,(R Z5444 u96 96),Z1045,Z1045⟩,⟨Z1859,Z7005,Z1859,Z1859⟩,(R u43 Z3009 43)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4863 u72 72) u96 96) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,Z5654,Z1154,Z1154⟩,⟨Z2178,(R Z7296 u16 16),Z2178,Z2178⟩,Z3456⟩,⟨⟨(R Z507 u78 78),(R Z5073 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5954,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u49 Z2505 49),Z7432,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3674⟩,⟨⟨(R (R (R Z828 u72 72) u96 96) u112 112),Z5219,(R (R (R Z828 u72 72) u96 96) u112 112),(R (R (R Z828 u72 72) u96 96) u112 112)⟩,⟨(R u26 Z1525 26),Z6833,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2714 113),Z7773,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4020 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4656 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1094 u81 81),(R Z5466 u96 96),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u109 Z1936 109),(R Z7062 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u92 Z3094 92)⟩,⟨⟨Z270,(R Z4912 u78 78),Z270,Z270⟩,⟨Z1177,(R Z5688 u112 112),Z1177,Z1177⟩,⟨(R u107 Z2238 107),(R Z7317 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3506⟩,⟨⟨(R u107 Z557 107),(R Z5104 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1381 u28 28),Z6302,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2528 49),Z7503,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z5270 u96 96),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1583,Z6892,Z1583,Z1583⟩,(R u126 (R u120 Z2775 120) 126),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4761 u72 72) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,(R Z5494 u112 112),Z1110,Z1110⟩,⟨Z2026,(R Z7175 u16 16),Z2026,Z2026⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z348 u72 72),Z4960,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1198,Z5732,Z1198,Z1198⟩,⟨(R u107 Z2272 107),(R Z7339 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3564⟩,⟨⟨(R u45 Z622 45),(R Z5145 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1448 92),Z6739,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u113 Z2602 113),Z7571,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩,⟨⟨(R Z988 u81 81),(R Z5319 u102 102),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u64 Z1629 64),(R Z6926 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u120 Z2867 120),Z4232⟩⟩,⟨⟨⟨Z158,(R (R Z4805 u72 72) u102 102),Z158,Z158⟩,⟨Z1135,(R Z5545 u96 96),Z1135,Z1135⟩,⟨Z2064,Z7211,Z2064,Z2064⟩,Z3375⟩,⟨⟨(R Z379 u16 16),(R Z5018 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1228,(R (R Z5769 u96 96) u112 112),Z1228,Z1228⟩,⟨(R u109 Z2324 109),(R Z7372 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩,⟨⟨Z724,(R Z5172 u78 78),Z724,Z724⟩,⟨Z1493,Z6784,Z1493,Z1493⟩,⟨(R Z2654 u56 56),Z7653,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3861⟩,⟨⟨Z1019,(R Z5373 u96 96),Z1019,Z1019⟩,⟨(R Z1780 u102 102),Z6959,(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2893,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4564 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,Z5448,Z1063,Z1063⟩,⟨Z1875,Z7011,Z1875,Z1875⟩,(R u107 Z3033 107)⟩,⟨⟨(R u65 Z227 65),(R Z4873 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1159,(R Z5663 u96 96),Z1159,Z1159⟩,⟨Z2204,(R Z7301 u16 16),Z2204,Z2204⟩,Z3463⟩,⟨⟨Z512,(R (R Z5080 u78 78) u102 102),Z512,Z512⟩,⟨(R u26 Z1315 26),Z6046,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u113 Z2509 113),Z7440,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5229,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1533,Z6851,Z1533,Z1533⟩,⟨(R Z2731 u125 125),Z7782,(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4700 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,(R Z5473 u102 102),Z1098,Z1098⟩,⟨Z1955,Z7083,Z1955,Z1955⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4918 u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1181,(R Z5699 u112 112),Z1181,Z1181⟩,⟨Z2242,(R Z7323 u16 16),Z2242,Z2242⟩,Z3521⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5109 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z6466,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2549 113),Z7508,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3760⟩,⟨⟨Z954,Z5279,Z954,Z954⟩,⟨Z1609,Z6905,Z1609,Z1609⟩,(R (R Z2811 u56 56) u63 63),(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4768 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z5522 u96 96),Z1114,Z1114⟩,⟨(R Z2043 u111 111),(R Z7180 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3317⟩,⟨⟨Z354,(R Z4997 u112 112),Z354,Z354⟩,⟨Z1204,Z5740,Z1204,Z1204⟩,⟨(R u45 Z2299 45),(R Z7346 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3572⟩,⟨⟨(R u109 Z659 109),(R (R Z5151 u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),Z6758,(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u113 Z2613 113),Z7584,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3813⟩,⟨⟨Z993,Z5324,Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6930 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2873 120),(R Z4276 u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z4821 u72 72) u112 112),Z164,Z164⟩,⟨Z1140,Z5552,Z1140,Z1140⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),Z7231,(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,Z3395⟩,⟨⟨(R u65 Z437 65),(R (R Z5031 u102 102) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z5780 u96 96) u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u45 Z2331 45),Z7399,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨(R Z749 u16 16),(R Z5180 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,Z6797,Z1503,Z1503⟩,⟨(R u120 Z2666 120),Z7657,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3875⟩,⟨⟨Z1025,(R (R Z5377 u96 96) u112 112),Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z6967,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2934 113),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5455,Z1070,Z1070⟩,⟨Z1883,Z7027,Z1883,Z1883⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u65 Z239 65),(R Z4883 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,(R Z5669 u96 96),Z1163,Z1163⟩,⟨(R u43 Z2214 43),(R Z7307 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3488⟩,⟨⟨(R u43 Z531 43),(R Z5088 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1325 26),Z6082,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u113 Z2518 113),Z7456,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3691⟩,⟨⟨Z921,Z5252,Z921,Z921⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z6859,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7799,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4744 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,Z5478,Z1102,Z1102⟩,⟨Z1965,Z7137,Z1965,Z1965⟩,(R u126 Z3204 126)⟩,⟨⟨Z300,Z4937,Z300,Z300⟩,⟨Z1187,(R (R Z5712 u96 96) u112 112),Z1187,Z1187⟩,⟨(R u43 Z2246 43),(R Z7328 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3539⟩,⟨⟨(R u92 Z599 92),(R (R Z5128 u78 78) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1391 92),Z6718,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2554 113),Z7533,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3764⟩,⟨⟨Z960,(R Z5298 u112 112),Z960,Z960⟩,⟨(R u127 Z1613 127),Z6913,(R u127 Z1613 127),(R u127 Z1613 127)⟩,(R u127 (R u120 Z2818 120) 127),(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4784 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,Z5533,Z1124,Z1124⟩,⟨Z2050,(R Z7185 u16 16),Z2050,Z2050⟩,Z3322⟩,⟨⟨Z363,Z5005,Z363,Z363⟩,⟨Z1215,(R Z5755 u96 96),Z1215,Z1215⟩,⟨(R u45 Z2309 45),(R Z7350 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3589⟩,⟨⟨(R Z665 u78 78),(R Z5158 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R Z6766 u16 16),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨Z2626,Z7602,Z2626,Z2626⟩,Z3820⟩,⟨⟨Z1001,(R Z5353 u96 96),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6937,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2882 120),Z4328⟩⟩,⟨⟨⟨Z187,(R Z4846 u72 72),Z187,Z187⟩,⟨Z1145,(R (R Z5561 u102 102) u112 112),Z1145,Z1145⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7242,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3432⟩,⟨⟨Z463,(R Z5057 u78 78),Z463,Z463⟩,⟨(R u26 Z1261 26),Z5804,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u45 Z2338 45),Z7409,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩,⟨⟨Z764,Z5208,Z764,Z764⟩,⟨(R Z1516 u125 125),Z6809,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u120 Z2672 120),Z7678,(R u120 Z2672 120),(R u120 Z2672 120)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u92 Z1029 92),Z5419,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1833,Z6977,Z1833,Z1833⟩,(R Z2967 u62 62),(R Z4496 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4628 u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1089 u81 81),(R Z5459 u112 112),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1888,(R Z7055 u16 16),Z1888,Z1888⟩,(R Z3076 u28 28)⟩,⟨⟨Z262,(R (R Z4895 u72 72) u112 112),Z262,Z262⟩,⟨Z1169,(R Z5681 u102 102),Z1169,Z1169⟩,⟨(R u107 Z2228 107),(R Z7312 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3498⟩,⟨⟨(R u107 Z547 107),(R Z5096 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z6238 u16 16),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u49 Z2524 49),Z7481,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3712⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z5263 u112 112),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1575,Z6871,Z1575,Z1575⟩,(R u126 (R u120 Z2762 120) 126),Z4100⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4754 u72 72) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R Z5485 u102 102),Z1106,Z1106⟩,⟨Z2018,Z7141,Z2018,Z2018⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z320,(R Z4956 u96 96),Z320,Z320⟩,⟨Z1191,Z5722,Z1191,Z1191⟩,⟨(R u43 Z2250 43),(R Z7335 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3546⟩,⟨⟨(R u92 Z608 92),(R (R Z5133 u78 78) u112 112),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1395 92),Z6725,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2558 113),Z7542,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3774⟩,⟨⟨(R Z983 u81 81),Z5315,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u127 Z1617 127),(R Z6920 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u127 (R u120 Z2822 120) 127),(R Z4216 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4792 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z5539,Z1129,Z1129⟩,⟨Z2056,Z7196,Z2056,Z2056⟩,Z3337⟩,⟨⟨Z372,(R (R Z5013 u96 96) u102 102),Z372,Z372⟩,⟨(R Z1224 u56 56),(R (R Z5762 u96 96) u102 102),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2314 109),(R Z7365 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3598⟩,⟨⟨(R Z694 u16 16),(R (R Z5165 u78 78) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1477,(R Z6771 u16 16),Z1477,Z1477⟩,⟨(R Z2650 u56 56),Z7639,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3854⟩,⟨⟨(R Z1014 u28 28),(R Z5365 u102 102),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1755,Z6947,Z1755,Z1755⟩,(R u120 Z2889 120),(R Z4340 u102 102)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4859 u72 72) u96 96),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1149,(R Z5572 u112 112),Z1149,Z1149⟩,⟨Z2155,Z7283,Z2155,Z2155⟩,Z3451⟩,⟨⟨(R u26 Z476 26),(R Z5066 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1299,(R (R Z5829 u102 102) u112 112),Z1299,Z1299⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7423,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3654⟩,⟨⟨(R Z775 u111 111),(R Z5214 u102 102),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u26 Z1520 26),Z6823,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2682 49),Z7708,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u92 Z1033 92),Z5424,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1850,Z7001,Z1850,Z1850⟩,(R u126 Z2984 126),Z4528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22143 ok22143)
