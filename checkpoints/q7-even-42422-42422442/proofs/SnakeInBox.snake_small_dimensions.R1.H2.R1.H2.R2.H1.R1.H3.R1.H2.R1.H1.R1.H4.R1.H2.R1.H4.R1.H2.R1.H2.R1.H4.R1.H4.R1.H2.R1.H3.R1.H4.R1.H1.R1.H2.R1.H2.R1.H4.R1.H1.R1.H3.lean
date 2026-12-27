import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144019869408149568) (lf 57349) (lf 57349)) (node (lf 93696104730989123407855638) (lf 864783492532666408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 1008922872817385556) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 8560226092389193351210) (lf 3522841) (lf 3522841))) (node (node (lf 3691192343) (lf 7379454317788934766616) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244535) (lf 954868679756480556) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906709733) (lf 134156258107500) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 1153051260133146692) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707362447522) (lf 1008889885857775640) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125357748953282) (lf 954858786567913518) (lf 125357748953282) (lf 125357748953282)) (node (lf 1957999) (lf 8560054940210190172174) (lf 1957999) (lf 1957999)) (lf 1080947480969371672)) (node (node (lf 61026184060943) (lf 7600923336363444011038) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434569) (lf 9371954898024021098554) (lf 62127843434569) (lf 62127843434569)) (node (lf 134706416615636) (lf 8707664933691781955620) (lf 134706416615636) (lf 134706416615636)) (lf 139648916504620))) (node (node (node (lf 11208351879) (lf 13087211596) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 1080956277062467624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 116009482878996) (lf 1007643) (lf 1007643)) (node (lf 3522869) (lf 1153022671488221232) (lf 3522869) (lf 3522869))) (node (node (lf 3825410057) (lf 83570937135128) (lf 3825410057) (lf 3825410057)) (node (lf 69823216672815) (lf 8053686316) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257831) (lf 8707601867903835865096) (lf 15638257831) (lf 15638257831)) (lf 3441009)) (node (node (lf 57727649128485) (lf 1080947481506611224) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 864791189114060854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9372026984762366017742) (lf 134151424737300) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 878304192522305566)) (node (node (lf 131403384938639) (lf 1144001175227039774) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 1144019866924712000) (lf 16174948553) (lf 16174948553)) (node (lf 13872496543862660726840) (lf 8560172045895129923620) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1144009973803499566))) (node (node (node (lf 110512261243017) (lf 1144030866671910996) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639513) (lf 819750793317302316) (lf 8120639513) (lf 8120639513)) (node (lf 2089183) (lf 134155385208868) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 1098982774628925490) (lf 3547567) (lf 3547567))) (node (node (lf 122056462221454) (lf 7600878297068635340824) (lf 122056462221454) (lf 122056462221454)) (node (lf 105015911243935) (lf 6863008546213539004462) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474212521) (lf 8707655911099364409352) (lf 128108474212521) (lf 128108474212521)) (lf 3416479)) (node (node (lf 101716168319113) (lf 864777994169057310) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 7822347328837284118582) (lf 5302231115) (lf 5302231115)) (node (lf 13577312604388730732592) (lf 134153169780756) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 92369915838504)) (node (node (lf 11216124835161333678120) (lf 819747494782402600) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134154714497220) (lf 954873077803089992) (lf 134154714497220) (lf 134154714497220)) (node (lf 208915397443676) (lf 8560081975002093977638) (lf 208915397443676) (lf 208915397443676)) (lf 1080963977066709046))) (node (node (node (lf 1450127) (lf 6715326495137909162008) (lf 1450127) (lf 1450127)) (node (lf 34638576050203) (lf 1008906378532012076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925351) (lf 1044957721445335096) (lf 1925351) (lf 1925351)) (node (lf 3178833) (lf 8560226103384309628990) (lf 3178833) (lf 3178833))) (node (node (lf 1466531) (lf 864774696439644184) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 864786794020339758) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943787) (lf 8781695088973470040072) (lf 16040943787) (lf 16040943787)) (lf 89620398571544)) (node (node (lf 1053944579064422562) (lf 7379517371482252951582) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 7822320309438543102010) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419117745) (lf 6789167521225479897124) (lf 141303419117745) (lf 141303419117745)) (lf 100066497314860)) (node (node (lf 837769598262853778) (lf 6863008542915004121128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728663) (lf 1144027563506122828) (lf 1728663) (lf 1728663)) (node (lf 141304358904033) (lf 140753864278054) (lf 141304358904033) (lf 141304358904033)) (lf 1080971125435793466)))) (node (node (node (node (lf 1335431) (lf 954873085252239432) (lf 1335431) (lf 1335431)) (node (lf 101717107957911) (lf 8855301938875533361192) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368537) (lf 1144030862041350228) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 1099008062859870250) (lf 3490079) (lf 3490079))) (node (node (lf 10268893319) (lf 8855193843688383250456) (lf 10268893319) (lf 10268893319)) (node (lf 35738356211759) (lf 1144019866924613676) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443613413) (lf 17181868255) (lf 16443613413) (lf 16443613413)) (node (lf 3473761) (lf 1099008065410007120) (lf 3473761) (lf 3473761))) (node (node (lf 1384489) (lf 7822347312344609701912) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 1080959576134516782) (lf 13893181639) (lf 13893181639)) (node (lf 69826438094895) (lf 1098982772213006350) (lf 69826438094895) (lf 69826438094895)) (lf 83570937323544)) (node (node (lf 34637770743823) (lf 864777997927317534) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192781) (lf 900825483691229248) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7674674287159932289060) (lf 8121147447) (lf 8121147447)) (lf 837765199141748782))) (node (node (node (lf 7305658333200028598407) (lf 1008919579315667022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825655849) (lf 8855364989270316662824) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 16376389652) (lf 6510321749) (lf 6510321749)) (node (lf 3522871) (lf 1098992670099505200) (lf 3522871) (lf 3522871))) (node (node (lf 101165338640520) (lf 7084333434206809341976) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691405487) (lf 1080977167783411756) (lf 106115691405487) (lf 106115691405487)) (node (lf 15503777959) (lf 6494001586253917896712) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 31339370061833) (lf 6420223629252828135454) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035269) (lf 9371810780636921724982) (lf 128107132035269) (lf 128107132035269)) (node (lf 9372026984762097385646) (lf 1062942977795899412) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107212987531294)) (node (node (lf 8781505959783715651726) (lf 9371873817837565493278) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 942163) (lf 927847084408291392) (lf 942163) (lf 942163)) (node (lf 1040507) (lf 1098992669294198820) (lf 1040507) (lf 1040507)) (lf 864791194952532022))) (node (node (node (lf 1171471) (lf 123158389522528) (lf 1171471) (lf 1171471)) (node (lf 106115288719529) (lf 927837185984806956) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345441489) (lf 140748629106726) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424585) (lf 140753864376370) (lf 3424585) (lf 3424585))) (node (node (lf 4362330137) (lf 819738703118647320) (lf 4362330137) (lf 4362330137)) (node (lf 140200551833775) (lf 8264961095818015064110) (lf 140200551833775) (lf 140200551833775)) (node (lf 1049465172316979368) (lf 7674674271766769500168) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539325)) (node (node (lf 8560118009301034123428) (lf 954849988058644510) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710789) (lf 8855392018564662329398) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419363561) (lf 134156257165332) (lf 141303419363561) (lf 141303419363561)) (lf 878301994170105896)) (node (node (lf 132504104607919) (lf 92364077367336) (lf 132504104607919) (lf 132504104607919)) (node (lf 680007) (lf 8265069196502723313736) (lf 680007) (lf 680007)) (node (lf 14093884496544902529118) (lf 1153019372282200102) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 864793393975787578))) (node (node (node (lf 1450121) (lf 711652309108768792) (lf 1450121) (lf 1450121)) (node (lf 11585104751532957843482) (lf 864793387331960876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 140752455139384) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 1099005865178759230) (lf 3391829) (lf 3391829))) (node (node (lf 11275640994) (lf 8855301930079440338968) (lf 11275640994) (lf 11275640994)) (node (lf 17248559281) (lf 7822320302841473335342) (lf 17248559281) (lf 17248559281)) (node (lf 7315742797) (lf 140753864032264) (lf 7315742797) (lf 7315742797)) (lf 878301993096364056)) (node (node (lf 59926672416805) (lf 8264961087021922041886) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532717199) (lf 954865381221695546) (lf 131405532717199) (lf 131405532717199)) (node (lf 9445818464106941382832) (lf 8781415881189735350308) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 105564055535660)) (node (node (lf 8929061901273685835922) (lf 8264961092519480180776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 1144030862041055308) (lf 1630359) (lf 1630359)) (node (lf 141304291786976) (lf 1098975077510545450) (lf 141304291786976) (lf 141304291786976)) (lf 1144021520219095098)))) (node (node (node (node (lf 106663500726406) (lf 109964249989192) (lf 106663500726406) (lf 106663500726406)) (node (lf 101717107859607) (lf 7600959370658021179432) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627771322520) (lf 1144046255204139120) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227941) (lf 7010564485504485965872) (lf 3227941) (lf 3227941))) (node (node (lf 10671546503) (lf 837753097467297816) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956079) (lf 1008916274136809516) (lf 69823350956079) (lf 69823350956079)) (node (lf 16443547813) (lf 765686706262409224) (lf 16443547813) (lf 16443547813)) (node (lf 3228003) (lf 1099008067020619880) (lf 3228003) (lf 3228003))) (node (node (lf 57727112241189) (lf 9371873814539030609944) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 837769591349788726) (lf 1646665) (lf 1646665)) (node (lf 140203907735783) (lf 8707908115977032499214) (lf 140203907735783) (lf 140203907735783)) (lf 756694358199435294)) (node (node (lf 105015240155307) (lf 8265042151815214858270) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085573321) (lf 8855337980866691924032) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 1098979475154468900) (lf 17114783987) (lf 17114783987)) (lf 107214061273134))) (node (node (node (lf 9740205152083657170948) (lf 1144027565989544014) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31339772715033) (lf 954855488033030184) (lf 31339772715033) (lf 31339772715033)) (node (lf 761941) (lf 1004399484933111844) (lf 761941) (lf 761941)) (node (lf 3506491) (lf 1153051258790969392) (lf 3506491) (lf 3506491))) (node (node (lf 118759605084296) (lf 8264925054926368129048) (lf 118759605084296) (lf 118759605084296)) (node (lf 106115691372703) (lf 116556286296108) (lf 106115691372703) (lf 106115691372703)) (node (lf 66528037642281) (lf 1153012773199069192) (lf 66528037642281) (lf 66528037642281)) (lf 3449251)) (node (node (lf 92919941079177) (lf 7822176178857304195102) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 8265042165009354391606) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856946257) (lf 134152230141972) (lf 62129856946257) (lf 62129856946257)) (lf 1008895937332641822)) (node (node (lf 35737416622125) (lf 9371900839435329765406) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 954868682172563520) (lf 1728659) (lf 1728659)) (node (lf 17114816747) (lf 1099008062457217060) (lf 17114816747) (lf 17114816747)) (lf 100066497495094))) (node (node (node (lf 11745222791) (lf 131954482544752) (lf 11745222791) (lf 11745222791)) (node (lf 864792845495894168) (lf 95665565057068) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1153045214564909264) (lf 134152230428720) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440973) (lf 8707908139066776682552) (lf 3440973) (lf 3440973))) (node (node (lf 158336117375006) (lf 837753098675372056) (lf 158336117375006) (lf 158336117375006)) (node (lf 9371810785588483047582) (lf 837765193303277614) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315742763) (lf 1153022668803866632) (lf 7315742763) (lf 7315742763)) (lf 3441023)) (node (node (lf 32438747504683) (lf 1144001175226777630) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285802504266) (lf 1008906380142968886) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507191877809) (lf 6789149506826970382372) (lf 132507191877809) (lf 132507191877809)) (lf 900827139132686376)) (node (node (lf 16174817457) (lf 1080956277062205480) (lf 16174817457) (lf 16174817457)) (node (lf 974871) (lf 954873080219074632) (lf 974871) (lf 974871)) (node (lf 115457101795695841518534718) (lf 1098979475288686630) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 107214866579514))) (node (node (node (lf 114361021612168) (lf 8855148807692109463576) (lf 114361021612168) (lf 114361021612168)) (node (lf 12550824107) (lf 954865381221548076) (lf 12550824107) (lf 12550824107)) (node (lf 1990819) (lf 140751649882174) (lf 1990819) (lf 1990819)) (node (lf 3539285) (lf 1099009163713691710) (lf 3539285) (lf 3539285))) (node (node (lf 30239724216359) (lf 7600959361861928157208) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 954858784151928878) (lf 1614019) (lf 1614019)) (node (lf 7315693645) (lf 7010501416418004992014) (lf 7315693645) (lf 7315693645)) (lf 878307490654584856)) (node (node (lf 34637904994347) (lf 7379535385880762466334) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297806) (lf 1144016568389828666) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 6789194542823244169252) (lf 16443662515) (lf 16443662515)) (lf 116559171977260)) (node (node (lf 3825508373) (lf 7379535391378320605224) (lf 3825508373) (lf 3825508373)) (node (lf 6510288981) (lf 131949449314380) (lf 6510288981) (lf 6510288981)) (node (lf 141303352131776) (lf 1098976177022189610) (lf 141303352131776) (lf 141303352131776)) (lf 954868685058244672)))) (node (node (node (node (lf 1006706695) (lf 116561319460940) (lf 1006706695) (lf 1006706695)) (node (lf 7010591510958326464662) (lf 9371846801737359360040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1004403881100640264) (lf 761883) (lf 761883)) (node (lf 3391789) (lf 7010591507102250238000) (lf 3391789) (lf 3391789))) (node (node (lf 1677910037) (lf 927825091356885016) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 113254932774956) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274535) (lf 6493992579054663139336) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 140753864851564) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999399) (lf 9371900836136794882072) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 8855274924974350483510) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507191861423) (lf 140753864081422) (lf 132507191861423) (lf 132507191861423)) (lf 878297595452440606)) (node (node (lf 131403519221903) (lf 954849988058906654) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206735) (lf 954868679756578880) (lf 15101206735) (lf 15101206735)) (node (lf 1144050111280365750) (lf 8781505953182282924068) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 1080959579020197934))) (node (node (node (lf 110511187370119) (lf 1080980471888609364) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362543129) (lf 9371954888128416448552) (lf 4362543129) (lf 4362543129)) (node (lf 1040479) (lf 1044957720103157796) (lf 1040479) (lf 1040479)) (node (lf 3440961) (lf 8707691962986127622194) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 6863008534118911098904) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 1144037459110920236) (lf 140200686117023) (lf 140200686117023)) (node (lf 132506789404841) (lf 8560054936911655288840) (lf 132506789404841) (lf 132506789404841)) (lf 3187075)) (node (node (lf 128105521160359) (lf 9371702681051725103134) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 1008906378532192310) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454063665) (lf 140749434142740) (lf 62129454063665) (lf 62129454063665)) (lf 89620801847326)) (node (node (lf 35737416605737) (lf 1080950780041494558) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429731860) (lf 9371954901322555981888) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052310303654074) (lf 6567806593440074252326) (lf 1144052310303654074) (lf 1144052310303654074)) (lf 954863187500105782))) (node (node (node (lf 13892968591) (lf 139651063988344) (lf 13892968591) (lf 13892968591)) (node (lf 864792845495894168) (lf 900819985864507436) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1925349) (lf 950363986925699122) (lf 1925349) (lf 1925349)) (node (lf 3408207) (lf 1099008063799394360) (lf 3408207) (lf 3408207))) (node (node (lf 352291) (lf 8855274908481676066840) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 9371783754641110941742) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906726091) (lf 8707800026287440527368) (lf 15906726091) (lf 15906726091)) (lf 734173610880778264)) (node (node (lf 102266259726498) (lf 7600842271570151194654) (lf 102266259726498) (lf 102266259726498)) (node (lf 61028197556295) (lf 864793388137316410) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303419347121) (lf 8781397866791225835556) (lf 141303419347121) (lf 141303419347121)) (lf 107213658980392)) (node (node (lf 102816619585683) (lf 7084333443002902364200) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777863) (lf 1080973869785677896) (lf 1777863) (lf 1777863)) (node (lf 9445881521099733975230) (lf 1153025969352065062) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 954870335869190202))) (node (node (node (lf 5704458261) (lf 6420223625954293252120) (lf 5704458261) (lf 5704458261)) (node (lf 1126004372998078634) (lf 1144016568389681196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 134155989573736) (lf 7047258181) (lf 7047258181)) (node (lf 3490135) (lf 1098992671441682500) (lf 3490135) (lf 3490135))) (node (node (lf 100617059377319) (lf 900803496411463704) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 1144009971320061998) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957302051044) (lf 8781388847497343172622) (lf 131957302051044) (lf 131957302051044)) (lf 954870333587488792)) (node (node (lf 26941189316623) (lf 837756400163045406) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 954865383637680186) (lf 44535523156041) (lf 44535523156041)) (node (lf 134706416615636) (lf 8707655926492527198244) (lf 134706416615636) (lf 134706416615636)) (lf 131952334995500)) (node (node (lf 1499191) (lf 8855274917277769089064) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 954876378753957966) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 1098982774092054570) (lf 3547567) (lf 3547567)) (lf 1080969474624847936))))) (node (node (node (node (node (lf 90119) (lf 1144021520621748288) (lf 90119) (lf 90119)) (node (lf 93696104730989123407757334) (lf 7600923341861002149928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 9371954912317672259668) (lf 8120901657) (lf 8120901657)) (node (lf 3359007) (lf 1098992669696852010) (lf 3359007) (lf 3359007))) (node (node (lf 3691241495) (lf 756688305382555672) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244527) (lf 1008911876090232876) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443580645) (lf 140753326932051) (lf 16443580645) (lf 16443580645)) (node (lf 3375457) (lf 140753864523844) (lf 3375457) (lf 3375457))) (node (node (lf 8486285992611741450374) (lf 1080947480969445400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358554259650) (lf 8855446057362144362542) (lf 125358554259650) (lf 125358554259650)) (node (lf 69826572574799) (lf 1153014972625010702) (lf 69826572574799) (lf 69826572574799)) (lf 1080971123154092056)) (node (node (lf 34637770743847) (lf 7822284265248361283614) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192783) (lf 1080966173204283450) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443539668) (lf 1098976176619536420) (lf 16443539668) (lf 16443539668)) (lf 139651063988268))) (node (node (node (lf 13355835527) (lf 139648916504652) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 92367030419496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 122606552645652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359031) (lf 8707718983484380266544) (lf 3359031) (lf 3359031))) (node (node (lf 5972893705) (lf 1143997876691894296) (lf 5972893705) (lf 5972893705)) (node (lf 69823216672799) (lf 139646433067052) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040911047) (lf 8781388844198808289288) (lf 16040911047) (lf 16040911047)) (lf 3457393)) (node (node (lf 31338833158153) (lf 9372026936926361485336) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485861384) (lf 8265006136212335362102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9372026984762366017710) (lf 140748494503956) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 864780749256523806)) (node (node (lf 7010555477762724118670) (lf 7822347315643144585246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079633) (lf 7822347334334842257472) (lf 16175079633) (lf 16175079633)) (node (lf 13872496543862660726840) (lf 8560226089090658467876) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1144021519413788718))) (node (node (node (lf 900812294652502150) (lf 1080987066810892384) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 66524816023593) (lf 837765192095219756) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826975) (lf 140752454975524) (lf 1826975) (lf 1826975)) (node (lf 3195205) (lf 1099008063396741170) (lf 3195205) (lf 3195205))) (node (node (lf 122058542669974) (lf 7822239225953552613400) (lf 122058542669974) (lf 122058542669974)) (node (lf 140200551866543) (lf 7379517380278345973806) (lf 140200551866543) (lf 140200551866543)) (node (lf 132506789159081) (lf 1098975075228844040) (lf 132506789159081) (lf 132506789159081)) (lf 3441021)) (node (node (lf 128105521160357) (lf 900806791724892190) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772278987) (lf 8265069186607118663734) (lf 15772278987) (lf 15772278987)) (node (lf 132507192107241) (lf 134153572483092) (lf 132507192107241) (lf 132507192107241)) (lf 107213658357800)) (node (node (lf 106114751783081) (lf 837761893560320040) (lf 106114751783081) (lf 106114751783081)) (node (lf 729159) (lf 1008916274136842312) (lf 729159) (lf 729159)) (node (lf 208915397443676) (lf 1153018272770555942) (lf 208915397443676) (lf 208915397443676)) (lf 1080971125167358006))) (node (node (node (lf 1712271) (lf 6862900447727854010392) (lf 1712271) (lf 1712271)) (node (lf 11584834533905444192282) (lf 1080963973643681836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990887) (lf 1062972119954849848) (lf 1990887) (lf 1990887)) (node (lf 3244369) (lf 8707800055974254477374) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 7600923333064909127704) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 9371810776238875213870) (lf 141300197744825) (lf 141300197744825)) (node (lf 16846250155) (lf 1153049057083326472) (lf 16846250155) (lf 16846250155)) (lf 107212584615960)) (node (node (lf 26941055131685) (lf 819741998700740638) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644899552838074382) (lf 8265042167208377647162) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464107210014896) (lf 7010528450110397169700) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 107214597963820)) (node (node (lf 1089973376620322978) (lf 7379517376979811090472) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023647) (lf 1008922871206674508) (lf 2023647) (lf 2023647)) (node (lf 141304358904001) (lf 6567833617236861780010) (lf 141304358904001) (lf 141304358904001)) (lf 102265521111098)))) (node (node (node (node (lf 1597575) (lf 1008916280780783688) (lf 1597575) (lf 1597575)) (node (lf 135802102669491) (lf 864783495485456424) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272265) (lf 1080987063925211232) (lf 15101272265) (lf 15101272265)) (node (lf 3244321) (lf 1153051258388316202) (lf 3244321) (lf 3244321))) (node (node (lf 12282175639) (lf 756688308335345688) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 109956263641132) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676933) (lf 7674485120582419595272) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 1153051260938453072) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663461) (lf 8265069170114444247064) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 9372026949020989390894) (lf 13490512007) (lf 13490512007)) (node (lf 110620845065368920025317422) (lf 8560172033800502018062) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 107212585238552)) (node (node (lf 61027123585067) (lf 9371810767442782191646) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192777) (lf 7600959383852160712768) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896951) (lf 8560118002699601379364) (lf 7986896951) (lf 7986896951)) (lf 878304193596047406))) (node (node (node (lf 1122313) (lf 1080977173353726030) (lf 1122313) (lf 1122313)) (node (lf 3825655833) (lf 927833890268758056) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 17181597716) (lf 6510321741) (lf 6510321741)) (node (lf 3359035) (lf 1099005864239235120) (lf 3359035) (lf 3359035))) (node (node (lf 118757524684936) (lf 7379481339386699038744) (lf 118757524684936) (lf 118757524684936)) (node (lf 106115691405471) (lf 113257751363628) (lf 106115691405471) (lf 106115691405471)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841)) (lf 3375481)) (node (node (lf 57728186064937) (lf 6862945487022662680606) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 900819986133090358) (lf 114912455598217) (lf 114912455598217)) (node (lf 9372022478413690945710) (lf 134151827439636) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 927848736225869854)) (node (node (lf 8781505959783715618958) (lf 8265096195010743402526) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1745107) (lf 9371873836529263165504) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 8707908128071660404772) (lf 1007675) (lf 1007675)) (lf 878307492667850806))) (node (node (node (lf 43433863667727) (lf 1144037461594194016) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288719513) (lf 954858784151683116) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709958062288) (lf 134155385258026) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457353) (lf 8707718987882426777656) (lf 3457353) (lf 3457353))) (node (node (lf 6509813785) (lf 9371765728147973521432) (lf 6509813785) (lf 6509813785)) (node (lf 140200551833759) (lf 8855256906177794457646) (lf 140200551833759) (lf 140200551833759)) (node (lf 1080992019110232232) (lf 8707691939896383438856) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359103)) (node (node (lf 8560081976655523119240) (lf 1008893184392396830) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 954863184614424630) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192074417) (lf 140753326931988) (lf 132507192074417) (lf 132507192074417)) (lf 878304193193394216)) (node (node (lf 16174686383) (lf 927833887449907240) (lf 16174686383) (lf 16174686383)) (node (lf 974931) (lf 8855365006862502707272) (lf 974931) (lf 974931)) (node (lf 14093884496544902398014) (lf 7010591501604692099110) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 878307492936286266))) (node (node (node (lf 1712265) (lf 7600770210677578252312) (lf 1712265) (lf 1712265)) (node (lf 12819325107) (lf 900822184887795756) (lf 12819325107) (lf 12819325107)) (node (lf 1925315) (lf 1062953972912513086) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 1153049060707205182) (lf 3424597) (lf 3424597))) (node (node (lf 125355601207458) (lf 864774699392434200) (lf 125355601207458) (lf 125355601207458)) (node (lf 141300197695665) (lf 8265042160611307880494) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584194637) (lf 6125057700878335901710) (lf 7584194637) (lf 7584194637)) (lf 837759151089598488)) (node (node (lf 1351106279510458404) (lf 8855256897381701435422) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 131405532684431) (lf 1008908577555447866) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818463007429755056) (lf 1098971778572959780) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 107215269134380)) (node (node (lf 3825623077) (lf 8855256902879259574312) (lf 3825623077) (lf 3825623077)) (node (lf 2023575) (lf 1080987063388209228) (lf 2023575) (lf 2023575)) (node (lf 141304291786944) (lf 1153018273038991402) (lf 141304291786944) (lf 141304291786944)) (lf 900827140743299136)))) (node (node (node (node (lf 4630585349) (lf 1144024267454660680) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 7822320299542938452008) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 122604673466376) (lf 761939) (lf 761939)) (node (lf 3162407) (lf 8707664940288851722288) (lf 3162407) (lf 3162407))) (node (node (lf 12282224791) (lf 864774695634173976) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 1080973869248479276) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 936823494652624904) (lf 15369543845) (lf 15369543845)) (node (lf 3309923) (lf 1099009166532264040) (lf 3309923) (lf 3309923))) (node (node (lf 31339370061863) (lf 8265096191712208519192) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453701) (lf 7600896327959819272246) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 1099005861957533710) (lf 132507192058031) (lf 132507192058031)) (lf 89620801224734)) (node (node (lf 97318524510351) (lf 8855337962174994251806) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595529) (lf 900825486644019264) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880247) (lf 1153022670682914852) (lf 16577880247) (lf 16577880247)) (lf 927848737299611694))) (node (node (node (lf 10268778631) (lf 1144027568137027662) (lf 10268778631) (lf 10268778631)) (node (lf 66524279136297) (lf 9371900844932887904296) (lf 66524279136297) (lf 66524279136297)) (node (lf 761933) (lf 950360687451242532) (lf 761933) (lf 761933)) (node (lf 3522875) (lf 1099009162774167600) (lf 3522875) (lf 3522875))) (node (node (lf 3959676955) (lf 8855220865286147522584) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117047) (lf 1144030862041055276) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129453998121) (lf 6494019600652427411464) (lf 62129453998121) (lf 62129453998121)) (lf 3473785)) (node (node (lf 101716705222823) (lf 8264898036627138740254) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769540) (lf 8855337975369133785142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856946225) (lf 140749299908628) (lf 62129856946225) (lf 62129856946225)) (lf 1008913529518686238)) (node (node (lf 62125695688749) (lf 8855446048566051340318) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 17114816699) (lf 1153051257985663012) (lf 17114816699) (lf 17114816699)) (lf 107214598144054))) (node (node (node (lf 13892706439) (lf 1144046257687216240) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897448) (lf 1144009971319816236) (lf 105565532897448) (lf 105565532897448)) (node (lf 876647) (lf 134152230527024) (lf 876647) (lf 876647)) (node (lf 3457357) (lf 8781695115361749106744) (lf 3457357) (lf 3457357))) (node (node (lf 158336117375000) (lf 7600896311467144855576) (lf 158336117375000) (lf 158336117375000)) (node (lf 1581121) (lf 7600896323561772761134) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 7674701293364533772296) (lf 7449960491) (lf 7449960491)) (lf 3473791)) (node (node (lf 90067113590792198824411146) (lf 7084333437505344225310) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153092) (lf 9371954895824997842998) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419347177) (lf 7674593222366639472676) (lf 141303419347177) (lf 141303419347177)) (lf 107213658619944)) (node (node (lf 1080969475564880040) (lf 92367030157352) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 103367511432038938879508502) (lf 9371900862525073948744) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304358985919) (lf 1153022670817132582) (lf 141304358985919) (lf 141304358985919)) (lf 927843788759089210))) (node (node (node (lf 12013723795) (lf 711652312061558808) (lf 12013723795) (lf 12013723795)) (node (lf 16845856947) (lf 1008908577555300396) (lf 16845856947) (lf 16845856947)) (node (lf 1597603) (lf 134155385471044) (lf 1597603) (lf 1597603)) (node (lf 3359063) (lf 1153052359242137662) (lf 3359063) (lf 3359063))) (node (node (lf 88858040197222780681601030) (lf 7822320290746845429784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 1008901980485681198) (lf 1630403) (lf 1630403)) (node (lf 7315497005) (lf 7674584203072756809742) (lf 7315497005) (lf 7315497005)) (lf 900827138058944536)) (node (node (lf 26941189349391) (lf 7600896314765679738910) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 7822347331036307374138) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 7010555471708161441828) (lf 16577880243) (lf 16577880243)) (lf 116561319460908)) (node (node (lf 169328549183524) (lf 837761894768394280) (lf 169328549183524) (lf 169328549183524)) (node (lf 5973385289) (lf 1144046255204073548) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 8707691958588081111082) (lf 3252619) (lf 3252619)) (lf 954870336271843392)))) (node (node (node (node (lf 2617368583) (lf 123156241842252) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 927833887450169384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 950373879711924232) (lf 680011) (lf 680011)) (node (lf 3178801) (lf 8560118009296671146032) (lf 3178801) (lf 3178801))) (node (node (lf 1677910025) (lf 954846689523761176) (lf 1677910025) (lf 1677910025)) (node (lf 34638576082975) (lf 116553870311468) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449927719) (lf 6789140484234552836104) (lf 7449927719) (lf 7449927719)) (node (lf 3309935) (lf 140753864867950) (lf 3309935) (lf 3309935))) (node (node (lf 57727112241161) (lf 8855446045267516456984) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 837769594302578742) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 765702099425329172) (lf 140203773485231) (lf 140203773485231)) (lf 819744752982736926)) (node (node (lf 96218744414351) (lf 1008893184392658974) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948559) (lf 1008911876090331200) (lf 16174948559) (lf 16174948559)) (node (lf 1693419988264484952) (lf 1098982773689401380) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1080971124630487086))) (node (node (node (lf 11342651529) (lf 116559172272212) (lf 11342651529) (lf 11342651529)) (node (lf 8120705081) (lf 1080956277599633448) (lf 8120705081) (lf 8120705081)) (node (lf 778271) (lf 1062972118612672548) (lf 778271) (lf 778271)) (node (lf 3473729) (lf 1098979476093993010) (lf 3473729) (lf 3473729))) (node (node (lf 4228112407) (lf 7084369463003828371480) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 131949449314348) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608430249) (lf 1098971776693911560) (lf 128108608430249) (lf 128108608430249)) (lf 3219847)) (node (node (lf 128104447402121) (lf 783713199668428830) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 1080963973643862070) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577312605488510992464) (lf 1062950674377408532) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107212987891742)) (node (node (lf 62125695672361) (lf 9372026940224896368670) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098997070630109380) (lf 1080969471739166784) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 208915397443676) (lf 8560054953404329705510) (lf 208915397443676) (lf 208915397443676)) (lf 954870335600754742))) (node (node (node (lf 113811198697607) (lf 6198817661073102192664) (lf 113811198697607) (lf 113811198697607)) (node (lf 105565532782744) (lf 100060658843692) (lf 105565532782744) (lf 105565532782744)) (node (lf 1990885) (lf 1004407182454145074) (lf 1990885) (lf 1990885)) (node (lf 3440975) (lf 1153051259327840312) (lf 3440975) (lf 3440975))) (node (node (lf 1351843) (lf 837753101628162072) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 7379562416274619760686) (lf 12953575609) (lf 12953575609)) (node (lf 15906726059) (lf 8781587002582412951560) (lf 15906726059) (lf 15906726059)) (lf 878288798956634136)) (node (node (lf 1053944579064422562) (lf 8264925058224903012382) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929465414) (lf 8855301948771138011194) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057660081) (lf 1098969579549671460) (lf 132507057660081) (lf 132507057660081)) (lf 1144021519011135528)) (node (node (lf 133603213631667) (lf 7379481348182792060968) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023641) (lf 1144024264971583560) (lf 2023641) (lf 2023641)) (node (lf 9445881521099197104318) (lf 8560226090190170095654) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1008908582051905594))) (node (node (node (lf 5704425477) (lf 6715371531134182948888) (lf 5704425477) (lf 5704425477)) (node (lf 1581243) (lf 900825483422728236) (lf 1581243) (lf 1581243)) (node (lf 7047258149) (lf 134156257165395) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 8707908145663846449220) (lf 3359067) (lf 3359067))) (node (node (lf 96218610196615) (lf 9371846792941266337816) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 927837188803641390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16108069098) (lf 1098968478561632270) (lf 16108069098) (lf 16108069098)) (lf 1008895936929988632)) (node (node (lf 61026184060967) (lf 9371783745845017919518) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 9371900854828492554298) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443654372) (lf 1098975077107892260) (lf 16443654372) (lf 16443654372)) (lf 131954482479148)) (node (node (lf 34638307680279) (lf 837761897721184296) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120967257) (lf 8855446074954330406990) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 1153025969620500522) (lf 3227913) (lf 3227913)) (lf 1080971125838446656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109964249628744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015777091763) (lf 7822284270745919422504) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 1080980466855444564) (lf 15101272277) (lf 15101272277)) (node (lf 3408159) (lf 8707908131370195288106) (lf 3408159) (lf 3408159))) (node (node (lf 10268893331) (lf 7822176175558769311768) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244511) (lf 1080969471201902636) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241477) (lf 17181868115) (lf 15638241477) (lf 15638241477)) (node (lf 3408225) (lf 8707908152260916215888) (lf 3408225) (lf 3408225))) (node (node (lf 8486322021408760414342) (lf 83570937397272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 1008901982096457774) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 8707691943194918322190) (lf 69826572574767) (lf 69826572574767)) (lf 83570937061400)) (node (node (lf 25841409253391) (lf 8265006123018195828766) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 9372026955618059157562) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1153019372147982372) (lf 2023543) (lf 2023543)) (lf 819750800632234030))) (node (node (node (lf 11208417415) (lf 139651063988300) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 1144006672785178664) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 122607358050324) (lf 2056395) (lf 2056395)) (node (lf 3408183) (lf 1098982774494707760) (lf 3408183) (lf 3408183))) (node (node (lf 84628054252196339615170568) (lf 6715398552731947221016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216607263) (lf 954876376337989676) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040911015) (lf 1098968478158979080) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 57728185999397) (lf 1143997876692516888) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 8855301946572114755638) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855513644349823500462) (lf 792726996127137812) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878307491057238046)) (node (node (lf 8781505959783715651750) (lf 8265069173412979130398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 8265069192104676802624) (lf 1728595) (lf 1728595)) (node (lf 1693419987324829752) (lf 8707800041680603316260) (lf 1693419987324829752) (lf 1693419987324829752)) (lf 837769597188259894))) (node (node (node (lf 2885804043) (lf 1080987068958376032) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023577) (lf 900815587817930796) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 1004399485067329574) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 1153051258925187122) (lf 3227973) (lf 3227973))) (node (node (lf 122058542669966) (lf 8264961083723387158552) (lf 122058542669966) (lf 122058542669966)) (node (lf 140200551866527) (lf 819750794793762862) (lf 140200551866527) (lf 140200551866527)) (node (lf 1080992019110461640) (lf 1153018270757289992) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473789)) (node (node (lf 128105521225897) (lf 86866519228446) (lf 128105521225897) (lf 128105521225897)) (node (lf 128656686538946) (lf 8855364996966898057270) (lf 128656686538946) (lf 128656686538946)) (node (lf 141303419363565) (lf 1044949469739221012) (lf 141303419363565) (lf 141303419363565)) (lf 783718705078321192)) (node (node (lf 11879702697) (lf 864783491727196200) (lf 11879702697) (lf 11879702697)) (node (lf 974937) (lf 1080973869248512072) (lf 974937) (lf 974937)) (node (lf 25502253148) (lf 7010564480006927826982) (lf 25502253148) (lf 25502253148)) (lf 107214598504502))) (node (node (node (lf 14026924169) (lf 7084261376612771282968) (lf 14026924169) (lf 14026924169)) (node (lf 11585104751532957909034) (lf 100063611633708) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892547) (lf 134154580066360) (lf 1892547) (lf 1892547)) (node (lf 3260753) (lf 1098992671039029310) (lf 3260753) (lf 3260753))) (node (node (lf 3020234789) (lf 7822284261949826400280) (lf 3020234789) (lf 3020234789)) (node (lf 12953526449) (lf 900815588086579246) (lf 12953526449) (lf 12953526449)) (node (lf 15772246187) (lf 1099008060578168840) (lf 15772246187) (lf 15772246187)) (lf 878297595049787416)) (node (node (lf 59926672416811) (lf 7600878300367170224158) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967755) (lf 8855337977568157040698) (lf 131405666967755) (lf 131405666967755)) (node (lf 8892402629997261095088) (lf 7674611236765148987428) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 102265520603180)) (node (node (lf 1089971177395601554) (lf 819747496258879528) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826967) (lf 1080980466318344268) (lf 1826967) (lf 1826967)) (node (lf 141304358772929) (lf 6789194546121779052586) (lf 141304358772929) (lf 141304358772929)) (lf 107214866939962)))) (node (node (node (node (lf 1335443) (lf 1080973874818842696) (lf 1335443) (lf 1335443)) (node (lf 105015777091751) (lf 9371810772940340330536) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 9372026976508780085344) (lf 15101272217) (lf 15101272217)) (node (lf 3277089) (lf 1099009162371514410) (lf 3277089) (lf 3277089))) (node (node (lf 10671546515) (lf 783709901133545496) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 927851479636181036) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676901) (lf 8559928836122088685576) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 140753864622160) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 8855364980474223640600) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165191) (lf 1144009971320422446) (lf 13893165191) (lf 13893165191)) (node (lf 140203907735787) (lf 8560226076996030562318) (lf 140203907735787) (lf 140203907735787)) (lf 1144003925751349272)) (node (node (lf 61026049810447) (lf 900806791993557022) (lf 61026049810447) (lf 61026049810447)) (node (lf 12396716465226540220488) (lf 7822320312737077985344) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523800631) (lf 8707691955289546227748) (lf 8523800631) (lf 8523800631)) (lf 878307492130979886))) (node (node (node (lf 40134926082057) (lf 113260637388878) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639543) (lf 8265096200508301541416) (lf 8120639543) (lf 8120639543)) (node (lf 794717) (lf 17181696020) (lf 794717) (lf 794717)) (node (lf 3391803) (lf 1153049059767681072) (lf 3391803) (lf 3391803))) (node (node (lf 118759605084310) (lf 783709903146827800) (lf 118759605084310) (lf 118759605084310)) (node (lf 140200686117051) (lf 1008922871206674476) (lf 140200686117051) (lf 140200686117051)) (node (lf 66527500755017) (lf 8560036922513145774088) (lf 66527500755017) (lf 66527500755017)) (lf 3408249)) (node (node (lf 57727649128457) (lf 7084306415907579953182) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 7600959378354602573878) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 140748897206292) (lf 1974385) (lf 1974385)) (lf 954852741804097566)) (node (node (lf 1450033) (lf 8855392005370522796062) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 8523833403) (lf 8781695104366632828964) (lf 8523833403) (lf 8523833403)) (lf 900819991971561526))) (node (node (node (lf 9961593105863866925062) (lf 1144037463741677664) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107875993) (lf 1008901980485435436) (lf 101717107875993) (lf 101717107875993)) (node (lf 140752589668568) (lf 1004403883784994864) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375437) (lf 1098982775031578680) (lf 3375437) (lf 3375437))) (node (node (lf 6510092319) (lf 7084387477402337886232) (lf 6510092319) (lf 6510092319)) (node (lf 140200551768223) (lf 819750797746552878) (lf 140200551768223) (lf 140200551768223)) (node (lf 1080992018976014504) (lf 8781478916191355863048) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3383707)) (node (node (lf 8560118009301034107016) (lf 1080950779504066590) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947140) (lf 9371900852629469298742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363537) (lf 17181868052) (lf 141303419363537) (lf 141303419363537)) (lf 864783498371137576)) (node (node (lf 12953460905) (lf 954855485616783400) (lf 12953460905) (lf 12953460905)) (node (lf 679959) (lf 8265096218100487585864) (lf 679959) (lf 679959)) (node (lf 14093884496544365527102) (lf 7674674288259443916838) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 900822190994817082))) (node (node (node (lf 1712305) (lf 7822131139562495524888) (lf 1712305) (lf 1712305)) (node (lf 12819325099) (lf 102259682132012) (lf 12819325099) (lf 12819325099)) (node (lf 1925283) (lf 134154580115518) (lf 1925283) (lf 1925283)) (node (lf 3473749) (lf 1099008064202047550) (lf 3473749) (lf 3473749))) (node (node (lf 125355601207458) (lf 9371810764144247308312) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620231119024) (lf 900815591039369262) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584194605) (lf 6272631653468280750094) (lf 7584194605) (lf 7584194605)) (lf 878304192119652376)) (node (node (lf 1433647) (lf 819742001653530654) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1080966172667117626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 1153014974101405732) (lf 16577896691) (lf 16577896691)) (lf 13086851116)) (node (node (lf 3825623061) (lf 819747499211669544) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002143725928598) (lf 123153356161100) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304291655872) (lf 7010564482205951082538) (lf 141304291655872) (lf 141304291655872)) (lf 107215269232704)))) (node (node (node (node (lf 2483200005) (lf 1144024269602144328) (lf 2483200005) (lf 2483200005)) (node (lf 105015642841255) (lf 8265042157312772997160) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 1004392885984198664) (lf 761931) (lf 761931)) (node (lf 3162411) (lf 1098976177424842800) (lf 3162411) (lf 3162411))) (node (node (lf 12282159239) (lf 900803493190008856) (lf 12282159239) (lf 12282159239)) (node (lf 34638576148527) (lf 109959216431148) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041038983332) (lf 1062924286098046984) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211625) (lf 140753864818792) (lf 3211625) (lf 3211625))) (node (node (lf 26940786663433) (lf 8855392002071987912728) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 7822257256844736544822) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735759) (lf 1099008060980822030) (lf 140203907735759) (lf 140203907735759)) (lf 107212987269150)) (node (node (lf 131403519221927) (lf 900806794946347038) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 9371846814931498893376) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 7674701308757696561188) (lf 17114783975) (lf 17114783975)) (lf 954870335063883822))) (node (node (node (lf 11342520455) (lf 1008922875703066708) (lf 11342520455) (lf 11342520455)) (node (lf 66524279136281) (lf 8855446054063609479208) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 1004403882979688484) (lf 794719) (lf 794719)) (node (lf 3375425) (lf 140753864359984) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 783709906099617816) (lf 1302559) (lf 1302559)) (node (lf 106115691307167) (lf 1080987063388209196) (lf 106115691307167) (lf 106115691307167)) (node (lf 66527500509225) (lf 6789167505832317108232) (lf 66527500509225) (lf 66527500509225)) (lf 3506553)) (node (node (lf 97318121824393) (lf 8855193846986918133790) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9371846809433940754486) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856913489) (lf 1062947375842476052) (lf 62129856913489) (lf 62129856913489)) (lf 1080953531370700830)) (node (node (lf 35737416622121) (lf 1008893186003435550) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200349672429731908) (lf 8855446067257749012544) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846315707) (lf 1099009161968861220) (lf 16846315707) (lf 16846315707)) (lf 927841589735833654))) (node (node (node (lf 11745353871) (lf 1144046259834699888) (lf 11745353871) (lf 11745353871)) (node (lf 105565532897432) (lf 837769590141796396) (lf 105565532897432) (lf 105565532897432)) (node (lf 106994141370981130044981282) (lf 134155385307184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490125) (lf 1099005864776106040) (lf 3490125) (lf 3490125))) (node (node (lf 303139) (lf 7822257240352062128152) (lf 303139) (lf 303139)) (node (lf 4362592305) (lf 8264979110216524578862) (lf 4362592305) (lf 4362592305)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235)) (lf 3506559)) (node (node (lf 90068884532267570048622626) (lf 7379481342685233922078) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12249124504285802504260) (lf 1080963974181027894) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057856689) (lf 8560036937906308562980) (lf 132507057856689) (lf 132507057856689)) (lf 927848736896958504)) (node (node (lf 1466419) (lf 1144006672784916520) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 8855446071655795523656) (lf 1777875) (lf 1777875)) (node (lf 141304358887615) (lf 8560145025396877279270) (lf 141304358887615) (lf 141304358887615)) (lf 927848738104918074))) (node (node (node (lf 115460667523219) (lf 9371657641756916432920) (lf 115460667523219) (lf 115460667523219)) (node (lf 16845856939) (lf 1080966172666970156) (lf 16845856939) (lf 16845856939)) (node (lf 8929278100447367282850) (lf 1071984262045827155) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424599) (lf 140753864474686) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120685952419553314) (lf 8265042148516679974936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 1080959575597350958) (lf 1663171) (lf 1663171)) (node (lf 131957302051044) (lf 8560027918612425900046) (lf 131957302051044) (lf 131957302051044)) (lf 107212584878104)) (node (node (lf 61026184060971) (lf 7822257243650597011486) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 8265096210403906191418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 7674638258362913259556) (lf 16846315699) (lf 16846315699)) (lf 123156241842220)) (node (node (lf 169328549183508) (lf 7822257249148155150376) (lf 169328549183508) (lf 169328549183508)) (node (lf 8120901717) (lf 139646433427532) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 1098979475557122090) (lf 3293443) (lf 3293443)) (lf 1008911880586788928)))) (node (node (node (node (lf 9597689991) (lf 123158389325900) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 954855485617045544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 1004417075240370184) (lf 1007699) (lf 1007699)) (node (lf 3424565) (lf 8707691961886615994416) (lf 3424565) (lf 3424565))) (node (node (lf 1677893641) (lf 1008889885857513496) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705583) (lf 123151745384492) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040927463) (lf 7674584199774221926408) (lf 16040927463) (lf 16040927463)) (lf 3375473)) (node (node (lf 31339370061861) (lf 1008889887468552216) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877828) (lf 9371783759039157452854) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773452463) (lf 792723697592205332) (lf 140203773452463) (lf 140203773452463)) (lf 878301993499017246)) (node (node (lf 131403384971431) (lf 1080950779504328734) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353737) (lf 1080969471202000960) (lf 132506252353737) (lf 132506252353737)) (node (lf 1693419988264484920) (lf 1153025969217847332) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 95668451344430))) (node (node (node (lf 13490135177) (lf 116561319755860) (lf 13490135177) (lf 13490135177)) (node (lf 3825541145) (lf 9372026945722454507560) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 1071972720797663268) (lf 1843423) (lf 1843423)) (node (lf 3506497) (lf 1153022671622438962) (lf 3506497) (lf 3506497))) (node (node (lf 4228112399) (lf 7379517368183718068248) (lf 4228112399) (lf 4228112399)) (node (lf 105015911309471) (lf 1144046255204073516) (lf 105015911309471) (lf 105015911309471)) (node (lf 132506789388489) (lf 7674638242969750470664) (lf 132506789388489) (lf 132506789388489)) (lf 3375485)) (node (node (lf 101716705222821) (lf 819741997224263710) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443753096) (lf 100063611813942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577312605488510795824) (lf 134152767078420) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1144003926154002462)) (node (node (lf 62126769446957) (lf 1144001175227400222) (lf 62126769446957) (lf 62126769446957)) (node (lf 118761551708356) (lf 9372026958916594040896) (lf 118761551708356) (lf 118761551708356)) (node (lf 25502367852) (lf 6567833615037838524454) (lf 25502367852) (lf 25502367852)) (lf 1008906383028650038))) (node (node (node (lf 927837191354310790) (lf 711652306961285144) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1531963) (lf 927841584031383596) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 140752455090226) (lf 1876163) (lf 1876163)) (node (lf 3457359) (lf 140753864425528) (lf 3457359) (lf 3457359))) (node (node (lf 1368227) (lf 9371783742546483036184) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 7822284274044454305838) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 1098992667415150600) (lf 16846282987) (lf 16846282987)) (lf 756694357796782104)) (node (node (lf 128654538793122) (lf 6863008537417445982238) (lf 128654538793122) (lf 128654538793122)) (node (lf 100948774286038799349235726) (lf 9371810782835944980538) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419314385) (lf 1153012775078117412) (lf 141303419314385) (lf 141303419314385)) (lf 95668450738220)) (node (node (lf 133602945163411) (lf 783718702192640040) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777815) (lf 954876376337989708) (lf 1777815) (lf 1777815)) (node (lf 9445881518900173848766) (lf 8781695105466144456742) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 1008913531397734458))) (node (node (node (lf 1237015) (lf 6862945483724127797272) (lf 1237015) (lf 1237015)) (node (lf 1573050) (lf 105558217064492) (lf 1573050) (lf 1573050)) (node (lf 7315693637) (lf 134156258009196) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 8781713136357328388164) (lf 3391835) (lf 3391835))) (node (node (lf 100616656707719) (lf 927825091357147160) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 9371873826633658515502) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906717924) (lf 1153011674090078222) (lf 15906717924) (lf 15906717924)) (lf 1008913529116033048)) (node (node (lf 34637904994319) (lf 7379562407478526738462) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 8855446063959214129210) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443654356) (lf 1153018272636338212) (lf 16443654356) (lf 16443654356)) (lf 10939727916)) (node (node (lf 93694038668630720082395158) (lf 9371783751342576058408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 9371954909019137376334) (lf 6510288921) (lf 6510288921)) (node (lf 3293455) (lf 7674728333653995716650) (lf 3293455) (lf 3293455)) (lf 105564055994432))))) (node (node (node (node (node (lf 1204359) (lf 927851487487967304) (lf 1204359) (lf 1204359)) (node (lf 101717107957927) (lf 8265006128515753967656) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 9372026969911710318676) (lf 14564368585) (lf 14564368585)) (node (lf 3473695) (lf 8781695107665167712298) (lf 3473695) (lf 3473695))) (node (node (lf 10671562903) (lf 8264898033328603856920) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956091) (lf 105561169854508) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638241445) (lf 17181868243) (lf 15638241445) (lf 15638241445)) (node (lf 3440993) (lf 8781695128555888640080) (lf 3440993) (lf 3440993))) (node (node (lf 8486322024707295297670) (lf 1143997876692156440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302198343) (lf 9371954891426951331886) (lf 5302198343) (lf 5302198343)) (node (lf 62129856700463) (lf 1098979473678073870) (lf 62129856700463) (lf 62129856700463)) (lf 89620399194136)) (node (node (lf 61026049810471) (lf 8855301933377975222302) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 1144016568390189114) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 7010591500505180471332) (lf 8523817079) (lf 8523817079)) (lf 878301994572759086))) (node (node (node (lf 13356032135) (lf 954876383787122766) (lf 13356032135) (lf 13356032135)) (node (lf 4362543159) (lf 8265069178910537269288) (lf 4362543159) (lf 4362543159)) (node (lf 137453853360330) (lf 129757338238996) (lf 137453853360330) (lf 137453853360330)) (node (lf 3424567) (lf 1153025970023153712) (lf 3424567) (lf 3424567))) (node (node (lf 119309428007049) (lf 6862972505321892069400) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405495) (lf 1008919572671741996) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577781927) (lf 1153011673687425032) (lf 16577781927) (lf 16577781927)) (lf 3506545)) (node (node (lf 57727112224777) (lf 756691601769955358) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 864791192066850870) (lf 128106595147913) (lf 128106595147913)) (node (lf 9372026984762365821102) (lf 828755793682972692) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 900827138461597726)) (node (node (lf 8781442908838841073806) (lf 8855364983772758523934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 696403) (lf 8855365002464456196160) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 8781587017975575740452) (lf 2056315) (lf 2056315)) (lf 878304194132918326))) (node (node (node (lf 5033287691) (lf 123156242038880) (lf 5033287691) (lf 5033287691)) (node (lf 66524279021593) (lf 95662612267052) (lf 66524279021593) (lf 66524279021593)) (node (lf 12986944728738600517712) (lf 1004403883113906214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408201) (lf 1099009162908385330) (lf 3408201) (lf 3408201))) (node (node (lf 999903581552427150) (lf 8855256894083166552088) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015642808479) (lf 7600878309163263246382) (lf 105015642808479) (lf 105015642808479)) (node (lf 1080992019110461608) (lf 7231952413996934955016) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506557)) (node (node (lf 6789194545579406164104) (lf 927828389891768350) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388921925) (lf 8265096208204882935862) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107217) (lf 1062963868517138452) (lf 132507192107217) (lf 132507192107217)) (lf 878297596123529256)) (node (node (lf 12953460911) (lf 900812289283031080) (lf 12953460911) (lf 12953460911)) (node (lf 729111) (lf 1144024264971223112) (lf 729111) (lf 729111)) (node (lf 2089087) (lf 1098976176753754150) (lf 2089087) (lf 2089087)) (lf 1144014371850010678))) (node (node (node (lf 14027202703) (lf 7379409281792660979736) (lf 14027202703) (lf 14027202703)) (node (lf 11585104751532957909018) (lf 1144014369366392876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 134155385372728) (lf 1892515) (lf 1892515)) (node (lf 3375445) (lf 8781695118660283990078) (lf 3375445) (lf 3375445))) (node (node (lf 88255274378863047984037892) (lf 8265006119719660945432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559289) (lf 7600959373956556062766) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 1153051256106614792) (lf 1941613) (lf 1941613)) (lf 819744752580083736)) (node (node (lf 59926403964965) (lf 7822239229252087496734) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 9371846811632964010042) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107209818288) (lf 8707628904894762926116) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 107214866432044)) (node (node (lf 1089973376418857106) (lf 7822239234749645635624) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023623) (lf 116556286296140) (lf 2023623) (lf 2023623)) (node (lf 141303419248833) (lf 7010555475006696325162) (lf 141303419248833) (lf 141303419248833)) (lf 1144016570873266234)))) (node (node (node (node (lf 1597587) (lf 109962102505544) (lf 1597587) (lf 1597587)) (node (lf 135802505339063) (lf 900812289551695912) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564270233) (lf 1144037459111116896) (lf 14564270233) (lf 14564270233)) (node (lf 3178789) (lf 140753864310826) (lf 3178789) (lf 3178789))) (node (node (lf 12282159251) (lf 819738698689380376) (lf 12282159251) (lf 12282159251)) (node (lf 35738356146207) (lf 954873077803057196) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443547845) (lf 738665108095533064) (lf 16443547845) (lf 16443547845)) (node (lf 3539297) (lf 8781713156148537688168) (lf 3539297) (lf 3539297))) (node (node (lf 22542605918217) (lf 927825094175735832) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 7379535399074901999670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090799) (lf 1098992667817803790) (lf 132507192090799) (lf 132507192090799)) (lf 1144021517937393688)) (node (node (lf 61027123585039) (lf 7822320294045380313118) (lf 61027123585039) (lf 61027123585039)) (node (lf 12396716473473078771784) (lf 8265042170506912530496) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986798647) (lf 8781478931584518651940) (lf 7986798647) (lf 7986798647)) (lf 900827139535339566))) (node (node (node (lf 9740205152083657170950) (lf 113262784872526) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 66524816023607) (lf 8855392010868080934952) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820749) (lf 1004393987374891044) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 1099008063262523440) (lf 3440955) (lf 3440955))) (node (node (lf 972878684850667656) (lf 7822203197156533583896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691372719) (lf 1080980466318344236) (lf 106115691372719) (lf 106115691372719)) (node (lf 66528037642313) (lf 8781397851398063046664) (lf 66528037642313) (lf 66528037642313)) (lf 3424633)) (node (node (lf 57728185999369) (lf 7379454321087469649950) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668971721) (lf 7822320307239519846454) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129856946281) (lf 1062946276330831892) (lf 62129856946281) (lf 62129856946281)) (lf 954870333990141982)) (node (node (lf 26941189365801) (lf 954849990474891294) (lf 26941189365801) (lf 26941189365801)) (node (lf 1990867) (lf 8855392024062220468288) (lf 1990867) (lf 1990867)) (node (lf 17114816755) (lf 1099005863433928740) (lf 17114816755) (lf 17114816755)) (lf 900827140072210486))) (node (node (node (lf 10671480967) (lf 131952335061104) (lf 10671480967) (lf 10671480967)) (node (lf 106115288604825) (lf 1080959575597105196) (lf 106115288604825) (lf 106115288604825)) (node (lf 140752589668560) (lf 1044957720908464176) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391821) (lf 8707800052675719594040) (lf 3391821) (lf 3391821))) (node (node (lf 6510092313) (lf 7379535382582227583000) (lf 6510092313) (lf 6510092313)) (node (lf 9371810785588751548590) (lf 9371765740242601426990) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7315742795) (lf 1098979473275420680) (lf 7315742795) (lf 7315742795)) (lf 3408255)) (node (node (lf 1400875) (lf 86869472018462) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458500) (lf 8855446061760190873654) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 141303419363505) (lf 6494001601647080685604) (lf 141303419363505) (lf 141303419363505)) (lf 878307491728326696)) (node (node (lf 16174686377) (lf 1008898681950535720) (lf 16174686377) (lf 16174686377)) (node (lf 974919) (lf 8855392028460266979400) (lf 974919) (lf 974919)) (node (lf 14093884494345342271550) (lf 8560118003799113007142) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 900827140340645946))) (node (node (node (lf 14027202697) (lf 8264852997332330070040) (lf 14027202697) (lf 14027202697)) (node (lf 16845889723) (lf 927843783054671916) (lf 16845889723) (lf 16845889723)) (node (lf 1990851) (lf 140750239719486) (lf 1990851) (lf 1990851)) (node (lf 3490133) (lf 1153051259730493502) (lf 3490133) (lf 3490133))) (node (node (lf 15302172834) (lf 900803493458673688) (lf 15302172834) (lf 15302172834)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 62129722466349) (lf 6789140487533087719438) (lf 62129722466349) (lf 62129722466349)) (lf 864780748853870616)) (node (node (lf 26941189349415) (lf 9371765731446508404766) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 102262635069498) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 6567833613938326896676) (lf 16846332147) (lf 16846332147)) (lf 113262784528428)) (node (node (lf 3422855189) (lf 9371765736944066543656) (lf 3422855189) (lf 3422855189)) (node (lf 1777753) (lf 1144037459110920268) (lf 1777753) (lf 1777753)) (node (lf 1157564758318907584) (lf 8707664936990316838954) (lf 1157564758318907584) (lf 1157564758318907584)) (lf 927848738507571264)))) (node (node (node (node (lf 4630814725) (lf 113262784528460) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418983) (lf 900812292504485928) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007709) (lf 1004399483054063624) (lf 1007709) (lf 1007709)) (node (lf 3244331) (lf 1153019372953288752) (lf 3244331) (lf 3244331))) (node (node (lf 1253401) (lf 83567984345112) (lf 1253401) (lf 1253401)) (node (lf 34638576148511) (lf 1144024264971190316) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167)) (node (lf 3162479) (lf 1099009166800699500) (lf 3162479) (lf 3162479))) (node (node (lf 57727649128487) (lf 954846691940007960) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 8264979114614571089974) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 1153051256509267982) (lf 140203907735727) (lf 140203907735727)) (lf 783715955963707422)) (node (node (lf 131404458762415) (lf 9371846796239801221150) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353743) (lf 927847081589702720) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783927) (lf 8707718976887310499876) (lf 17114783927) (lf 17114783927)) (lf 1008913530592428078))) (node (node (node (lf 92919001325703) (lf 1008922877850550356) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362543145) (lf 1008898683561574440) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 950373881590972452) (lf 778319) (lf 778319)) (node (lf 3408193) (lf 7010591508201761865778) (lf 3408193) (lf 3408193))) (node (node (lf 2080595983) (lf 9371729699350954491928) (lf 2080595983) (lf 2080595983)) (node (lf 140200686117039) (lf 123153356161068) (lf 140200686117039) (lf 140200686117039)) (node (lf 108807751488355205487820872) (lf 7674611221371986198536) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3539321)) (node (node (lf 101716168335497) (lf 756691606870229022) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 954863182198439990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856913457) (lf 134152364376084) (lf 62129856913457) (lf 62129856913457)) (lf 1080971123556745246)) (node (node (lf 62126769446959) (lf 9371954882630858309662) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762089264516544363790356) (lf 1008911877701107776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846250171) (lf 140753864261668) (lf 16846250171) (lf 16846250171)) (lf 927848737836482614))) (node (node (node (lf 13892837519) (lf 139648916504696) (lf 13892837519) (lf 13892837519)) (node (lf 101717040758936) (lf 864791188308672556) (lf 101717040758936) (lf 101717040758936)) (node (lf 1892581) (lf 140752455073840) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 1153049060304551992) (lf 3359055) (lf 3359055))) (node (node (lf 319523) (lf 8264979098121896673304) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 837765196256067630) (lf 4362543153) (lf 4362543153)) (node (lf 16846266603) (lf 8560226073697495678984) (lf 16846266603) (lf 16846266603)) (lf 3539327)) (node (node (lf 90068884478223274941366282) (lf 783713201681711134) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 9372026953419035902006) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419347153) (lf 8707610890496253411364) (lf 141303419347153) (lf 141303419347153)) (lf 92369916461096)) (node (node (lf 3959873587) (lf 6862972514117985091624) (lf 3959873587) (lf 3959873587)) (node (lf 1827033) (lf 9371954905720602493000) (lf 1827033) (lf 1827033)) (node (lf 9445881521099734106334) (lf 1098982773823619110) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 954865386523361338))) (node (node (node (lf 5704425491) (lf 756688303235072024) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276715) (lf 102262634922028) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 134155988697171) (lf 1876069) (lf 1876069)) (node (lf 3473751) (lf 8707800059272789360708) (lf 3473751) (lf 3473751))) (node (node (lf 88859811084653856798556166) (lf 8855337958876459368472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 95665565302830) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 8707601871202370748430) (lf 131957302051044) (lf 131957302051044)) (lf 927848735823216664)) (node (node (lf 34637904994343) (lf 8264979101420431556638) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 8855392020763685584954) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 8560081973902582349860) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123158389325868)) (node (node (lf 169328549068820) (lf 8264979106917989695528) (lf 169328549068820) (lf 169328549068820)) (node (lf 5973385241) (lf 8855392031758801862734) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 8707718980185845383210) (lf 3514795) (lf 3514795)) (lf 1008913531800387648)))) (node (node (node (node (lf 11208302727) (lf 131954482479180) (lf 11208302727) (lf 11208302727)) (node (lf 9076626847213796245654) (lf 1008898681950797864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 950349690858405902) (lf 1007691) (lf 1007691)) (node (lf 3506485) (lf 1098979475959775280) (lf 3506485) (lf 3506485))) (node (node (lf 3825410069) (lf 1080947480969183256) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705567) (lf 131948912148524) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863)) (lf 3408241)) (node (node (lf 26940786647049) (lf 9371954879332323426328) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 7379562420672666271798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773255855) (lf 1062939679260966932) (lf 140203773255855) (lf 140203773255855)) (lf 837759151492251678)) (node (node (lf 131403384971407) (lf 86869472280606) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206729) (lf 105561169952832) (lf 15101206729) (lf 15101206729)) (node (lf 1693419988264353848) (lf 7674728330355460833316) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 107214061633582))) (node (node (node (lf 13490266249) (lf 1144030864524427348) (lf 13490266249) (lf 13490266249)) (node (lf 8120639529) (lf 1144006672785539112) (lf 8120639529) (lf 8120639529)) (node (lf 1827023) (lf 134154579902500) (lf 1827023) (lf 1827023)) (node (lf 3522881) (lf 8707718984583891894322) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572064459407374) (lf 819738700165857304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866551) (lf 139646433427500) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789388457) (lf 8560081958509419560968) (lf 132506789388457) (lf 132506789388457)) (lf 3391869)) (node (node (lf 97318121808009) (lf 837756396002181150) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 1144014369366573110) (lf 1663051) (lf 1663051)) (node (lf 13577312605488242360368) (lf 140749836845076) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1144021518340046878)) (node (node (lf 62126769446953) (lf 783718697226567720) (lf 62126769446953) (lf 62126769446953)) (node (lf 134154915848402) (lf 1144019866925072448) (lf 134154915848402) (lf 134154915848402)) (node (lf 25502367836) (lf 6789194543922755797030) (lf 25502367836) (lf 25502367836)) (lf 1008913531129298998))) (node (node (node (lf 1171593) (lf 6420178589958019465240) (lf 1171593) (lf 1171593)) (node (lf 34638576115755) (lf 954863182198259756) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876131) (lf 1044936275599712312) (lf 1876131) (lf 1876131)) (node (lf 3490127) (lf 1098986073969164350) (lf 3490127) (lf 3490127))) (node (node (lf 1400995) (lf 7379562404179991855128) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 8265006131814288850990) (lf 17248559295) (lf 17248559295)) (node (lf 16040943819) (lf 8707908112678497615880) (lf 16040943819) (lf 16040943819)) (lf 878294296514854936)) (node (node (lf 128655344099490) (lf 7084369466302363254814) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644900102929465358) (lf 900822185156345914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314353) (lf 6567806592340562624548) (lf 141303419314353) (lf 141303419314353)) (lf 107214061027372)) (node (node (lf 133603213598867) (lf 9371729708147047514152) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728711) (lf 1080977167783411788) (lf 1728711) (lf 1728711)) (node (lf 9408965512754617893054) (lf 1153049059096592422) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1080966176089964602))) (node (node (node (lf 2080579607) (lf 7084306412609045069848) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 927847081589604396) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 134156257165407) (lf 7315693605) (lf 7315693605)) (node (lf 3490139) (lf 1099008064604700740) (lf 3490139) (lf 3490139))) (node (node (lf 6715398561535624495238) (lf 954846689524023320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 116561655931074) (lf 8265096203806836424750) (lf 116561655931074) (lf 116561655931074)) (node (lf 16108069092) (lf 1098969578073276430) (lf 16108069092) (lf 16108069092)) (lf 1080947480969109528)) (node (node (lf 61027123601455) (lf 864777994974527518) (lf 61027123601455) (lf 61027123601455)) (node (lf 53331750412361) (lf 1008908579166224442) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706416615636) (lf 6789203550022498926628) (lf 134706416615636) (lf 134706416615636)) (lf 13087211564)) (node (node (lf 93696104730989123407855654) (lf 7379562412976084877352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901705) (lf 8855446078252865290324) (lf 8120901705) (lf 8120901705)) (node (lf 3408153) (lf 8560172049193664806954) (lf 3408153) (lf 3408153)) (lf 107215269593152))))))
set_option maxRecDepth 524288 in
private def p25378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8c1cc89d1139627242578437060e0d042d186ab0d9a195c1ae835b0092141c28180c51e0a26fa345c4431382274c4e2822f0b1210d41fd80cf10ee021c060805713963c1c204840f139a271c214837f088e1a2c34686b50b3d3c1e12980ac9e0b0b344ea4ea58b1208b47524f0393a60ddc1cf83991392271c4e584eb095e140c29d4f018746113a77fc443058a030a77ec3ff095e168a761c439054a3b0a77dc3f90716111a77cc39b06e53bde1e783209deb110c77a43e387c60fac77ac2ab01853bce15e80c29de301940574eef84fe0a840628055137d3bb610086278d62189a268c4d10d953ba628a836c9dcb110415c80c29da716c42d784748aef0ebc2d785769da311042d982c50bbd150e02b836e877f0eac1df43bb87560eea26ac68d0d1509de26a854304ed147628d851d08e93b3e2d585be8a23143428884749d8714142e64eb78456080260dc4430562306a027c091009d18a6320862899bb0214044801099b71a0c66cc6cd0d95334e21c858d051a172a65ec4390b1a0a8c2e54cb78b1a0a3430a4cab8d821afa335c66b0b7e1ac43614c9d8646324e33486c10c8d322e358866a983b0af460dc0930185185621c85a90c2712a42e586118d7e183e36086ce8c13021c056457f9d6e1afa2aac68d0c11134e345868d0d6913463668634843b022c2cb821c895316a42df449b810e030a23dc43d09fd11de20383bc833b067476744538952129c1f643258b66165c2ec421781ba12a477640d581ba094c10983ed09520352105c48109f90786270815f81be057a0edc4630af5068624484f702f711a42bd4161891213f2001ced3193a000c66481f11925055e2aa84fa827303842b9821702f60412099c2d304f903ce269818d008a055a073c0e103c103560138102802b123c2bd40038266081c655820519a603cc0ed820b041209740018ed3193a035423b827105ca32dc0c181a102c2336426886170d5218447698c9d01aa306c60e8c93002a039c66e811119ae120c09c41a1826603cc1388cb703b63b4c0d08c9c826704cc66e80e10ae2079213bc48109e9077e22d846909f904ce0798ed3193a077c0998271196e06860b38cd902c3055466e41339da63274649801501e6077c003825d0006038406a847704e209ac1728cb719a604cc66e815519b2134430b86a90c22039c084825282ab12242bd413382da060c655813301fd04e60a2813882a7120c2bd41398afe096c2048325077903ce7688003997a3b4c64e8003021632ac084820701c2048466b84a1020a00940138007183630740f2845b0ae60fb412b840f0991000e65e800302c2097409c8155196e11dc7698c9d02c605b406a80f31926336c00a81a101ce322c30780450d7218540a9415584e2058209cc25d040e03847698c9d1dde09dc07f81070272129466b8cdb08f63ba4079ced3193a03540b1817509a6055430b86a90c2203ca13bc20701c2001c0f2417b800e07a20b0c003040e3bca07ac0e103c611a40af4003997a0384655800302da3b0c0bd817719b6334c270827702c1000e65e8ed3193a035400186b90c1e03d423b80f381e6039a07ac0e11da632740b18169196e3b9466c40f3802a324a001ccab197a3bc430a861301c23b4c64e80d503f203d407984530936000c00d8cdb19163bdc0ab8ef49def03847698c9d02c63bd665b8271033e0562778c615197a038477a8ef11da6327477b81631dd13bde12e8ed3193a03540aa8ee89deb3b4c64e86150c2632ac65e80d508a603dc0018ef304ba3ba406a816302a53bce0708ef183c63bbe2b88cdc81eb3b4c64e80d503f2081c655810b01e90c9619283ed093e1322771c4831dc111de23b8ee29ddb009c0824eeb891a03ba766c48701dd1a6636686aa8c37136c27b460189c6109a0e0c61b038117e62fc86008c1b1234075430385e20c0a075c0db01d5128e06d8ecc81db036c24880ec86d71a64306402385e6008c1b584a3061d3ba61388cb689a313440aa44d789ae1364213461b8c261ae430d4ee7812a0882772c2711db93b8e66e8ee18ae215ea76fc49101df036c077449385e2124c1804edd89b6057a76dc0db090e03aa769c0db1da53b6620383be8c8b1aa43224ed78ae2079a074c0db01d13b56272815e9da7337424880ee9da30b9413e469189b613f22f9c5f30d221152767c4e102b93b360f1845b01dd13fe202844a89f713ec22c84fe8c071b34301452f8a5e3a52765c9d309662a52297ce990a5e3a6a764c6af0d6218e2763c6b31d8b1a943254ec3995632f40b78cb69d6710f4205839f089516de4338871095e21ca027c04f018113362ae84cb899a115c26545b5822e042c64f432d887e3aca192c32d064a0fb219ec5b70b6a11d219bc33d07b20cda760c0db092603ba75fc4df09ba109a75ec40f015d3aee3428eb98d8219a275bc6c10d093ad61a0834e8cbf0d6c2fbc5f70cbd3ace18483729d6316cc2ed4eaf8b6615d40f3452989c20582293c52908c2149a756c6090d1a1b52755c15d09c602c62728426815302c41ee80a88a17125c269850a9d53120c2624ea7844e0a04752c1d7040107d60eb81f49d47100c11a859e9d4302ac056803b04a53a7e74f8989176e032c4754e9f9d3e26d4064891c964f3a8411c822b164d3a86475822711913a7e06780cd10e53a76236845901dd) (q (ReplayFast.packedGroup 6 0x10dc1b14361886e0d821adc43706b50d7e21b835e8c67190431946218c821882211c68d084519e634686788bf71aa42fd46438d76190a329c6a50ca519d635886748cff1ac4357461d8d62187233bc6c10ced193e360864e8c331b0430c467b8d9a19ea315c6cd0c5517f634085fc8cfb1ae434b44558d261152211c67f084519ee33d84228cef19f421143d38cee0f4a33ac67507a519e633c83d29df710d477d4ea38ae201cc10481e48b9f10e42e744a78b123a8a23bc40f1e5904e61d5847681e7129c09c40d981b203ca0cec0df0339013e221804e9daf038476b4eb188823ac2757c0e11d5d14a606f852880eb0ec403a410581ba0412083c0dd020d056606f8158889f10f4227444b887a112a081c0dd0205040606e810081ff037407f43c187560f021dec3ab07790d1617a834485ff0bc417f430185e20c021b7c43f06dd114621e8450861f0bcc187415b81be056a0aec0df02b90dc621f837086db10fc1b64373887e0dca1bac43f06e9177e22085de8baf11042eb45db8882176a0f3c0e103cd07a607081e883cb03840f241e381c2078a060c4430181176622085d88bbb11042ee45778b2215da76ec0df1db93b5606f8ed48c97004404280aa89ff13fc325444d887a102c22644ff91260e9454384ff1e9d271e21e840b073a112a27fc403048e10f475983a314f613fc25a8a81074e10c42d289c70d593d3e44983a51d66132c5438a850962091c53e84fb09d6096c72840c78886031a7a6c27f13a13d2e221804f00be004404680c09e930e242758e8a9e8f0c241ca833a9e8b032c4a04f4380aa0b04062c4430189192e12d864a94af3c242cf40c38882030a325c3a511262a1c1238a830c9617b42168441019625040278a5714d31da43b585ab14d23bfc634c08d0021192e54383a5048e10b463480cb12823d04544864b14af295c799464b8b4e16ac5348eff058a192a52bc58914ae030e04982cb01853d0621685a90b0e3cca79fc3eb01593cf621f830907d93cee17b83348cab1a3432a46698cde1b1a2ffc66907a21b042ff80a49e730e8401e80ab07d20cea799c3fb1e653cde10d85be9e6b12242b54f338d7e16fa798c6ad0b353b2676482d89e5f18fc16c44d189a20b62324c6b10c913cb6043803d01553cae1bc8a9c9e53168c35586cb8d9a10e436585ca8c5b16b421c82990b1a172a307c60f0c593c0621e8f008a87110c18483950a853c9e11985890b450ede1d383b69e4b10f42264f23896212d45494f21860e0c82350c5410d5e1ac435045f5871229f2002c0050d0217d278fc03d074201c2192c44106493c0e2c2858907da022c52b4ef781563bce04582529dd30c247744caf866a328e1f480aa8cdf1a343374c1d887a103422649d599c2328c0888cae8caf1b3432b49cf8542273a351c6a50d45126e16284410935274e221849a93a3110c06149cf81e2080a35fc59f0437086c35f49cd9d9e272e655863693931d0c2cf49c58a2e17c210dc6c10d59086610c83eb0435270e77b859a924f022c20480ac87730e9c1dc487788863072192c2bf0649197e01e8ebc874b274c4e18927074a21dc0658403139e197c20289cd074e10c44e289c78d8219a403c83b8938b274c4e18927074a21dc06589cf1d66271c06489c50e822744257843d08061ab4323859b0b4a0f3c2c380a113aa0c842f28377089d1d0621e85e71e01197e4e18927074a21dc06589cf1d66271c21e80c9138a10ec226844b0bca179c1bb839913aa27444e489cb1e060d0418385030cbe1a9a1d2c741139e10f4206844b074a022c03580aa8e873ae43564741874a022c4e189270e821d0c06689c504963bcc1ea8409081e27344e380a9006601ac00889c905fe01d40ee82f9070a15f473c4f1d80660042779c9c3124e03344e283a504963b6604580ac93870e944e984431836024c06189c51de609fc16589c313aa10e42c385ad0b961b2c36686ab1db221dc20182450b3d3b6676c89cf08860e94049840d1e32112a78dc23b0b3d3c6622180c100ca02aa76cc443074a024c0618c1b138a03043a08743019e21dc027805f002202a41d8820500e927062c386148c270eac76c43a5874a274c4e085890c26249c041827b138608b40eb8297016616ac78bc2011e2b099c3128f138d8218b2788c3a705f20ed2782c5a9197938de1d383f508620ee2311c6cd0c45184e1d2861313aa3b9404680910e821d0c008469983ae38da309c3a513a627042c48613139e3bbc43b808104f6270c14c8ea50d323a8a777c443010e103406182df0899184e2d4843913a627042c4861310ee3bbc2e58f050d953bbe2218eee8c2710b44e985a90872110c4e08589010e030c13f86129e1f1b2c36686bd0b7d3c3628d89be9e17167c34cc6990c453c2666c86aa8ce71b3433983d2937f16442ca84748d17110477282b90c970fac2ec463f8c8218fa1d2c9c113a6271411785890d16249c21d80830192033443b89cf081a10f42258eb306ee0e8c1cc89c713a2272c1ff84af060e168c35586b30d9a1a94339864b07a60c741d383a505ee0ef44e6468b9382274c4e2822f0d1626fc4e74f078da61976352865c937f110c4e989c10b123acc4e383ff137e11ec22589cd07ba10341d380c110ee015c04089cb086e0c1c1e986731e0b1b343558ea2937f274c1ff844306ee) (ReplayFast.packedGroup 6 0xff46004ff19246032c4dd4fef929e3fb606588a09fd72d340eb8b7a8d971b2c2234f7988523de27f4c42f1ef13f9e17c83b69fcb19a42544fe3886210cc5f34fe187ea3de27efc9171802032c4d74fdd9fba032c52b89189fbb26c452bc5a914ae172a7edc8c30196259a7ecc5870b122d327ebc4d5088d3f562cf8fd389a6111a7e8c5870b12232a310c5870b122d4a0fbc3f508620ee43388c8b0c421b0c0fb81690b853f3e36185c29f7b0e5c22749799f7a10c47b68667191633643618ecf170e2c6c78289789f9b0b9c79246298c521b5a7e5c3f508623de27e4c6c31d9d187e337861e9f8f0a647524f7185f23dc27e2cc050e8230027e1cf2505b60f744e84eed96f23bb448b4fc185ce0b6c7248e7504be057c7074fbf8d7e3b3a7decb791ddb2d2c604862d053202040eb858d1dda1b427ddccab0b7d3ee6184839306753ede020824d01163af27dac30306653ece28b85dc8d971b2c3414f5987e63d627d8c60706c13ebe2d6829d0b953eb60f682669f570bd42134f758a2a0db27abc5150bb93ad62c3859e8387070c260c0f9029112ee25d84c108e938861598ed30bb12a1608f8e209503122c18046a58b1208b42d045f5895e0ffc2c3843906820c1c281835b0cb619747cd86d3083a1722001c0030bea1a9453fc40d14fb0ef41df848f1d663dd253dc6bd0b751a9654086a507e63eac53d46a5800617d4206844b06ee2a0453e842f0d4a29fc1c8839714f62a1417c84eb06ab0ed47ab83548d4b000c2fa840d08960ddc5408a7d1d6a0be43524eb5885e3ad47ab83b49f573acc2fa4743876a1d0c2cd4fa98b5619ea7cdc67f0c9219d42d1832100fa08947cd4fa78cf21ad27d2c0831e0a163433a86d083b7120c0ed8ea89f47099c319c6330d911da62b7857a8beb1da42fa80030ed710247744769800600f42fa800308121da43b58fa19f0202aa7cfc22d0b3d3e762d985de9f3700ac0574f9986120db27cbc08b015d3e56258823f0b493e4e33f86490d813e4601e80a88baf14542eb4f8f868219ea7c6c3db07d602aa793c3070d752a0e25a8f268beb17d453d8a83150210a41f88a7d1d770e1417c8ebb088d3e2e01d80a89f13163479c4f8785f239da27fc6490cfe13fa543c087018117d60018a830bea00f45434f858cba1a22781c087015d2a1e54083a108520fc45438003081e02a4055822507c20f941f48f03066a167c7c1c2f71dcd17d654085f515053e06044864a9eff336432b85a90a0617241e783608beb2a14001840f007a17d47bf8a869e33021c78c4f7f88520fc400184470d0e19fc05580a907c20f941f482251e06167a7bec2410b3d3dee32e86d30b9d327617c842f193a0eda7bcc9c907713dde04f859e9eeb0c041de4f738cd216ea7b8c64f06a93c1e21c80810b1a19e436a85c8899f0d6c78385c8800b133c0024f6f8d720d427b6c43100f20ee27b0c5a90b0e3d827b5c2c51ed316cc2ec46078cba181a77cc3fd00f23be27b3c5050b993d962d485c89ec70f442cf4f618a061722329c41f0b910f4e75a865307a53d162c385a90cea19e436886c30d6a3d127afc5a91ebb161c2e44ebf997a3c242534c9386462a2664983b493873cec1da4941937e175a1b4cebf06d20d12449c30906dd160e183835c89ff12bc4e1400394fa2504001837708f62a0421784ff11263d740e7847b15022a1c1fb8f011d66178453d858315113d764a0800314fa2a141c386a59d6629ea04ac0950d49160e2c185870b52199c75c8c8b19b21ab43618f458b92166c2dd85010956139c2b245838862160c1da494180060ddc27f889315063d140e78a7d070a0dec53d8a7f007e25040384f5b8b5216ea75dcebb07693d1654180030bea2a124a0c0571e89000e001894107462a141cf8a7b150e29f41cc8a7f112609042008341086613ac25785a50d5a193c1a84f5985f20edc1a68f578ca619b27aac6231d4925064498a830196250400187690ed63d4e0278f528d4f0d6c29d85f78bee1a9a7a9c0631ea331a40604f4f8b0e3ce62d485ca9e670f740604f2d8d8616fa774c3bd0d9b0efc2bec48f0601000e449800304822a1a001c89300062a1c2be8003112611ec3664ee78e860ed22c1c2f914f915f623d8a8107ee10c41dc8eb90d5a3acc2278a7b0b4a167c2578587150a178454444558b06116c2be400388aa224c54187690ed6032c00189408d9b01e4540445591262a0c1fe84ff00563ba45408ee712822a0c53e842b009e111c34186850cae32ac22a81cf00e2012402b86cd14fe29ec183834106b93ba6541889307fa3ba477cc429088e3aec1dc4ee9813a224a773c0cb1125000e0278f4b0022000c534c08d00e9115653e8a83085a2a1427d84eb1d16170453485ee800b001422a4ec38b5a172a755c4850601273e07c822081fb03f477346c18d82166a366c6850c9e101c2618f47066e29fc53e82f71d691b061e7831c8d770d041ad46b9883e1702358c5050542173a357c50306b51aa62d48ec28d4b023c008469786fa13ac1a6835b0cae1932349c4091d411a362168f328d03037c7554641881e3ce22dac58d139d10fe1c98ee885f710fc77c40f7822a16d206bc0d701ed0bbe17782fa86bb10dc1ae43b5874e0ed2223c435088d172e21c85ca817f10ec05f45cd887217322e4c4390b91174621c85d086c7))) (q (ReplayFast.packedGroup 6 0x32c38150299112032c49a50279faa1cea7e9c76103ae1d9270bc00504ad384e0eb8a769c2335ac6d881651af527ae0f780e51a9227ac27789e49bf73b542134dc59bf6389c0b181651b3a3bac7374dbd9fa6168a6b7c11b1a9d04fe09f80e89abf385c6c281691c89060e0c18d5f1c26058c6c04d5f82ca059c6b741839bde378c0b48d5e82df05bc0b881831b7905be708816f1b8940961168241114935fe1148d7e9a6f38ec6c181f11a6d408e2028f24a04301ac2b54ec38b0e3b0a80ec42b088d406e752901988be11c42bd501788ba11bc2bd501588560e242235011870a111a806c4ab03ed402e232846b0a4915a628a839b0ad13fae2198feaa00f107c1ad5005873211ea7f5c5a909d63d847efc6cf195616ea7eec57102a93f6e0f185750ae617627ecc57b091e0ef27e8c5a90b3e3c242e44fcb8a2e17742ed83db0b2a0ef41df848f1da5136626c8344996732cc04e8d248123187c04880c6937f26fc2ee405180a20042300c60102bd3c362ec8f0d0bb53f1e1c985150ad131a60278c689f83116c0f14f4b80ae3d2c0384d63807e0cea345c03f00e113762d686ca83ef0f741f48338808f05a46b140058d16001422a901c800b0b9c124824f03ee00140238ff90d1609ec22a82db1cea3f042c285891fa2177445c85d909ba16bc0f1815f201639227e0c429044a167c3568eb9076a08942cf86b509aa111c1278fbf044a3ec41a588d09e1700fc8034b7b8b123c2c2e1468b849e011c00281f704921a2c7fc822516f60ab415c8fc096f708947ec8fcb04fe10b47df8fc716f53f2e7ec827f044a295a7e3c2ab1fb93f1631686291f8d3f067ed8589085a3fe480a80cb11862354776c5891f7d1a2e0fb842d000a093c0238ff90492089413d868b203616247df901920291a2e13d8455000a07dc1738d4d044a3d0412782490c3e039c72481ef1fd636dc34581410b6233a47e0809d11a93a9630f8835809e0042002c0050492093c41d883d044a20d4752804f18d23bb2752c83b107a3f1241ac005049e011c7ef461f811a2742002c27b049e092422a901d044a232400282db11b623240eb80c5201a0a5402a88b483ef011c1278249044a07dc5a8891d180209ec1fb80791eda187c80241f7808e093c1248ff903ee20d441b8ea51f8a2d1c2c4822516ea407c5f14c6998d23b92752c047049207dc5a389ab04f627245ba41f79d4a01e4124804703ee09ec80b8b1683ef115403c822505ca34c47e585ab03ee29827e2cef51f8a024604880109d4b093c0238249118a09ec46b8ea5204221bc16d901113a2015404688b101ce0a5422a8e40a043235c46289c9816616ac4e4501185b60312806c9d11c8202340734ffb855603127e2c08d1de93f0e2798fb18b3e086c2e24ea5918a075c46b4e3f8b660f8c2ec4d198cae0dec642c34106bd2d2e0488c688d5f0e1c1a083070d5d2cf602a80c496370be46a149c983ae0a5c78a85c292f313ec74c49758732113a479c3f507fe23ca382c5e50e091c2615a8055018d1c16792858f87ba3b922c5c40b073e0cea1cec5ab09d617020fac40b073a1142023c24f1636011c0fa858f0b151a9617c863193920ed22e1c0831d49163e1fa8589044a10c47df458b87ea162413d82251d66167c3568eb908623db41da88cf05f223420facb1b008e16247e1827b049e0924759874108aa07d44ba88d516ee2d8421d8083080612bc35286ab0d6a33647828b7b0bca113c64283990cf20c1c5b941f588aa3f0c13d843d05ce0b6c2278f2507320f540fa81e308d215d42aac345084d07d60eb9011052e3902023c047044a093c7e18b1b04f62de42aa8c09049207d479283db135e0a5c0eb84450e823f145f382db0bb213ec2d784eb03c638fa2aac9af052e02cc0eb8ffb0b5a163478b447f9e26099a0fac5e51dd9011e1278b1b0492011a03bcfb1017d011e7e1827b044a115400283f7008e089413d8fc3000a01e46a640478bca25e2002c3a71ff61c2438288db10e6075c0598297087610c42d582670c5e18c4315861d0c4e155421186bd03ea07cc0fe8201017e170c03d80770b16163c023801b08fe001258dc2491a322d2c12788c907ee3f0c13d8b1b167a10c42d58f731ed934661738249049e3f0c68c82db08aa09ec58a8fc312ce40345a68f2507b6230c2018225204216bc2d881e31f8140862ec8fd9166e407e2198fbe9f870b9c7e14d1984f63462806c29f1ce90d5621782f906a93466127824908aa40341fa824f0492089468c88b91eda3ae43568eb30e822c3c58c84af0b49346621883f5203a093c124822505ce0b6c227844d1e4a22f41ed83771d9e3efc73a86bd0d860f3c7e8829b017a195c33f85dd114a34642d2850106ce145c25783611689407603c82e71a994036112895d10c216ac03c82e5201a34c27e4c4311f923db280dcfdb168d406606588d4a02f08947e54ea5852e3a9280ac9ab12ea404e2168fbea02325d40eb8e48a01f108c3634fc999163f22806c1f712793f2e2c48fcaa017097c7074b3d919225b40658b510e822d542758b3ca01313cc2e0500789860e8419b500583ea2dfa0a5cec10295400e01f83369ff30fec7fc500180b201c22d0c6730d5616827ffc6270da218b27feccdb088d3fee041808110e53fe61fa840312253fde21783b89feb10a41dc4ff3922e) (q (ReplayFast.packedGroup 6 0x10bc30a506b87ea3ec2834c40b0722112a833c4eb09e62532352c4330d493fa620180791fd10b5e1ff83870d861b1433f86a305ad19461ff843305f23e4c328834c85af13ac25785a505ae1502832c15f0351416621982f91d9e414e33483b4a0430e647f38ff387b2112a7f3c0590a3e0dca763ce8705ee1694763831c858f024c16389d08d170e843454f3387323ccc2254fd1885e3f9a7d2c46701ba037c236852103493dbe25884af1101052e261803f02963c2a7b6c5871fa10e76219839c993b0fcc64e46b18b1a1ac271fc2c51c7d3bd67fc8ff28b8b10a42e24cd38b52334a479c40311e53b4e1fb8f6c887f110421f45738ae611a423185250aea177a74bc0871de93a1e20283bc9c7316b414385da9bdf092c0458e389927140c80385cc8bb7161c2e545958b2a164476985110bb527ae1bf8753860e0d6a1b4c369084d1afe2c386bf09511a5e1a084330d2d1d2e178846f08ba416210ccf8b08ca002c3a981c7020611bc007827b05ba079c10c874a8ea71d4c237800f08ca002c176827b03ce1d2c04582af015a040c1ed821e8e971d4c178904d08de11742c089eb0e951d4e7c5845d01de11ac27e82f1209a11bc2c084c70ea61dfc410875901ca13cc6d8475388ba11bc2c082e908ba03bc23584fd08de003c64983a50ea613cc72c8e2f1b6209ec0f5816302be079c6f74c9388ba03bc11f81fe898f119422e84c9192e131a4f5c45d1f16325c23284c9015211ac27e81d120411d2e22e80ef08de003c0f3874b0fca3a5c3e2474b88ba03bc7b780a900563e2c7c8846f001e079c178904d1a6e27ac0eb87d90fa21f3c3a58e8708620e1c17c84b5192527ae235845d09fa1d8c4f58c751b613dbe237800f03ce1f843e18e9783ae34da743c3f107ea0fcc4248811138e417273ec3f11cbf10c4335c66b077135662198f6e98eb31d427584f30ef531d640f84ed0ed92156826881788de11742c0480d8d9e112665584a881770a7c7a7409b89f20bc4237845d087635642f2905d1d2e026c4158851103e203442a837906820c1c2c3843307fe16a426785090f3641842bc8839074e0be47d283b50f86199c15786730176397a04dc46508d63a5c290845d20ba131421d8e7d104220144128817095e161c1ff83810a060c1c7b08c751d0e1b4422486491f3619d4790809b0de939f6232846b0a42117426282f109d639f480b9063107a20244208827095e414a831c4050775414e2818e8e9cfb11bc22e83b30af239f274bc2f508d60bcc232839920a60dba73ec4eb08ba119426282f108d6148474b82f91cf639f425788590a0620ba74bc815100e140c74b506185e2417e237845d080a416282ec2f105e6119422e840b073e0ccc19a803f098d3566237846508ba408c2268579098a356482e8821100a12bc74a505d89d63a626acc45d08de15e4178881f101a20e465fc2f91d05275665f89d50236049c6ac505b85e211bc22e840920b315ec1dd50578b72109a82ac58709b9414e02c852306d940ae69b8d3d03d634826eec52306e913e6235845d09f1104620883ec997f33846ee810f1b5932b6215902a992f0e8482540f7992e32fc07b8d55023e32b2828c2f105e6103c19c47038e0621126f9ce1d1be605a46f24e1d82c6059c70e504588820eb417985972089413e827837b070a201a827c81706fe2012826c4090779412e17882f3007a103c19a50498736411a817c40f205d411e17a82f31ee932fe64b8cbf1aee043c6e0504581160fb2821c0cb0e1535fe0eb8d7ea0831fb417c87f29ee7209440a82f9108117161f884468b7b10c47b983b884cb0b0c7b4426384ca108413144e18b7a105c2e2419f89c2067a81fc2a3053e2952289c48b0605143e289850f08e9304e04f80a1182540f6065887e87cb0f941eb80aaa07711840ae5039819e216a81bc0cf10b939c610682d0988f1284080413b827639c2622c46109f112962528104803b007c00e81a69863260c17c897c985f30bc6268c31021a3112617d037185e047462350378226042c61a4e718942318600f8104983312940804c17804203fa285c3570a15305610a8c15183231340868123182d305610a8109186230d40898129185e318460a4c198212042c08e811f188e318460c4c17821208546228c61182d38ce00f81029c1b007c07f4c61803e12840814c4f894a040a61cc9d713be0a7c4944215842a318462681211869085610a8c4f024a30c210ac11d025630e20bac1751c4a37a40c58e3283ff364472a81211c3d05fe135821503c505d60bf8e7102ea37e20bfc17102fe38320fec1ff07a207f20cfc19f02b940d615a8b3ca06714242e65031860e0dfc1ae4e4f819603344724e39881a02b26c0ce3903e207b46c04e399b1a07bc71c4d479a8e36940f88e4ea05f00f432080ab097a0fa4181833486ab0fcc1aa4ff187f20dfc2234fa187f23c8e21684469bdb024c15880c687871b4c36a865d09aa0d6c1e184469bc7140c357858d1ef536e620483bd077e123c180803d1f4135be25884af142932a67f88c0c993303c41508dca8d131a2448e822b16a11a261168241118905de351868882df037c06e80e102de37b46dc81771bc5325e64c8121022e04b464b4c999932049c0888ca8993335bc64c4ecb874a3c8c7658abaa05b0184036836ea0570fec1c48fd48e07) (ReplayFast.packedGroup 6 0x246486b90dca1b70acc2f185970bba0bb428685150492057c0748db71d1a38d4707837b02c62262460d0db0c2604e413d82fd019622e41fd842b1d9e15ec3b486bd0d8e15b466c84d5203a0dec46085d70176232a2ebc5e30bad436e1fd842b086a09ec06588c321b622e286ececf11b938862c9847108c6178c71050db9d9e435e05985ab074e1af4363867b09aa19bc80e83470769419e2f183249f5f18447d75065974e24fa319ceb102a218ca82ac62b04d13ac62d59008855b11042f182ad0b663ac4213850d0a2a0d12319c63304d13dde7bb83b8977b12f42b3834309f92e9e2798f5a876f01241db484389e6224a3fcc2ad1ed1108e21187f9174e2ed41fd842b13a6021c5de84470d0e19fc4218b250b124234116908b21ad210e15e8842977b0e1423b8b90974f2e9c2c480871dca3a5c4e9827f177a2df4606822d1f8a0f1c52b4bbd810e3b942f483fb08ee1dac22a9064974f021c7728e971836274c13f8b4f16322d5c21583fb0b0e16b4365838508ee2cca421d05516b51fe62118843176a0fec21588e90ff61fe45d38b250b1208d4752827f1f7e295c5ad82c517792e9e2118843176a024c215887713a203045ad805720aa0dec5d3505587f609fc165905517792fee2c38b569087306c833891b169e100c11a8843108a3a9415c843317f5436602b80c0a0cf306c85f83fb20ce306c3e087c31e823a9415c8b56a19b0ae4864c0570189419e2c4859f0d5a32ac8644743972216243a14423a0ce108c5da83fb0856433459290d517223aec86bc76b175d43567db8ef6a19b108c5da90cd07f610ac5c88385088e4346343867f15114336833840f0b12108c5da83fb08561fec3fc822d0b3e1ad426a901d06ee00f46dc802f175d419e2118bb5130e032c4744bff8d762e9a211c43308462ffc4d983fb20ce32a44b5824b0116249c4d68ebb0cbe264a833c3fb0e6e1cd435a84d5203a0e1483d8992995316241fd8f9e97ff10cc654824b0116249c8668bff07ea197c5ea82f9076a322c3618ecf20cd43361fd8ca90496249c045843b086609ec86486bd0d8e1354337901d070a197c5b28bcf016616ac1d383b5068e19ea832c43309f63a642798c75155e1de483d9064995332a45a789c920cf09ec5be4ca987f6432436384d5203a0dec1bb86c30cfe19bc6548f3ba09a10241df905b091e15ec2388db899530fec2198a89169232a45a283b5081e00f41848f3aa0cb3aec5494ca996923aec5994a898b123e7a1a4ccab1d7210cc1fa83b506922a22211c42310e226cc654896b048241947a089baa0cb21c420187370e6a165c86486c709aa19bc80e8ed3070a0dec4d68993134e3f9e1d584071e7b025479e4491892215ea654c871046a1624201843320ce3ec2211c4331952246c201824108462fee35f8c0c8847246c7f38b4f0482100c21d843304f643245be8ab50d7a1b1c05985ab1f7e18ac1e5842317f643345814bfb86822fec2cb82b30a3e071c02c85df0b6241927f3c241080610cc2c48fc3156932a60658fe721a232a2869ccab1d9d434613d90c911b2433e35e829f19b23d3a7f3c3fb04f6432446c889f0d7a1b1c05985ab0c56135480e8377070a0dec47b890d06123f9c45990cd85364302865c4f31d31432613d85bb14ea431e27984e08b7710cc7674349869216ea862c493078141ee01e840f20f6192a5bdc22d16f5430e20483be86170c2c24250c182a209a285fc241045a231a26ec29f09b942f685b863b8436167229fc1b70506141c16c853f0d4618ea85dc8f1115613ac02585f693970b644e584e08bef141c64285f70a7932162838c84a17306fc0de83a4a16f13ac2704743a0f21d0c11684af16491d0e1ff842f05f21d0a85ac587086616a427590b38b3642c610d85baa15f0e5c28c90ad88960f641b950ab9d3a057a854c2f3075a0fb2853c3b10aa93b9e1fa8ee6988b120462250a5980603344d84f8187ba3e02851ca57180542861ed83eb0b2e3a8284fcecf16c542761ea83e101553846708909ba13605a40b18e08a13738bc0b38de8a133116423084c8a12f021403a509587aa0f840564f3f87b63cfa849c08900513bde207803d1dee3e42848c1cb07364002847ca151472161c83c4ca387b2328a4e2c30b0051131e01e84c720a1121619d8335090a0c0a132c2c304ca27147ce508d881e02ac056804104a5422e1fa859e88ff11fc3674a89874e10bc33b49c387fe10cc17c8a89063900be1fa859f0d5a02ac75c83e9138500060178001006116762ce83c50b4932761c384af193942262c384330c29421e66c8e38a10310bc1fa9080a10b1624117906aa0fb10ec5b280b320f9420e59789c916c1420625782f91dcf3b9c2d24fa981663ea283ec42f074e2f2c2d5907d1d9d41fe045803b049a02ba806c3f5076a169417b900c939f0b242cb808b049a273a38ec71b0e3a004283ec341201d41ee044803901551b36366904ca0f30ffc3525077881a41d6035844aa0db0a1c83642c185822742191c387064541ce2c382930c2941c6149906c912710cc1fd84470d0a32ac3278d58876f0e54449432d870a219c1bb838906f621c443580590a320cb2191c42f05f2100c77e84af0d5a1acc75c8ec5076e0274191506f868213ac257865085af13ac16b84e08d4f13ac257838706820c1c353506d8b0e)))) (q (q (ReplayFast.packedGroup 6 0x2d0e2d589a314f52c5e7ef8f4e95ab0f5c21344918ae2124253ec48909160f0252bcd3b013a332a362c6c511af101453e46c5944e13ec13d82d3016a029427586c51a9613ac52b8e5b05ca0b6c7188e6f017a345c02f8ce7013a227446b81bb1392221c12488c494af07c474c8edf1b651b1617386c50c2604e417e857b0ae21da40778a270bd2110416980b5014a13ac27d827b07560ba416f8dfb14ae22746c081831a7607ac68f46c584f60b9c29d46a39d9e12bc31d453b944e17a416980b5014a13ac27d8433162e23d4497889d11ae0ffc25783870d861b144e4867f0d4623147ca853b0a820acc4438501035a06cc56a88b0962f13ac16f8a578482295a56ac5970bbe16c407c815f0349295e69d8e4b013a02f4665805f1a09289e16980b50a5a1d0405249a388763ea2488c433087602cc2d590cf0cf60d044884529934614a24d4c3f507fe2f324d1cf3b08aa162421989a3044a0b9c16d8e75052e29cc5ba84f320d5268e22a8f8b01d2268c2f1822d1cb9268e22a89c9045a268c5ba82a3117b0fd409645299e76115429482ad886610ec58b88bd168e02cc2d58ecf074e0fd435e86c70cf619bc15683b505f22cc2294c1d10866092c0458f8b015a0fbc074852913461afc460823f13ed268e55c8a3901ca08fc6c8497b86820dec28483c30b9d25ce65590c692e316241168fbe92df136c0ad496586f640724aec2a3045a04b21a1c5e306852506858859e925f3b3c8638890921707442f182ec918310cc86748bd962e433c5a944bd897a0a7c1528ad4897b2e0414d8b06825b161c52b40a5814a04b425e886f04f625dc11a84030b12407a25ec12d014a09ec25e437187360dc2430c613218915a622a8e5c868714541a144bd897a272446b44bd846a100c2c4843313923f0c539412d814a108c25e896910de04b413d8976825b090420184331d9e3efc35f86bd0d8e16141e789b70cae19bc15985e31da617744d585010a2a04b44d2899106f21aea25ec0a5097a2314219843b084615a448f82b30bc6165c83385dd0bb23ecc46b85150b4e22c40598ecf12160a6c35e834118de19ea2b4c433219e09ec46b44bd814a108c201843b086615a40e8827b0a52090435f8b81016616ac7678fbf0d7a0f2c33d833f06822ff41cd84bd0b27146402c8370897b02cc583829b097900561d584070c2604e42c980148a5309ec219843b0566178c2cb85dd0bb20bb47d985150a52169c112824901d2218409685bf0d7a1b0c33f859f0b3a0f2c43580b30cf60d0451384b5179121ae5b184b513ed218622a8e751c6a36dc707817102c629323fccfd9077d04b6203861302720bf43a5812c8ad310cc201843b0482074453084f30d7e3ec42708b530b0a0f2c35e86c30bc619fc3fc859d162e12ac05985ab0cf60d042b48b428c6712d421782f91dcd12f62d58433157218cc58342ad867e0d0421f8b42814b108c0528589097a0ab411683fb08563f0c42e42ad855a08d42c483fb08563efc25386b509aa40741c2827b12e10ab61d081d104f60ab225ec0a50846032c25e858907f610ac430901d070a22541168fc290c316241fd86870cfe3e7a25ec3a103a216241fd842b21a240741bd8a890d56336478289c9045a12f47e188a2897b218413d88d2868710fc7e38425068612f44a042ad87f610ac25386ab0d5a1ad466c8cab09aa40741bd82ad10c221ac316906490d725ec758895090c3178c28a843f177a3f1a156c9731d62251a052c3fb0856108c0528861055a219c1c284470d0a32ac13d885d1d62218a156c861084602941fd842b055a09ec0e8886b117a0e14223868519563b3c832897a917b265c12086be90d70fec21582b30bc6165c7d985d905da169c2d8824902be21ac1c2844711733eec342486b92e225544a1892f02a206bc6f542ad87f610ac4b08241070a19c422389670d0a1a1c1d58cab0cfe3b3c2cf895d0b0e0ab44b7486188460294065886107f610ac0e8827b10d60e1422386850c9e32ac6ac8ecf09e62242435c3fb08561bcc4678ecf219e1b1c47d84d50bc621ac80e812d06ee120c79a486b8566178c2cb90671cea3ecc467829b115521861fd842b117a0e142238685195609ec76788b88ce30fec2ebc42b1d750cb62f18fca814b230405288610bae21d42c3842b0ce20cb442f827b09523ebc431467187f6111c22486848baf0fec21582b30bc6165c83385dd10c614547678fd710d5029646085d7014a0eac203861302720bc417e812d04f60fec215857b0b26090435f842b12f626a42fccfd71d9d04b6710857a814b0e840e883fb085611544b28241014a1afc4d840a584823fa403c8ed307a2161c69e8d310ce23ae412485f90d5a24e4052812d0b39259622a82b30bc6165c2ee85151d1a35341bd80791345235633f8eb48baf090446a8613027209ec17e895d07f610ac7df8ecf0ed216142c386c712de13542eb901d06f6259246ac2411c2e259c03c84551a79230646080cb11aa0eac2038613027209ec17882fd07f610ac21a857b1c42164c86b85870b52433c469834106f6111c3658683017a02e432b867b07920d7286bc42b21ba24447ebc6c706f63f5a2c9c59308e23cf246ac27b074207441fd842b08aa436c86b90cf11aa12a435f86c7047e19bc43e83b505ee3c2a867d0cf1d9d435e215843511ba) (q (ReplayFast.packedGroup 6 0x13c61da866d1d723b1435686c089d312c42ce44ad89ca0d1206cceb301b10ea61be84eb068210cc2a08ece85af19fc7b140d983662ffc5d380d909d615f416b83a911e20df427d8895037a42ec22a823b1c5e42f40e28f6e875323cc2758433095e0e1c1d482f90ca23e4c20f8f2c875313ac2198f7112110b5e06c8ba703662ffc4ba85eb20420b5c455828f112a08ec75540d9974e10cc0d98bff11ee0ffc5de89151d6211ec1bb8399121a0c1c06c88d9113e13cc11d90c71f621af42c285890cae231c35d82bf0a023e7206cc34107fe1c0437f8faf09e613a427885ab050a02cc183834107fe10cc21d8ecf0d7a1b0c315865713463a1c33f826906ba0f2c1d480d90b36185c25685f29f5f16ac21985c10d7a268c1e5823b1f7d2ef61ff843305f20ed464586c3218e227a5d3c1b317fe2ef45a98ba709e6226c83888a2977b3ebc7584ba788662e9c14988d2974f23cc2198bbd1232414c27041b397fe10cc75988df174e23a427584af1f7a06cc454902111c63dc685b8c8586820e1c2a0c6c70caa0d420d9cbff1d66237c5d388e9070e12bc2758433000606cc2a0869d0d3e195c64288e3073211ec7b888e49f7b3acc46f83ff11da161c2d490b2974f2ffc75988df07fe10cc5a988ed1d62239417c83b519161b0c5d3800297ff03245ff4faf8bc2408a5ffceb304823ebc5ff827d000613bc2d98403086642dc7d886bd0d8e1b0c2c283cf0b12195c337867f1da616942578b8d163e11ec15f83770732177c5c585010d752ffe759827d17fe3eba7dac5e106492ffe2d9800308062d4c21984f30482431c7d886bd0d8e16141e785890cae19bc5928ed3057e2ebc2ef847b0a020ddc1cc8bfe9f5f000c758824108062a0433490c687230e44184840b1f693ea60a2825a9f47165c16485de9f3f01648574f7f8bc23eca79ec4af21793cd62f08fbc950310cc35f8bb31e222e520d0c1a115020eea75ac0790cd53ac6811847b1ac70e8c2f54b5d8b5216ac5ae4b538bc23c0256fc589045e167a48fc4810989246e2198eb091eb0a4c1458b52916322c40db81bd149922c658181b115691a26149828f160d0d8e1b18adf118a00c4473828b0b121a246ee84332112247c44e90c709e63aac3618fb1139622c433f83ef07fe06e40de82650b3a23d4443891b07ce12ac1d08d629d5713cc725c1b113952b7e1b1868901922b7a591c28f05162b2256fc40300622c8c2c4859f0d5a32ac286d0c700050d8e6ee803106c6239c2199073123e110415f8597064a16cc7ce82650be2143428a854511620a3c75a84551cda13cc44e436381920d8a488c59704c90d8e0188e4b080637741b184230be210cc275832512222ee21b1c0311c963774201803106c604b45dc8441057e165c2d98f9d04ca143428a8adf174a012c75a84551a1231b41b44363806209fc75585971f3a0994280850d0a2a2b7c5d2834100963cd45d68fe91da60f3c333865706c53cd62d984411d6b0eac2aa4eab8866100c35f8bb89d5303e40e281a2990b0df40258c848c0f0df402580bf0c0e3212743c3410cae19ec1e486ba86e314541b84e6f9b6e35340f78e489cb7101c09c861305fa1d2c0bd857b0ed211c42b684070756109c79e83449c9708ec12088e69bbb00c413e45299f463b3a018c0311bba14a2710c4eb1d2137ee0fb80aa9bbb30746c0c2e7081a41d40544d6f88ca11bc2cc90a89ab311bc23582f520ad34ee22e8465098934d6206907e9a271194179846b05ea37725b0cb6111822f4a4bcc45512f1341e0458220993b10ec05985ab06912d1e5ba89c9168d14a664e84551a0e0b4c2948d129a2f0be417f8e829a27108c4bcc4eb12f1341e1738c9d08aa00c41698529084613ec2758f911f1635bc2658e908a5300c413d8528993b3cec0184c5da0b636e2621cc43185a07bc62e4b17813e028464e43318662132a53ec39520010ca620283be8603116422d85b881ff0f043098a7d0601009607f8101004a114a0edc32903b6418a55ec0bd06b90cae19583008afb10141df857d1d0d289e73480bd1a2512ee0a684bb144d295e29d8a56944f05340a384a11d5128462588a1286530ca475549419d660e6450848cb9c9a02f468346c5848208b4465456f8cfe1692249c4f3155d05ee22c817a860715bc2dc84590ed100c636280310606124c55e49118b0e16a44a048d38b522c5a249c4eb04f6289c27d849305ce3a62249c4eb0926179474c449389d6396474c84e118f6352416f86bd1a0a39b405e81f11b62124c2059069089624441bb88dd1efe234a249c4eb11e6124c73f8bbd118242d425788ce977b246417c88fa957b0c0c01886c5157a289c0028fcd05ce13ec2058e99099613cc7658e94957b0c0c018827b144e13ec55e85e51d32353472e84f3013e227a55ec4fb08662ef455e8d059a92325604f8e5898df16242c389ee97f716245fd4bfd8b5616a44fe49139ca236340938cca8a77027c0508c948063289c36282d3016a0294275845509f63a64173803086071b1422a407b891e0c0a018c2d3016a029427586c5144e13ec01884551d3100c613d8a270d8a0b4c05a80a509d6115427d853b1cb23524188809f01a6244c305807b047e17ec4438031007e33925c2c5ab0b522e125dec8d9219e248a55ec4f3157a230453a4b819b0234ec68f81eb1a69) (ReplayFast.packedGroup 6 0x11542498eb30476032406a80670bc23072033c0c9047603540338ad115e22bd457285ab086212bc31d85be80cf103416489cf0996019c73481858e022f1425a8a2080cf0a1416a8b6d16be12bc2258a2700ce38aa06ac597115a23fc47788d105923dfc21886a31205008e22a85970192110424985b3057e3ed42ef81d3051e39347598c6d02da0b4c274840d0116093406a83ed0446375c01182711a1206146fc44e985a6240c477825b036e12bc71281451cd1074e22a84931d6603242748fb5057e074c7268c6d0a3622b4572824d095e132c734451b857e165c2d985df0882146c28f855483a7032427482bf0b2e16cc2ef8fb505a60b542b7840d0dfe2b9483f84af0996074c71546ff939e132c37f8701896212bc50746ff944e0664715456f8a0222b4477851f095e1bfc47e44e9857e165c2d985df1f6a07e42208af51206273c7598a21099615bc25a8a2718f20da2195c23b0192124c81185e106561c0427486c309c213b43b5889690d70a3c0db82d889d313a43b588ee8657101419589028e030e7c23d4141828203a237fc59d07020c1c35586ad0cae32ac1ad86cd883e10542df46c1885a1a861fd8fd48a9b0c942a685f08adf2f145728b2b09e3145c7d144ef828a132a16bc3c705ad13a625783ff0add124e0668492899b0e1c27840d98a2a1812018c0d9000229fc018432ba09a112c1df848f06560bc420686ff01550ea611f84e8806300c424983a901b20004206844b08660e7c1cc83a3171a2e8c5d7800309d6321486344938476000406c840d0d421b3435084cd0752124c36081bd09de42f425789cb05162cba360cf3d151d124e35084cd0d820ea45a48bcf086616241ff84931f611bfe2bd84711f01133611d800101b2103483f800101b2103422583990d4203640008c1d081a112c26680310d8217ac3b583a906ee1bfc38090bd0e8712bc508470188aa2ddc5178bf7179e16ec25a843306821af463b89a28dff165c15f8f9d0a021bfc85c84eb0a7a1a7c65590b68dff13ec22a8a2f179e124c25a8e908d83036400086a5881a19461d1844a8c6708fc4ff43a987520364000840d089630740188d628c2f0be431043a98752000406c8c1d0bc2103422583770062185c319865109e20e7c1168b1e8c67089476c46178062000406c8c1d07521784217840d08960ddc30b839f0c6613c458f84eb0d13162483546338e862c9230bc0310766000406c8c1d075211542f0840d08960ddc1cf907f099a185c27889ff096213ec7104617972218cc50443a984760ecc00080d9183a1154206844b06ee1a941d485e10d420e641fa84eb0c2e13c4217908509f629644f18b2d037a38bc34481c50a0e2b0a352c23b00020364206844b183a17841d4839f085e0fd43608589210a1a942798a928d832ccc53182f9218e19a431043a980020364045840d075219b611280ac87530364000840d08960ddc33684f109d60fd430b86a10d8241fc06c8001081a112c4f883a912811b0633680d900020ecc22a8597081a112c21e85b3057e3e7428086c1049a31941b488ca8d830ddc27583f50c2e13c434489408c2f06fc25886168cdb08ec35080d9000230742f083f5081a112c33686c10c66416483f89f88d830e6483e466d8b2e022c60e85e107ea10342258377057e3e7428086c10c660be43528621079e199c33686571d8a1aec18f802b015e09341cc8a288d830ddc1cc8bcb152613cc34446a19d660002344c42f20d613841e786bd0cae1aea278c42f05f212bc2784651845a2c92310c3f5085e0ed230bc6a10b4915362f6854d0c0b165c2fdc2bf1f3915060da8e248a1b110472d44f187fe13c20fbc6230a81000600081f70a190dc62c48fb0855b0c9415f824d0be239340e782d51c3d07de11d80d900624284156840f007a3e4479d8ef721aa130c75084550be209f41328b23116217ec3028e3507ea10bc2c481450b3e3e0c0fb42ad80620364850823b0ed626a415682650bf6185c2f9862115d60dc45484621885e0be41da8ee7191612d436190c70749185e11d8b230c0a162483c8aeb1d562a42302ca611d562b222fdcaff155a0dc61478eaa855b26a411d85fb085e0dc45b1908120f20be45be85891dce0ab42f9886a86e310bc1d3823b087602cc14289c90c2e17cc82c909f142a16ac7df8c9d0d7a19ec1e886050d5a0cfc1a080bf1f2a2f24024837117a9185e82c8b308bf726a411d8bcd168e2dd42f985bb145a1b0c25a856e8a1b00c406c87f70fea41ec2198b8f07fe1dac5d682f9076a322c361850c89873bdc26186408be709347c54001800203642f986170bf63cec11d843320e6303460184eb217a0fd42588fb114723edc3104617800200c42f680d908463cec4bc460b88664022000c0310bda036405a85f3000208ec2fd803d07423cec20784550d12185c217802f21aa18822fdcbd705264222000c5f3006217b406c80970fea1fdc5dc8b8f0866161c207803d074236e45d68455005e33a411f80d3000217ec30545f3806217b406c831107fe17cc11d865111ea188483c876b2145194611d83ff06221dac22a8e5d049a1b043288c028d830c4421782f9211e12d477346898d120b540e58e348ca310cc35f4617a11242922f9c311006217b406c876b175a115468b45418d56422a1b1c33f0ced036601880d906c5))) (q (q (ReplayFast.packedGroup 6 0x10b41fd82250496093c02989c91d9e433c7df89e70d7a1b0c5a683cb134619fc19f83411f2a14cc5a04053849e131c1258225007a103c3eb8b150b1232b4350842306f6074478f8b7300a6192a052c3cd085a005437f83b308aa068405281db071618cc5888f8b0c7518ce1d3842d07f610ec319438b874e10b41fd808b07163b3c86786bd0d8e1b0c4d184d50cfe3e2c056833f088e3fc477d818507b20ddc5108a251eea286a1c5c42d07f60e2c22386870cfe3e2c0c289f287170e2c5b68843047e3e2c4f948439cba178c7a08b7083b72d7c4218ecf219e1b0c5e3861d05663e2c10e8a8b141e0754072823f03e5029621682250496093c421863b1622076c052463b93923b3c31d89e483b70e9c21683fb08762c444f98589010612d40ed484396be272459541a1885a0fec75d8621108629ac7c581a113e1210e1258843161d18861d3842d07f61882421c9c915121ab465590c714d51bfe1e6842d002a1bfc421876b17822da44e48ecf219e2cdc3638be909aa0acc77d890b17c9210e1258f3b0ea72cdc4e48b688dff0f3421683fb002a1bfc3b58753088e1a146558ecf218e29c23a9c023070a0e248418b6108461c06159890a8dff10b41fd822504963cec8418385088e1a84342858919563b3c58a46a3874240ba2c2c6d10cfe166a261c37f17b9061611f8184879b005401180031e7611542c283cd098617c45ce84fb0bf713b474c4585804600541fd827d0d460e9c79d842d087616145c485fb164218ce2c4822d01062a2435086310d560c4c33945fb885a17cc500823f096a3d042ce8ba10d6a16cc8508325057e13542f885df1fe214545cb4585800610b41fd90c71d76210c27986c70d860e241bd866f0cfe108c5c58a89163e17cc3198fb11502161428a85fa8d473cec22a8003085a2e6486383cd0d461b1a31dc4b5047e18ea310cecf193a1af43638685134619bc22383470c411a8e26a901117190f3626180030be213ec86540a58b121a8200ac0a504f6008c00a832d80022e6a00ac0a504f6032c01186f1085a0fec00188e1218e1b1c36184d50cde19fc2238389070a0dec21188df11c62a2445d801508aa239431082f71e16096c43f81a1847e03940748d90814b0cb40d080a5120106861e6832d014a0682286c4d51fe1068621683fb11a23b3c86781a10d8e1b0c48384d50cde19fc1598597088e1a8c47786ff0a1a115447f83b505ee225c380890309f63e541c184ed1cda220c47e829b007e29f445647018bc63c2c7d98e35110606bc45646ff83a207344818f9511051a8e77d8ff1120623f42f18f56865b0cb406580a508061a8a35bc4af0b391a8e5b58fc917c50cb606583cd014a0904201832c8cdb0a7c096432d96d6272459c8a9d065a2fac27684e10d8619fc2ce859f095e161c5e1850d17dd0cb654e8b6b13922ce40e8832d025a2fbc15985970bc63ecc73a8dc502f6056a196c81d103609fc14d829f15e60cb45f743cd814a008c1e688e0884b10c475a43cd804602940658b9a814b0f346ee83fb0866008c05a80a50712111c3428cab019624ba1e6cddd07f610cc01183cd0cda23344b888ba879b37741fd8433004619b446680b311823b3c47686bd0d8e165c30184d5088e0e241c2837b0846237c4718309087e145419f84250bbe0bec4d1827f00920f3405f466d81963772333c37b11c515be0a8829b20aa199a2a0c55f0be114ce21f842289d30ffc541449389e613ac531432b89da1382156c3791e4d074e07c8597059208820c2c4b50b39008e0c282ad0926033401181d307ea3cec5f14023819a008c156849317dd0616156818483a708ec0e942ad85a6008c156840d183a358c22542ad85a6008c758823b09263acc47980c9120e074e149812c81ab0354336859c81ab0ffc3598ec51e4200ac055402381aa008c066849303a62ce44e48b6a83a7074c06a802304760324066849305a62ce44808be30b120a2c84586b7214218fc1328a9d05b206c457941d381aa032406684931036317448040d5804608ec16980d50bc2408c22a8e5d183a095206ac023092603540e9840d08960ddc11d8eb307320ab41958589051613a477e86ab0d5a1adc32b8cab0c7e1b3427082d909da14cc3a98a9889d32f04545843109da4212195cb2b14b612bc276859d04361382156c43b16762f145ef8be50b12020c1ff8307074e3e9c84541d394fe0356011823b092603540e941a1834222fa0e9c0c903a5076e31883130b41074e45f890311fe16241fa84311f6213b444b40d585a6095411d80c9092603520d0c9c911a10356202847b12063acc0d088ef112e12bc27681db1ca1008e11d80cd0926008c06a81d30656115415684e88a373b242ce44e984760b4c5b58be30b5610c42df86c30cfe43542f9859d178612d450f42ad8b2e0afc1928f9d0a9e165c1698265057e2bcc156828f0a82287a195c1d30046124c19543a9807a0cda195c0cd103631720e9c023030b0324066849312010356011849305a617c419282d30be208ec06480cd10362dac4808beb18ba11545f18e5d086209347678a1f0d8619fc1d4406788623b3a011c23b09260cac011806716a63acc11d80c901aa10340e9886b0c7219fc2ce907f0309074e5b68be520fe10c40c2863b1d9d035611d88ff11a2240c21889cd10d5019e11d832b0046) (ReplayFast.packedGroup 6 0x14a62d585288eaf16ac0eb85288b7b10342254531857a274a01cc08900723af2267ccab1eb50f2e04989d0871b0dec80e89090d050d362d9827c865f0d2c18b82ee84c7103422840b98a620d5c1c640b7865e132a03bca0f111601dc50580c9126e1d643ab8f5304c628dc507888b00ee282c7598a17019224dc3358a2b14460de41a0830708f6112c51883dd085e030402484cf06b901de1318a37144601dc4f680b9016e24da05cc74114763acc50b866b0e0a40d45158a3f13ba0a846f140b784c628dc3a08a3b09d601dc4f68eb3142e0e1c1a68a31200a25045158a3f0546378a03bc263146e3acc50b874114760e1c60d893709d60d345189005128228ac51f85a90a061abc1e5865d016e02e43698076869b283c445840100f20d3420f85bc84c710b4507888b019624dc0678a0b206a277460d89ed04f60e944fd85ab03ae0a540a882630c561af48048a22941f285451b8a0f14620fc421687590eae288c75d907b142d279621689a3a1a61a12460c9e50d8e3b3a3ebc057150d193666c86570a06230405e87d6869b0be421883a7069a193413d89a313f52856206844b183a3acc1cc83a31446285c5158a3b060e283c51882f90d2e140c83b8a3f015602a42f28ef294230e8c2f384508cef13ac0db85f6899f19641a7c64f069d0f2e281830708720d0435784cf0cb20f2c2198676941f1d643ab8db89413022c20480c100be02aa500c2db04a927fe4ff81f103de38f24ffcd3f03d634e2087c10f023e370a310c37d0c4127e61a083a7201d08ce2c4823311ed27ce3ee87bf1092272439949f187f636f24e6c2e51399279626a85c4939f021c77249cd9c4e376408b810b1cd63b6c6ce49a98ae2078a1a7c2f9069d25ee271815e92f3110c351497181ca35fa460c65719b223024a0c5e5204524ee125892681af274c16d86088037006c0bc80d6925f35c46c581171aa1247e173825a92170b4c11d8b26921310dc2158f8e91eb353472e81f11b6d232e1d583af0b0123061b0835f079e194a335c0571e65173e1f480c0883b092c32f4323948e0e8c335407f949e23045298587148e3acc52285cf111a01fc524839908f60c8c525407f87fe0e1c2c38439060e1074310807d00fe09fc4e8893a8b9f3acc522840d0b9e112c1cc8a489183293c4658a4b2046179446048cb948e1334465466b8cd6294c2f0844e8cd711ec525866b0e82000a335c3f5004641b449d8a4310ee23d452046158cd60f1430a44e589ca057247bc3fb20251086116842091eb2b7c466cf0919a5230652388c114821624001822f09d610cc6568a4d1f620ffc465ceb3148923060018023127622ee43b827c9087133c20d88429127385c12a467587e219d243fc3fb135121ae1f98fd090870ffc7cd45f588723d122e7c37d0be913fe1f984fe88430fd47bc40778b9a173c21083d1079e01da3ebc5cf079e324a2dac2310b691f4e1fd8ff48ea7090411688ba8dff10b476746a3875a3eaa34ac42d09511a2e28a85f08b8315fc2e0467588520ed207dc0fb21250cce20383328c87190c34a46738b2e0acc2ee44d3861203520c2c5c509a6061231dcf851fe118ce66b8da3021e376a318c4b5047e168a310c5031ef61aea2e5cead017d170e215897a8b4b03946c94323962e0c8a20ec3870d5e140c1a083070cb6133c20e86748b2b16542ec4533848208fc43f4485845e091446243cd8062225a1cfc031143d0e2e2c38f2886b3038406e822283ef16240fb85c286930fd45bd432d806223ba0dfc1bf0962146a0d9c1cf0d15035602c851905f500060d98023087600041a4832d11c22e6420683a707ea3acc5c486a5173a12bc06a8b21010616242cd86ab0ce60c1c5cb8399089503565ce84af081a022c225840d06ee0e6406a8b96869300040d98023065a29fc470432d80021114018402180420412182cc45123d06ce01180cb03660c140008eb300622e24257832d0716100c1a486ad048216921a4ceb91da50cb6000847b07320e7c1bb8023019606cc182840300622e245cb84af060e0904763430580622e720edc403046a16242d041b38196000401181b316a6076c2d48ebf065906ce01180cb00020e8c23d838b080601fc21d81b31f6a076c2d48587079a3d3c2e480b91efa140421883a70d561ab4339867b06920c1419f835906da2e5a1e6c43108060f320d9c023019600041d1847b071610c42018097036616ac5a981db0b0e0a7c2e583cd8d9e1b4475c867f1eed0e2e0188b98865b00c459041db97fe2e820d9c1b316b102961528ada805f165c15f85111f39005606588e0800300bc0008015014a206c40e907a814b02940178001002a2f0c0ed876b17c606842188ecf0d8619fc7c58185143d076e052802f000200541258b391392068613d8b6a814b008c017832c80a71f341bf87d2805f00bc13d83cc805f0f3400a8023014a00f479d8053005e3e44207842d044a092c0d0858916223b3c36386c30cde19fc80680aa8343103c21683fb0c621a8417b8377195d00be029803d081e10b431081a106ee00bc32f83e90909068644984eb0d46108a017c24f098e092c112803d081e0ddc1c4837b005e108c2c4858703a21e9458983431639014e0d0824b00a61d4a0d0c03d081e10b41fd865f07d2022c2428377088e1a143438cab0cfe3b3c5448b1480a7)) (q (ReplayFast.packedGroup 6 0x1b8411880db01ba08cc3b2826705d2163a119c2e30eba0e940fd86e10462037c06e80e104f208cc2d982e719321e022c7c267052a0b9c4e042e381be037402a82b5038e068a133c0f1052a374c16d8dd884670e940fd86e1046203747a18e3f05560f8c3ae878119320b9406e83a51e863dac155875d0f020bb415089cc83f711dc1d28e97010e1c24119822901e218242c482e303f2110c1338a6b0fae13a41ff8a6f0d561ad421b83070c4618940fd812d14f2178c15c858f13b907ee3b281f904fe2c440fd809114f219e42f18c488c4b1d940fc81fd04fe2c4430f809114f2039c2f18dc884cf03c42d5829503ae099c0fe90d30c49182674b8a771c260a540fe8a090c4a189c20c8cab0da218b458b42e3874a3a5c0438709046603c40ac86090cbe11dc17142eb870627c2171c4cb1d9636ec6ef82e305d637540b88dc08cbf021c38481f9182e2a1a304c3a504523a5c0438709046603c40fc865f09963b2c304840d081211545998e571b9e17a415c809084670c8c521823314a12cce06e875d01e208a46e84b31853218a62c686290c592cbe369865d05590e2e257838a965b16342c48abe8a7f12bc29f4b2b860e0e0428190071eb904360868e1a96432aec0188a9e8c5318a45904b25858a3a92591c3a308f52c8604081d71d6d10862c48420963f16342494b19881a284258bc0871d2e3b947678a7895170df427585a91eb6140c2e486bc83333acc0cc47c1938e2baa167c055059d17de04382c083332a540cc84450bee000c7778b188bef06642de85f707462a4a2fbc2d3033214b457541999d6606645498b531d6606645498895162e000c54b80c912860e8c54a844b048a100c1ee8f4d025906667598a8b1d662c5c001844509d617dc4a1866b151a0df43e083230a0e06dc0cc853d0d3a1a7c32b8cd919561aec1ce83cf14d63d9406282c5152d1f0675985f712862c5c0018f43058e29ac52c839d0d7a33646698a97059b0b3459e45f79d66225458b87c083330df402480550bee0c8a0cbc199032e031258ec02310b92c5e7598895088a2a5458b8b19928600c45454b17952a1c1460d827b152e296453580811f892c564a6894f095e250a058c0b104f12c4e15782ec96230a8414c8a428073197c01c808500212c3e06788a08243373c0908dbe95f31b8406587129597033c0014a838196223a531c2b51d49282653b85ab1c263c540fe49fd88ae118427e85628123040460b8465012127ae1c98f9892d7118c26448c780f21f4a105d09904151f0606480028c87190c1bf8f2a8c872a441bd8a8a896f228c065895088f309ac0f142ef88f20c5429a82ef0c8612da0cac195189d1b360bd84fc8d93008c4d086c90d9a1f0c5f746cd8d921f045f480231342021c0608049086211dc02b8bc717c23fc4183837f0d061a1432b8cab0d9a0d723e1c40d1e3216f2364c02313420b4c4128823120e033c5f786c91ea6112a3e0c2d30f823ac45f747c185a6008c4d080cf120e021c3b58a0921191b261ee80c100aa2744027890715f22e841ee83d707aa20944118bf5048a01840088aa30d0201d40d8826b16e20b3c0a882051bc9176e1258597044110561fd837f082a40c432b865d0d061b4c22384170bb510561fd8587083e10543654653893609f22e1c1e308d215d485340d78812035a2ddc443075a25e41378d58899f3fc428486830cae336432989ea89270a442e1418193fa2c942dd88c7030203244b54181967627f459285bb118e1f0c3e08181163208e45318f43159606c421984931d4a09fc16282d916ae133c31b44df89be0d122ddc9fd15d62a0c5a7418193fa2c942d587c10f862a0c5a78b55004608ec4b58aeb118e100c759866b16662d141838aff16ae10945a4847b06ee3a9459d82cd068216ec56586bd0d92195c31f82ad06ba060413f82d895ff08ec143812c95d73074572c0ab0bd52a0e4fe8b250f821f0c21680cd019e25ac46384771b722ccc59d8b4915030fe475d49fd93fa231c527896b1502032c5a74a8196aa1114527896b00622cea53ec9410bca224c1764a4f949e1f043e18ea4949f1f0402787c3149e2d3c15582b505722d5c59d8b190b5a2b2c13f83c3168a015c7a843c388560dec1e14a4f8f861f044fe88c716aa100c3828b57217e04b413f8ea493fb2cec4fe896b1d2e11dc7778b1916662d3c4fd8a6293fb27f459d4a4d9f0202ba4fec9fd00622d524fecb55088a03342118b3a9383361c6e5810b1c3118ce1b38526853718cc14d829d127118ce49582a513f90c9e1f68327015d038e0718d53023618ca071c0e3024e18ca3abc431138101060208ebc8c5f09047f0434383a20d0a1a8c34106a10ebe1d781e6878f0a5c3ab42678832099a16bc5ab0476075c2c48267083216fc7df86bd078e3d52133c58904ce3c5c16b862e948b1cdc0118850815730742f2840d0b7a0e64220806b069a29140554a4980622eea523c2cd13a529161f086a319ba109c51dc46d068928e62c3908a8647293403fca51064601fc5284a2b80c20302514c0571bd9287e2c385850175286e1598597043a3abc2ec4a1584e2079a2e4c65719b21aec1e785c8941f13cc2758aae93f70fe41c2891b13db15fc80e447f83ae11fc31649dd98e200946ec49378b523d9a1e1c50906820f0c8194027804e040a484c58911ed) (ReplayFast.packedGroup 6 0x546066873a8103020413187f70a4a054439280010ffd05463a787ff008205442f087fb20ba030c25887eb0f560ffc183838109d21acc7628f21063a00b4378905b208105463a787ff05e2119422e800b02a2113481186f10fd613240219041096a00b466a45258ffe0c7c2c742638ffe010413185a50b1e10b429245a586f61fb2292c7ff1006161c2d683fb0d960a6414e85b484c7020402087ff0b1e098c3f584c70de21fac3ff85250fe61686203874a8a4b030c3f687ab06f61692131c74f0ffe0dfc7d086870cfe13a406187aa8103010404086f104c61fdc29282f11e161fac1bf89e50b4116d63d582c70f19168617885c5209a1fca292c04101021bc413187f70ff60e0c3ff833987f610b44d1844684c71ffc21e840d1a6a00043928087015635ba0a8c7ed04c61134811837707461fac3f9906f0ff5020602082f101021fec78587eb02a21fdc3f683a305e211bc22e837908f641042bc8e7882a31fec3f682f11e161fac215837f08a102063ff81510f5608d40408589067214b42018097008210dc2928d3b0fd60c1c2d0825518bd149629687ff008241743fb8383085a27c20a8c3390a5a1ffc12e804108d611942da83111a76163c163878d02b614942838e0702a2000a2dac7ff08061fac2da80c30b1d16d6020852d20ba1fdc1c187ff100616b42818f5d0daa135480e87ec867314b43ff804105e20bcc25584af0fd6417401f87f706720e0c2038ef90fe516962e286870cfe129a2c7c0010e4915fe2df8cab1e6111464d18fa08873306c52742cf93a20b3c0604425838e2c4a0fec50303f90c7e12e823388d611bc0fcc5b912f10106417831f106601043f781f90e5608cc3ea80c30f6e0b5e14082d684670c7c41982330b660cce21e86a283f307e437b804101921fba18fc1f90dee01043f78333104e1094361867f063e20ba212c333104e104e21884a887670fdc212433385e2417c119c1f90dee010411987ee863f091451c4233819e20a20fcc04103f21cac000882e83f30c7c414840d087a021c85481f90f6e0f2c060820f046507e618f8829087a1034043833303f235ba199c31f015620a218fc82f05e2413441380410fde008c39589d304fe0c7c3ab8832863f01043f780230e560b1406187d50f6e16ac2c4822f0d19010613d87d5063e209c237845d07661edc2bd882f05e2418c41483fb0dfe10b436386c309aa19fc22383770666104c120823f0dee1d540458041209d104e4178f411cba167441982e90bc6387c29c882a866720bc17882f3044a09242ce8755095612d419988068767405c417822d0b120bc483188f710510c7e007846f03ce1f54417845d0766205c18f87b7045a075c71d80050eaa03ac6c180e50edd0c7e007846f03ce0c7c1d9881708ba0f8e07783d39a6e40ac0f681ef1b210c7e3ea85ab105e0fd412584250ded0bae1bb904b209d0b8e0728d7085bb027418f41fd860e0be434b41fb885a23020fac3f3095e166a0edc2b503fa076c58282b9056a07f40ed8b0703f60ac4564827f080608d409641db83f60ac415a82b90cd6076c16e8acd01022c242f383a303ea2c3457d902308a22bb457b84390b1a2c041f7826685bb07ec20181db05620ad415c827f05ba08d417585e705c50bae78082e3825a2c2a16ec7410301076e33582b1056a0ae40ed8acf158e2b347f58ac483b719ac0fd82ab056a0ae413f8eb303b62b5c3148b0c83b707ec13f8403046a04b42c481fb046a100c04082ab056a0ae456c8afd15de10dc18384af03b6104c7df426786f20c1c1d3842f05f20f4a0fdc2b9056a099c45b82ab114e0ac4452827f03f507f613382ab056a0ae413f82e303fa229c45b81fb83f622320fec2b9056a0aac17181fd15b208ac16e41fd85c609fc7c486d509aa16342d483fd085a1b2c1bb82b5055618a43c5878903fa3d2c568896515a507f60e681fc85c7099c15882b5114a0ff41558ac1158a2904171857f12350b8e3c3878512ca080c5634267810e0ac415a82b904fe099c5678acd0182436423b8eef00922b1c56184151591099e133824f03f90b764848b0c84cf3e2c0fe4233881a3bc42de42318f1e0dfc3c941fd85560ad4048823103fa1d143c480db01c20b6c4b84231857216ea0fec1f9056a013c155809103fa36e40ac80e90022425c0f1845b08d213f422a82dd1c2107f615582b5057209fc04882df05b603a40fe823110f208a42d24231845618a46c980e513ad07f645b89df01ca08ac6c941fb8b1a3ce43678cab123618a4456409183f602440fe827f05720ad41558a53111a18a45214203969643620fec091046240d43af8ea4812308c40fd83a503f205b407881fd012208a410182571b95080e10183a503fa08c40b68229052a0a8411987831d4908ce30f81f90e0a178c062805704660f8c76885b3033e09e42b981e4846729cc53a8a7714de10b42c484b105d5080e1d281fd03f208c40b6809101e2376414a82a1040609ec53c42039c7e1d9c75241fd874a07ec13f82b90556080c11481fc8407224453c80810b6a189c3688f8883fb0ae413f83a501e207ec0fe88a301022cb455f82030806188c3558f7c83fb09fc1d280f10c5a1b4431381d703f908c60fd83a50dc20204118877d0b120b8c3ae80f1046609fc15c82ab04061e047ff876484670b8c3ae83a503f6))))) (q (q (q (ReplayFast.packedGroup 6 0xf2439043e385221d5a1e4c72f08620ccc2d9873f0b0e08ec84584490d590f16040827b0e410e3606486ec867310c465b42dd819e1bb212bc6e50f36325c3c7421b86f610ac1e283cf088e3e1435d41f7819e1b6a0adc79105f21e3a078c4eb0e51012e04087e502b6012c07888490bee1cec0fb8811098e03343ff824f043107de410815b01e221241fc842b05e2413475d883c81e3012c0ad882101021f94020846508ba07dc2fb88110e7602ac42c80f10f8a34d415d875909921a9442c804108d6119442885210a0612cc733809b05261ffa078c1f710220a8c6f186a510a1012e0ad80810fca012c424843d081a03c439d808710ee126c6b741f7992e4172078c5bd0746026c575404b808202043f2815b0f3e012c410800b03ee1cec02e82f1209a1e7c237846508ba002c06687ff0432001412585790eb2040c3e280f119fd07de74b849b0ffe216443b8b1f0f89012e024804b150e1cea0adc04102b6212438580810fca032c067873b0ffe0aac60d89d107ba1d2c237845d0af220f43e2870b112601e41158d3c82b71c2c41083411d6641843bf88111fc620f4279830706f2100417c834f1eb2191c16e408182b6020402081f710920ce41c6873b0436306c3e285ab206a20843cf829504ae0f0c42c425783a2095a1c6c15b03ee21240209043016616ac178904d107a0e9c1f8838d10410ce60ad81f7109216ac02082f110420ce405980cb0e16413441e83a707e20e3219cc15b10a207dc424804110421cec10d870b07fa25943428cab073907de040815b07920ce40ad83c901020974235846f0b7225e40fb43c98e82020219cc70503ef026c39d4107810e1c22053c00b08ca041c22e824f014e132407580f70ea21d6c3a38c6f099d07a61258700830b273c60d858e82b702040f4874106720fec0c2815b0082032c1f186f483d306140ad81e90e0607dc0f4818502b60204020843707920fec235845d0bd213d406580b30dea1ba414b80830b5613ac303838d0dca0adc63543c9808210dc1c183fb03ee07a40c2815b0166020427c80cb0bd21bd415985ab09d60d0480a838d0d060f246358657157910de0f48339863e056a0fbc1e902b607dc18fc031103907de0f4804102b6061438180b307f613e406585ab0dea13ac641838c83d3056c04d8080830b056c04081e901360bc482680810432093c263824b044a07a40ad80b504ba01044f9818512121eea0c2c1f703021d243d7838303090bae237800f04960acc0f3821c83d3056c04082eb03d2097405a831f07f60bc48268c9713921eec3d985d70f5d0c7e58c800f109a178c4f9824b14350bae0408b1905e241340ad80b504ba325c10c887f049627cc17580bb19b613a20adc0810082056c18f833916321ccc21b845186f61ca221bc2f1209a1cbc58c81fb0e650f8e4f289648673056c18f86db08060204020872908661d042fc8732863f056c040821b03a2110c12e83ad1ab2095e60d8ee50572178c1ee82ed0e96224a0adc08104ba0eb40ad843d04ae098e3828d5884af02040ad9061008211ac237846508ba1cdc2bc905d0e4e34ec2578e950bca148439f85031d2507a6125821882b701040ad87330e6e0e0c19c419787f610b4813415b8102306c10d82630e96056c002846f08ba15e412e800f03d20f8a0adc081063e3b941f582b91836056c2ee900b032e095c176415b810213e4131874b04ba11ac81a815b08ba11bc2bc808118ea03ac17382e91a0a38443714263810209741ee8ee50465086e04089d305b60862040c08104c610dc10d84510b4241743998443090a030c16b87be8b4300c482e881c88a310dc1fd80810436098c02085a508a216844b28383103d16861fd901d019e1bd2228c5b50b4211422dac685195610a476745a587f60bc4826803d05d64144255823b09d21a1c33f859c89d340742e28818843710dc13180810082086c2748c9707f6033c06686f50db625940618683210e1c3a274c21b04c602042748eb30dfa03243998443018612162da884c843710dc13180810b4a325c75987bf090a162440e84330436168441b421b84363b3a2dac25d075a171c6ac45a5886e098c040804109d2169406786e88b4b0a04117858907f60bc4232800b019e3c2c1d086f5020a096436f842b06f625944f88dcd0d1e045c79744e9992e098a10dc21b211510de04084371092010413184e90b4220f42d28c9710a1169642483830b8a1a14655839d104110de7598263886e098a2c7c0871add10de21e825d075a3564040843701561bcc408840320c2202406480670e4e1b0c061867f15be1eba21bc58f0102010418385a520c229141c08437000212bc39789c30e5110de21b873b107a20842d58433073a02cc4fc45a592f216942da85d300c6113a2dac9d107ba018c22545a5818203141ee85d31e49163e1318b5304ba10f4292c3ad1ab1098e040804104c6204440583fb00021c9c29288151c721b5426a896510091496408842d019e030c37987af0b1208bc17586a089d3033c3854451819e1be218ec0cf0e1d098e020831d04c50d7602a8a86863b0dfc216845084c7098c40e426785064302131c04101020de41a0884907fe0c1c000873304c60304024835d0cb6197433f86d31c7221340618adf0f7d098e42483ff086e0f7403e80930f7e1624133874b106d) (q (ReplayFast.packedGroup 6 0x14ae22c815e808f011c6cb81631bed011e0b280468a4313e40f88d250a23059c69744f99c3a3792278cd291a4a05a468d44e982ca3bac6a542438566090a263c5af0ada177a259c22d0d310a6e14d8c388933220c17c8884892717ac2274485881e3d1a23ec36d06de140402485cb0ba111e619f836c88a316cc13c4219886216a41228587043107ae0f58db6836b08dc0da82d88677152c2a8833a88931124148829312a91126577828f132d10de2ef854f0bb110761f787f91dea3fe41f883f7123910564478231114110262d785b10a3a26fa1e4c5af0b6214444df43c59b2607b46c2439d871227b41ce41138566044c33943af8b82111a0e1c24903850eb673a82e71c99074e12481d28723090403c8d3c871b179460e41138496090c176811301510cce045841c865f10243fc431d87620eba188c4d11f11050e0a18eda8037126400d42eb87aa01b422542e187aa2b5216ec075002102e61a580b8826b04d45d042c1896a24b2131c4891195095e13583d284670fcc788415b8b52397a09ac6c917e9044e09a8112817308cc18b86450cc602e207dc00b01f60e6c0ad41bf885a098a0adc0fb037e1e8c00582f305ea0db4280815b0f2e095c216879f04c70fec7fe8f5e84af056c3cb80fb00160bd4179836f00ae1c6429680cb04ae0e143c8415b80160bcc17a80fb072e0db42808f350f46117423d879f0f2a161c7af83f508621b3c3688eb90cfe0ed42cd84ab0722056a07dc79101f61e6c005879f20c241a43ca84cd0f1d03ee3cb80fb0f1a002c06780cd0dca1f5c38c40fb8f2e002c07d871904c60e5482580cb0dc9098e3c780fb0e321e5c3c882f101961b94826822f0f2903ee005805703b6031201bc03701f5090e04585da846711f41974231845a2422117c42b1501086e1028478841f344c00541bfa08e002a0cbd0490015065612181be8297073c0a5418587fe18c2092c42f1eb104861fa8a88823308ec2994113803e0652088c1ef1b6d0436088810d125e044c08c8d7682230444090811d024a3702088cd511a9e04ac6aa410d8216044408640a789b6058204dc09d1a7902066d98d4b03de3912025c2ab2191010614889368017061413d800b00960204053818500820bc404d85e70fba0fec21680cb0dda325c82681970f9d026e04d85e880830614053800b0096020402085e50bc61f7410d87dd0fc20e0c1fd842d088e1a1c33f82eb15121e9a0c2c00b0002012a053c081030a029c00587dd0f9630741c641858102029c3e580cd0015029e0538081030a1f74005820f0f9e325c10dc0cb0dd9083e0258081030a1f741fd800b05e2032c376904d085a065e3e88ebb0fb106163a080a78102029c3ee800b05e211bc22e80cb09f21bb4826810798ea0d42053c09b0017012c0838081030a1bb405387dd001625e42d381970f96091410780c320c21e9c3ec85890862086679b908a841f0614119800a832f002c04080a7030a1f7422183ad04c5061613d8185014e002c02581070dfa100c3fb81970f7e25e42d98adf119a21320cbc877001506160c283dd032e3c9419985b304f617aa0cbc18507ba19420c2c00b1dfe002c2dd89d0820f002c2218087020e06140cb840d0461065e0c2800b020e3a5c04380a70886012c3fb884d10ee274c3df8d6f04fe08bc1f7812c830b002c24d81078016029c04087dd015611940438443081a42a423785990896021c221840d21522744060820f00ca3c0a078c65b0da22caa053c00b0886020407881971d2e029c3e7840f0309029e04081971d2e041c18880870886012c02082f1183641344e98ee5043206143ec82e10852029a083c107032f09ec025808100821bb42168c1b0f4e162411a86a106f61f42078c00b010203c43e582dd0102002c07887cb00960fec02082f1010e41344e980c10fb209fc0248429032e1f3c7f884150d0e1fa433f80c315be1e9a0cbc5a5009503c6025804101e2065c10d88030b0e10b43a583dd080e1fac26782c10f1908c643b8d6e84373d0c0cb874b080e0f7407882f1209a0c744bc85a700960fec0208587085a086c1188f4d0d95086e26784931009065e07884450bda086c1e2846f08ba15e4216819710ee3d0c65b8786878b086c237845d0af2111407885ed032e3d0c3c6421b81e2200c420804b0d9210a44bc85a700960fec02088b912c9065e020846b08ca05b4284852b1d3503c62d98978801f003c768405d9ed6003e1f58efe801701041e48733032e012c007800b00ba1c741fd82f1209a114439790d10b8901761e48733009601041e28725086e0104040872107921ccc0788197078a086c00585b30a9a0c942788605057e411402e87190a9e103c393837f1cca343c0be8e28886f1cfc2c3845104761b0210dc2f110a9065e1e48197008107de0fb8724832f1ccc22890170e661b6c17883c11df21cba078c0f10db6086c02083c90e661cdc1c1804b07f60204390800f001610b4223868319b23d8439f8325032d03c610d873705e211ac237845d209a13d407883518af23a6210dc04107921ccc39b838305e2086c826872f08521714342864f0e5203c41a8421b81021c8402083c90e661cdc1c1804b0db6086c2f4800f001618140cbc71d0b1208d40cb421b80820f2439987370706012c2808729043609040cb43c9a0c2012c1e287250102) (ReplayFast.packedGroup 6 0x125e4dd89a1099a265a23acbbb09d62e7a107c00b00ae1484107437d86fa19da0d9c433151502e616981b28027004c05c442f8a6a11d21b0c2b306c10e362d9838c869f10bc1a74147828e12ea193c40f064d1216218868888ff0bc401c447d89121b3223ac18d0a15038e01580e288a702ac53e443b80f218ba21bc63b07f30d041fc440985e60bd4078433d88123c32058c33d016211d2200c00b07360db21fcc3790b050fb630e863887d714245979032870313ac1c043e1847221ca028c00b00a102be3d080fb002102260448033015d0f261f6802788a6009a0a3c0dd01b6051a1d7c5970b660afc21b40c79ed60b141f580c6871b0b1413c42ef892e0bba1c5c51f001614721c0c3890a790d7e29e869d0d3e195c65586b906bd0b8e27984ac835f06bc17143758736164a1b0c24b04390d6e02c8ed503510ac605985ad053e11f2155c3c90b2909a621685ab075d091e420883f002106ee0b38e3081e30dd4005406f83762e640788be9080206ec5cc8361133203c45f4806f17c62cdc2c6842d019e09a447f41bb848e26640dd8b6900de2f8c60d8b3704622f9a134c9d304fe021c0788be903762da42d6806f17c60fe423b90d907c21b2a123c1bb16d203c45f4829f00de2f8c5f382459d86184437f41db853e02cc2d6847e837709ec5cc8361133203c45f48f4306b62bc2078c0f113320d845cc81bb04f62da20ddcbe700de2f8c21680f113320d845cc80cb11fe06ec2f18be513923b3c59b86c7066613540ed41bb80de2f8c0788999019623fc1b08b991392044c59b40f181e223fc5f381bb16d201bc5f189d305960912078c0f100de2f8c5f381bb16d2306c122c231166d076e77d8bc0837706ec24d88fe837709ec078c06f17c6033c5cc406f837603c45f385e117ca17945cc806f133202ac1b488ff16d209143358eb3059a2f745e0838115e106ee037899917d206ec5cc8eef183609ec47f8b3716622da20ddcbe717d2100459b8cd30da219fc16980f10bd6271c5e083ff151103c67808be5183a23fc0788b9917ce100c12281bb17d216a42008b37089a0a341c58bc083772f9c0788b9900de266402e8b6901860b5c59b40f1889e01bc4cc80f115e2076c59e40f180de26643828be9183a23fc0dd8ffb018a03c45b441bb9e022f9403789990e0a2fa4282816d0c6606ec5b4887705562cdc1508e72837701bc4cc8f0117ca1c145f4850502da18cc60e88ff053a39cc078c2b116622cda037c361173201bc47f840d14220d845cc806f11fe03c41c68be881e32f945f3806f11fe103421d85a90b0e3acc2de8bc106ee0e6425780f117b901be5f38269143a0d845cc8247089a2f0401684b50e82132c0dd844f00de338a0ddc247089a2f041348a1d096a2f942658e2d03762a6a123c269143a0d845cc85e50bce2fa45f38be50b0e100c12384b10b461ab4655832b153509a61b08b99000a07343a084850bca2fa45f382df04f613ec5b4845504d22a6a242cbe708aa090472e4381870214fa1fcc3f907fa2f0423b88fe87c3130c5e04369858a16cc22189d1001e03141f08368883700f424244018802106c5784401858e100220dc35b080326641b0c02317cd0d6e1ad85010a0a14245f285cf17b90d6e1ad836117c50d6e1ad87c311fd0d6e3358bdd1d662f0418385030da619742d4840106b60ddc20d45038b52334c2e68b3704fe0f2a20dc5bd0b9223fc1228be686c316a421680cf11fe021c281847721b217345e08bdd0a1a1b521adc35b06c2106c0248f070182024c59b45c99eda2f9a281c27f13a5126624c888081e303c42818307108512b62d48fdf19790cee28185a9086613ac2e48a7a840709d425684268293141c353404b80ae14840a4804b040506ce08c8239046e222a0a4c5150b9d012e23880db08be038402580570736173c0a48071039e03041ee83e90126021c19d82511dd215e41e941498b9e012c02b866b21b2024c04380c502921ef4425881b0fea10cc65b414980d2036c06e8149036609442e8810d0e9a033c36e45d181b603842e8414980d2036c06e80e10012010c50081490ba3152480c81788097015c290804b0405173e02b85cf05f5172e5a580c0809711c406d845f1452012c0738057018a0b6c2bd83d28b830464593411f9c6a36dc08f8ce882f305e472445bb83c6116c4b5414f829e060a185c24f1f1507ae6b28d7502ca36920e0c03d081e192c62e830a82f307ac72e414f89f207b40a7401b82f2070400d452185ea14822dac5b51b2635f40948ca68b6b16d4668811d198916d60918a8486db0bcc17a836d00150dbe17982f500160e6c1b6819f0a3213941b74233885e08ca24ec567093a15aa2a6c643154e2a641c28a8c8a430bcc2a6800a8a1f1464005850e897b148425e895b053a26da0a7c4f1029e152e2a58d1c8b63058c70f45af9bd605a4705458f9ada15446be454d87360dba27cc54d09f1148625e897689f313e46b8426981660a7c13442219e7e0882134c5ad04d2183c76142698b1e09a2023c0470a41169e2d3809d013e32d22d3cc910142349a2d2ca71053e25222d0c13101d116666fa8d2b03da37c22c7ce2502ca39b22a8c16302ca36ca290c5211ae515366f98d6102ca36322a5c4f102ca347a1e2c9ff078a348a299c1691a95148671181671bcd053e0a781630a41))) (q (q (ReplayFast.packedGroup 6 0xab422282ea863705ac49042eb96422532156c2d3002609f415682d306d217aa156c013055a060411382d309f60bac21984f304aa0c6466580c901460dc44dc42ad9d660b4c13e801305d617ac18c86050a0203244c990c70d7a1b1c32b866f055a3b4c4d3900513590c6643882ef80462482175c99d00462fc2161c2d300260b062e385ea84b30b0c22842198192267a109c0c9137108465bb907916c905ae4388031120504be1b4827c809f17ac009c0130bce013c09786a511d504be00985e70bc2013c5df850b16462ec2027c0130bc2179c222804f025e23b42de87c106ee0e5c5ca807f17422eac54383410ed601241088bb2825f111403f8ba1138e2e54097857d176504be30b8eb919161ab436184a7002e2ca443b8b5c809f004c2f383a308963acc23d804f024f00044be898312fe16a409740138d4a178409380130bce24941d1844b019226f4027c66b009e05aa009c6a50025062633482328027179c0c4801282b70f74005815a804f23e448788b507d62412009c12700262c8c4e385a90746112c03883d90092009c7f185a910e6245c48288f911420a4c17c860b09e61af4363865719b219541fc85cd06a6243c280847884230fe41a78658841b16a42c38f371e3506b646e88fb11462464261891a831f16ac1d94127824e062e2f38189874619ac027844b02d7009400583dd04fa056e135826f05ba28ec170412f8986005a093c6a50246271c2f0802310ea0e8c23d82ff136211542c980791a85048e2c385a904760e8c225847b07de167c3568cab0952005c08dc43300dd038e1fa815a81a323b43ab88e480ff262c0188ba0805b16cc432402781920ecc4d7401380c2004a012c9d107ba112a009c1cf0025005e21885be802715842f385e10a9e15642af801301d2072c21e84451d66112c23d802707aa0f740608681004a00b400b8077000224a449c83e3126100b666f8c9f19c2323465c818d02ce0c8a00bc44b1d6611ec17f83dd018216f4016825b0172326c4898cc7199a332400b82ee805b000425a8867132e08644c74025805a00044be802505823382016cae1177e2e4c4c48ba9173e16a415283ea804f3fcc17d40259302262c2848952802703a401280d10ac2157c2ac85e1087a072c00983a508f60bac2de8eb3004e0bfc340802d062e126404e8d44805b39ec6d081671bfd004e01285610abe153c2f380131b5a048c72985bd04b5004e75981cb004a15842af85590a9e10f42de844b08f60f541ec83dd06e6030417f868100263434742807f1b45004e21e8681088a004c1088d0b062e0662009c357002606345738959005a165203fce0102ce063403f402581a215842ac85e1004a0e9421e81cb05d61a04759847b004e0c6c18c80e305fe37f40b38e7681c7367c23d82fe804f28644ed8a17052211ec3ab8a12804b049c09780d10ac2157c2a785e10bce072c01289d51b1e30f46d380270636038c0c48d9881c708347388a8704b100960e58127025e03442b0855f0bc200940718c3719e63624013816b08f6046a0b5c18d031e35946ca820d0c0d046e08d84b5005a16f445a411b95d22bb457785bd043222aa013c43d0816162c1f48026804b072c093812f0236034418d816b0bc2179c21e802519d633bc205840d04b208340c48cf082d7072c0d685e10a5a11141ab838f0cc219f42178eb3033205ac30c863705b209fc0c4c0c50891034607480d0802738140098dfe81a710c41fa86be81a306242f380030ac2157c2ac85e103960bac23d80d301a2084c108818d031e062c7008e6104da0562108ccf51a22059c3118d008317072c109818d03160842109cae115c62b7421883f50a21084670280131d660bfc6ff418b85d6188a069ca0b13b228340008509125a19ac50140d1824e034467986231d6635940c68ae1096a2b6a068c12f024e11ec18d80d10c463acc6768adb171a2e545c9818b1179034618d852d088a0d5c1c7866506d63acc06880d317262ffc5c44025983e33ac6778025042608441e4418981d2072c2b0855f0ab2153c2f085e705d611ec30e818908c2188e21e86808313000c0c48e8f02ce36b230eca0b141a28147af84311019062623d8127025e33e46d3831b1d662b6c5c68b951726062445e44619c0e049c6b4445788ae118427e45678ace0e141bd8b8a8c2301cc073460fa05228d2246c48d0d21159e5c7837917490e2e0318566809b11bc17a838b0099182608c80b9047a23aa303d03b020117e67c6825485df0d2c17740f189e625fa026c2f301e1006600c804c803714e400d417782ee40522eec10901d1176e103825087c308ec1f040a592fa02945ca45d9847608dc51b45d79e4a113c1ee80630181174e2118c0a865b0cb447c45d191b600c446845cf874207021cfc39f00ed17265248b9c8b67238401888ea87ef01e41fb8ff68b47000474f4595915a00c445a4593934226c417c89968b0721a443682f910cd152e24b89b08a1b143455a84eb153914fe27684f317e5125e24b89bc8a23161c2d4857e89e3152c27881630a2114f600088648a6b30c44bf451d8b520fcc450851d113d147e2d483f314ee29d428ec587095e15fa286c4ed09e62faa285c5a90765045608a8d5c8a0b0a847c4450389da13cc48144c38cd2185a25dc4ed09e62e72258c8d50d8512b62d485ab170d) (ReplayFast.packedGroup 6 0xe8c57240259d66237c4708445005a23ac012866b04fe238c183809b0bc20b3447481491151026e33588e311da161c31088e91646034203fc01d002e1114759807f0bc2026c05a80010b92039c23a8b93070e013c2be8bb081373acc2be8017003a01fc2f0809b1d6604bc092407f802e17ac759801d002e11141d1847b0316039c03f81230062142c5d8412380fe049c4c4409b812e2eec4c3809b173a100c0618369086606047768b5a823710c408d401d80263acc0ad8017003a2bac09181ad05860d4c0118445065a13ac1c3857d03b70d5448b41ad95d617ac18c80c3004a06041628322833313ac027c079009d056e46b815a83130afc111415b803a3acc064812308aa004c17f815b012e0f8427d82ad00d238bc0de834e82b7264c4d6899d00f22c6a091c013004a007400b85eb058a09f200ec6a50bc2007400b80130056062c1d1847b08960fbc09189b100023022091c431024626f41f0887500f23b4c2ff843a824700040648924806b24644d88bff1811009e1098920803b007400b82c0803f13b4279899c803b005c13e812303120e8c2de80170b8e11ec0cc829308aa112c009843d00d2007c59382551c9a0b447cf826f05c20f54101815b09be007200fc017024606241d185bd0b5211ec0cc829308963acc009843d003e3f8c02f90ad0a0220342e6401f85260f5402f8203006a007c0648026803f068c754801f008500d61ee83db02b609ac00f803504b6087a0ccc8730a1626ba091c0170b8e048c2f54189802e171c0c585ea82d7334c0d884d0824b076c4bf40a3894a06a200bc01704f6179c2f282df00262e146c088d7004a115409280a311ae05ac5bb8915135a090414f83ac82d71114285816a824b3044490850b1809028e60383b31245005e051827b0bce17941738125002e3acc46b845500ca13b427086c70d8619bc33f81891c6e13ec64a81ac831324645e982410d6d01964518a79031e2aca00bc125014609ec2f385e505be004c01585bd13a60ddc53f8455002e13b4759803b00ca13842a5818906621d0c51341898d8613fc5b38997069237bc59a4017833229e455984ff0b561b0c00b4125814609ec2f284ad024a24941d988d71811049653f8eb3072d028e00982df004a235c22a8eb304f6179c17382e9088a04940c488f3014613b427d838f04823962051c5870b520664257857f0862028c5384189824a16a400982df004a235c759827b0bce17940c484ed09f63f8c7ad86bd0d8e195c3378238804b03140328024847313b414c8ed300de2f445bc89af070e1abc14f8bf90732398a0c4c3711141049683b8012814706644a484af143d013e219886b024a322c20f8fce8027028c0278239002617ac575836b0186062410841db92fa262426689828313000c11284bb09f6295a04dc09b11d1028e02782250026111416f827b05d2179475988d709f606241dc81db07920f2c051824106350ee6112844507721b141e5854b00622dc4037818f120d0ee6222840d13a63e5c2a5803116e2272459f41db88aa3acc112844503b60f2c05188f304820e3e2d48587077213b471784e10d7a1b0c66c867f1eba14dc2cd41db88aa3acc22281db071e19ac59e90250a4e05640ba438f848223cc2d4838f0862005c28886bd0b6e336405d85d083b7089405441899d660e5c0ed8b8317e22f646028fe303123b3a1cbcbf517b62e1c55f8c090312246a0edc22503b60f2c0518299095a0e5c1b8c3b315610a6622a8373120a13ac73641db844a02a414c83711fc60e5c0ed429988aa241446d88c909d60a6473641db929e2ac40cc851f03b629921e4c22d03010ee61e6885c872f13b429d438f845a230a1b5c753164d0ca65058001125906b649281ad120d0c1628e8198814710347cb409b84822eea027c2390026026c02780ab01462eec47480010806261c06181810b122e741b484331f7e2d6a051ceb30afa013c04d812f009e004c11c809b08aa3acc05584450422039c275843309c21b1c33782ff09f639fc67285350146027401883b91761084629e88ea80ff01fc5df40e7973e00044bf404f809e026e009843d05be09ec17385e501520c1404d8c1b0c3e10e4073852506d62fec19484551c76075c759821116d90dae6088b831662248204dc8d700260b7c17385e5060a02a413d8455075a0dac04d8c0712462e141d9409b999e026c069891486d730445c1829f13710ca680d8328860b235c1b880a91d66115413d838f11e60eb4667839706d62acc1828bd286d70dac2d2439781a6026c45188fb060b13b42578e59060a39521c7c0a908aa09ec1d68373095a0ecc4d78c09053e2de21b9c34110e50dc6012806301890dae258832a8683249414f88da858724140118868855b13ac276894500462a8211cc2d3002608e42f582d3025d08e6169801315d60ab4009823905a63acc1a98001120a13ac1a082c286a721a41f088730b6e42f21a0c4fb1d660b4c2228001065a24141c3834108f611547444341837a13ec759806d0afa1154717423984723acc27d80c9069e13b41a0847b08aa0bfc672832b1d1239fc36383170cde3b4c4c7434189da06f41a0434f928a253c58a90bc868301b4660809d1a5d0b0e58e88a0855b0b4c0098aeb055a0b0c1698013025e19ac00582d310a63d4c249432391b20b5c49042ad8026)) (q (ReplayFast.packedGroup 6 0x9ec535409981320ccc06881850196043c0688185017609ec44841f58b5210a478740bb8b0e16b4059829f01761b3c3688f131d7219fc3e98fad2115043e11980d18132306c01c8943066621740c2894f04c6231a05fc27b127d026613d80bf01a229540fa810f013107d614f829d127a40d45204099817e034452a80991e71034606881f50b5216340c283f108520884365837b14d908861518b11206a24fa068c039030a0fc42148221088e1a0c66c862d14ea29ac0e883a101a1088601c818508520e9c21a837704721de43bd8a9314ea2aa431683090d9e08844a6809b1e9508862d6858d044108e61bb803903a207d4068c1850ece1d945358a6f1e9624fc06580d11121088604180b306c60ac2087c58714c902fe1108a550072296405f893d08ee063c44740bf94aa16b40c283f108520e9c21a810f207e02cc11c844709ba1a0c1e886030cf6193405f833f076e297211cc7610471088601c818507e210a42c681f50eca29ac2d48221127e0a8c06586cb112208e61bb80d0844307d42c6818507e210a481a8b110d960e2453641f58c5a02663678cab00cd00e604c8185085200e477d868319b207d453286b11e0a294481a894e83eb061422285c7007214b42f4809908523bec3418cd91836253c11986a9049610945284099830a10a401c8efb0d0e19fc2c381f4807306141f88429044200e411c81d1045e090c2e282630132225a131cc8b0d86104a04cc377074e38dc1da8099062617d2121c6851956104a11cc221030a0fc421481d10b5208e44a7877d0efe306c81a8a6514a2163415086cb099e0ddc7a58aaa847300e4119cfed0309043e5418184807300e413d810f030a08bc550410f830a0fc4117830b14da043c1d24039846606141178c1b0072296a119c185045e2512110cabb030a11141698423153d07fe0c7893e830b004c55b82210eea1ddc5a589d104fe061444e81ff1572030c7728eff14c2000c16b8a72830b1dd43bb818508ee2a1c6dc8a9d1522012402b802b154e0fe432c8eb904650886110894a830b06144a5422180622a7210fc0b3078d074e12185e8830b2a740188ab681231a2c2f6402b8056004c556402b80560614001402b84f600ac4a48a7103a6030c1668a5f14960a540c280031dca0ae40488611000a12cc5584185830a033c44d41d3830a226c5658ab3030a226c015894918362cc452f418580562524543804908ee015c547806f03a610dc552403986160242015cab1000200e40158a5f052e09ec538402b80de00ac1fd827b14e2032c1ce889b03d22aba01cc001085a00ac065889b04f629c405982310a52297c0ea83608057000455983fb0056257452f402b8196226c1258ab100560c2c1d2402b8ee21dcc01c8a8f096a0ffc03780a9005641dc5568385203a1a1c33f864906420f3c0c242199ad6061c6ad405180a206a210bc2a511a5084e0458220828f051c490420181b640641e9405180b201420ffc403048204b20fec3270995076e2c385851e9d074e215842900dd070637386eb0df608c438341b39ffe08020d6c1ad0492093c46241ad910e092c4f4411593c2092c43e410f896a287a085c10b035a043c08a410b835a329c0858cb0835b33140878d7c834f24744378031120106661cf89328317108c51041478846240a02dc4910ae2051a026c00b00b21174026403780b600da0adc0690151052668c8682806f0c3401b4135870a3e82093c3db0b221fe2092c393066d023686c808d0095048e60c8c470ac5013e0e5804e823b042430440e792160daa071c0130be1034682581c0816f098c26b409b839a024203fd09106ea035402c851900763b5410b81a680cb0354848830d008501760669036809f14641ad8374804f106420b8266804b038406f838d0f9100762f8805c802f07fc6d7811d1c55004e00e8013088a3074012827b12821c1422a802709f6005c1758e9909d601bc44b818f14d9005e012802709f600744a084550026432c012802709f600744a0845504f6004c60e8975009e250427d84550e0a2504032806f002e17ec5b68af51da616ac059856e802f1134227800b1e4a0f741ed8941056e071c229835903a6005c17f80b701d21252032c01f1d31013e2818e98804f2d4c00e40258026307446b8eb31e02113c1bb8065004a2ec45cf88eb172611d402740258026307446b8f01004a019422783771d66009c03f82c311f213ac0ed407f91ae004c780802500ca009c22783771d66086406484eb132a013c4d74027802630740134065804a004c46b8f011d6601fc000806480ff004c46b8455183a007411d8e5d04aa0c9413e4065824a261a01ac09f09e100b62198034803b004c016844f06ee408c4ba8f011d66307400e827b072e01940378c0506762fe2032c50b120a248448781fd11f100762278377183a007409a892518122f6c0cc8c10803b0074285806f180a06cc5fc401d983a007201ac2f907e63f941da402d805a004c811845504f6307478084fb00fe00d4032853f1d3101fe0378a0f1d3100d681184550236034c0718e99013e140c182402d8026408c0128013183a11140168135006a00c47598f01092d00b60128013183a3acc09388f302360832012c0130bad00764828f25080a102c17f8455122e32fc47c401785920cf2009c013002e007403f80250b7a) (ReplayFast.packedGroup 6 0x35c2015c0df01ba00aa01cc03908e211b422f857b09fa000c06f80db1c21013670581631c6100e680c80db05ca03841e9402b9f4a01640d14017801600cc84b80108017005c01c800b05e241343a5906107ba4364015401780ba00e4830804d002d0176001803905e241343a5840700ba1bcc37a813512e61a1202ec0390e960f74001805d0d0a32ac065800b21b2431c394405d80721d2c20383dd0016032c02e90d90e4d017601c874b07ba002c09a90d90e51013601c874b07ba11ac237827b1dca07e201cc01300160bd401c804d00ba1ffc3f987ed045e1fac04d843f13d617b428080b280bb017407d8091013700e42f8845d08d613d423781068123002c17980d480bb026c02e800b0122008c39480570a41024604d84010136017401c800b0a02024428a80b3809a11bc22e857900160bc474180b31d1a06fc1c98f7281670bc4237845d0af23a0c235834b09fa3a6204dc16d08d6119404d85230a0200e42f8845d09ea013402e83fb085a11bc2bc800b05e2008c0598839103e1cdc7418e990696111c746868506ce32ac06380670fc102ce01183fb001606dc06780b30e521f5c37a40b382ee0e0204dc40906da00e42f8845d08d613d423785790016119402b8395098a14bc522405d809a00e400582f108d6117441e882100ba13d42f888511e9213ac74082f9072a204202ec04d0016148402b8150809b20dc424800b05ea005c40e80570a86148440584cd108900e60058039002e40d4866820e807300e463a846b08e600e422e84f700ba17a4026815d000611bc2bc800b05ea0bcc81680ef1c210176237845d06a100e60cb82f30016035410780fb080214040e8839b000611ac22e84fd013600e4410806f104a1ca440283fb04c606fc1528675062a076a01cc42d00060bc4279803913f6017413d87d881370dbc237845d0af20bc478580eb1c2101761c28f868073204440a82170e4d00ae00b802b000207da015d0430e75005e424831f0e65000e00b802b000624ec13d803918ba06142168765043e1d8201cc02b002e035c001c017005641341788039030a000c066827d1b721e041b4871280570614015809b00ba000a04dc02b0136061413d80b3112202fc2cb8414817f09ec05980bf1132228413d80b3112206141fd86ff0d8e13544b28896817f00ac13d80b30442228400b802b04f602cc44886e30366061411886ff111e1b1c7f384d5026a2252059c02b030a032c38a83fd013606cc00b842d127e3b3c36384d51e4602cc2cb80bf128a3f9c4b28946817f06144a18385128902ce0c280cb127e24f41188228813700e425b8184805700e40c2802b0006306c13d809b14ce29e41188abe813702cc60d9035057231a43b08fd30eba026c0b740b38072002c8668782805700e40c282d3019e228c37186e1164a09f200bc18500560fc400b8003019e033405980bf10ba225c13e8185058a003c06285010092015c44c814912c902fe05f80170006061406684770e261c5483d40bf8056061400b8003019e03340598445017e250c44a8a870936015c11c8a6a817f00ac0c280170006033c11788970056061411780170006033c06680b3030a11144a28a870936015c11c8a6c816700e40c288a312a211dc551822f152d005e068801700721e043c1818500562a8c117907b152d005e06880b308aa09ec199836103d2044c12585970116110418e830b074a03a40fe8ecb05d2005a059c0d1005606141f8842d017e09ec059821f0eca1d9c536822f14d6048480a896514ea0d0c53741218d0e19fc0908a7681670e9c0c2842d086a295403381fb0b5602cc35e86c70cf619bc33a834714b502fe4e780bf139e24f40c28231129d03460158039030a07fc4518abf019601e44a8842101a107fe22a802b03fe224c121823301c20802121c02b0dc60e443bf41ff830a0e9c2168435183607fc42e827b11221bfc0fd85ab01661af4363867b0cde19d41a3889683ff306c0c280cb04f607fa119c02b112608cc447818f04f62952119c185085a31a4114822d0b12397421d85e3113e32b43b68c69044108a67f781848443061444b80cb128906ce57c818481a3306c53340999dbe218201cc0390132000c0688c1b04f606cc53b8b3114c906ce2d481850072161c087c2410d19034608781850072032c4a78587127e020e12088f68073034401c810f11220a7c0418184821f026413d800281a300e437086e30132000c0c2885d1836298c447888d04f60a844488083848a228201cc03900560264001893b01a202640018039005609ec49d810f207e020c2c68099000600e4015827b12760c2c1d28c5d1fa61d9411481b2821f00e401580990006035e06b871318b9026601c802b030a0b4c06780cd044202640874221844222ec42e4221807200ac82682f111761c4c6dc410f911e03463b087631b71026666986cf19561a540c24039830a00e4001810f01a2026443b80cf0672223a068c22101330264068894e8443043c4e9827f0bee21dc01c80030b520ce45438057030a290452e83c314b5043e0c28445021e08841198a8708ee015c11cc54d03f508ce01c8003021e02640c283f115fe253a110c0390006043c14381850eae2c3a087ca7701a300e4001818507e210a410640998072000c06681848073026401c8a950132034401c81850176)))) (q (q (ReplayFast.packedGroup 6 0x274404740398006012c13d80530072075c01584a30136004c286806300b60bb405080e902b20ad400f80af81960c2c28140a1800616640b28e148137012c001809b05be0b9c13d805300261434031805b005602842518c1b003e032c28180a90b42074a050c59902ca389412f8e14813700ac74e809184f6057a031c27b00c6016c172802b0096004c001850d00a6032c0478c1b094600e40eb822b1c75023e025801f0005018e025800305ca00ac09f80a90a05016e76f802a809700ac27d804b00563b7c13d802b2156016a026c04d1cb1016e17384fb1cb213ec026827b0056128c60d82df05ce0ba427d801305a638bc7368d051c1205c407780e9090e3a44185805b1d12018c7548d15017a217a02dc539028d01366a481ed1c85012e76f8e98808709ec012402b84f600aa01cc4ed030100ae01581cd00560b94001804b01ca00e40ad806905d20b9427d80130006010c0b385a70a05010e52b8887110622240368f488057000c0258039005613ec27881f11be6426c1738ed70ae226a4003824b049211543fc8407008601340b381691966140a025c03909f6000c025805b09f20b9c2c7405b80960b941748d92809700e427d80870096016c1748db280b7002c01584fb0072021c0258d1f1b6226a460d8571013e08940098d79011e3284094841d02f6016c307888710fa0e74441408f89f600ac01c8087009635e468f8db11dae26a40038571013e359c112805f00d633dc6a381731af215ec22a848f090604e46d580430a7213044594087801608940048003015201a46dc805c809700e400184fb0a06028404f8c8f00d213c201cc02b063a13ec0018ed501ea05640af846909c628540478709004a071c170804b007230ec04380ad186a027c281408789f630ec009824b010d012e001809103e2012c173817b191102466128169184d012e626816918c500e66118038805700ac27d804a810f000c28685030196007a02ec4551c21014e27984ed16d9012e025805305d20f12029c14f0005012e00182e505ce01260c1858f03de14cc699403998420092015c02b02f6057a015c00309f600ac1e982e700ba357a015c2e505d205e2012ced50c01003605b8160801300e400487fd0072002400686ef048202440658723004a3d04400400d80720024048847108be00342bd89d304fe430c3f8802b10020096061802504621ea2015c1f51e9d003601c800900021c8a004c02b0122111401c847101be003407080cf001202bc061838d0382021c197908d00a601243f1883b101e012c0fd837f1059014e04880cf01c2037c00480af071a111401c809b01860704043908d08e20cbc015800d017e1ee43d6804b03f60dfc3da40498122033c07080df001202bc1c684450072030c0e08087211a0804112802b001a08c42c486c10096014a004d01900720244066809b019e111439c873d0db24284861872d0166031c00481ef04fa03740708dc701be37c402482650baa1c5c0c38e468013003406e80e10012108473e871d0b56022c0c4871e818f09f406f80db01ba012413285d50e2e08646da40b381b6038473740af8122026c0678471001a0024386832f08ee091c409822f1045026e04880af019e11c404d832f0e0d026e04880af0b52171c222803908e2036c22f80e10b0220ec2f6809a815f10b41fd820c813739f40888e488093037c07084508083058c691402b812210b4059802b00921f7c06b8789008206dc066871f017e0a2416c863d09aa3bec3e680cf08ee1baa024c091019a00e404880b30056111406f80e100921cd43cc838d013617bc075829110ee000c0b58180809300ac06f800d01c20024024838d08a21c5c13f82bf036e000c38e84ed044e272a024c091019e00e4015842d088a003400485ef018e1cf438680af150e1f5c0db804910620e0c283800309da0d7a063c091005610b407580410e2e21dc65b8784808306dc14884d1008100ae04880b30056033c375835d018d00ae048802b01aa03347a1873c805700e4048844501aa17bc0668f43085a0034004802b057632dc38e402b8e6a035423680db08be00ac00184f7038a13b438880e51b6503ae06d80e1044a0f1206ac0df01c20962059c0d50122033c07d80b3059a041c16b80ea820f1e140c086e7010e2a1c86c80490f6a0df43d840eb81d60b343ce884f044e16ac21681b705b23eec31b40fb812210b407d82d7196e215a07dc0d50122033c07580fb0e1a091438340fb81aa021c01c8091088a17bc06780eb04ba11b423382cf058e406429180fb01be03747078de1030e3a6a07dc0fb048a0b1c3ce40fb801a00243e382c7015d03ae13f828105060a1c07589d30e1903ae05986e7148e1e1206ac0fb0122035407580dd01c2041c13f82810e36165c0458222820f024439a8445007217c404880db01c2406439c81790462065438d824d0e2103ae04880eb01f61cf4122873881f7033404840eb850a0a1c39e40d784761f8a06ac0cf0db103460438692818f033438f40bf8fce02cc3d2409b81be0384429838d0fbd024606f80e10122026c00980bf0e620e3405987db0f7a0b5c42340bf8046211a059c59701ba038416580930445026e01c80130fe9024601c80130fea212c0488293051a0a1c39887bd10ee1f6a048c81b2112211a02ec1111a99016611b80e50372) (q (ReplayFast.packedGroup 6 0x7bc70a40a5814a3502058cea30ae2086c4e840af804640f2055c9311256063c42d40a59b3607bc7204097802624cc0118a06812b004c4d280231749024e009899b00462e6a047c27101e901fe0e681cf00fe007c001407f8012018403f408d832606440624087803a032c0074015802a2e6a042c86d019e26aa00fc4bb0046007a041c227047625b2011c02304ba04ca011c013019a02142ec808d019a021c042800301060b4c0098023146e03940478c0f057e244402b8b0503aa0a3c0da83ed03e5023e00180cd002602140118a3703720a4c4e584f317d9015e302859700ae1142042c083010e02341268085057e08740ec859701fa00240084085810e0334041808d05a6004c2f6892708aa15a411d8c0f18020a4c0428e7503da09ac72440838106004c066802316a1021e0668013010d023600980cd0192008c48e408989ae122c27e40838106000a043c02316fd020e06682d3004602d400480130106303c19c8e9f18ba3002041c2d304fa008c05a80131d3e020c00990a104c9020e011801317da13cc113828b1c962c1203ecc5d08a9015e045819d044501562438564804f023460d827b0012110c04185c314d1003e02a88710026007400788e9087209ec46c82311241003e013892300aa21c416680271246015443882d304fa0b1400780c5033e015c2288573011d015604382ef11d1009e04388e90632009c46c808711d221dc0c08f43051a22cc28286d70c7e089c16c81b10005009e04388e9004e030403e80930302163431686d10c4e3a9a013c903004e021c47482870b5a015c48683c300aa22ca043c027088a0b4c0a340278026007600e82d30ba62faa00ec00304fa009c4d98f430039009e0438bb4803b2ed4013801d10ee022200ecbb5003a02264d980878046302a00ecbb51606060414488b1044e021c00e8027976a2df458182831162009c16c823b1815009e5da8b7d160618d431b862b1956009c7674087981a0c445da408588620a4c2d4861480cb134c032400b801641ea041c00b106901fe00585ca80ef002c058402f801600ba03ac00b01290046005801080a7074401c402d8026005c0168bef00a626844838c1b167e1624041827b16e1014e0098bef002e032c483402d805a100c009805300ea266c60d903516722bcc11a82a1025901d620182410cda0682029c587005a16a4087402d802e004c480827b11a208c412288bf053e306c43440178616005c0298076802f00b402980970006002462e8075002e089412589e703020fd4195843101a61b1c36189ef09aa19bc33f80ab076a16740d682f7095612bc2e289e306ee0ea203ac053005a002462e807500fe000c0098a2d045a13b4242407f946a28bc0558eef07ea28f44ae893480eb00b4029844500ea0b4c0c5407580060fec116858909da10b47d8402d80162c640298f3b002e00242e7807504960894001811b005a3a5c0cc807718de01fc037893113ce0b8c519407fa1161ab46558695218e2892016c11b00fe28fc5188a17005a288a03fcbfd10fe31bc7df868d13ed01d600b824b1e76014c13d89cf00ea24c44f38a31139227d203ac27b002e00240e88f3b08aa092c029809700ee178c71a822500060b6c1d680af1fb6383c724825f02ca121408a403384da09ac0a74017815201a400580a90066002462e830b01d23e4484a827b002211540428075015a0f5c01c802511ea0b7c03f84d7041613f400b8fc080ff021c001405380fe0424029407f8212074403f8333049609ec07480a504260bb404484a1213215240af80a900be06a4719408980fe092c0e8810901d2029410a80178016092c0e882ed042624ec199800905fe03a422a80a9212a00cc02f8f1d00d6005c02181dd0112151422b81a90205022624a85650a1e313a03fc27b001201fc2ee808901ea056417381d1021202dc00b810a816f066c0ce8f1f0a5602dc25089fc816f132476e8562815f002c29582aa8113177403f82e703a20424057810b0112028a057c00b001241ec035801703c6116c2318469099213f42b540a38202115c0914089801600242ee81d100fe0b9c6dc845505b60424044811f18c201ac22b849c8113068c02f810a80ff042407481d1015e042403f808903a203a410a81d1016e02a484a803300be010c0514089827602a203fc10901d20744617810d00fe0f5404480b700860bb42a481a480ff0424074807f03a2043400480b90112426405f805f02be074405b81a2817f002c52640b9874200f423f83348113042407481d1015d01fe0e8810d185e0f641f483e707be127c0448327061e01fc05740b780160024154807f01523c7400b808503c602b4234857501670f5c85340af8016002408485cf0152383400b85bb0219029616f85b50016002401982a706660abc60a808b0566000c0ac801105ba017c0ee80ad02fe0f6408690990b72429c17d8277010f021c27c40a183c60f4a04dc1190172282a047c61f10ee07941c6406384f63b72022c00b1d4900660e58c35186601b40308d8919de1a046c98d61008a153c0318d8f0d360d5c0c680690bfa006464d40638abe153c6c5842f1b1d016e22480a480970b9c12840398006004c025850d0072306c00f80af00a703a40154039805603a4025800300720b6c009850d00b600ac7608005049e0eec28183dd0196) (ReplayFast.packedGroup 6 0x237a011c01301323b7c7608015004600bc2798d491c5e39fc03c81bd0b063c2c007402b802600c402780190056247c2f885ed02f6000c28b80e902c209f40198074805709f4009804f00560efc2f683db04c900ae018803d00260054015800301ca013c00c80e9009613ec2ab806500b201740498d211b5201e4333808480bb004c017886500f2348202cc0e5037235ea025c031007a0054015800301ca13cc00c8031001635e40358dab0256045c6c68d57040e012a00ac0130029013e07480590062006412d800304fa013c02e8e108127393c5d64059806200f40158019123e03b404980590005024e018803d042200c448f803d0026006404985a31309024e015823d0196254c0018edf035d021600980ac803300640014075802617b422a81271f39006601880e3010a024c074803d0026026c00c807481270214018825a810b073c0714083888e17141fe8e4f10d901ae48f8b8080af03a476f813d00fe013200ac0150126008c0678868807b004c09785ec8063004c2f68653006200f40018013004626d411d85ed0be209f403586050a8a015a035c013001231744d589b512d21214279899a80af002462e84550026008c2f685f10a9e145c4ad81b11c5e13cc049403d8062004c2f685f10012015c01e405584e2384201ec0230106004c2f685f10012002c13e800318ba01ac0428055133e08bc863803d1329021621683fb0b1232a43608fb10d5a13cc75c806f0cea03343208265131a255c18a82890362146a035c00b12da259c4b18671218e258401ec6c7081e00f4337867505ee37ea018c0130bda17c4004803100af317422a827d00060ebc30280570a8a09c470885f301d100c6035800b010a000c018898912be08b407884848063004c04a8bb70062024a04ac00307e200045cf822f218e2e4c363841b09aa25945d44085801231744c18001176101ae00986530bd900a601489c519460c34035401d803a05942cc407784e242aa039cdb11c8607bc6a44055935e008c5d8402f810a260a015c097015e01ca00dcee10789002e001805500123b3403b83d3005e120400d8e11012a002c051401b80ee00bc22c8ecd00aa0f4c015801302ba17b400d85f080ef3b3401580090026054c22a80a504fa17b42f8847d0a921814263803318ba0952017cecd005601541e9802f028a025477b80a2805f3b3402a83d30056002400980b70172139c0b48c3f188202ec2f685f10aee00bc03b40b99d9a01541e9802b0012004c13e80bf0bda17c42bb8553005e31f403bc253097201dc1368e10814b00ac05c401b897e006a015cecd014a0b7c13d82e700aa00241e9817b008a057c01540559dc60154173827b063a034c85580a70049034e02a80a505d2000c7718ecd1c2101567718013000609f413885410be215742a4855300aa384205dc0251c2102e60098540815b239c011886e811702b404586108167008c1f040a798ce31040f88c28803b007470f40a58aa600e2050c2570141028e1748fa8812b157c277408788aa096c04d8e5c80eb3a7c000893300e740e4194401d9a6207b470a400f801e007404380cf130d01c603a822280d7004c0358023017226444cd8379012901ae2b38015802a25fa02ec60d11ea000c002827d0c1a0f4c139805104ae13ec009854500d6017479f85df0bd901ae27d8545000a09f400986050bd901762e0804680a3029c76e804f84e20f4a00cc0e5003100860098bad1da6239a00dc517069a3e8c129400788b61fe2002c00503a213ea002c06308fa00140398eeb04f6077c173800703c6081c02f806b009e000c1698021003638d40b18e0e803735ec6d78d5b003633ea010cda91c52058c701400780e63bac1738e6e800b01cc0ef8007000a055407f400780e63bac02e81df04f602cc0f18039004e0b6c17380170012013c00380f710fa21ec05d81d7014a316c62c84d702c1001e22b81050042028c00380710a8e014205dc87d10f60a5c42d40b380e63bac02e81df0072009c173827b0026005c2738249009e055420e80ff0a2639bc10380f710fa2214441888710b6046c1d3826916860d1c741405d88fa3bac059800300ba027465d8163198502ce690809d194901ce23e827b1dba077c77583d303c6306c01a88f480bb34c40b18d2a809f09ec24084fd03be15ec737831d1912135a01ac00305d200ac17380390bc6155c2a9827b002e151416f801308fa115c0ef803507a603fc00383b103c601cc289804700ba06a40e181a5009e017c0798337061e104410a8c731826126202ec175008e017412080d3034e22bc45380bb116d017645a8ad7031e2c02023cdf50b62364201ac47d03be079c1e9402b85d2000c17384f905be00d4023827b005613c402781ed1c22060c02e830302f63b5c2b880b30ff100d601a80478bc600aa01ac01700060ba417384f905be011c0098035005a08fc120827b097a0a6c27881f103da38440c184550ae21fe40a98407029a01ac06a838503d5035647d88cf053e219a01ac01705d2000c17384f905be011c13d803506e5034e120885e803f00e400f4057857e015a00dc1170035033600b90a08193076412a405581de3bac02a40c782f60572062c36509bd026e08e809a818709d44bd40bf802611042f68c428173033c05c88ef06fe23f205cc38506f623c205bcd7b1a62))) (q (q (ReplayFast.packedGroup 5 0x1a471a816300be0086003800b0346005c67e401d800e002c2c78551037500660058e6f11ea095410283ca802f05f405e82d512a5001e0018007002e006413d8039039225ba00cc01709b609f40b0801c802f005c0108007018e072c04680171dbe09c4007401784fa056400381cb0071001e00b8007003a09f2003c45500323b7c06180170016001c004827d04da09c4005817b0af6006c0ae8c5d0ada095412d80f900e1001e2418489000e158c2b580c505c1006600b827d003209c41368009008a3b7c007401780c6002c13d8ed502be0564061845908d205ec17080ef0ff2008c1768025002e224a012c00b04f605640af846902f61164077802305da0784012820703560e2c01c4025816e01cc0b48c41187e02ea011c2db055e0282010c27b003b007401080231f1603a2011c01d091a09c402b801d00061234136800901d23b34022802280430074001814302821234138826d001203a402b804500460f9484e8271212e0024340820301d200dc008401f80160c942fc8f68803b09c40058e6e8033122430d400f8016007c040400b801e00e4007801d1dbe3b042f1800b016a0b9c16f8013003203a4785827b0132005c001802109e600b40378905031e2dba010c017016a39b42708d050d8e0d040d380d509aa04d4016401d801e002c05a803505ce00ac1e98271063a029c021400b801e00e400780270042003c2f182e705be0ba4001800b1dbe009402680ef003a1164048402584f601dc18e84a300063b7c04c80ef01d20c040128427067e00bc01e80311a0a382463f8e6d18f600ca01ece251c3e34c46288c531bd2027c019c86d10ea218c03384310b5209848074031800605946fa8d2b013e21cc279802c805f02a479f81311a0d00966258c5502ca3202005c00f05ce0ba4005803500560f4c0478271063a00940ac83d7042a070c04583bf015500ae0bd8090804300140074019801e0b9c77583d3006a09c476e400f8006003c27d85451dd609f400c8031002617b423e860504aa039c0288046801f00c401e801504fa00ac00c800b0046003c279802f00421152017c05500e500861d5827d003200f401880130be217b40598441069a049c213826509ca384427c817b04aa03641a2400f802600c401e800b003200ac0118015218e1b1c26a800f0756008401f813905fa184c20385f11dc21da40bd8fb9017e1552010ce9f0002261409a897c801f004c00a90c70d8e19bc26a84330042020c09a83770712003c2b2802f171a0fdc46f402f9e16052c03d819d1c21008e00a8ec11dbe026401184f3218e10cc6a486c709aa19bc0108083026a0ddc8018b8d00f2) (ReplayFast.packedGroup 4 0xf747608e6f11ea0324135825504b60224103801700fe0114008806d00c200a4745400f80063b7c00783bd02720f7423e80170016000c012827b001a004c515806d002a3a7c279800119ce3a04745809d062e219a007c0031dbe009413d80070016123c7708769078a09e423e825504b60af400b81cf001d0096004807d001a02a4005827b004e321c67480071c1e3224001802b04d609cc00f8e75084e00946db816302ce38d474c84fb011213640ab81cb0ab604947418e8d062e016a015c00b1cde009601280e8804f000c13d800d0016274c298826b01a202a422a82531cde009609e8eeb0035008e006800b19d10036001800d00063bac09f8edf0037001c0058e0f1d32059471a400d801a01a400b400d801a002c01184890035008e00588f4801b0504006800300430b940028017800e002c2c7801d0b5d00360a080070016008c03480171886000c0068048802f01a402f8023028215c4058821b004a00ec12982070006005c0104025804615c410d80b100d2017c0a080030042005c09b85da8043001c0058c571bd6003400e4017800e068c0058dc50042005c0b18d028047000c0058141000e383c011805f00d238d40b18255001638d47378209040e081406080211ce9008e00581411cde001c707803b04a6081c1028e7513a6)) (q (ReplayFast.packedGroup 3 0xc003800b11ea383c1728005003900360008003001a0084001800b078a3f7400b805300010036001800980163b7c0748eeb001e006a000c27d001200040018007001634b46158c2d1a46059c6a584d709fa002c0008003000e34b40048d2302ce352c2448d4c80130024000800b01d23bac03f8d4a801300240008003000e002c69684e91a6500260008003000e002c69680411a6500060048455004a09ec006800b002600447758e6f004623d400c826b013a089474f801f010a00047a088748023002c0018009004a09ec00d8e9900fe021a007c07f1d310026012800304f60034004800b0756003c1df83c107ae) (ReplayFast.packedGroup 0 0xc004800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25378 : (runProg 6 (evenMask 217) (s25378,get4 s25378 0) p25378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h58 h62 h64 h70 h72 h78 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4586,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1383,(R Z5374 u102 102),Z1383,Z1383⟩,⟨(R u43 Z2251 43),(R Z5854 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3439,Z7618,Z3439,Z3439⟩⟩,⟨⟨(R u43 Z522 43),Z4943,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1573,(R Z5467 u86 86),Z1573,Z1573⟩,⟨(R u113 Z2549 113),(R Z6696 u58 58),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3756,(R Z7829 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z984,(R Z5031 u102 102),Z984,Z984⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5574 u124 124),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2787,Z7102,Z2787,Z2787⟩,Z4107⟩,⟨⟨Z1158,Z5270,Z1158,Z1158⟩,⟨Z2055,Z5746,Z2055,Z2055⟩,⟨(R (R Z2997 u90 90) u126 126),Z7440,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4640 u102 102) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1411,(R Z5393 u102 102),Z1411,Z1411⟩,⟨(R u45 Z2311 45),(R Z6174 u74 74),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3570,(R Z7651 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4963 u86 86) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1590,(R (R (R Z5485 u86 86) u102 102) u124 124),Z1590,Z1590⟩,⟨(R u113 Z2605 113),Z6789,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3828⟩,⟨⟨Z1002,(R Z5051 u124 124),Z1002,Z1002⟩,⟨Z1862,(R Z5664 u102 102),Z1862,Z1862⟩,⟨Z2834,(R (R Z7200 u58 58) u74 74),Z2834,Z2834⟩,Z4212⟩,⟨⟨Z1193,(R Z5291 u102 102),Z1193,Z1193⟩,⟨(R u72 Z2094 72),(R Z5767 u102 102),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z3076 u58 58),Z7469,(R Z3076 u58 58),(R Z3076 u58 58)⟩,Z4418⟩⟩,⟨⟨⟨Z187,Z4692,Z187,Z187⟩,⟨(R u26 Z1429 26),(R Z5419 u86 86),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6344 u58 58),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3620,(R Z7710 u58 58),Z3620,Z3620⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4995,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1612,Z5521,Z1612,Z1612⟩,⟨Z2670,Z6825,Z2670,Z2670⟩,Z3875⟩,⟨⟨Z1029,(R Z5212 u86 86),Z1029,Z1029⟩,⟨(R u45 Z1892 45),Z5687,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2866 u64 64),(R (R Z7270 u58 58) u74 74),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4254 u86 86)⟩,⟨⟨(R Z1226 u8 8),(R Z5315 u86 86),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z5790 u102 102),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7507,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,Z4498⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z4925,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1480,(R Z5449 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3689,Z7803,Z3689,Z3689⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5013 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1656,(R Z5548 u124 124),Z1656,Z1656⟩,⟨(R u113 Z2720 113),Z6875,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4062 u86 86)⟩,⟨⟨(R Z1094 u69 69),Z5249,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2021,Z5719,Z2021,Z2021⟩,⟨Z2886,Z7413,Z2886,Z2886⟩,(R Z4322 u86 86)⟩,⟨⟨(R Z1301 u90 90),Z5352,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2234 107),(R Z5822 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3298,(R (R Z7566 u58 58) u64 64),Z3298,Z3298⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4600,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1389,Z5378,Z1389,Z1389⟩,⟨(R u107 Z2272 107),(R Z5861 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3465,(R Z7628 u58 58),Z3465,Z3465⟩⟩,⟨⟨(R u107 Z547 107),Z4948,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1577,(R Z5472 u86 86),Z1577,Z1577⟩,⟨(R u113 Z2553 113),(R (R Z6712 u58 58) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3761,(R Z7838 u58 58),Z3761,Z3761⟩⟩,⟨⟨Z989,Z5036,Z989,Z989⟩,⟨(R u107 Z1815 107),(R Z5581 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2807,(R Z7150 u58 58),Z2807,Z2807⟩,(R Z4111 u124 124)⟩,⟨⟨Z1162,(R Z5274 u124 124),Z1162,Z1162⟩,⟨Z2063,(R Z5753 u102 102),Z2063,Z2063⟩,⟨(R u43 Z3009 43),Z7447,(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4378⟩⟩,⟨⟨⟨Z139,Z4656,Z139,Z139⟩,⟨(R u26 Z1415 26),Z5399,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2330 45),(R (R Z6228 u58 58) u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3579,(R Z7676 u58 58),Z3579,Z3579⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4969,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1600,(R Z5490 u86 86),Z1600,Z1600⟩,⟨(R u113 Z2617 113),Z6794,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3854⟩,⟨⟨Z1006,Z5194,Z1006,Z1006⟩,⟨Z1875,Z5671,Z1875,Z1875⟩,⟨Z2838,(R Z7223 u74 74),Z2838,Z2838⟩,(R Z4224 u102 102)⟩,⟨⟨Z1198,Z5297,Z1198,Z1198⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5771 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7477 u58 58),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩,Z4474⟩⟩,⟨⟨⟨Z300,(R Z4700 u124 124),Z300,Z300⟩,⟨Z1444,(R Z5424 u86 86),Z1444,Z1444⟩,⟨Z2478,(R Z6397 u64 64),Z2478,Z2478⟩,⟨Z3654,(R (R Z7732 u58 58) u64 64),Z3654,Z3654⟩⟩,⟨⟨(R u16 Z783 16),(R Z4999 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1616,Z5527,Z1616,Z1616⟩,⟨(R Z2678 u124 124),Z6842,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3879⟩,⟨⟨Z1037,(R Z5216 u86 86),Z1037,Z1037⟩,⟨Z1949,Z5694,Z1949,Z1949⟩,⟨Z2871,(R (R Z7288 u58 58) u74 74),Z2871,Z2871⟩,Z4268⟩,⟨⟨Z1236,(R (R Z5319 u86 86) u102 102),Z1236,Z1236⟩,⟨(R u43 Z2216 43),Z5797,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3232 u64 64),(R Z7521 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4514⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z4929 u102 102),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R Z1490 u30 30),(R Z5454 u86 86),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2515 113),(R Z6568 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R Z7810 u58 58),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z5017,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R u94 Z1666 94),Z5553,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u62 Z2742 62),(R (R Z6883 u58 58) u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z4076⟩,⟨⟨Z1108,Z5253,Z1108,Z1108⟩,⟨Z2038,(R Z5726 u102 102),Z2038,Z2038⟩,⟨Z2891,Z7420,Z2891,Z2891⟩,(R Z4330 u86 86)⟩,⟨⟨Z1306,Z5358,Z1306,Z1306⟩,⟨(R u107 Z2239 107),(R Z5827 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7576 u58 58),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4612 u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1394,Z5383,Z1394,Z1394⟩,⟨(R Z2294 u124 124),(R Z5870 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3491,Z7635,Z3491,Z3491⟩⟩,⟨⟨(R u107 Z556 107),(R Z4955 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1581,(R Z5476 u86 86),Z1581,Z1581⟩,⟨(R u113 Z2557 113),(R Z6751 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3769,(R Z7844 u58 58),Z3769,Z3769⟩⟩,⟨⟨Z993,Z5041,Z993,Z993⟩,⟨Z1837,(R Z5655 u102 102),Z1837,Z1837⟩,⟨Z2818,Z7163,Z2818,Z2818⟩,Z4190⟩,⟨⟨Z1176,Z5280,Z1176,Z1176⟩,⟨Z2080,Z5757,Z2080,Z2080⟩,⟨(R u107 Z3037 107),(R Z7451 u58 58),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4392 u102 102)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4670,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1421,(R Z5405 u124 124),Z1421,Z1421⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6304,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3595,(R Z7684 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4974,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1604,(R (R Z5496 u86 86) u124 124),Z1604,Z1604⟩,⟨Z2646,(R Z6805 u64 64),Z2646,Z2646⟩,Z3861⟩,⟨⟨Z1018,Z5202,Z1018,Z1018⟩,⟨Z1882,Z5675,Z1882,Z1882⟩,⟨Z2843,(R (R Z7236 u58 58) u74 74),Z2843,Z2843⟩,Z4234⟩,⟨⟨Z1203,Z5302,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5776 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7484 u58 58),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4482 u102 102)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z4712 u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1460 u90 90),(R (R Z5428 u86 86) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2486 u80 80),(R Z6485 u58 58),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3674,Z7759,Z3674,Z3674⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z5004 u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1623,(R Z5534 u102 102),Z1623,Z1623⟩,⟨(R u49 Z2688 49),(R Z6847 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3883⟩,⟨⟨Z1044,(R Z5221 u86 86),Z1044,Z1044⟩,⟨(R Z1967 u6 6),(R Z5699 u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2876,Z7401,Z2876,Z2876⟩,Z4280⟩,⟨⟨(R u72 Z1247 72),(R Z5323 u86 86),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2224 43),(R Z5804 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3237,(R Z7529 u58 58),Z3237,Z3237⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),Z4933,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u94 Z1497 94),(R Z5458 u86 86),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u113 Z2519 113),(R Z6626 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3715,(R Z7815 u58 58),Z3715,Z3715⟩⟩,⟨⟨Z941,Z5022,Z941,Z941⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5560 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u62 Z2751 62),Z7074,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4084⟩,⟨⟨Z1150,Z5259,Z1150,Z1150⟩,⟨Z2046,(R Z5731 u102 102),Z2046,Z2046⟩,⟨(R u113 Z2928 113),Z7424,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4346 u86 86)⟩,⟨⟨(R u26 Z1321 26),Z5364,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2243 43),(R (R Z5832 u102 102) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7586 u58 58),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4628 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1407,Z5389,Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z5992,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3528,Z7644,Z3528,Z3528⟩⟩,⟨⟨(R u16 Z566 16),(R Z4959 u86 86),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1585,(R (R Z5481 u86 86) u102 102),Z1585,Z1585⟩,⟨(R u49 Z2579 49),Z6781,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3823,(R (R Z7851 u58 58) u64 64),Z3823,Z3823⟩⟩,⟨⟨Z998,Z5046,Z998,Z998⟩,⟨Z1853,Z5659,Z1853,Z1853⟩,⟨Z2823,(R (R Z7172 u58 58) u64 64),Z2823,Z2823⟩,Z4200⟩,⟨⟨Z1184,(R Z5286 u102 102),Z1184,Z1184⟩,⟨(R u72 Z2084 72),(R Z5762 u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z3047 u124 124),Z7465,(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4406⟩⟩,⟨⟨⟨Z176,Z4680,Z176,Z176⟩,⟨(R u26 Z1425 26),Z5411,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6332,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3616,Z7693,Z3616,Z3616⟩⟩,⟨⟨(R u16 Z727 16),Z4991,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1608,(R Z5502 u86 86),Z1608,Z1608⟩,⟨Z2661,Z6813,Z2661,Z2661⟩,Z3866⟩,⟨⟨Z1024,Z5207,Z1024,Z1024⟩,⟨Z1887,(R Z5682 u102 102),Z1887,Z1887⟩,⟨Z2859,(R (R Z7247 u64 64) u74 74),Z2859,Z2859⟩,(R Z4242 u124 124)⟩,⟨⟨Z1212,(R Z5307 u124 124),Z1212,Z1212⟩,⟨(R Z2178 u58 58),Z5782,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z3153 u126 126),Z7490,(R Z3153 u126 126),(R Z3153 u126 126)⟩,Z4490⟩⟩,⟨⟨⟨(R u72 Z336 72),(R Z4728 u124 124),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1464 u124 124),(R Z5445 u86 86),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2507 113),Z6502,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3682,(R Z7764 u58 58),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5008,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5541,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2713 113),Z6870,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4054⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z5228,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z2008,(R Z5709 u102 102),Z2008,Z2008⟩,⟨Z2881,Z7408,Z2881,Z2881⟩,(R Z4304 u124 124)⟩,⟨⟨Z1292,Z5330,Z1292,Z1292⟩,⟨(R u107 Z2228 107),(R Z5811 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3260,(R Z7545 u64 64),Z3260,Z3260⟩,Z4532⟩⟩,⟨⟨⟨(R u26 Z475 26),Z4938,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1518 u77 77),(R Z5463 u86 86),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u49 Z2525 49),(R Z6682 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3722,(R Z7821 u58 58),Z3722,Z3722⟩⟩,⟨⟨Z967,(R Z5026 u124 124),Z967,Z967⟩,⟨Z1742,(R Z5565 u102 102),Z1742,Z1742⟩,⟨(R (R Z2783 u86 86) u102 102),Z7079,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z4100⟩,⟨⟨Z1154,(R Z5265 u124 124),Z1154,Z1154⟩,⟨Z2050,(R Z5740 u124 124),Z2050,Z2050⟩,⟨(R (R Z2993 u124 124) u126 126),Z7430,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R Z4354 u86 86)⟩,⟨⟨Z1360,Z5369,Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z5840 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3339,(R Z7610 u58 58),Z3339,Z3339⟩,Z4574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4588,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1385,Z5375,Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z5856,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3460,(R Z7621 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u43 Z531 43),(R Z4944 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1574,(R Z5468 u86 86),Z1574,Z1574⟩,⟨(R u113 Z2550 113),(R Z6697 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3758,(R (R Z7832 u58 58) u64 64),Z3758,Z3758⟩⟩,⟨⟨Z985,(R Z5032 u102 102),Z985,Z985⟩,⟨(R (R Z1782 u66 66) u102 102),Z5577,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2795,(R Z7106 u64 64),Z2795,Z2795⟩,Z4108⟩,⟨⟨Z1159,Z5271,Z1159,Z1159⟩,⟨Z2057,(R Z5747 u124 124),Z2057,Z2057⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7442 u58 58),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4646 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1412,(R (R Z5394 u102 102) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R Z6176 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z583 16),(R Z4965 u86 86),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1591,(R (R Z5487 u86 86) u102 102),Z1591,Z1591⟩,⟨(R u113 Z2613 113),Z6790,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3829⟩,⟨⟨Z1003,Z5053,Z1003,Z1003⟩,⟨Z1863,Z5667,Z1863,Z1863⟩,⟨Z2835,(R (R Z7201 u64 64) u74 74),Z2835,Z2835⟩,Z4214⟩,⟨⟨Z1195,Z5292,Z1195,Z1195⟩,⟨(R u72 Z2095 72),Z5768,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z3077 u64 64),Z7474,(R Z3077 u64 64),(R Z3077 u64 64)⟩,Z4420⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4694,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1431,(R Z5420 u86 86),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3633,(R Z7728 u58 58),Z3633,Z3633⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4996,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1613,Z5523,Z1613,Z1613⟩,⟨Z2673,(R Z6827 u58 58),Z2673,Z2673⟩,Z3876⟩,⟨⟨Z1030,(R Z5213 u86 86),Z1030,Z1030⟩,⟨(R u109 Z1930 109),Z5688,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2867,(R (R Z7276 u58 58) u74 74),Z2867,Z2867⟩,(R Z4256 u86 86)⟩,⟨⟨Z1232,(R Z5316 u86 86),Z1232,Z1232⟩,⟨(R u43 Z2212 43),(R Z5791 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R (R Z3183 u30 30) u58 58) 62),(R Z7511 u64 64),(R u62 (R (R Z3183 u30 30) u58 58) 62),(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,Z4500⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z4926,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R Z1487 u30 30),(R Z5450 u86 86),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2512 113),Z6556,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3691,Z7804,Z3691,Z3691⟩⟩,⟨⟨Z883,Z5014,Z883,Z883⟩,⟨Z1658,Z5550,Z1658,Z1658⟩,⟨(R u113 Z2725 113),(R Z6877 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4064 u86 86)⟩,⟨⟨Z1096,(R Z5250 u102 102),Z1096,Z1096⟩,⟨Z2022,Z5720,Z2022,Z2022⟩,⟨Z2888,Z7415,Z2888,Z2888⟩,(R Z4324 u86 86)⟩,⟨⟨(R Z1302 u90 90),Z5354,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2236 107),(R Z5823 u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3299,Z7567,Z3299,Z3299⟩,(R Z4542 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4604,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1390,(R Z5379 u124 124),Z1390,Z1390⟩,⟨(R u107 Z2273 107),(R Z5863 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3471,(R Z7629 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u107 Z548 107),(R Z4949 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1578,(R (R Z5473 u86 86) u102 102),Z1578,Z1578⟩,⟨(R u113 Z2554 113),Z6742,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3762,(R Z7839 u64 64),Z3762,Z3762⟩⟩,⟨⟨Z990,Z5037,Z990,Z990⟩,⟨(R u107 Z1819 107),Z5583,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2810,Z7153,Z2810,Z2810⟩,(R Z4112 u124 124)⟩,⟨⟨Z1163,Z5276,Z1163,Z1163⟩,⟨Z2066,Z5754,Z2066,Z2066⟩,⟨(R u43 Z3015 43),Z7448,(R u43 Z3015 43),(R u43 Z3015 43)⟩,Z4380⟩⟩,⟨⟨⟨Z141,Z4660,Z141,Z141⟩,⟨(R u26 Z1416 26),(R Z5400 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2331 45),(R (R Z6230 u64 64) u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3589,(R Z7680 u58 58),Z3589,Z3589⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4970,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1601,(R (R Z5491 u86 86) u124 124),Z1601,Z1601⟩,⟨Z2628,Z6800,Z2628,Z2628⟩,Z3858⟩,⟨⟨Z1007,Z5197,Z1007,Z1007⟩,⟨Z1876,(R Z5672 u102 102),Z1876,Z1876⟩,⟨Z2839,(R (R Z7225 u58 58) u74 74),Z2839,Z2839⟩,Z4228⟩,⟨⟨Z1199,Z5298,Z1199,Z1199⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5773,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7479,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩,Z4476⟩⟩,⟨⟨⟨Z320,Z4706,Z320,Z320⟩,⟨Z1445,(R Z5425 u86 86),Z1445,Z1445⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6444 u58 58),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3656,Z7744,Z3656,Z3656⟩⟩,⟨⟨(R u16 Z784 16),Z5001,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1617,Z5528,Z1617,Z1617⟩,⟨(R Z2679 u124 124),Z6844,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3880⟩,⟨⟨Z1038,(R Z5217 u86 86),Z1038,Z1038⟩,⟨Z1955,(R Z5695 u124 124),Z1955,Z1955⟩,⟨Z2873,(R (R Z7289 u64 64) u74 74),Z2873,Z2873⟩,Z4272⟩,⟨⟨(R u72 Z1237 72),(R Z5320 u86 86),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u43 Z2217 43),Z5798,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3234 u64 64),Z7523,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4516⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z4930,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u94 Z1493 94),(R Z5455 u86 86),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u113 Z2516 113),Z6613,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,(R Z7811 u64 64),Z3710,Z3710⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5018 u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1669,Z5554,Z1669,Z1669⟩,⟨(R u62 Z2748 62),Z7068,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4078⟩,⟨⟨(R (R Z1116 u6 6) u30 30),Z5254,(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,⟨Z2041,(R Z5727 u102 102),Z2041,Z2041⟩,⟨Z2892,(R Z7421 u58 58),Z2892,Z2892⟩,(R Z4332 u86 86)⟩,⟨⟨(R u26 Z1309 26),Z5359,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2240 107),(R Z5828 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7577 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1395,Z5384,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z5964 u74 74),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨(R u107 Z557 107),(R Z4956 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1582,(R Z5477 u86 86),Z1582,Z1582⟩,⟨(R u113 Z2558 113),(R Z6758 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3773,(R Z7846 u58 58),Z3773,Z3773⟩⟩,⟨⟨Z994,Z5042,Z994,Z994⟩,⟨Z1838,Z5656,Z1838,Z1838⟩,⟨Z2820,(R Z7165 u58 58),Z2820,Z2820⟩,(R Z4194 u86 86)⟩,⟨⟨Z1177,Z5281,Z1177,Z1177⟩,⟨Z2081,(R Z5758 u124 124),Z2081,Z2081⟩,⟨(R u107 Z3041 107),(R Z7452 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4396⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4672,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1422,Z5407,Z1422,Z1422⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6310,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3596,(R Z7685 u58 58),Z3596,Z3596⟩⟩,⟨⟨(R u45 Z634 45),Z4975,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1605,(R Z5498 u86 86),Z1605,Z1605⟩,⟨Z2647,Z6806,Z2647,Z2647⟩,Z3862⟩,⟨⟨Z1020,Z5203,Z1020,Z1020⟩,⟨Z1884,Z5676,Z1884,Z1884⟩,⟨Z2844,(R (R Z7237 u64 64) u74 74),Z2844,Z2844⟩,Z4236⟩,⟨⟨Z1205,Z5303,Z1205,Z1205⟩,⟨Z2155,Z5778,Z2155,Z2155⟩,⟨(R u109 Z3147 109),(R Z7485 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩,(R Z4484 u102 102)⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4718,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5430 u86 86),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u49 Z2495 49),(R Z6487 u58 58),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3675,Z7760,Z3675,Z3675⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z5005,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1625,Z5535,Z1625,Z1625⟩,⟨(R u49 Z2694 49),Z6857,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3884⟩,⟨⟨Z1063,Z5225,Z1063,Z1063⟩,⟨(R Z1968 u6 6),Z5701,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2877,Z7405,Z2877,Z2877⟩,(R Z4284 u102 102)⟩,⟨⟨(R Z1249 u86 86),(R (R Z5324 u86 86) u124 124),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u43 Z2225 43),Z5806,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3241,(R Z7530 u64 64),Z3241,Z3241⟩,Z4526⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z4934 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1499 94),(R Z5459 u86 86),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u113 Z2520 113),(R Z6648 u58 58),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3716,(R Z7816 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z957,Z5023,Z957,Z957⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5561 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u62 Z2754 62),Z7076,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4088⟩,⟨⟨Z1151,Z5261,Z1151,Z1151⟩,⟨Z2047,Z5732,Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z7426,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4348 u86 86)⟩,⟨⟨(R (R (R u26 Z1329 26) u30 30) u58 58),(R Z5365 u102 102),(R (R (R u26 Z1329 26) u30 30) u58 58),(R (R (R u26 Z1329 26) u30 30) u58 58)⟩,⟨(R u43 Z2244 43),(R Z5834 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,Z7593,Z3322,Z3322⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4630 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,(R Z5390 u102 102),Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z6006,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3545,Z7647,Z3545,Z3545⟩⟩,⟨⟨(R u16 Z570 16),(R Z4960 u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1586,(R (R Z5482 u86 86) u102 102),Z1586,Z1586⟩,⟨(R u49 Z2588 49),Z6783,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3824,(R (R Z7852 u58 58) u64 64),Z3824,Z3824⟩⟩,⟨⟨Z999,Z5047,Z999,Z999⟩,⟨Z1856,(R Z5660 u124 124),Z1856,Z1856⟩,⟨Z2828,(R Z7189 u74 74),Z2828,Z2828⟩,Z4206⟩,⟨⟨Z1186,(R Z5287 u102 102),Z1186,Z1186⟩,⟨(R u72 Z2085 72),(R Z5763 u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7466 u58 58),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩,Z4408⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4682 u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1426 26),(R Z5412 u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6336,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3617,(R Z7695 u58 58),Z3617,Z3617⟩⟩,⟨⟨(R u16 Z730 16),Z4992,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1609,(R (R Z5503 u86 86) u124 124),Z1609,Z1609⟩,⟨Z2664,(R Z6816 u58 58),Z2664,Z2664⟩,Z3868⟩,⟨⟨Z1025,(R Z5208 u86 86),Z1025,Z1025⟩,⟨Z1888,(R Z5683 u102 102),Z1888,Z1888⟩,⟨(R Z2861 u64 64),(R Z7253 u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4244 u124 124)⟩,⟨⟨Z1214,Z5309,Z1214,Z1214⟩,⟨(R Z2202 u110 110),(R Z5783 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),Z7496,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,Z4492⟩⟩,⟨⟨⟨Z345,Z4921,Z345,Z345⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5446 u86 86) u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u113 Z2508 113),Z6504,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3683,(R Z7765 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5009 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 Z1652 94),Z5542,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2714 113),Z6871,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4056⟩,⟨⟨(R Z1090 u86 86),Z5230,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z2017,Z5713,Z2017,Z2017⟩,⟨Z2882,(R Z7409 u58 58),Z2882,Z2882⟩,Z4312⟩,⟨⟨Z1293,Z5331,Z1293,Z1293⟩,⟨(R u107 Z2229 107),(R Z5815 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3261,Z7552,Z3261,Z3261⟩,Z4534⟩⟩,⟨⟨⟨(R u26 Z479 26),Z4940,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R Z5464 u86 86),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u49 Z2526 49),(R Z6693 u58 58),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,Z7823,Z3733,Z3733⟩⟩,⟨⟨Z968,Z5028,Z968,Z968⟩,⟨Z1754,(R Z5569 u124 124),Z1754,Z1754⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z7080 u58 58),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,Z4102⟩,⟨⟨Z1155,Z5267,Z1155,Z1155⟩,⟨Z2051,Z5742,Z2051,Z2051⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7432 u58 58),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,(R Z4356 u86 86)⟩,⟨⟨Z1372,(R Z5370 u124 124),Z1372,Z1372⟩,⟨(R u43 Z2248 43),Z5843,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3353,(R Z7611 u64 64),Z3353,Z3353⟩,Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4592 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1387,Z5376,Z1387,Z1387⟩,⟨(R u107 Z2269 107),(R Z5857 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3462,Z7623,Z3462,Z3462⟩⟩,⟨⟨(R u107 Z542 107),Z4946,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1575,(R Z5469 u86 86),Z1575,Z1575⟩,⟨(R u113 Z2551 113),(R (R Z6709 u58 58) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3759,Z7833,Z3759,Z3759⟩⟩,⟨⟨Z986,(R (R Z5033 u102 102) u124 124),Z986,Z986⟩,⟨Z1784,(R Z5578 u124 124),Z1784,Z1784⟩,⟨Z2796,Z7133,Z2796,Z2796⟩,(R Z4109 u124 124)⟩,⟨⟨Z1160,Z5272,Z1160,Z1160⟩,⟨Z2060,Z5749,Z2060,Z2060⟩,⟨Z2999,(R Z7443 u64 64),Z2999,Z2999⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4648 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1413,(R Z5396 u102 102),Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R Z6188 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3574,(R Z7665 u58 58),Z3574,Z3574⟩⟩,⟨⟨Z589,Z4967,Z589,Z589⟩,⟨Z1592,(R Z5488 u86 86),Z1592,Z1592⟩,⟨(R u113 Z2614 113),(R Z6791 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩,⟨⟨Z1004,(R Z5055 u124 124),Z1004,Z1004⟩,⟨Z1866,Z5668,Z1866,Z1866⟩,⟨Z2836,(R Z7215 u74 74),Z2836,Z2836⟩,Z4216⟩,⟨⟨Z1196,Z5293,Z1196,Z1196⟩,⟨Z2102,Z5769,Z2102,Z2102⟩,⟨(R (R Z3078 u58 58) u64 64),Z7475,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4696,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1432,(R Z5422 u86 86),Z1432,Z1432⟩,⟨Z2435,Z6356,Z2435,Z2435⟩,⟨Z3635,(R Z7729 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4997,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1614,(R Z5524 u102 102),Z1614,Z1614⟩,⟨(R Z2675 u124 124),(R Z6828 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3877⟩,⟨⟨Z1033,(R (R Z5214 u86 86) u102 102),Z1033,Z1033⟩,⟨(R (R Z1939 u69 69) u102 102),Z5689,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2868,(R Z7278 u74 74),Z2868,Z2868⟩,Z4258⟩,⟨⟨(R u72 Z1233 72),(R Z5317 u86 86),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u43 Z2213 43),(R Z5792 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z7514,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4927,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1488 u30 30),(R (R Z5451 u86 86) u124 124),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2513 113),(R Z6562 u58 58),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3692,(R Z7806 u58 58),Z3692,Z3692⟩⟩,⟨⟨(R u26 Z894 26),Z5015,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u94 Z1662 94),(R Z5551 u102 102),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2726 113),(R Z6879 u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4068⟩,⟨⟨Z1099,Z5251,Z1099,Z1099⟩,⟨Z2025,Z5721,Z2025,Z2025⟩,⟨Z2889,Z7417,Z2889,Z2889⟩,(R Z4326 u86 86)⟩,⟨⟨(R Z1304 u90 90),(R Z5355 u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2237 107),(R Z5824 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3300,Z7568,Z3300,Z3300⟩,(R Z4544 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4608,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1391,Z5381,Z1391,Z1391⟩,⟨(R u107 Z2275 107),Z5865,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3472,(R Z7630 u58 58),Z3472,Z3472⟩⟩,⟨⟨(R u107 Z551 107),(R Z4952 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R Z5474 u86 86),Z1579,Z1579⟩,⟨(R u113 Z2555 113),Z6743,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3763,(R (R Z7842 u58 58) u64 64),Z3763,Z3763⟩⟩,⟨⟨Z991,Z5038,Z991,Z991⟩,⟨(R u107 Z1828 107),(R Z5585 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2815,Z7158,Z2815,Z2815⟩,Z4118⟩,⟨⟨Z1164,(R Z5277 u102 102),Z1164,Z1164⟩,⟨(R Z2072 u8 8),Z5755,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u43 Z3018 43),Z7449,(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4384⟩⟩,⟨⟨⟨Z161,(R Z4662 u124 124),Z161,Z161⟩,⟨(R u26 Z1417 26),Z5403,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6232 u64 64) u74 74),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3591,(R Z7681 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z4971 u102 102),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1602,(R Z5494 u86 86),Z1602,Z1602⟩,⟨Z2636,Z6801,Z2636,Z2636⟩,Z3859⟩,⟨⟨Z1008,Z5198,Z1008,Z1008⟩,⟨Z1877,Z5673,Z1877,Z1877⟩,⟨Z2840,(R (R Z7226 u64 64) u74 74),Z2840,Z2840⟩,Z4230⟩,⟨⟨Z1201,Z5299,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5774,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3121 45),Z7480,(R u45 Z3121 45),(R u45 Z3121 45)⟩,Z4478⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4708,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1447,(R Z5426 u86 86),Z1447,Z1447⟩,⟨(R (R Z2484 u80 80) u110 110),Z6456,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3671,(R Z7746 u58 58),Z3671,Z3671⟩⟩,⟨⟨(R u16 Z787 16),Z5002,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1618,(R Z5529 u124 124),Z1618,Z1618⟩,⟨(R Z2680 u124 124),Z6845,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3881⟩,⟨⟨Z1041,(R Z5218 u86 86),Z1041,Z1041⟩,⟨Z1964,Z5697,Z1964,Z1964⟩,⟨Z2874,(R (R (R Z7292 u58 58) u64 64) u74 74),Z2874,Z2874⟩,Z4274⟩,⟨⟨(R u72 Z1244 72),(R Z5321 u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u43 Z2218 43),Z5802,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3235 u64 64),Z7525,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4518⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),Z4931,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u94 Z1494 94),(R (R Z5456 u86 86) u102 102),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u113 Z2517 113),(R Z6622 u58 58),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3712,(R Z7813 u58 58),Z3712,Z3712⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z5020,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨(R Z1676 u80 80),(R Z5556 u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u62 Z2749 62),Z7069,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4080⟩,⟨⟨Z1148,(R Z5255 u124 124),Z1148,Z1148⟩,⟨Z2043,(R Z5728 u102 102),Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R Z7422 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4340 u86 86) u102 102)⟩,⟨⟨(R u26 Z1310 26),(R Z5360 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2241 107),(R (R Z5829 u102 102) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7580,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩,(R Z4560 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1397,Z5385,Z1397,Z1397⟩,⟨(R u45 Z2299 45),Z5972,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3517,(R Z7641 u58 58),Z3517,Z3517⟩⟩,⟨⟨(R u107 Z558 107),(R Z4957 u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1583,(R (R Z5478 u86 86) u124 124),Z1583,Z1583⟩,⟨Z2574,(R Z6760 u74 74),Z2574,Z2574⟩,⟨Z3794,(R (R Z7848 u58 58) u64 64),Z3794,Z3794⟩⟩,⟨⟨Z995,Z5043,Z995,Z995⟩,⟨Z1849,Z5657,Z1849,Z1849⟩,⟨Z2821,(R Z7168 u58 58),Z2821,Z2821⟩,(R Z4196 u86 86)⟩,⟨⟨Z1181,(R Z5282 u124 124),Z1181,Z1181⟩,⟨(R u72 Z2082 72),Z5760,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u107 Z3042 107),Z7462,(R u107 Z3042 107),(R u107 Z3042 107)⟩,Z4400⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4674,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1423,Z5408,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6312,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3614,(R (R Z7687 u58 58) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z724,(R Z4976 u124 124),Z724,Z724⟩,⟨Z1606,(R Z5499 u86 86),Z1606,Z1606⟩,⟨Z2648,Z6808,Z2648,Z2648⟩,Z3863⟩,⟨⟨Z1021,Z5204,Z1021,Z1021⟩,⟨Z1885,Z5679,Z1885,Z1885⟩,⟨Z2846,(R Z7244 u74 74),Z2846,Z2846⟩,Z4238⟩,⟨⟨Z1206,(R Z5304 u124 124),Z1206,Z1206⟩,⟨(R Z2176 u58 58),Z5779,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u109 Z3150 109),(R Z7486 u58 58),(R u109 Z3150 109),(R u109 Z3150 109)⟩,Z4486⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4720,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5443 u86 86),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u49 Z2505 49),(R Z6488 u58 58),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3677,(R Z7761 u58 58),Z3677,Z3677⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1633 16),Z5537,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2708 113),Z6864,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3885⟩,⟨⟨Z1064,Z5226,Z1064,Z1064⟩,⟨(R Z1969 u6 6),(R Z5702 u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2879,Z7406,Z2879,Z2879⟩,Z4288⟩,⟨⟨Z1254,(R Z5326 u86 86),Z1254,Z1254⟩,⟨(R u107 Z2226 107),Z5807,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3246,Z7541,Z3246,Z3246⟩,Z4528⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),Z4936,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u94 Z1501 94),(R Z5460 u86 86),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2521 113),Z6677,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3719,(R (R Z7817 u58 58) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z958,Z5024,Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5562 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7077,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R Z4092 u102 102)⟩,⟨⟨Z1152,Z5262,Z1152,Z1152⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨(R u113 Z2937 113),Z7428,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4350 u86 86)⟩,⟨⟨(R (R (R u26 Z1330 26) u30 30) u58 58),Z5367,(R (R (R u26 Z1330 26) u30 30) u58 58),(R (R (R u26 Z1330 26) u30 30) u58 58)⟩,⟨(R u43 Z2245 43),(R (R Z5836 u102 102) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3325,(R Z7595 u58 58),Z3325,Z3325⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4632 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1409,(R Z5391 u102 102),Z1409,Z1409⟩,⟨(R u45 Z2307 45),Z6008,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3566,Z7648,Z3566,Z3566⟩⟩,⟨⟨(R u16 Z576 16),(R Z4961 u86 86),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1587,(R (R Z5483 u86 86) u102 102),Z1587,Z1587⟩,⟨(R u113 Z2602 113),Z6787,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3826⟩,⟨⟨Z1000,(R Z5048 u124 124),Z1000,Z1000⟩,⟨Z1858,Z5662,Z1858,Z1858⟩,⟨Z2831,(R Z7190 u74 74),Z2831,Z2831⟩,Z4208⟩,⟨⟨Z1187,(R Z5288 u102 102),Z1187,Z1187⟩,⟨Z2092,(R Z5764 u102 102),Z2092,Z2092⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7467 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4684 u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1427 26),Z5414,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6338,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3618,(R Z7696 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u16 Z732 16),Z4993,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1610,(R Z5505 u86 86),Z1610,Z1610⟩,⟨Z2666,Z6823,Z2666,Z2666⟩,Z3873⟩,⟨⟨Z1026,(R Z5210 u86 86),Z1026,Z1026⟩,⟨Z1889,(R (R Z5684 u102 102) u124 124),Z1889,Z1889⟩,⟨(R Z2864 u64 64),(R (R Z7255 u58 58) u74 74),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4250⟩,⟨⟨Z1216,(R Z5311 u124 124),Z1216,Z1216⟩,⟨(R (R Z2203 u74 74) u110 110),Z5785,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z7501,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4922 u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1466,(R Z5447 u86 86),Z1466,Z1466⟩,⟨(R u113 Z2509 113),(R Z6532 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3684,(R (R Z7768 u58 58) u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5011,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 Z1653 94),Z5545,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2718 113),(R Z6872 u58 58),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4058⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z5247,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z2018,Z5716,Z2018,Z2018⟩,⟨Z2883,(R Z7410 u64 64),Z2883,Z2883⟩,(R Z4314 u86 86)⟩,⟨⟨Z1296,(R Z5337 u124 124),Z1296,Z1296⟩,⟨(R u107 Z2230 107),(R Z5817 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3262,Z7558,Z3262,Z3262⟩,Z4536⟩⟩,⟨⟨⟨Z512,Z4941,Z512,Z512⟩,⟨(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R Z5465 u86 86) u102 102),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126)⟩,⟨(R u49 Z2528 49),(R Z6694 u58 58),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3735,Z7827,Z3735,Z3735⟩⟩,⟨⟨Z970,(R Z5029 u102 102),Z970,Z970⟩,⟨Z1771,Z5571,Z1771,Z1771⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z7081 u64 64),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,Z4104⟩,⟨⟨Z1156,Z5268,Z1156,Z1156⟩,⟨Z2052,Z5743,Z2052,Z2052⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7433 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,(R (R Z4358 u86 86) u124 124)⟩,⟨⟨Z1381,Z5372,Z1381,Z1381⟩,⟨(R u43 Z2249 43),Z5846,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3388,Z7612,Z3388,Z3388⟩,(R Z4578 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1388,Z5377,Z1388,Z1388⟩,⟨(R u107 Z2270 107),Z5859,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3464,Z7624,Z3464,Z3464⟩⟩,⟨⟨(R u107 Z545 107),Z4947,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1576,(R (R Z5470 u86 86) u124 124),Z1576,Z1576⟩,⟨(R u113 Z2552 113),(R (R Z6710 u58 58) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3760,Z7834,Z3760,Z3760⟩⟩,⟨⟨Z988,(R Z5035 u102 102),Z988,Z988⟩,⟨(R u43 Z1789 43),Z5580,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2797,(R Z7135 u58 58),Z2797,Z2797⟩,(R Z4110 u124 124)⟩,⟨⟨Z1161,Z5273,Z1161,Z1161⟩,⟨Z2061,(R Z5751 u124 124),Z2061,Z2061⟩,⟨(R u43 Z3005 43),Z7445,(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1414 26),Z5398,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6220 u74 74),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3575,(R Z7666 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z611,Z4968,Z611,Z611⟩,⟨Z1599,(R Z5489 u86 86),Z1599,Z1599⟩,⟨(R u113 Z2616 113),(R Z6792 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3831⟩,⟨⟨Z1005,(R Z5193 u86 86),Z1005,Z1005⟩,⟨Z1873,(R Z5669 u124 124),Z1873,Z1873⟩,⟨Z2837,(R Z7217 u74 74),Z2837,Z2837⟩,Z4220⟩,⟨⟨Z1197,Z5294,Z1197,Z1197⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5770,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3105,Z7476,Z3105,Z3105⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4698 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1433,(R (R Z5423 u86 86) u102 102),Z1433,Z1433⟩,⟨(R Z2456 u64 64),Z6364,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3653,(R Z7730 u58 58),Z3653,Z3653⟩⟩,⟨⟨(R Z776 u77 77),Z4998,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1615,Z5525,Z1615,Z1615⟩,⟨(R Z2676 u124 124),Z6841,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3878⟩,⟨⟨Z1036,(R Z5215 u86 86),Z1036,Z1036⟩,⟨Z1944,Z5693,Z1944,Z1944⟩,⟨Z2869,(R Z7279 u74 74),Z2869,Z2869⟩,Z4260⟩,⟨⟨(R u72 Z1235 72),(R Z5318 u86 86),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u43 Z2214 43),(R Z5795 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3211,(R Z7520 u58 58),Z3211,Z3211⟩,Z4510⟩⟩,⟨⟨⟨(R u72 Z389 72),Z4928,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1489 u30 30),(R Z5453 u86 86),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2514 113),(R Z6564 u58 58),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3707,Z7809,Z3707,Z3707⟩⟩,⟨⟨Z906,Z5016,Z906,Z906⟩,⟨(R u94 Z1664 94),Z5552,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨Z2734,(R Z6880 u64 64),Z2734,Z2734⟩,Z4074⟩,⟨⟨Z1102,Z5252,Z1102,Z1102⟩,⟨Z2032,Z5724,Z2032,Z2032⟩,⟨Z2890,Z7419,Z2890,Z2890⟩,(R Z4328 u86 86)⟩,⟨⟨(R Z1305 u90 90),Z5357,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z5825 u102 102) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3310,Z7570,Z3310,Z3310⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4610 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1393,(R Z5382 u102 102),Z1393,Z1393⟩,⟨(R u107 Z2277 107),(R Z5867 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3488,(R (R Z7632 u58 58) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u107 Z554 107),(R Z4954 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1580,(R Z5475 u86 86),Z1580,Z1580⟩,⟨(R u113 Z2556 113),(R Z6749 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3764,Z7843,Z3764,Z3764⟩⟩,⟨⟨Z992,(R Z5039 u124 124),Z992,Z992⟩,⟨Z1833,Z5654,Z1833,Z1833⟩,⟨Z2817,(R Z7161 u58 58),Z2817,Z2817⟩,Z4120⟩,⟨⟨Z1168,Z5279,Z1168,Z1168⟩,⟨(R Z2074 u8 8),Z5756,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u43 Z3019 43),Z7450,(R u43 Z3019 43),(R u43 Z3019 43)⟩,Z4388⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4664 u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1420,Z5404,Z1420,Z1420⟩,⟨(R u45 Z2334 45),Z6296,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3593,(R Z7683 u58 58),Z3593,Z3593⟩⟩,⟨⟨(R Z616 u80 80),Z4973,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1603,(R Z5495 u86 86),Z1603,Z1603⟩,⟨Z2645,Z6803,Z2645,Z2645⟩,Z3860⟩,⟨⟨Z1009,Z5199,Z1009,Z1009⟩,⟨Z1880,Z5674,Z1880,Z1880⟩,⟨Z2841,(R Z7234 u74 74),Z2841,Z2841⟩,Z4232⟩,⟨⟨Z1202,(R Z5300 u124 124),Z1202,Z1202⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5775,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7481 u58 58),(R u109 Z3143 109),(R u109 Z3143 109)⟩,Z4480⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z4710 u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1456,(R Z5427 u86 86),Z1456,Z1456⟩,⟨(R (R Z2485 u80 80) u110 110),Z6476,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3672,Z7755,Z3672,Z3672⟩⟩,⟨⟨(R u16 Z796 16),Z5003,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1620,Z5531,Z1620,Z1620⟩,⟨(R u49 Z2687 49),(R Z6846 u58 58),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3882⟩,⟨⟨Z1042,(R (R Z5219 u86 86) u124 124),Z1042,Z1042⟩,⟨(R Z1965 u6 6),Z5698,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2875,Z7399,Z2875,Z2875⟩,Z4276⟩,⟨⟨(R u72 Z1246 72),(R Z5322 u86 86),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2222 43),Z5803,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3236 u64 64),Z7526,(R Z3236 u64 64),(R Z3236 u64 64)⟩,Z4520⟩⟩,⟨⟨⟨(R u72 Z398 72),Z4932,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u94 Z1496 94),(R Z5457 u86 86),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u113 Z2518 113),(R Z6625 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3713,(R Z7814 u64 64),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z5021 u102 102),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5558,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2750,Z7072,Z2750,Z2750⟩,Z4082⟩,⟨⟨Z1149,Z5257,Z1149,Z1149⟩,⟨Z2044,(R (R Z5729 u102 102) u124 124),Z2044,Z2044⟩,⟨(R u113 Z2924 113),Z7423,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4344 u86 86)⟩,⟨⟨(R u26 Z1315 26),Z5362,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2242,(R Z5831 u102 102),Z2242,Z2242⟩,⟨(R Z3314 u126 126),Z7584,(R Z3314 u126 126),(R Z3314 u126 126)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4624 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1401,(R Z5387 u124 124),Z1401,Z1401⟩,⟨(R u45 Z2300 45),Z5984,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3521,(R Z7642 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z565,(R (R Z4958 u86 86) u102 102),Z565,Z565⟩,⟨Z1584,(R Z5480 u86 86),Z1584,Z1584⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3818,(R Z7849 u58 58),Z3818,Z3818⟩⟩,⟨⟨Z996,(R Z5044 u124 124),Z996,Z996⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨Z2822,(R Z7169 u64 64),Z2822,Z2822⟩,Z4198⟩,⟨⟨Z1183,Z5284,Z1183,Z1183⟩,⟨Z2083,(R Z5761 u102 102),Z2083,Z2083⟩,⟨(R u107 Z3044 107),Z7464,(R u107 Z3044 107),(R u107 Z3044 107)⟩,Z4404⟩⟩,⟨⟨⟨Z175,Z4676,Z175,Z175⟩,⟨(R u26 Z1424 26),(R Z5409 u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6326,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3615,Z7689,Z3615,Z3615⟩⟩,⟨⟨(R u16 Z726 16),Z4978,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1607,(R (R Z5500 u86 86) u124 124),Z1607,Z1607⟩,⟨Z2649,Z6812,Z2649,Z2649⟩,Z3864⟩,⟨⟨Z1023,(R Z5205 u124 124),Z1023,Z1023⟩,⟨Z1886,(R Z5681 u102 102),Z1886,Z1886⟩,⟨Z2847,(R (R Z7246 u58 58) u74 74),Z2847,Z2847⟩,Z4240⟩,⟨⟨Z1210,Z5306,Z1210,Z1210⟩,⟨Z2177,(R Z5780 u124 124),Z2177,Z2177⟩,⟨(R u109 Z3151 109),(R (R Z7488 u58 58) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩,Z4488⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z4726 u124 124),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5444 u86 86),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u113 Z2506 113),(R Z6492 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,(R Z7762 u64 64),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5007,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1642 16),(R Z5539 u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2712 113),Z6869,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3886⟩,⟨⟨Z1065,(R Z5227 u102 102),Z1065,Z1065⟩,⟨Z2006,Z5704,Z2006,Z2006⟩,⟨Z2880,Z7407,Z2880,Z2880⟩,(R Z4302 u124 124)⟩,⟨⟨(R u26 Z1255 26),Z5329,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2227 107),Z5810,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3258,(R Z7544 u58 58),Z3258,Z3258⟩,Z4530⟩⟩,⟨⟨⟨(R u26 Z469 26),(R Z4937 u86 86),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1503,(R (R Z5461 u86 86) u124 124),Z1503,Z1503⟩,⟨Z2522,(R Z6681 u58 58),Z2522,Z2522⟩,⟨Z3721,Z7819,Z3721,Z3721⟩⟩,⟨⟨Z959,Z5025,Z959,Z959⟩,⟨Z1731,(R (R Z5563 u102 102) u124 124),Z1731,Z1731⟩,⟨(R (R Z2782 u86 86) u126 126),Z7078,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z4096⟩,⟨⟨Z1153,Z5263,Z1153,Z1153⟩,⟨Z2049,Z5739,Z2049,Z2049⟩,⟨Z2942,Z7429,Z2942,Z2942⟩,(R Z4352 u86 86)⟩,⟨⟨(R (R (R u26 Z1333 26) u30 30) u58 58),Z5368,(R (R (R u26 Z1333 26) u30 30) u58 58),(R (R (R u26 Z1333 26) u30 30) u58 58)⟩,⟨(R u43 Z2246 43),Z5839,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3337,Z7608,Z3337,Z3337⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4636 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1410,(R Z5392 u102 102),Z1410,Z1410⟩,⟨(R u45 Z2309 45),Z6110,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3569,(R Z7650 u58 58),Z3569,Z3569⟩⟩,⟨⟨(R u16 Z577 16),(R Z4962 u86 86),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1588,(R (R Z5484 u86 86) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2604 113),Z6788,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3827⟩,⟨⟨Z1001,Z5050,Z1001,Z1001⟩,⟨Z1859,Z5663,Z1859,Z1859⟩,⟨Z2833,(R Z7198 u74 74),Z2833,Z2833⟩,Z4210⟩,⟨⟨Z1190,(R (R Z5289 u102 102) u124 124),Z1190,Z1190⟩,⟨(R u72 Z2093 72),(R (R Z5765 u102 102) u124 124),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7468,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4690,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1428 26),(R Z5416 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6342 u58 58),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3619,Z7708,Z3619,Z3619⟩⟩,⟨⟨Z750,(R Z4994 u102 102),Z750,Z750⟩,⟨Z1611,(R (R Z5507 u86 86) u124 124),Z1611,Z1611⟩,⟨Z2667,Z6824,Z2667,Z2667⟩,Z3874⟩,⟨⟨Z1027,(R Z5211 u86 86),Z1027,Z1027⟩,⟨Z1890,(R Z5686 u102 102),Z1890,Z1890⟩,⟨(R Z2865 u64 64),(R (R Z7256 u64 64) u74 74),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4252⟩,⟨⟨Z1219,(R Z5313 u86 86),Z1219,Z1219⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5787 u124 124),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z7502,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,Z4496⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z4923,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1477,(R Z5448 u86 86),Z1477,Z1477⟩,⟨(R u113 Z2510 113),Z6549,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3686,(R Z7801 u58 58),Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5012,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1655 94),Z5546,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2719 113),Z6874,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4060⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z5248,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2020,(R Z5717 u102 102),Z2020,Z2020⟩,⟨Z2884,Z7412,Z2884,Z2884⟩,(R Z4316 u86 86)⟩,⟨⟨Z1299,Z5339,Z1299,Z1299⟩,⟨(R u107 Z2232 107),(R Z5819 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3263,(R Z7560 u64 64),Z3263,Z3263⟩,Z4538⟩⟩,⟨⟨⟨(R u43 Z519 43),Z4942,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,(R Z5466 u86 86),Z1572,Z1572⟩,⟨(R u49 Z2529 49),(R Z6695 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3739,(R Z7828 u58 58),Z3739,Z3739⟩⟩,⟨⟨Z983,(R Z5030 u102 102),Z983,Z983⟩,⟨(R (R Z1779 u66 66) u102 102),Z5572,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z7093 u58 58),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,Z4105⟩,⟨⟨Z1157,(R Z5269 u102 102),Z1157,Z1157⟩,⟨Z2054,(R Z5744 u124 124),Z2054,Z2054⟩,⟨(R (R Z2996 u90 90) u124 124),Z7434,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨Z1382,Z5373,Z1382,Z1382⟩,⟨(R u43 Z2250 43),Z5853,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3433,Z7613,Z3433,Z3433⟩,(R Z4580 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25378 ok25378)
