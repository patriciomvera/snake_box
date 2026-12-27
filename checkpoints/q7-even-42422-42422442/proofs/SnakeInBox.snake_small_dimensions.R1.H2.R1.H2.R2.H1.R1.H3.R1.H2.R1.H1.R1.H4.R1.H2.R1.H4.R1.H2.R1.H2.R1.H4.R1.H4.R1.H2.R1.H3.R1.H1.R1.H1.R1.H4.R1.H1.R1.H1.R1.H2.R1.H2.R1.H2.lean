import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28753 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114833121) (lf 155653) (lf 155653)) (node (lf 417827) (lf 819738698689249304) (lf 417827) (lf 417827)) (node (lf 101717107875993) (lf 1004403881369075724) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023647) (lf 97868346441776) (lf 2023647) (lf 2023647))) (node (node (lf 110511187370119) (lf 3350935) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 927851479636181020) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575609) (lf 1044957720505810986) (lf 12953575609) (lf 12953575609)) (node (lf 1827023) (lf 8781505953182282924068) (lf 1827023) (lf 1827023))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485327) (lf 9371873823335123632168) (lf 7449485327) (lf 7449485327)) (node (lf 7181295691) (lf 7010591485112017682440) (lf 7181295691) (lf 7181295691)) (node (lf 128108474212521) (lf 8560172056890246201400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954862087250813074) (lf 15033720928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7852171301) (lf 8265060184905422045248) (lf 7852171301) (lf 7852171301)) (node (lf 6510223439) (lf 7010501416418004992014) (lf 6510223439) (lf 6510223439)) (lf 16577896691))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 100065759117336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1007659) (lf 1062972117136277518) (lf 1007659) (lf 1007659)) (node (lf 15101272265) (lf 129754720993336) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379454317793767399558) (lf 3391821) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053936882281627786) (lf 17046683676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713432342661) (lf 1044957721847988286) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 7010591501604692099110) (lf 1990885) (lf 1990885))) (node (node (lf 44531361882121) (lf 107212987154460) (lf 44531361882121) (lf 44531361882121)) (node (lf 401453) (lf 100067101294636) (lf 401453) (lf 401453)) (node (lf 59929625468941) (lf 96766418878476) (lf 59929625468941) (lf 59929625468941)) (lf 16846250155)) (node (node (lf 12282224791) (lf 900799095143366672) (lf 12282224791) (lf 12282224791)) (node (lf 1098977826827436180) (lf 123158724870216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085573321) (lf 104463537258516) (lf 123709085573321) (lf 123709085573321)) (lf 134705544077493))) (node (node (node (lf 10000375941) (lf 3375389) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 864777994168942620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592311) (lf 14161576004) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 130857722298476) (lf 2056415) (lf 2056415))) (node (node (lf 15944059559947) (lf 3375457) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288702989) (lf 100066161770526) (lf 3288702989) (lf 3288702989)) (node (lf 13490512007) (lf 93467615510536) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 9002803834970951778346) (lf 7852630117) (lf 7852630117))) (node (node (lf 792713258540826760) (lf 13087522846) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105564995944592) (lf 9371810779537410097204) (lf 105564995944592) (lf 105564995944592)) (node (lf 130305886822541) (lf 8707601870102859120652) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930598572)) (node (node (lf 828746454143238280) (lf 7379472327789397770256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 139651802185806) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 9002839851673342902292) (lf 1990867) (lf 1990867)) (lf 1144050111280365750))) (node (node (node (lf 13355835527) (lf 3309863) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 11543085084) (lf 57728185999397) (lf 57728185999397)) (node (lf 8523341879) (lf 1044957720103157796) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 6789194542823244169252) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 8560027915313891016712) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 7674701315354766327856) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 112162400469046) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967695) (lf 8707655913298387664908) (lf 131405666967695) (lf 131405666967695)) (lf 139654017630414)) (node (node (lf 10478164980977407000588) (lf 109960827043856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 31339772813337) (lf 1004393985495842824) (lf 31339772813337) (lf 31339772813337)) (node (lf 729111) (lf 101166210285606) (lf 729111) (lf 729111)) (lf 139105067245805)))) (node (node (node (node (lf 1138821) (lf 17047716064) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 1134990677302804504) (lf 1466531) (lf 1466531)) (node (lf 106115288604825) (lf 1062972117002059788) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023575) (lf 127555160834096) (lf 2023575) (lf 2023575))) (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104984289417) (lf 954875276826345500) (lf 128104984289417) (lf 128104984289417)) (node (lf 1597507) (lf 950363986791481392) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 8707908128071660404772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228210703) (lf 9298167911833444024360) (lf 4228210703) (lf 4228210703)) (node (lf 13758980235) (lf 8781505937789120135176) (lf 13758980235) (lf 13758980235)) (node (lf 128108541313192) (lf 8781695118660283990078) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2080579607) (lf 17046986878) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740181) (lf 116561118134336) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 8707628892800135020558) (lf 5436448841) (lf 5436448841)) (lf 16846315699))) (node (node (node (lf 2483101701) (lf 3375377) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1024065) (lf 14161313828) (lf 1024065) (lf 1024065)) (node (lf 761931) (lf 129755123646526) (lf 761931) (lf 761931))) (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 3288703019) (lf 92369580261406) (lf 3288703019) (lf 3288703019)) (node (lf 125908377247941) (lf 1044957723055947856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 8781505954281794551846) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605750792) (lf 105564055535644) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 532529) (lf 109962706092076) (lf 532529) (lf 532529)) (node (lf 100344827939109294114947084) (lf 107761535320076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389501005)) (node (node (lf 10330428896601853558792) (lf 1143993478645252112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 139651399532616) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 6493992585651732906004) (lf 114912724066449) (lf 114912724066449)) (lf 1103514964915290292))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 10603446300) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592311) (lf 15839420524) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 7674593222366639472676) (lf 1728667) (lf 1728667))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234853) (lf 8265006123018195828766) (lf 7315234853) (lf 7315234853)) (node (lf 8486430125394151096454) (lf 104462731952136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 8707691958588081111082) (lf 6778560549) (lf 6778560549))) (node (node (lf 936845489248239752) (lf 819747502097350696) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031301390908245950482) (lf 9298077846437966217268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 7674593209172499939340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135037413527748780)) (node (node (lf 972878684850667656) (lf 9371720687753653223440) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 100617327796375) (lf 9371954912317672259668) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 96768029491236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1040507))) (node (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 1008905279020367900) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200686117047) (lf 1004396186532397094) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 8707655926492527198244) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 1062946280693907596) (lf 8264952085320225423400) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912455598217) (lf 6567788562548890320904) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8707746005082144538672) (lf 15638257863) (lf 15638257863))) (node (node (lf 83417800140907063963435012) (lf 12885426211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187605) (lf 123157516910646) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297862) (lf 8707718963693170966540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449976881)) (node (node (lf 10551960982613777399822) (lf 112159850332176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953542185) (lf 1004407179635572744) (lf 35737953542185) (lf 35737953542185)) (node (lf 974919) (lf 129753513033766) (lf 974919) (lf 974919)) (lf 1139548161054703836)))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 9297870665461944008728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864792845495894168) (lf 1004392886386851854) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385289) (lf 101167015591986) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001391241) (lf 3260741) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 13825064988) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630403) (lf 1044957720908464176) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 7010528451209908797478) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 927828394254614662) (lf 819744752043212816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449600039) (lf 9372080988917983051816) (lf 7449600039) (lf 7449600039)) (node (lf 8634004080183119200394) (lf 78074720927756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 8707800059272789360708) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691241495) (lf 9297843639466133225488) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 7600977402648716738632) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448785) (lf 8781505941087655018510) (lf 5436448785) (lf 5436448785)) (lf 68727329169461))) (node (node (node (lf 4630618117) (lf 3522833) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 116558433779736) (lf 100616656707719) (lf 100616656707719)) (node (lf 368669) (lf 14161362986) (lf 368669) (lf 368669)) (node (lf 614427) (lf 127556503011396) (lf 614427) (lf 614427))) (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 8264916051025648255006) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412634141899923931268) (lf 1071984269629177960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 8707908129171172032550) (lf 1925315) (lf 1925315))) (node (node (lf 114908697059469) (lf 116559171977244) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288702993) (lf 9371954890327439704108) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871749) (lf 130851279847436) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639757)) (node (node (lf 10330573028832560971784) (lf 86871082516496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855654) (lf 9371954907919625748556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 941365585509941392) (lf 9002749779680795328532) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800691))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 1008898681950502940) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956063) (lf 16376291444) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 6494019616045590200356) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112709673787531) (lf 3309923) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 7600977379558972555294) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 129751499767816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 8781587021274110623786) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 1144006675268616232) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 9298113875234985246772) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 7010528436916257636364) (lf 1695823) (lf 1695823)) (lf 909391)) (node (node (lf 237595) (lf 7379562399781945344016) (lf 237595) (lf 237595)) (node (lf 7010591510958326464662) (lf 138553498501216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 107763145932836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816755))) (node (node (node (lf 40134926082057) (lf 3506487) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 927841584031383580) (lf 128104447402149) (lf 128104447402149)) (node (lf 139650863194294) (lf 1004407181648838694) (lf 139650863194294) (lf 139650863194294)) (node (lf 16980353237) (lf 7010564478907416199204) (lf 16980353237) (lf 16980353237))) (node (node (lf 5301739535) (lf 3187075) (lf 5301739535) (lf 5301739535)) (node (lf 4228259883) (lf 7527091329569755938856) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443769540) (lf 8560036922513145774088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 8781695110963702595632) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 1144019869408149568) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 139650191573046) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 96766553096206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7315726417)) (node (node (lf 999886538786652302) (lf 116557896908816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94298575369917379513745432) (lf 1071979315988381704) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827033) (lf 101166478721066) (lf 1827033) (lf 1827033)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 9371702677753190219800) (lf 125905692598437) (lf 125905692598437)) (node (lf 1007679) (lf 1004403881503293454) (lf 1007679) (lf 1007679)) (node (lf 5973286937) (lf 134152364916786) (lf 5973286937) (lf 5973286937))) (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 876587) (lf 1144030862041055260) (lf 876587) (lf 876587)) (node (lf 97926681079912863791333380) (lf 1004417078461595704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 7010555472807673069606) (lf 942183) (lf 942183))) (node (node (lf 26939175854089) (lf 1144003925214478352) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142328850567661961230) (lf 8264952087519248678956) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 59928820162629) (lf 6493920523659648335884) (lf 59928820162629) (lf 59928820162629)) (lf 15906726059)) (node (node (lf 12282175639) (lf 774698303697944592) (lf 12282175639) (lf 12282175639)) (node (lf 134702322458773) (lf 7822347338732888768584) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223377) (lf 93468420816916) (lf 6510223377) (lf 6510223377)) (lf 139104664576181))) (node (node (node (lf 9463472261) (lf 3375385) (lf 9463472261) (lf 9463472261)) (node (lf 819747502366670982) (lf 138548666662936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8389042205) (lf 12751364158) (lf 8389042205) (lf 8389042205)) (node (lf 1810635) (lf 129756331606096) (lf 1810635) (lf 1810635))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 8264952079822667284510) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198343) (lf 6789032397843495747592) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 7674638261661448142890) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316510998665) (lf 1335324) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 100067638165556) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 6493992581253686394892) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590573)) (node (node (lf 101715094446217) (lf 7379454313390888255504) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091763) (lf 9371900865823608832078) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 9002803822876323872788) (lf 696403) (lf 696403)) (lf 16577880247))) (node (node (node (lf 10134560903) (lf 3260709) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 810742494416699420) (lf 31339370061861) (lf 31339370061861)) (node (lf 516127) (lf 1004399484933111844) (lf 516127) (lf 516127)) (node (lf 8389402717) (lf 8560054952304818077732) (lf 8389402717) (lf 8389402717))) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 116558836432926) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877768) (lf 6272631650169745866760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 7674647272159237783600) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013756563) (lf 1144008871808172067) (lf 12013756563) (lf 12013756563)) (node (lf 1089970077883973778) (lf 138550545711156) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 100949364644900102929432590) (lf 8781415867995595816972) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144045712696983758)) (node (node (lf 86871821664394) (lf 105562780467216) (lf 86871821664394) (lf 86871821664394)) (node (lf 9076653869361651826838) (lf 1004380791356112904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 130852890460196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566573))) (node (node (node (lf 84122371432583) (lf 3277113) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160359) (lf 1144014369366392860) (lf 128105521160359) (lf 128105521160359)) (node (lf 139650796011678) (lf 1004399485335765034) (lf 139650796011678) (lf 139650796011678)) (node (lf 778319) (lf 8707691955289546227748) (lf 778319) (lf 778319))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288653839) (lf 105564391079976) (lf 3288653839) (lf 3288653839)) (node (lf 8560262142083443769480) (lf 8560054936911655288840) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8781505960878864318514) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 13826023502) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 8265042170506912530496) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523155985) (lf 129751902421006) (lf 44535523155985) (lf 44535523155985)) (lf 1657385143260282928)) (node (node (lf 8191210140077751713934) (lf 138548129792016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107974313) (lf 1004393985764278284) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728711) (lf 127554758180906) (lf 1728711) (lf 1728711)) (lf 17114816703))))) (node (node (node (node (node (lf 155655) (lf 17114833089) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 900803493189877784) (lf 1351843) (lf 1351843)) (node (lf 106115288703145) (lf 950363984375562252) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826967) (lf 101166881374256) (lf 1826967) (lf 1826967))) (node (node (lf 110512261111943) (lf 3375425) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447385737) (lf 1008916274136809500) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575601) (lf 1062972119015325738) (lf 12953575601) (lf 12953575601)) (node (lf 2089183) (lf 9002866882067200196644) (lf 2089183) (lf 2089183))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228210727) (lf 116559507521576) (lf 4228210727) (lf 4228210727)) (node (lf 99740291179273090748661770) (lf 8560117987306438590472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 8707908139066776682552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087049461892) (lf 15033983072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7852171285) (lf 112163071557696) (lf 7852171285) (lf 7852171285)) (node (lf 53331750412305) (lf 8560027918612425900046) (lf 53331750412305) (lf 53331750412305)) (lf 16846332147))) (node (node (node (lf 1089541) (lf 3326217) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 9297978751853001097240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532533) (lf 1071972719321268238) (lf 532533) (lf 532533)) (node (lf 15101272217) (lf 134152767569976) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793767399556) (lf 3457357) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128654337392778) (lf 1144052852273938460) (lf 128654337392778) (lf 128654337392778)) (node (lf 125908377215173) (lf 1062972120357503038) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 8560118003799113007142) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398537) (lf 92369915805724) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288670225) (lf 105564659515436) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114947140) (lf 97865930522636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15772246187)) (node (node (lf 12282159239) (lf 927820693310242832) (lf 12282159239) (lf 12282159239)) (node (lf 1098979476296204436) (lf 9298167929425630068808) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912858284177) (lf 114359142055956) (lf 114912858284177) (lf 114912858284177)) (lf 1135041812513980628))) (node (node (node (lf 11074117765) (lf 3391773) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 927828389891653660) (lf 1384489) (lf 1384489)) (node (lf 532543) (lf 14161674320) (lf 532543) (lf 532543)) (node (lf 1826971) (lf 6272640672762163413028) (lf 1826971) (lf 1826971))) (node (node (lf 24740957921293) (lf 3408225) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315267629) (lf 9371765731446508404766) (lf 7315267629) (lf 7315267629)) (node (lf 15503843527) (lf 96766150443016) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 7010564482205951082538) (lf 7315693637) (lf 7315693637))) (node (node (lf 936828446616682632) (lf 1144003926154002462) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105564995911824) (lf 109963242962996) (lf 105564995911824) (lf 105564995911824)) (node (lf 130306960629901) (lf 8781388846397831544844) (lf 130306960629901) (lf 130306960629901)) (lf 1067481769849749676)) (node (node (lf 972861642219094152) (lf 7600833256674315042832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841255) (lf 9372081009808703979598) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 8707800032884510294036) (lf 1728659) (lf 1728659)) (lf 2056315))) (node (node (node (lf 11208417415) (lf 3326247) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 1144008871808172060) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672799) (lf 1062972118612672548) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 7231916400593078714404) (lf 8389369933) (lf 8389369933))) (node (node (lf 918828891648401546) (lf 3506545) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 9372080983420424912926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107132035271) (lf 8707601867903835865096) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8781505959779352690736) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 918841539252813888) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 9298077847537477845046) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532717255) (lf 8781442889593360089100) (lf 131405532717255) (lf 131405532717255)) (lf 1144045712696983758)) (node (node (lf 1302559) (lf 9298059812248247402512) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 1004396184519131144) (lf 35737953558569) (lf 35737953558569)) (node (lf 680007) (lf 104464745218086) (lf 680007) (lf 680007)) (lf 16980549869)))) (node (node (node (node (lf 1204357) (lf 17047716032) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 6198817661073102192664) (lf 1351717) (lf 1351717)) (node (lf 864792845495992488) (lf 1071979316256817164) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002143725928598) (lf 129754184122416) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 92919001325701) (lf 3547567) (lf 92919001325701) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 1008918473160097820) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 1004407182319927344) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 8781695104366632828964) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 927820697673220230) (lf 1597475) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600043) (lf 9371954888128416448552) (lf 7449600043) (lf 7449600043)) (node (lf 15772278987) (lf 8560226073697495678984) (lf 15772278987) (lf 15772278987)) (node (lf 128108407095464) (lf 9003074061943710777406) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1677910023) (lf 17047249022) (lf 1677910023) (lf 1677910023)) (node (lf 134702591025331) (lf 123158187999296) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 7010555459613533536270) (lf 44535388905489) (lf 44535388905489)) (lf 9224480056519836713138))) (node (node (node (lf 4630585349) (lf 3408145) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 434221) (lf 14966620196) (lf 434221) (lf 434221)) (node (lf 1007709) (lf 130854635290686) (lf 1007709) (lf 1007709))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 9297915704756752678942) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747289221) (lf 1062972121565462608) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 8560226090190170095654) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090457605734408) (lf 112163272884252) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 401425) (lf 8265069181109560524844) (lf 401425) (lf 401425)) (node (lf 100344827939109294114897932) (lf 114358605185036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389500973)) (node (node (lf 10330573011789929414664) (lf 6198817656675055681552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638441930791) (lf 8265069198701746569292) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556881) (lf 6567779561946705330196) (lf 123709085556881) (lf 123709085556881)) (lf 9298262528114529304756))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 1134993975837704220) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956087) (lf 15839518828) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 8560036937906308562980) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 107761266884616) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8707718980185845383210) (lf 15906709733) (lf 15906709733))) (node (node (lf 1204243) (lf 864783498371137576) (lf 1204243) (lf 1204243)) (node (lf 100617462112403) (lf 8265069185507607035956) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898132620) (lf 8560036924712169029644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999)) (node (node (lf 972878684850651272) (lf 7084360451406527102992) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135801968418983) (lf 138552693194836) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 97867541135396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114833147))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 12080021532) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200686117023) (lf 1004399485067329574) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 8781442902787499622436) (lf 15101305037) (lf 15101305037))) (node (node (lf 1140973575) (lf 3309941) (lf 1140973575) (lf 1140973575)) (node (lf 1062944631225090188) (lf 98967321215016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 6789149491433807593480) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 8560226095687728234544) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980732527781374738436) (lf 12886237248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7852171315) (lf 9298167919530025418806) (lf 7852171315) (lf 7852171315)) (node (lf 8191291231262545068174) (lf 8707908114877520871436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449944145)) (node (node (lf 10551960982613777367054) (lf 8265069165716397735952) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35737953542169) (lf 1004417075240370184) (lf 35737953542169) (lf 35737953542169)) (node (lf 581655) (lf 130853024677926) (lf 581655) (lf 581655)) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 9371657641756916432920) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864792845361676440) (lf 1004393985898496014) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973385241) (lf 104465550524466) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034107016) (lf 1144027563506122780) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663171) (lf 1071979318672736304) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 8560054953404329705510) (lf 15101272273) (lf 15101272273))) (node (node (lf 1187857) (lf 878307490117713936) (lf 1187857) (lf 1187857)) (node (lf 7449403407) (lf 6715425585324827770924) (lf 7449403407) (lf 7449403407)) (node (lf 1679437) (lf 6493893502061884063756) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8707908152260916215888) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 9371630615761105649680) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 8265060189303468556360) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 8781713106670514438158) (lf 6510223433) (lf 6510223433)) (lf 13724936101522781798452))) (node (node (node (lf 2483200005) (lf 3358995) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 9298113859841822457880) (lf 127005875314855) (lf 127005875314855)) (node (lf 1024045) (lf 14966669354) (lf 1024045) (lf 1024045)) (node (lf 1007643) (lf 129755526299716) (lf 1007643) (lf 1007643))) (node (node (lf 10403045515) (lf 3424597) (lf 10403045515) (lf 10403045515)) (node (lf 59926403964965) (lf 94568603549726) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 76974940848136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 8781695105466144456742) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015049) (lf 116561319460892) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288670225) (lf 138550008840236) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 134149814779916) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639725)) (node (node (lf 84122774184073) (lf 9297870661063897497616) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 138552156323916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322190992) (lf 6494019607249497178132) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800679))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 11274616860) (lf 31338833174537) (lf 31338833174537)) (node (lf 516151) (lf 1004393987374891044) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 6789167521225479897124) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 112160789856286) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 130851011411976) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 8707908131370195288106) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403094675) (lf 1144021519011135528) (lf 10403094675) (lf 10403094675)) (node (lf 819754100241744018) (lf 9371900851529957670964) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 100949364644900102929465414) (lf 7231889365801174908940) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735119)) (node (node (lf 253979) (lf 7527136352371890192400) (lf 253979) (lf 253979)) (node (lf 9076653869361651925158) (lf 139653010145376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 114360215797796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816747))) (node (node (node (lf 79790579942186610048679940) (lf 3522871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 1008906378532012060) (lf 101716705222823) (lf 101716705222823)) (node (lf 1144019871287656606) (lf 1004417077253636134) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980353229) (lf 9002812838871671652388) (lf 16980353229) (lf 16980353229))) (node (node (lf 2080497675) (lf 3219847) (lf 2080497675) (lf 2080497675)) (node (lf 3288686607) (lf 8264961092519480180776) (lf 3288686607) (lf 3288686607)) (node (lf 7969930299079227113608) (lf 8707610875103090622472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 9003074054247129382960) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 13423370312) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639461) (lf 9372080996614564446262) (lf 3825639461) (lf 3825639461)) (node (lf 1712209) (lf 104463134605326) (lf 1712209) (lf 1712209)) (lf 7315726385)) (node (node (lf 999903581552459926) (lf 123154966773776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11511056563710617616424) (lf 1004380791624548364) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777863) (lf 104465013653546) (lf 1777863) (lf 1777863)) (lf 14093884494345342271550)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 94568200896536) (lf 99517145063557) (lf 99517145063557)) (node (lf 417835) (lf 950363984509779982) (lf 417835) (lf 417835)) (node (lf 15101272277) (lf 104465953177656) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 94569476931722) (lf 15033171996) (lf 94569476931722) (lf 94569476931722)) (node (lf 97926681115941660810297348) (lf 1044957721445335096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 7674638259462424887334) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898505) (lf 756694357796782104) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567661928462) (lf 98967589650476) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 44535388872717) (lf 90169349013516) (lf 44535388872717) (lf 44535388872717)) (lf 16846282987)) (node (node (lf 10671546515) (lf 810727101253779472) (lf 10671546515) (lf 10671546515)) (node (lf 828761849185206420) (lf 8265069196502723313736) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912858317001) (lf 96766955749396) (lf 114912858317001) (lf 114912858317001)) (lf 139104664461525))) (node (node (node (lf 10000343173) (lf 3408153) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981128999074) (lf 139648178307096) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8388976669) (lf 14161526846) (lf 8388976669) (lf 8388976669)) (node (lf 2056413) (lf 130855843250256) (lf 2056413) (lf 2056413))) (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 3288703013) (lf 98966650126366) (lf 3288703013) (lf 3288703013)) (node (lf 6912860231) (lf 8559919828922833928200) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 8560081977201117233194) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697043081) (lf 548892) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751733905) (lf 7600923348458071916596) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510062301325) (lf 6789140486433576091660) (lf 121510062301325) (lf 121510062301325)) (lf 130307497500845)) (node (node (lf 119307280490633) (lf 8264898028930557345808) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091751) (lf 123159127523406) (lf 105015777091751) (lf 105015777091751)) (node (lf 679955) (lf 6789203541226405904404) (lf 679955) (lf 679955)) (lf 17114783975))) (node (node (node (lf 11208302727) (lf 3309861) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 918828887084204060) (lf 26940786647049) (lf 26940786647049)) (node (lf 1040447) (lf 1004400584444756004) (lf 1040447) (lf 1040447)) (node (lf 6510321693) (lf 8707628904894762926116) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 6493992579054663139336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 7010591507102250238000) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 139650057355316) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100949364644899552838074382) (lf 9002776796880513089548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139654017663206)) (node (node (lf 1946378253) (lf 7527172381168909221904) (lf 1946378253) (lf 1946378253)) (node (lf 9076653868811560468630) (lf 14161084424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729171) (lf 134151425392676) (lf 729171) (lf 729171)) (lf 14020088513050675347548))) (node (node (node (lf 92918464454791) (lf 3244349) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 12885426204) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 1004403883382341674) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 9002839860469435924516) (lf 1040479) (lf 1040479))) (node (node (lf 113809185431691) (lf 3441021) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449485351) (lf 109962437656616) (lf 7449485351) (lf 7449485351)) (node (lf 8560262142083443753096) (lf 6789194527430081380360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 8560145035292481929272) (lf 7047028777) (lf 7047028777))) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412361) (lf 130851414065166) (lf 53331750412361) (lf 53331750412361)) (lf 1657385142991847472)) (node (node (lf 303139) (lf 139647641436176) (lf 303139) (lf 303139)) (node (lf 101717107974297) (lf 1004396184787566604) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023635) (lf 129753781469226) (lf 2023635) (lf 2023635)) (lf 17114783935))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17114603713) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1008889885857382424) (lf 1368227) (lf 1368227)) (node (lf 106115288703129) (lf 1004407179904008204) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023623) (lf 104465416306736) (lf 2023623) (lf 2023623))) (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716705222793) (lf 13422362652) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953526449) (lf 1071979318270083114) (lf 12953526449) (lf 12953526449)) (node (lf 1826975) (lf 8560226089090658467876) (lf 1826975) (lf 1826975))) (node (node (lf 113810124955783) (lf 3473791) (lf 113810124955783) (lf 113810124955783)) (node (lf 2886000655) (lf 9371900844932887904296) (lf 2886000655) (lf 2886000655)) (node (lf 13893214411) (lf 8707691939896383438856) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542568) (lf 8781532989073698357310) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 954862087250813060) (lf 16912769148) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 8265069192104676802624) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 8707601871202370748430) (lf 5436465169) (lf 5436465169)) (lf 16443662515))) (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 105563317338136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 532525) (lf 1071979316391034894) (lf 532525) (lf 532525)) (node (lf 14564270233) (lf 114361960628286) (lf 14564270233) (lf 14564270233))) (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 6715371534432717832222) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 1071972722542493758) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 8707691956389057855526) (lf 1876131) (lf 1876131))) (node (node (lf 10035389073414974177288) (lf 94568939094044) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 401449) (lf 7600959372857044434988) (lf 401449) (lf 401449)) (node (lf 100344237589254090412032012) (lf 101164465455116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224444023324234301610)) (node (node (lf 1253401) (lf 1008885487810871312) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9371954905720602493000) (lf 1499191) (lf 1499191)) (node (lf 123709085573265) (lf 129752305074196) (lf 123709085573265) (lf 123709085573265)) (lf 1135041812513980596))) (node (node (node (lf 13221601413) (lf 3440925) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 954849988058529820) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592287) (lf 15570985064) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 6494001601647080685604) (lf 1728715) (lf 1728715))) (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 7600923336363444011038) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165191) (lf 97865662087176) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 7010591503803715354666) (lf 7315693605) (lf 7315693605))) (node (node (lf 936845489248256140) (lf 1144021518340046878) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 8265060178308352278580) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 6494001588452941152268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413930401964)) (node (node (lf 972878684850667668) (lf 8264916043329066860560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642841239) (lf 123159530176596) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 91270471270436) (lf 1744981) (lf 1744981)) (lf 8523849851))) (node (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 819754091852234780) (lf 31339370061833) (lf 31339370061833)) (node (lf 8523341855) (lf 1071979317867429924) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7674638258362913259556) (lf 6241755165) (lf 6241755165))) (node (node (lf 918828891447050372) (lf 3178869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907620) (lf 94569274638376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147913) (lf 8781388844198808289288) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 9002866888664269963312) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190509573) (lf 927847087293972544) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864371) (lf 113261912113206) (lf 64325255864371) (lf 64325255864371)) (node (lf 113813078204559) (lf 9002803818478277361676) (lf 113813078204559) (lf 113813078204559)) (lf 7449976937)) (node (node (lf 10551960965571011592206) (lf 7600977371862391160848) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558553) (lf 1004399483054063624) (lf 35737953558553) (lf 35737953558553)) (node (lf 679959) (lf 114360350015526) (lf 679959) (lf 679959)) (lf 16980484317)))) (node (node (node (node (lf 1335429) (lf 17047486656) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 7600770210677578252312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 864792845495992472) (lf 14161133582) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 130853695766576) (lf 1777753) (lf 1777753))) (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 13690830876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 614467) (lf 950373882396278832) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 8781713118765142343716) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 927828394321764490) (lf 89619861569552) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449436175) (lf 138549740404776) (lf 7449436175) (lf 7449436175)) (node (lf 13893197963) (lf 8707908112678497615880) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 9003083069142965534782) (lf 1925227) (lf 1925227))) (node (node (lf 3691192343) (lf 684626310076760080) (lf 3691192343) (lf 3691192343)) (node (lf 99517816152213) (lf 138551351017536) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 8560081961807954444302) (lf 6510223437) (lf 6510223437)) (lf 2007157))) (node (node (node (lf 1409392645) (lf 3440913) (lf 1409392645) (lf 1409392645)) (node (lf 3691323431) (lf 113259898847256) (lf 3691323431) (lf 3691323431)) (node (lf 434205) (lf 14161330214) (lf 434205) (lf 434205)) (node (lf 761883) (lf 134153170223166) (lf 761883) (lf 761883))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416811) (lf 9371702681051725103134) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 1071979320820219984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 8707800042780114944038) (lf 1892515) (lf 1892515))) (node (node (lf 79724190736521) (lf 113260637044764) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288703017) (lf 116559775957036) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 127552744914956) (lf 114912724082885) (lf 114912724082885)) (lf 7315497005)) (node (node (lf 10330573028832560988180) (lf 6346391609265000529936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 116561923440716) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085524113) (lf 6789140490831622602772) (lf 123709085524113) (lf 123709085524113)) (lf 1135041811574325428))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061863) (lf 810740295393411100) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592287) (lf 15973638254) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 8707610890496253411364) (lf 1663131) (lf 1663131))) (node (node (lf 81000834017453136196747268) (lf 3539297) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7315234829) (lf 9371810767442782191646) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874309) (lf 114358336749576) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8781505956480817807402) (lf 16443580645) (lf 16443580645))) (node (node (lf 3422724115) (lf 900812295390167080) (lf 3422724115) (lf 3422724115)) (node (lf 133602945179827) (lf 113261777895476) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854107422429315212) (lf 6494019602851450667020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523735119)) (node (node (lf 1269787) (lf 98965710602256) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 139652204838996) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 101166076067876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980599027))) (node (node (node (lf 40133852274697) (lf 3408183) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824421) (lf 1135006070465789980) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551833759) (lf 1004400584578973734) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980386013) (lf 9002803831672416895012) (lf 16980386013) (lf 16980386013))) (node (node (lf 2080514063) (lf 3252619) (lf 2080514063) (lf 2080514063)) (node (lf 1062946280693858444) (lf 9371756729744811786280) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128107668971721) (lf 7010510420318724866056) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 8781587024572645507120) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 12885450816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 9371954895824997842998) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 91268994875406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449944113)) (node (node (lf 86441664369572064459407374) (lf 9298086833846011674640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339638497305) (lf 1044957718224109576) (lf 31339638497305) (lf 31339638497305)) (node (lf 974871) (lf 96768432144426) (lf 974871) (lf 974871)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 6715371531134182948888) (lf 99517413531813) (lf 99517413531813)) (node (lf 516147) (lf 1004396184921784334) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 114361155321906) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 14227767324) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 1099000916571226162) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 6567833615037838524454) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9346855575561) (lf 918823943845543952) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449600015) (lf 7527082324569524437036) (lf 7449600015) (lf 7449600015)) (node (lf 42336231399437) (lf 81373255860236) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 9003074071839315427408) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671562903) (lf 711647907975233552) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 112163608428616) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 90169885884436) (lf 53331750363153) (lf 53331750363153)) (lf 13724936101521842143284))) (node (node (node (lf 4630683653) (lf 3178773) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 9371900836136794882072) (lf 127004935774343) (lf 127004935774343)) (node (lf 1024029) (lf 14966718512) (lf 1024029) (lf 1024029)) (node (lf 104576584825608356753915930) (lf 130855037943876) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3473749) (lf 11476787339) (lf 11476787339)) (node (lf 3020251149) (lf 9371720695450234617886) (lf 3020251149) (lf 3020251149)) (node (lf 8412670172895966150788) (lf 6051162634893771505672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 7010555475006696325162) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059465) (lf 123156241842204) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766697) (lf 139649520484396) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886871693) (lf 6125057699778824273932) (lf 130305886871693) (lf 130305886871693)) (lf 130307900154029)) (node (node (lf 101715094462613) (lf 9371657637358869921808) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 139651667968076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322158224) (lf 8560081965106489327636) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523800631))) (node (node (node (lf 2617368583) (lf 3195173) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 1134999473395925020) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228309023) (lf 1004396186398179364) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 7010528450110397169700) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743109) (lf 3342697) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 113260301500446) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 134149546344456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 8781713122063677227050) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177462849698) (lf 123157382692916) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 100948774286038799349235726) (lf 8560054939110678544396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773485263)) (node (node (lf 10671579283) (lf 7600923328666862616592) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 139654889193596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 127554355527716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144052860663513322))) (node (node (node (lf 79791760605864921497911300) (lf 3178809) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 12214255644) (lf 97318121824393) (lf 97318121824393)) (node (lf 139650863194270) (lf 1044957720237375526) (lf 139650863194270) (lf 139650863194270)) (node (lf 1135030266232471756) (lf 7010591500505180471332) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 2080497671) (lf 3375485) (lf 2080497671) (lf 2080497671)) (node (lf 7449485355) (lf 100066832859176) (lf 7449485355) (lf 7449485355)) (node (lf 8560226109437932765320) (lf 8781397851398063046664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 9002839868166017318962) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 13691805772) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639445) (lf 7527172407557188288576) (lf 3825639445) (lf 3825639445)) (node (lf 53331750412365) (lf 114358739402766) (lf 53331750412365) (lf 53331750412365)) (lf 7047094321)) (node (node (lf 999903581552459918) (lf 9298167898639304491024) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11511056563710483300376) (lf 14966423564) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2023641) (lf 107763548586026) (lf 2023641) (lf 2023641)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1597579) (lf 3178761) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 9371720692151699734552) (lf 99517413499013) (lf 99517413499013)) (node (lf 1007667) (lf 1004407180038225934) (lf 1007667) (lf 1007667)) (node (lf 14564368585) (lf 107764488110136) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454313395251101828) (lf 3293515) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128654404575394) (lf 1135030259721961500) (lf 128654404575394) (lf 128654404575394)) (node (lf 97926681115943859833552900) (lf 1062972119954849848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 8560081975002093977638) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398543) (lf 13087473688) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 91268860657676) (lf 59928820162573) (lf 59928820162573)) (lf 16040943819)) (node (node (lf 12282159251) (lf 819734300642738192) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319140) (lf 116561655005256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085573325) (lf 97866467393556) (lf 123709085573325) (lf 123709085573325)) (lf 139104664461493))) (node (node (node (lf 11074084997) (lf 3424537) (lf 11074084997) (lf 11074084997)) (node (lf 1035920284480454790) (lf 9372080980121890029592) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11658900736126092673052) (lf 12751462462) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1810587) (lf 129757942218856) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 7084369466302363254814) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893181639) (lf 78074452492296) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 8707655929791062081578) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559501) (lf 1597468) (lf 114910844559501) (lf 114910844559501)) (node (lf 105564995944616) (lf 8265006135112823734324) (lf 105564995944616) (lf 105564995944616)) (node (lf 130306155323533) (lf 7010501415318493364236) (lf 130306155323533) (lf 130306155323533)) (lf 139104127393965)) (node (node (lf 119309428007061) (lf 92368640737296) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505339063) (lf 9371954909019137376334) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 7010564470111323176980) (lf 1745107) (lf 1745107)) (lf 17114783927))) (node (node (node (lf 13355786375) (lf 3326245) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128485) (lf 927836086473162780) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523341855) (lf 1004403882979688484) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 8781415881189735350308) (lf 6241820749) (lf 6241820749))) (node (node (lf 774698310208405636) (lf 3375473) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 9371954882630858309662) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 6789140484234552836104) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 8560118009296671146032) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 12080930868) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 7231916387398939181068) (lf 131405666967751) (lf 131405666967751)) (lf 131407344877774)) (node (node (lf 1946329101) (lf 7600959357463881646096) (lf 1946329101) (lf 1946329101)) (node (lf 1515577) (lf 14966390792) (lf 1515577) (lf 1515577)) (node (lf 729159) (lf 93469628776486) (lf 729159) (lf 729159)) (lf 16980599029))) (node (node (node (lf 110510650499207) (lf 3277117) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716705222821) (lf 1144019866924613660) (lf 101716705222821) (lf 101716705222821)) (node (lf 1441187619047669808) (lf 1004407181917274154) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 8560145024297365651492) (lf 778271) (lf 778271))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259855) (lf 112161460944936) (lf 4228259855) (lf 4228259855)) (node (lf 1663051) (lf 8560081958509419560968) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8781505964177399201848) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 810731505810817156) (lf 1135023665269669972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 9371846814931498893376) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465225) (lf 6272631653468280750094) (lf 5436465225) (lf 5436465225)) (lf 1657384043480219696)) (node (node (lf 319523) (lf 9372080975723843518480) (lf 319523) (lf 319523)) (node (lf 106115288719529) (lf 950356287794053132) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728663) (lf 130853293113386) (lf 1728663) (lf 1728663)) (lf 17114718399))))) (node (node (node (node (node (lf 1106053) (lf 16980385985) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 10200776728) (lf 1400995) (lf 1400995)) (node (lf 101716973658265) (lf 1044957718492545036) (lf 101716973658265) (lf 101716973658265)) (node (lf 1630359) (lf 114361021104176) (lf 1630359) (lf 1630359))) (node (node (lf 92918464454789) (lf 3506497) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521225897) (lf 927853678659469340) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115624272048) (lf 1004403883784994864) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 8707800041680603316260) (lf 1843297) (lf 1843297))) (node (node (lf 711647915559436422) (lf 3506559) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449436199) (lf 123156577386536) (lf 7449436199) (lf 7449436199)) (node (lf 15772262603) (lf 8560145008904202862600) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 8781587032269226901566) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 113262583201856) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 7010510423617259749390) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243))) (node (node (node (lf 1409359877) (lf 3293453) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 9371810764144247308312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532509) (lf 14161182740) (lf 532509) (lf 532509)) (node (lf 1008925627771322520) (lf 127556100358206) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 7379454321087469649950) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907571875973) (lf 1071979319612260414) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 8560145025396877279270) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750796) (lf 98966985670684) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 8265042159511796252716) (lf 4362477585) (lf 4362477585)) (node (lf 100344827885064449117683724) (lf 104463000387596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1941613)) (node (node (lf 31337759285257) (lf 9663905808) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930803) (lf 138551887888456) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 134150351650836) (lf 123709085556937) (lf 123709085556937)) (lf 1135041812513849524))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 1008893184392282140) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523358271) (lf 15571083368) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 6789149506826970382372) (lf 2056403) (lf 2056403))) (node (node (lf 42334217707533) (lf 3473761) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020201997) (lf 7822284265248361283614) (lf 3020201997) (lf 3020201997)) (node (lf 15503777927) (lf 101164197019656) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 8560118005998136262698) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256136) (lf 810740302842593320) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 6789149493632830849036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298226494919463764140)) (node (node (lf 7969822186296669536392) (lf 94567664025616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505322675) (lf 9298167936022699835476) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135043605) (lf 93469494558756) (lf 64327135043605) (lf 64327135043605)) (lf 1024123))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 864790088797028380) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691372703) (lf 1099000915631702052) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369885) (lf 8560081973902582349860) (lf 8389369885) (lf 8389369885))) (node (node (lf 918828891648401540) (lf 3195253) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 7084360464600666636328) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 6494001586253917896712) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8560172052492199690288) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 1008911880586788928) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 116560447045686) (lf 3557187621) (lf 3557187621)) (node (lf 131405532684431) (lf 8560117989505461846028) (lf 131405532684431) (lf 131405532684431)) (lf 7449976913)) (node (node (lf 10551960982613777399830) (lf 8265060158517142978576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339772715033) (lf 1004403881100640264) (lf 31339772715033) (lf 31339772715033)) (node (lf 778263) (lf 127554489745446) (lf 778263) (lf 778263)) (lf 139104664527069)))) (node (node (node (node (lf 1597573) (lf 16913268928) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 86871619387416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 833265998702641304) (lf 14966439950) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510288981) (lf 134152230699056) (lf 6510288981) (lf 6510288981))) (node (node (lf 110512261111941) (lf 3195205) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 1008919572671741980) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1614019) (lf 1004417077924724784) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 6494019617145101828134) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 927828394321764486) (lf 878296495001272336) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228177935) (lf 139649252048936) (lf 4228177935) (lf 4228177935)) (node (lf 15772246155) (lf 8781695088973470040072) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 8560226106682844512324) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 83572547584016) (lf 2080563219) (lf 2080563219)) (node (lf 134702322573477) (lf 139650862661696) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 7010591488410552565774) (lf 53331750395921) (lf 53331750395921)) (lf 64329148440629))) (node (node (node (lf 2483134469) (lf 3457297) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 9298086838244058185752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1024053) (lf 14966636582) (lf 1024053) (lf 1024053)) (node (lf 1007691) (lf 114362363281476) (lf 1007691) (lf 1007691))) (node (node (lf 11476770955) (lf 3375445) (lf 11476770955) (lf 11476770955)) (node (lf 3020251173) (lf 6641602572536254922782) (lf 3020251173) (lf 3020251173)) (node (lf 7822338331541218279556) (lf 1062977070374420584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 8781587019075087368230) (lf 1990891) (lf 1990891))) (node (node (lf 97316511015053) (lf 113262784528412) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477613) (lf 123156845821996) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082829) (lf 129751768203276) (lf 114912724082829) (lf 114912724082829)) (lf 110016824868412175078228012)) (node (node (lf 10330573028832560988168) (lf 7084261372214724771856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93694038668630720082395158) (lf 123158993305676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322191048) (lf 7010501419716539875348) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023543))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 864783491727163420) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523358271) (lf 15973736558) (lf 8523358271) (lf 8523358271)) (node (lf 2056347) (lf 8781397866791225835556) (lf 2056347) (lf 2056347))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 109961766567966) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 127552476479496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 8707800044979138199594) (lf 15638241477) (lf 15638241477))) (node (node (lf 82814444134824463330082835) (lf 11275624488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133602810945683) (lf 116560312827956) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898083468) (lf 6789167508031340363788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1040495)) (node (node (lf 2080612379) (lf 100065222246416) (lf 2080612379) (lf 2080612379)) (node (lf 135802505322663) (lf 9372081013107238862932) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 104464611000356) (lf 134704470204565) (lf 134704470204565)) (lf 16980599019))) (node (node (node (lf 40134926016521) (lf 3424567) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 918834384642424860) (lf 92919941079177) (lf 92919941079177)) (node (lf 105565935550622) (lf 1004403883113906214) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 6789203550022498926628) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288686631) (lf 7379517376979811090472) (lf 3288686631) (lf 3288686631)) (node (lf 128107132035209) (lf 7674593206973476683784) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 8707908134668730171440) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 138550679928886) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 93468018163726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449747505)) (node (node (lf 105014032031887) (lf 9371873810140984098832) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953443865) (lf 1062972116733624328) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 97867943788586) (lf 1777875) (lf 1777875)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 92369177608216) (lf 95119098552453) (lf 95119098552453)) (node (lf 516139) (lf 1004399483456716814) (lf 516139) (lf 516139)) (node (lf 6510288921) (lf 129754318340146) (lf 6510288921) (lf 6510288921))) (node (node (lf 110512261243017) (lf 3375433) (lf 110512261243017) (lf 110512261243017)) (node (lf 368683) (lf 1135023662652096540) (lf 368683) (lf 368683)) (node (lf 46734412161093) (lf 1004407182856798264) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 6789194543922755797030) (lf 843877) (lf 843877))) (node (node (lf 26939175854093) (lf 13087408144) (lf 26939175854093) (lf 26939175854093)) (node (lf 11142328850567661961254) (lf 7600869300864496861228) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 59928551710733) (lf 6272559594774731063308) (lf 59928551710733) (lf 59928551710733)) (lf 15906726091)) (node (node (lf 10268893319) (lf 756683904920027152) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025301) (lf 9298077857433082495048) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436416017) (lf 91269397528596) (lf 5436416017) (lf 5436416017)) (lf 139104664576213))) (node (node (node (lf 4630814725) (lf 3277077) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 123155503644696) (lf 127005875298439) (lf 127005875298439)) (node (lf 3557138461) (lf 14966784056) (lf 3557138461) (lf 3557138461)) (node (lf 1827037) (lf 127557308317776) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3539285) (lf 13624270987) (lf 13624270987)) (node (lf 7315234859) (lf 7084360459103108497438) (lf 7315234859) (lf 7315234859)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 7231916403891613597738) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559503) (lf 286748) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 8264961099116549947444) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323589) (lf 6272631652368769122316) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590605)) (node (node (lf 101715094462601) (lf 6715371526736136437776) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730988573316399126) (lf 116562057658446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229187940496) (lf 8707655917696434176020) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783987))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 1144006672784883740) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341879) (lf 950356289404665892) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 7674611236765148987428) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 8265096195010743402526) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 6125057697579801018376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 7010564485504485965872) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 9298167918430513791028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 8707628891700623392780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452495)) (node (node (lf 10671579275) (lf 8265006115321614434320) (lf 10671579275) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 1004379691844468744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 129753378816036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072701))) (node (node (node (lf 79791760605869319544422404) (lf 3211577) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 1135007169977434140) (lf 128104984289447) (lf 128104984289447)) (node (lf 1144019871287656606) (lf 1071979318001647654) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 8560118002699601379364) (lf 794719) (lf 794719))) (node (node (lf 5301854223) (lf 3391869) (lf 5301854223) (lf 5301854223)) (node (lf 4228259879) (lf 9371765736944066543656) (lf 4228259879) (lf 4228259879)) (node (lf 8560262138234951729288) (lf 6789167505832317108232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 8707718984583891894322) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 1144026463994478627) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852204085) (lf 7600959383852160712768) (lf 7852204085) (lf 7852204085)) (node (lf 5436465229) (lf 127552879132686) (lf 5436465229) (lf 5436465229)) (lf 1657385143260479568)) (node (node (lf 999903581552427150) (lf 9371954874934276915216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115288719541) (lf 1004392886252634124) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777815) (lf 114360618450986) (lf 1777815) (lf 1777815)) (lf 17114816759)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (node (lf 352283) (lf 1044957718626762766) (lf 352283) (lf 352283)) (node (lf 14564368537) (lf 127555697705016) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793297612932) (lf 3375437) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053936882281627786) (lf 16912449564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747322053) (lf 1071979319209607224) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 7010564480006927826982) (lf 1925349) (lf 1925349))) (node (node (lf 26939175837705) (lf 1135014318682636312) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 9371756731943835041836) (lf 3288702993) (lf 3288702993)) (node (lf 59928551661581) (lf 93467883945996) (lf 59928551661581) (lf 59928551661581)) (lf 16040943787)) (node (node (lf 10671546503) (lf 864770297587531792) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319124) (lf 9371900862525073948744) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912858316945) (lf 101165002326036) (lf 114912858316945) (lf 114912858316945)) (lf 139104664330421))) (node (node (node (lf 13221568645) (lf 3522841) (lf 13221568645) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 819741997224149020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 14966833214) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 130857453863016) (lf 1827019) (lf 1827019))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 8264961087021922041886) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503794375) (lf 90169080578056) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 8781442906086034505770) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559497) (lf 139648916504604) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318323159184) (lf 105565196386356) (lf 97318323159184) (lf 97318323159184)) (node (lf 130306960629957) (lf 8560027917512914272268) (lf 130306960629957) (lf 130306960629957)) (lf 1135037413930598604)) (node (node (lf 119309428007049) (lf 9371702673355143708688) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107859607) (lf 138552290541646) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 9002812830075578630164) (lf 1728707) (lf 1728707)) (lf 16577781943))) (node (node (node (lf 11208351879) (lf 3162407) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 1008900880973791260) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309023) (lf 1004407181514620964) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 6567833613938326896676) (lf 8389369941) (lf 8389369941))) (node (node (lf 918813498284261508) (lf 3457393) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577741) (lf 138549069316126) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 7010501413119470108680) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 8781478938181588418608) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639475) (lf 9371810780636921724982) (lf 3825639475) (lf 3825639475)) (node (lf 114912858267791) (lf 8560081960708442816524) (lf 114912858267791) (lf 114912858267791)) (lf 139654017663182)) (node (node (lf 6241361933) (lf 8265042144118633463824) (lf 6241361933) (lf 6241361933)) (node (lf 31339772813353) (lf 1004392885984198664) (lf 31339772813353) (lf 31339772813353)) (node (lf 974937) (lf 96768163708966) (lf 974937) (lf 974937)) (lf 16980599021))) (node (node (node (lf 92919001325703) (lf 3309885) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121808009) (lf 918844280247222300) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691389105) (lf 1004417077522071594) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 8707718976887310499876) (lf 1843423) (lf 1843423))) (node (node (lf 113809185431687) (lf 3383707) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600049) (lf 113260972589096) (lf 7449600049) (lf 7449600049)) (node (lf 5302231115) (lf 6789203534629336137736) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 9002866893062316474424) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954846693886673028) (lf 1135023667417153620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557072917) (lf 7600977398250670227520) (lf 3557072917) (lf 3557072917)) (node (lf 44535523123217) (lf 6493992582353198022670) (lf 44535523123217) (lf 44535523123217)) (lf 7852679219)) (node (node (lf 352291) (lf 756688302966538264) (lf 352291) (lf 352291)) (node (lf 106115288719513) (lf 1004399483322499084) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 134151828045866) (lf 1827015) (lf 1827015)) (lf 9408965512754617893054))))))
set_option maxRecDepth 524288 in
private def p28753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41de0c690368ba3128c2e84fa18b7a19c43cf8fa0a09f16f4338904ea0eb065434281f10392071407c90749e6f3a741358f36a0eb05bc82e43b5845a0ed2839c90510cf238443350718b7a413a837c45d1e6319ec798506d82f605cc010506b8ce21fa2834c0c503c1419e282865087a705c401043d187a218241e94f319e62079a832c19920c7187c0e25061900211d27f9cff308f9403e31e8637201d417e0498f52a0bb021403c8020a0b716e424b85c890d723fc43550598f6e1eec35c50578c6640122eac61f0ba941561b38dcc9113222c4445053920a22a647088a8a0a3117c791504f82f21752826c67b08ca4002344c6150b261a22825cf1d004141263a690478ebe313a822c06d0355410e3688222a0831a14233904100ae07da820c68508ce40447f681d5004140fe30a85950d15400e32d9002a07b05bc0104fc98b7a3f2281dd003031223340f388519116214281cc66b0b561a521d9c3b310df23bc43750378cb6185c80181ad206b231441ec8ef10793fc67f888fca067063422a9032a02719dc0e9868b118223fc0c484592025405680a8846a067185c33b81d30146079a818c5610eb91f463e987d10d7140be00c80e4a05b04042b5502b8b7a19bc2ea50298b7a1752813c49f0ba140962cf90238a0a151a810ce0d1bda0c1c6ef501f8d961d0280ec5bd0ba1232646588c89e6b05541a940a39e6a06b2050c0a1000e028a80dc67d01da07aa80cc32908f9405e1f083b29ff319ec7fc501591fe2302809c84703cd40463428467201f06840f94ff98d1a230447f884711fa3fe2806c1d701f207c2439c88b10e5402e46488cb110d4026460900791fe23f2802c67b0f6a118c3f750038c2e1a32800c74f0fe13ffe25e84f891ef23e447b48b18cfa11140e981e69133136c45888f9113122ce47788b29ffb16e430785cd1ff73d447924ff983ce17b43f74ff783320712427c8cb109d210e47c88429feb01a40944ff3908e3fc647f88829fdf06643de83d49083211c47f88408e9319fc3a44fed83ae07ca108c03704213fae337849f0ba53fa62868f3a9fcf02bc7bb4fe58dea1bcc3054fc78e3e1d6a7d6c2050dea3eb21e0c20508160f0430586f51f8d3f8e35786b302b20d627f0c6b30d4e016c11e4fdf808203927eec0af01b93f6e36587049fb31b3438242a18e3202bc16c82a09faf0e941f94fa98dd63ea27eacfc105c521ee378875a81cf02e432840e381c60024073485790f6215a7e9c71905393f4636586eb04ee1c127e5c2091f953f3e36c87a49f9b1bac13b8f9690fb236c43e4fcb82aa0e447be4fc98cd217527e3c06504793f1605a829e912722fc449485390be214a7e1c0e51f8314d42a1865095cf2b9c2138a4c9f7f05547dec04102f93eee37186fc9f731c443974fb788fe0d0a7dac4c100413ece24585c709353ec630e860a9f5f01242e781829f5b019411f4a0d809228327d5c7130e813ea602f82409f4f1abc3ad4811902200127d2c6d70e8121ee476887a9f471c8432844b5891e150425a4fa18c3a17527cfc53f0a621942434c8f110d120fe0d7881b903620fa7cec6eb0e093e6e24784b49f33019430548e991b623a27cbc05f0479236611c823b00221a9c1514817902e236242fc8f110bd3e56101804b0dba089a7c9c6e50e093e4624880610ace1bbc2644f8f8e7e3e3638a87170ca13e2e389875a846f1ae401082370d7200843df8f8983460f627c3c2030db61e14114800b06ad3dfe13682031f0e089434e869f1efd3e1e0038009047a1a9c14f4f858e320a7a7c1c48f00961b742584f818ffa203227dc48f00961b742594003840209541d484fb00060d227bfc23d00220a7a2a7c5f707b115262a786390a91209e45f88269efb1e141ac4f7b8406012c36e822491af235c476885680671b1401982129ef31c8c05d82a09eef1c7c14f47498cd2186c34a47458e8a1a7c3a44f7590523dce47f88469ee31b94795410f8d9e1c0a086c10d0022043a7b7c785071e1ea27b6c9cd13e21e444fc4f6b939a287c0368b4296532b9437d8b289ed30a4414586d10e053d9e3c286cd0f453d9605a871905451c2e3858ace9ec719fc31085ad0d291c2e37d8aa88e131c2c34e87089ec319fc2de861b0c153d7e128824519c13d7633f859d0a0a15aa79ec6811e793d6e0fe81fb03fe390a275c0af05a2037226fc4eb09be182a601cc03180a182a7accf2f03f23d5e0eb802089f71b8c11744f589f617cc27a4a0d891e173c36c84b48e3b03b4506471b8e3a1c6c3284f558c4a071a506c0f114193d4e31281c89ea3230c7a7c8f911613d3633085cb03c2211645988ef10893d2e32d81e10d163d2642188f911853d1e27f85249e8b14342b848ab8406081414747f78d06182c3fb8650903320644554f438dca1d6a7a0c40702f2071a2f3c5ed0bce1fba79fc681097a14142cd856a9e7b12f42b74f3b897a19fc2d0856a9e7310245544f3799ce33ec12a8cfc8ec31c7c151475f8ec21a9c3af4f35908e23fc41c4f338cfa074c3e481e91e631fbc0e5c84f1196241a0e0c1cb0bee0702797c19b03aa07e2796c75502153cae36687029e531cc439b86b89e4f1ccc39c86b89e4b19dc30786550d193c8e0c881e69e4319dc2cc86170d213c7e30b86889e3b02b405886509e3705541ab4f1983f6084278bc04101bd) (ReplayFast.packedGroup 6 0x44c601f809aa25f1ef423687fe9e63074c798512d8136004c0be512b91522132894d09f0ca141fe3c6907ea24f151402284b2912f401c44b512580820372891c7b9069a1e2a890c62f0fd9447e78e80e0a23b129427950579ee6401c82b8f22a23722a42ab511981da11940f581cb0fdd445e01d809aa22b00640be481b90362422889c0390a8d44463668f2b21bf1aa43d1419d833a437a887c8a70ab1443605a8f76a2171d4c3f95109897a15aa883c7cb101944162848546a20712e42aa5101807e12ba87fc32b025143f63698740a1f702ac07248ff834623fa87cc465210543de0c481cf03c943d67a885c8a1e7196c34681cf21e323047b981e4908321040f25009a0121a32877cf4f11861a32876c55920a61fc2875c5cb21d33d3c461868a8c6b18d448347778aa61ddc40cc81911c5439e0cd8020a1cb1f143f750e383e219342b850e18e521de286fc34b02b5437636c84b0a1b714142b447ad8ea215623d3c7ad0d421e9a798c7c908aa3cc286cc68b1ea2173286bc19b02b543563788240a1a71c6c3ae50d18bb23e0c1d150cf8e9e1fca865c6cf09613e261188f88a17b02bc07250af902220d2849c04b0dba08a283ecf7311820d22820c4ff0aa540fe1c6827107ad40de32d90caa02740747fec04909613f4e282856a9ebf1d342a94f598f8a41327a6c3e721793d2e01d803f0ba53d060d1805d0c153cce3a8877891ff067401048f9991e424a479c61f215d23c60d0904091db19dc81b48e78d0a3d62470c5b91e99236e33b8f4a91b31ed483e48d58c2e404a468c6551ff9233e22e8f32919719dc81f42118d92084245fc20711b122f61038fd29177093c7af403383f600ca348c61f1e8107a633e81e8869319dc348420184020d2224cc48b0931126e245849a893b122c24e420f83f6083a109c1fb0425155633c85548b9b16e42e645c98b721722347c6770d1d1fbe33d87ee83db19f40f641e58cfa07920f5c67d03d51fc633d87f08fdb19ec3f647f58cf61fd22adc6790ab5156633c85588aa719e42a945578cf2155a106c1fb041918d64658634902723b440948b991e6239a447c8f3111d2156479885491472384451482f91c220ba40ac8f91029228647c88a0906723fc419414f91fe053a432c8ff10c9220644088d4912b220444a4503917e140a410c8bf104121e646d8878906f236c41b469b91e21a6a408c8f110211a6e467869a913b234434d4635917a18d2419c8b90c69205645d86348a072274281414f9066053a002c8150009204e4098004a0df1f240e9906e845f1b8c0fec1fd045d1a2633b8688a19b06440f3c67d03cd432e30b868b8cee1a2a864c29d0d5e0a6c863c01906b1409e30e866f204d43160ca81f28fe719ec3f945d18ce2174281cc67f2071426e312909a9fdb1a147f64f3584123cd27d4c2051f513f161038fc49f2f08147cb4fe7840e3f9a7b2c2071ec93dbe36d8f6e9efb08247be4f87871e3e1a7a2c6811e891d8610387608453080c11442278406089a256c48f095912ce24784b28f1717043c5415b8b86056a111c2030445089610182248443080c110423f840a08fa120c20504810a6e103829a8d2b19fc34a423d840a08f211dc205047508e610282388bb316f42ec45d38b7a174a2ebc5bd0bad14462498510895f123c25744b1891e12c22b5c6810ad5132624884c88547081c151429d840e0a7214fc207053d15b6340856c8ad31a042b4456f8d0215ba2b8c6810ae11ffe34187fe86b308241ac435b84120d6a1abc20906ad0d4e104835286ab08241aa4f1b84123c6a0fbc68503ed07c634281f083e71a140f941f58d0a07d283bc62120ed0a8610382a09f9b08147e64f79840e3de27bfc2cf1efd3cbe3428f2ea187064c0e141f98d0a07e2860c4bf0c1542fe25e85a309f142f60c68f1f8c2e19dc0d790351e3d42ee282854a907f20fc46650b98072026285bc46d201d42d62d484f2a1671aa438245d18b7a1e6c2e850b18d0212f430550af838a07240b8905ca01b1a1480650ad89fa02fc2a550778cfe19ac2d38694a0a319dc1f39076914b232c45250038cee400a07cc0f901fa0082423c8ff108e4142346c6770d1942ae0e79050a153181c27c50a787f605e483250a58cfa06240f350438406410a0d4c15d0351428e7f8847ca143109c591509f8f9e1f3435c48ef8c7a193c3f4489b91de226a84ed0350351426e0ca8093038523f647f867b11fa1fba84cc6772006425e460909591fe23f4800c7c92001424e6468e9b1f5a182a800c45b0cf64002848c7c90cf6115c3da87eea11f196c3e481d108ba3fe67fc85e10bbe3cc2816c685097a168c816508d864608b46ef504f8c3e413a845c0d70041172e2dc85ca9b6b36d40ee8d5e905b226c477882c89b312e426c5089914e20a2834c66520d1421e101839c89ab125c26a5085808e05fa841c65b039e40ee33e903aa09f1e7c8274f77840e3dda840c189035917562de86710ba93c8e33e84631e4541fe2dc815d0b99102e0e081c30332102a828c67d20a1351631280930292051c05580e5008a01042798cf58c0e070a445c0c51a8920c6445883099cb343c672824b19e9229e47f88a69f0b00e406e41b1840e3e120d4c1b10bc206a283ec461076941ee80388dca04f16f48135079818a15e40934feb8b7a3faa46fc8e111bd)) (q (ReplayFast.packedGroup 6 0x640c1437ba03a060a1bcc38506f239cc1be8daa86f30dec1bc8dbe870b3bd46dd83851cdd4906080875ca47f1b5c111523d8082060a8b2c6f122c948ee37387c08a5310242018529143d48e62ab86290d1548de3ee8650a46b11ac07c52338cae16343455231820a040c010522f808a48b605580dea45702bc06f5229808e1762294c52908064886401920f94d6477e21a8b58a3af18f48eb85d6a377011c02585d2a28b1a9400686b702fa1e948144f6b84821eec37887fe8a53100c1fe8b390a5248842018a6b16b62d268018b1d9182401c84848f7a3761a32452c8a50e561ca458a48a596921cb458e483ba3be230a294c4030a5229aa333c62f0aa514a620183fd1672201c2018b590a52100c0af861b0cd21d244028b5b139a1ed43e2920f1ec640e42d287ed16862d1c5a6890511523d7a294c15f100a1d242b988070812100c1ee8a1f16b22d6c0c686670f6a1f1441d8619168641dc2d08b47169a0314394852890771f1433381130e9222945a380c51075229650f90770b3a3dac5a681af0e9a20e480387ec90771f1450f861b0cd21d242b987290a522d342d08f6b035e20ec45088f70a5645143ed452989fe1d3429488a50fd9489e3c292258da61e928d4c61b0cd24074814804902f93c8e23191a91e45488e28680209fd718747f5522188062d5290fc2f91bd548763538702a437010402285d281f3483407c9207a41a07dc0fa819f1ead4776043807b00410ece02191dc82bf057c1d98403240e2d5290ac0ab0215481e0af8403240e485278fc5951e3d486630b868ca42f1a841aa52158806057c2048a1ea427192c2a252118bee181c27b520787fa2ce40c68b4f07ba472c53551aba35643328ffc4c501fe15aa0d6c1ad06d247fa0d6cd9d06fe372a0afc42d152a481c216840902be06b2906c1d5033607ca0d6c409140e0ff453a86550c1e0f740d650ef8caa43ba0d6c18d0359481e21683b31535435e0ea90d6a39f06248e751fd8e7a153289ac1d50ca1439e2b085b291db06344764db98072037a518c57511f713fc2ab48af81da0cac093415f82be2a540b18a0682bf057c0b38a30876747f4204840307fa0f749068481090a201440388af07662d3c21c8bca87670ecc59c843916dd0ece3d388fb1b721e441d94db982c2481c5ad48fb82c2369a459c19f21cd22be3d38a9514d629d45508a9f0c26058c3da8791226a1f1432f8db9115e22cc80388fb0fda1da43ed4f5f8b1213fc25c8f5ea41f16943a68b4ca41b281c50f8807087228e26dec3671b7948060c884b908be4802905c7511771482627f8814a40f11846d052058d5e1d0a901c5110ca1480607b91bfa37e07b28ffc3671b2947f6204840303011dde39484ff0eed47ee08885a5020d3b0e1a38ec2a3f30b8c8fbcf6505d93b0e22982971d8547d68fa82bb055e0b1c6a651f5a3ea34e415a8e50a3eb0aa41608d369d83359415a8ec0a3e7011c8f8c6db045147be229845b16e1028e0c480a3214947b60248f9a9e3f01b478f51eb8f6a28828f4c86f23cf240c84844ed89da138c30551e58dd21b9c30551e38caa173244cc5891131478651886171789477e450852890af083c42b843c91fb23f434551dd8dae0b8411451db8d0a1a0c23c41ad835a40d43464c95892e172a633c009053d316e6338c950702316a633c36b06ce319a8ecc33505d921ce439890887672d641d98a38a3af17dc0f943b396de2f548488457031a0d1c3da83b3120547566888cbd023e35c28e9c5990d1d474604b840103323d4a8dbd1b709e1473e0af88eca34706448d148fd91fa23020c2d015235906060c2800b030147362c780c511b5472e0b088eca39345542ac51c78dd609028e2c0090135433e791884f120e118c3da90cea387010c06e51c1816a0082423c84711813e9638c8fa4a37f44ac2ac51bd815e0a7a8ddd057118146e602d90b8a36f00fc7cd51b581ee07928d9c06f025146c646691af906204a280dc465203546b632a868aa357405479251a983961fca8d3c32b01da04a28d2c6f90ef5468e22f901aa34311540e988c11ee643328cfc1d3233b11640f44ff983a611743e48ff8a337010c11447018dfe1c0435c489d913a224c24c514b81de452c2ab519983a61164852519780d63d328cac89510b9464e3ab87550d71464636a84b0a31f00848c6c1d7020607c2791c1cf1e45462e4538554a313073c0f351878992182a798c1911e6122964528906a2a345440f251858d9a3cac8c1c6a90f494606284854c9e933d24346517f8f061e928bec197013945ee05580dca2f306640e45177897a15a28bac07f032e070a8b9c8c90d1d45c627f8832a2df011425746098c1207128b6c6d9096545ae32a860f0b0e125c875516981fe0082877d0ef0b99459e25986d50a95459602f8240a26744cc3f45163a02a1a2a8b0c0910381457e04881c8a2bb1ed4872515b8a0a15c23d6c4b90f59456636e8f9a9ecf0e6c7b383a2a2af18240e451559152231a8a9c195039145462f58554a29f3ca43f4514d88aa074c866514b8c6207928a4c7130e85451e02d828ca28b12543c6901ca28711b40f95141822a236a89fc8a9120a1fca44cc4970cba22642e548cf81de233a89ec045096144ee2638f60a237446c48251399e960a4a89bc0ab01c144d632f81630f221732899c64b0a99) (ReplayFast.packedGroup 6 0x5bc0ce4beb8ede090c375821f0e092f5e9758c0f06ba1dbc60e8c1304260c34619470f86ba1dbc60e82130d021a0c3af820b17b21c3c5eb8beb04c20c346404bd78ede1a04341875f0e1e090c375823d00b62f5c12f8beb861a31ea5ebc30d17c51c3e121870f193d084e34086830ebe0ce412182a5059e0b4c1688213193e3194387c26104be32c428ed2d717e1084e61586810cfe2f5c64e8c010e1e1b14017821310ba205c39785130a3a16cc64c4bd784861a0433f826104be2f5c02d823d0dd6301c657802f0e1e1b14109885d102e1cbc289851d0b6632a25ebc6810cfe2f5c5f7802f0e1e1b14109885d102e1cbc289851d0b662faa5ecc24318323044130825f183e4b5c5ec4c13a5d61dbc340868325da1d7c9778c13184a31dc1828c849827304c18983071829304e609830d18d14bbe16792ef25e2304c18a848318e14bc61898c19048e3042977cc77193e091c63252eda5d61dbc60b8c8718d609546488313060a324c9588c78a5d71a04342810d067230d2974cc2f049a30da957c6010c064aba973c05f04714b9661a824325ca4b9c60f86eb047608f41fb805b183209945ec52e78486099c1348c1917b20fdc61052e58486017c7cb82390dd60fdc6238267186d4b8e5f4826919412f865f08c6b17ca092462c4be197c209141278bde97c32f8412d8c52983b1f5c60e52e18486322c64b824d04ca099c96c8c70a5bf4b7c135825f18c14b7e5f6826117bd4b7601d809ca5871bac9614cdf99be4b8496f8c87048e097c96e52e199be090c62c8c5d049a099462992d717bd4b7e121824504b2096c63792d717cd4b761218cdf18d64b5c5f252db80b608f296cc23b04721bac02d8bec9843016c11c4bf997f2308296bc05b0dd608f23b7c76f0d021a0c3af8c4f16031a043418b0097e7314c17d8c6496031d44580476f99061dbc05f8215066a100c17192b517e639f66078c350602313a5f9ce7d016a2fcc1454aad8806121a552c685154a1a0c3428aad08be2bda552c46508c22a9296ac4590d061a14969c45b15594b469688c15062a3212968c30b06123092967c30d194d3cc63da8f30a59b49ec3f852cb880e457a964c3f907a94b1e3bf879296031d3c58052c5821a303a961c23d002e1ae2960c45908b62b3295fc27500b61bc411e52b98d021a14099810ca54f014c0fe4cab8fd22022641c6830cfe2032610cc8505e63092601c6810d0a4ae23b7c76f256a313a5f9c6810d0a015c088476f98062fcc64182d90d021a141808c21021a04c43b74c218ed230823b7c76f0ed232aa641cc0317e62fe6340868505ea0bec1808c69182a017c055811097e7300c18e92a705c60bec1808bf91cfa2fca60ec6830cfe2022601c5ff0c021a0c33f86030be2320c61a8c1d05a2300c241880c983b30d464186810d0a4af46028c7d256a329c18692b718394af624192bb8d061a1423a52b9825a0432641d2a719064ae416982d108b61a0c22c8685155a110c8ec8acca573320c5ff80af0ec2324c1888c6b1cfa0c5460b4c838d021a0c6418c7906161d7c6494c83a572320c18592bb0eca320295dc311062a31a47e68c1499070c2c5fd82df19054ae634086830ebe1a043428c0b190a0c2461292b7825e043295ac6810d061d7a959c7350d7104260558108a5531a04341871f25514ac634086830e3e1b943b152af87ee0f62956c0b50ec14aae0e7865b03c146b630791aca5531bc43b148639102218a953c21517ea0b5416d8c33186a0bd46278c3505e60bbc6078c2f254b1bc47cb52a3805e083273ec6810d0a39f2950c6810d0a0bc417e8c85184a39f605a8d0780be044266fccdf1936321c12e8c5c99bf337c648826118b1337e12c826718c10ec61d8826104be341a1d8ce7d04d6337a1d7c3b10bda0eba94fc0291e3140c638986f120614a760178f18a53713a47c14dbba53636ec1bf8e6ea5370da41b38daca533188c81c52978ea61fc294ac7510b02155a949c62303890d5e3c28356a45b00e4096922c972316345c852918aee15f45c94b918b02164c5c8528f8e261cfa946c5690ae204d42db528b80b206cc93551298ce644a2944c6150af61a2a943c15301660082942c61506913dae02f8f6aa50717742f5868b202a079a940c1a108ce07da93fc5810e9a49ec3f685df0bd21a2c93ed1550aa549ee4828907115223242a985dd0d1549e630f808502ee070a47ec6150b2623f293bc29d054602bc17652758e321b5c16b8742a4e7390470687731c7d49c616a804301c9492615182e299cf339c73b8e4b04a63382673cce7048e097c6784ce79a0609247514cdb91be231a66bccdb04ba09441348cd699b7336c131824b19cd336e9248cdaa4df1b6c1ca87a8a4db49b415482bb1cb149b673382af1d75357e9368d5f057634fa936c2c70582399a753c453045a3a9a935c03b013d49a61d1926782aa0d6a932d265056a0b1c72d52659aae0abc6a05263825e04f42b55261801200640bf525f800e004c0bf4d69a4be3b2c15a8d68a4bf0adc1668d50a4bb0764328525b8dae089286cc60f21b1496641888cc830b183c0c25257818a04aa92ac6db0445494e68f82af1a35494622a8abaa49f3c74892524d8e3e0a72925c08b00fe0082924c2571c89491e229822d1bc54916535834714e9490e13f8220870b2d541a38b6886fb))) (q (q (ReplayFast.packedGroup 6 0x66e0cd81f0829f16ec0a7448d891a140a36cc6d91381309613a8c249a1f1b947ed4d07815e49c2672c03d2485335e05a829a842306848a141fb83f60842658c7870d5e1aa43ae87890ffd32be307865521d5271630d89c499530e648f945d18c3a1742651c3ff03324a4a333c74d0cce1fc264fc56f0ada13149114c9d8d12164c46388df0ef9326e2de8fb08d23066404b869089c3017427084c8988f311c1d14c9980da43fa64bc1950392403482e4c938f9249fa5fac5a317e9324635586a30e09321e3da88fc990b10142434c818c3619a480e4c7589261ac424886ab0b4a31d2635cc6b19ca095c1318e4e98fb1d3423191be98f716a45fa448f891e1ad4351861f0ba640740bc87a498ef06cc3054c758eb615a21b0c3791b820d846d84c718df63a9a637c75b0ae131b613f822498d7343c75982491d152cc624784930b7e19c491b901c9177335c59888bb1c96096c6784c65891e1244631c62509ed31869088f5298b311743f781e78bda079a615c20b05924992604d27705c92c9e3de8b2697eb123c2488bdf812618942794b3199ae33f473382491d392cae1408c06830b074c0c24b278332182a0c2c18503cd2c960d083d8959b085419a8292956b08541ce4ab181f614342b54a1d8b2243824e2c6690ba527062e784b2935b1a0433f8685156203dc59549998c0617c404a81c88edf115484142f38ede0bcc5ee81130d021a145fa8c35022e4b123b7c76f159a30ac5ef8bdd04261a0c3428487087e26644d68ab4933326641098683135a28748418a62935b1a04341874f208d266610986810d0619fc598904916551dbe109876f159a2b9433f8999181227124cccc2b0c0617c40e482130ede2b3457280910d0a26b434189c9211e26622cac6810cfe27042ca8b2b0afe2c9a2cac5830b2a2c924e0c6810cfe27144e1857b13813156347901503d1305e42889092215300e315863320750bce109876f159a2b946158bdd0d021a141798c030156341c14542f397ba084c1798fe71cf90bce5ee82f297f32fe463c8c93061a305a625c3a30da6311e1cd87850f4530de61b82a90576315261bcc59055e31e2615c2130ede2f7c2018ae5159b2f74629476f97ba1dbc6158acd18691dbe5ef8c3707ee2f743b74c3797ba337a617cbf30c0112d602286d509692fae62f82bb19152f7e1098bdf16462f7461a8beb05520b0c61982a118952fae61a82c117e92f9e034812a97bb084c340868317d62f7421f8bd7180a0fdc9578be70ebe4b425f3c6810d0a4ae4086833b25aa30bc7cb8fcd0d3a08945f34c0588b23012617c6810d0a303e003800902212f765f58c3318c2319461f92bb17ba318c6074bdd97ba0ad45fa4bdd84261a043428c0f186e4ae40868bdd06762b941358253188e3f346174c65987e11fc95d4c6197d64af463e92b5259d2fae10988bd17d5302e60582c718c92fae5f592bd042630fc6258c6b18c20b345fa80af00860a7c275869f06760892635c2130d061a14634c45908b62ad2602c6830d0a114c22d8ac297d74af41098c051fce318c61f8beb189d304e5c78753170d301695e8c049813180c2f892ca980b084c5ef8b2317ae0a746028719059a328a5fbc29b053a00246094be597ca2fdc1648c0898c71a0434292b698c3312c1648c2a98bb1c9435c42f3986a303c1798c3298a730d415d8c2a984b04e48dc4acd84b62f723b7c76f186918065668600983f1a9c14f4c1d801a039260cc6d104493056021925a98271a7c1124c11815e0a6a603c6d11803010c1124bf38dd608ea5f8c1d321490bde01e822484f709ec17b4be5858e2f925f3d2df18ba2f9c1318c9a97db208442d4be98d4e1d0a5f2c2cd18c52f8e8508a6097bf11ec6414acd959a2fb412d8c60959b09745ef476f848630ac122825d185e0bdc623460198b22f941318c908a3b115456642ff85fe321c62c824718d50bfe17f8c5304b231ba17fc24d048a317217bc6eb05e3016c11f42138ede090c34186850426180417882f7047608e45f486eb00b62f8c97142f797e20bc41c3860104261dbc341868517c60bdc638825105f60bbc6508ca7256231f217bc2f7082a31b2178c60104260c743b782430a3a4b8417f82f705e22fa46378c7718d2099c9588c7497d30bfc31f92a08a3b1dbc109831d0c021a0c34284770a3a1dbc974821297c7120423b460184260c743b7860107ee2fcc28ed2e504860c04179851d25521bc463d823d04ca016c5f1451d8486327c5f482650a392fce3b782130c020fdc9744be99962099c64f460198022fcc5f8821f0406084c3b786830d0a11d412186010c060f545eb834d192e099c1328ca117d23f849614c0197e60eec5f74bf397e6180430192bb07b12fce5f886010c060e1c95d83da97e3084c3b792b517e230041228bf298031dbc1098c2f17e3090c5f8823b04721bac02d8c0118c22f7e1348bde9803090c12e825b25b12fc618e8cdf04860fdc1dd8bd718be097412d8ca125ae2fa2109c21319052fbe5eb8c3e97d70c546074bd78d061a14387c4432581084e34086830426411a31fc6f10475084e1098c350d021a1419c847f021a303c18a8c3e842730d4609820525d630743b7824306ba1a04321863f0d060ce43af82130e1e2f5c64f8c65043a0b6c5f580bd196209ac5f8805b047208f404c86ab0042) (ReplayFast.packedGroup 6 0x455e2fa9156a7bf10c459153dd82c217329d7c73d01b24eba9edc45921054f6678e80e4a7af05747d053d5a052176430e8f8296eb164c2c68b74a7a74cfc4554f9b8daa3e6a9e8c6c5041d1b6602486d8a79f08c403352858ae61d22443c88711924a12840c593069140fe148903f051540d605190810c5a40d29e6c2fb1c554f2e343880ca1bb174c86e9028a72f19cc06c873d272d4f260238220a29f448c8a753b5880e4ed29e3c1410292168c08853c582ba236a9cac62502ee4e529e1c209040a0f6a9e0ccdb0ef54efe3cf8fc8a77b1ff471253bba3261ffa9c6c5a9271941ae3cf906aa1a319c486853b9889a40629dbc46503d14ed610a939e876b064422f83b4a7671b54369901ca76301040bf53af842a0cdc17653ad9fd60e5c81353ab8d0e203a7e9c59f1fa54ea622a903aa74f1a9c3a04b998b2616045cc53a58d661d029d1c5a9093e151a81dc65920754e861fb930691c3031424b88e0a2cf459c2a3539f81220cdc0e482930516065c8e3539d811605d40e0539b8b561d2234dc69b11c94d769ae81e8a7331a8c01053978a0a167c2a54ff787f63fda40cc751103120de02f81068fb7486c06f45238a4620dc3ed5395894a3d2c90d91bb00994e4e2fc8650a72303642a4538f893e18747da807d09e54e3606c81489c9f19ac2ce8e4f21b54e2e2ce8694a71316b43a453878c461a529c2c4a9190149f631784b90af649f240cc77b103215627e7c5d31f9e40a29c1c44d03d122de41888b6a23f101c99350c18f7e4302070c2d501c13c3e152911e895b3c3c36a84aca703066420081c6a6ff01a40e0537d897a168c870537b8332025c2008f54a6f310048b053778f3a1e6435c5375a0e60c629b9c0bf05c54dc6197914289ab162426a53699f064da4258536f8e4614427e4c61b1f914db631084bd0b4213ca7dac4911f694dae2c5812aa6d31b541725367905204a29b2c3f91f1146de2d084bd0c4246dc7f95363850e104a9b0cf7323312216442847ca6bf1be4147535d9eea049a9adc5a523fd20de24a878d190105a62d28748800b001441b8168a6b31b2c381493389fe24ca3ddc7bb0ffd4d5e3cd90289e2b0c9c78a53558f361ce43f453538b463cf29a8c57701ee46fa9a7c57701ee07b489591bea69b13fc45388330bc7178c820534b8d4a1adc3d251838d3a460a9a4c37f1cf54d1e35186b50f494d1612084c30de215c29a1cfe5047d4bf634e92fca6831aac35a87c123714cfe35286ad0e054cf635186ab0e054cee8f287029f530a2c7d4829298df1aac24886b1092631ba99cc6a50d5a1c1299bc6a50d5a0814101870305194cd6312809ca667015c083533187b20f443dc8358a2b3012c8ac532f8d3e1a9c382532d87264cae023822689df13bc3844cd5834e3352994c047259d4c9e10a83a2a4d349a41ce53258156041a991c69f0d421f52990c15506b14c7e3df87b91e4d4c7635286b30e85020e8a3808305254c6e8f28fdaa6333e0c64053178f021e9434e87c0a62b08e411d80631fc94c4e30d8fc921ba2712274c4e91e9612c2902c0bb0545326e2608c9a8a571a8490245278a4e18a4295531188ba4c3e22a8b6ca1a31e7c868530d8bea17dc1eb530b85260a2c3758f2aa61308548ec5307890e11a440450cb89ce432a982c6d7044d4c0e38c873ea6031b348c18704a5ff1b2c38192fd8d4e1cfa97dc71905454be62fa85f707a94aee2fb85f507ae33d495d52f78982020c27b52f58d3e1abc3d252f3a5a24892978c7830faa1a7c8bf52ef80ae0262972d2e51c414bb634f86af0f454bae36d82db18014ba67818e7904c63412972cda5034e3342971c2dd0e894b6696c82e4a5c312f42b852df851a49fc14952d98d3e49da961d2d125854b5e16f87448be317c432852d58da61b542ec52d18d421abc39f527b89fe15d43a9927b0fe54b3e36b8228a2d303fc0a340e1815e038207dc0fb22d14b2e7ca84f4a58b1b6c11352c38da61e8a960c4c50ae14af634084bd19354aee11880209e8f15d47a352b988f2121a0c2c4550309451e8a382928a9f17d42a752b7938208548a3d14701354ad634e8240a56312d427a52af897a2ac2954c039090e0f6409c827500b6027287ac587092e43d434552a18db61e92948c56d0ae212f42db50d1a0521874868527f80b60902938c203073540d681a9218a4b7134409552438c6607a2911cf4b038547ce3a891bf10321de28dfc75111f53fce31085a11ffd3c56076844d1fe607aa788c15d0f1a0e8a6e1cf151b86171c7884d899c36105c6f84d859b0a0abc6c451b9892216fc30551438e5a1de2885c6830b7a19c43e58f1ca213033c06a8020a187187c0b890c29acb3f6c3658be89a3335942e38d188c1317d430450eb832e019a67ac209040a0f5a648c5f319e931962608066888f024c6488c64888b111422350e189f213cc3678f9aa1b3015c01c809c93d716442c6857713d524ce2dc865d102924c6498893300413f860bc8fe0a0931d343f9905311f5411e0cc80911fcf10040e44fe1880e45827e6c3a307361e141ad4fb1832e02040e14eb38b464422753c6210b421a5273ec1f703ea17dc31e86949c9f17cc34a4c958b4a1a542f985f70ad619340f84acd8cba3252223c441088e2b0a44cc611113127062018acc933310244cc45bb8b024a42281c65521b1)) (q (ReplayFast.packedGroup 6 0x80c1028409051503fe07f84a38406081435686a501260ce425284090945129610182050d5a1a9414584a38e0a22ec4a740ffa712024c8618339271a189407f80170d560074358844717ea26647f084091ea60704a159157030e0574436848f0c76260c4a08809278e1d7405f87ff087e128c32980f70949128e0e984a290db00740ec8b3089472484495934f125d03fe04990c30b7a0ce49c686250946035406791091f6a3ec40cb817920be10241ff930101fe1744338944f141a21c416c8a6f00be21b2537c19720be0ffc20480930b7a1894632931b026213e47ed8d0f23ca2c0455291db194d21c617287e90f9e0a8a436d3150c7e2fe2420ca710aea29ba329c1cf10824aaa316c5a322d103fe31280932186128c8848fb102f203540678fb5032e417c204930106724e3407f46018cb64aac42188c30d1d12965a6842f177d0ed65868afd15fe2c1c331883a81ff065c82f83ff08123ec40bc85bd0126189432984a501fe4c5411d86eb0c0218b207fc19720be0f747d88179017e024c3128c6501d204c407f84f30e921254316886d17c2500c1da486d96c22da45b285751ba6381c12d8ccc8c5b2c34575843914a50ed60c8845f076a21b443888a1109e07b431681cf15222a6c7a38a8c8ca71a1407e931521d512960cb905f07fe10242de80930c4a3ce45608ad3045a12946179314894b319409880ff0e922b5456d857519de392412d8e9a8947024c8618339271a18940a094510ca6101420484a50945516622f945a8947406c05a8fb526020bb438c873f09464bf47ed84f6a6033e5411386d109ed12960498625094a49e40bb85d726024842329d45101260ce40a485a30b5a15cc0a090c30b7a4e347a981c12856061c301819702f205dc9438021016e194a9f0d3e1237d194e40480e9090e10fc3fc86510ca65162a2dc1d3269d5166a2b945918aa073c5dd934f175d516656f84391575515e5359455885e2a7a62ac1cf18a95146049833902821744338939528a23d4ca1584870332514e4018478a8a3413c204822723f14c6e5f0931b1175513e049862509e613dc09887050dd643aa41dc4ff0aea1ca441d868ea2e345c492cd259024d1a6642f8869254e1a64100544d864a3a62a25c80323bd51260e481c500ae00ec943539984064e6411354478b8616f40c150318a8e153481894458ffe2022a21c60907a9510621a8a6aa447187c0bb9222a87f1e141aa543d81ae052222ac1d3032211540f6543b87324caaa1cd1f9008e4c1411382e90d3e50de05a82a2a8630024085542fa86250ba838c61f20e13bd6a1b8e7306e63bd2a1bc35f06ce39ea829c8a7200e414aa1ac22d063550ce2b4856d098a041a730c3952589032e05280ca9b5b398473b82511c8d0dc66d683711cf550c615d82c9058e3582a17d42f05860b3469c542f9cd20b046a04dd19bb636542e38dd0a85b3f948c350af8e420a720b5d0af02d550ae0ca8f52a2e3195c2c7868e91c7237447188a711921a3c1a486290bba154a83cc6790cae45c22bcc4ff0af203c42ab908920f150a60a9817ca03311c4a134c998b2e3262224c449203144863de87fea0a715642ab85e9224132560808c950c7218f42b5860703e117b61ff905e83d307ac0f485eb0bda18c4319855b20a61fd2a13c19503ed509601286bb0a3e508e2688498a8430b5c967541f86a60d5400986a9048145ce8b99090a83b044ca00859716f137066e083811b5941d683a81d5192d506e38c8fc4913b0724243805b04ea08f23c7c6c70f1e22729f6c1eb03d217849f6514b914e3dcc8a55239909a48e445485dd0ab1481632c868ea0fb41f45f851bf8aee46fa8f1c60f23c5172630785c8959b184456650d9825a43627d8c6251f61066e0ea819a8e471c8c9024c7d832231f28a2c01f228950662f487f4a487141c39245e788ca179a62cc1d3200e3dcc3e48c588bcf3dcc92185e6a0af2f0482b8b64a48703b492147f3a0ae505a13bc2770685079e7b990070fe21fcc31981e68f571b6c3d54c9d8df6327280dc2e9260a0b8a2f3d0071ee611942f3901aa82f23043475415a346504e80a868ea8231b44852c04704511a6e34d87928ccf1fcc2f48666907320e441e8f73118a42922aad1550aa923661f388d8a583141496053eb8b264faaa07c6590caa2f2aa06c06b2819465e2cc9196980711943a78c030fe2241c464884f214b486431690a4a2e745cc4834f4d80e23d32a06c3e7035d502e2329296a7ef101c9fb46ed8dda1f02957c5a3255d038602180e0a813142405e5407a29e1e6435c879d229d4fd69fa8906a80b16641a44be7817e2f9aa01c7af193550062c9859913a14ffe2a685490a0a16d2938c20924e13d560408f54a7fb14142b653fb8e7a1fa22e4c6550b914fe62e185c106b54e4e28293930ae14fde04b8f54a7eb23241a450678d02419a8a8c8a71ee618cc3179150895712ac2e949ed81ee27b29f9cf3f0e054fc644788d2a29703bc8a585eb0ab140ee22c903aa33b074c8ce53ef8a0a166c8bb53ed8c5a1a2a91cc84d1ee622a44609238a33b03b48ce4847908e1a2a685cd0b1d0a09247554f498cb63d2495553eb8b022dda9cec40727394fa62fe819720954f9e261860aa27f1d3489f9040a7cb479438253e38c0e438402484f2a4f7195c93d4b3b885a2cea9f0d1550d15) (ReplayFast.packedGroup 6 0x2cc63fe875e9607143c392864f01792c062df85c10c8a191c62e4ad395a6367c1bb8da695a70dd41c18e228e870a943a143c1827a038a1dfc3bf078100ce164803295a3105420d8df295733eb411f80630c152a965528e0d243e35ea552caa506020c4c6ef4aa59ae20bec6b64a8981ba02b40f84a718022002404e4a6f94de366c6ca82451b2d29be53781dd1a3529be0ee8d21048a34721b3ca6f06fe0e041b38dbe94df29bc1b483831ce529be6d5836b1b6126660088009013124be93282cd056e34da0b6c14d02d908063bf82008d330ea434c492ba45e48b427949218342448432781f890db18947da8021010213ca420c0490a8d20ee394832923e51fde02b92148fcf06540e48c970ceb04d40ea81f08ca7119c0d090c507fe0754a2493310bea3e5c1ea86a906b118de2d28c9489ef065c07e81f08947024c312866f093e3fac2d4939509e605c47da80d1220911560e2917d0381111e1598fb8830f0ee41a9418587223c6a088c0130032042a07fc1850222128c07f809306724e340c380d508aa102422383ff080a120407c8b4716aa024c312937d0b5a201487084b716722d6c5a692510f6a15dc89f4455894606140c3833901264e3407f811101aa11545d78807085e2eca22ac3ff0812111c24080f908aa13da2f2c42f17a113de2168a9a88ab024c312937d100e16b4402814721c203a425b842f153e2dbc5df8adf17aa07442bb8c7c830f061420481110672024c0a485ad160e024c19c938d01fe04440c2840507fe05242d685a3030e102432985e50c4a13dc22a87e305da39849378f950db6011c35489210385179659b8ab916962d140c8945889ef0d4c79a8157038511560c284050812061c3298093067205242d185ad02820ffc0888455287206141ff84091f6208e404986250386064c6488fb10672061420284090282128c2238653029213dc27385e505c601348e045e58bca4c1227bc4f71f2a22ea22ac80309021d7c22a8abf15ba115c31b46538672024c0a094392135115698884548c6f18dc32986750ed20dac786467586d63b92329c36b1e1518de77c8ed70ed23bda22acbbb070a2f4c3a68ef8830f024c19c81490b5a05040c28409088e0ffc202811109464e34312845521363ec464881c303262c1c0c393010bcb00249e34187830e08e445d418789ce061c02691c105cd1156049833902820614204840528710ed617192fb05d9087e0a981d8830f4bf47ed41858672024c7a981930946065c0c28447221205040cc942b038203fc9c693c7001202d40c1848705c60ba410f8f9b10da514c97e4185812607047a98199032603fc31293b5030e4e7a088c0ff01261894088815f208e3d4c0e08193030a03549da8182830b0444049833901fe06120c3c217030506160af8f53032e064ca1581c10c4a411c9da93c70012060a088c4a301fe024c19c938d088e04440c381950326065c0cc91090282052407485730b460ed40c285e508aa2b4c56a8ad90c1e4f8222ac1490ae6050407484548bcb194c2edc80315410ed632a86570cb62a220c2c187032a06641da818515bd0ed6a0783b488ab073c878868e876b03a40cc8195086a29d452487c70cee074c22a88491ee6230434591ad0bb62eb49048bb6830b2dbc0c28bca8223024c19c86250386044406a8047076a0bb2271d08f161d0ed6049862503860444023833901aa002497d82e28223138c08883b50d3e024c19c938d0c4a03fc9be81c320be0ffc20281830bca0ce49c686370ca729d45468a911492118c3da927a8c6f18dc2178a6a8c6f2a844018a9e89c7024c07f905f0c4a070c20283b50d3e04440c185e506724e349be80190026057427188030fce20ea2f2c153067207c431b943902624ac2271c3b50d3a417c1ff8405012618940e180ff0306004c11f865b02220ce49c6937d02ba138c0748147028215cc05f86011255138e32d80930c4a4df40e1815d20be0ffc2718653039e02fc0a485730d1e23047b9905722a207942f2819120f22d8231bc15300320ce40f89439054604c496582e489c710143128ad315aa3ce456c84ff0aea22ec8d69301118212dc8c54111a0be10141ff80930c4a070c1da86a10d3e0ce49c680ff26fa0574223868709461b2c3668183002600642e181530a2218dc3fb84e3028e052407480bf0222200c240920d0cea210432d865312572b845698ad509fe324a420ca49154229d45468a9108c61ed482446758cea194c420845510a224248488581152519d62c0858d15a1194e7a485e10ca504460a385110d0e19d432887d5246a044241dc65b12562f2c5d6883b176d1fde31281c302a6170c1ff860b2476200c2e186870cea1fda31bc6831012190431b87e8876b417c20280930c4a070c07f8339271a47b411383b50d5212fc3d484f70dd610141ff86a91e36060c2e191e517c2316c57547e7817e4f1a1dad05f080a024c19c938d0c4a070c07f91ed030600642e1815302aa1f9c1ff8013047e089c9be83b49257183c7a48abb085e2b7a1dac0bf01260ce49c68625038603fc8f6905f0d0e1c1445d84f5026207c41da880314a60ffc57a8f39160647bc0e791aa8fcf089c0498339271a189407f937d088e128c176901b0e0a1c6427b85110d721cfc30285ff0f9a1e2c3f386509243024c382921090db024c3828c60894b)))) (q (q (q (ReplayFast.packedGroup 6 0xf060c6940c85730c94704427d84764b9c11c86ab000e481a100c34703ff114c74f416d834e332a0a6c61f2039000e6f283051ae9000615b82c90e4e0a946e3816d099605346fa80011be24d3c02182c31bda09f424d822107263662000c7270592371c0b684cb029a37d436181ff057237fc152934f0086301c16183770fb208941108df91bda1a7424d8d99071a37bc3bf879311ca23ac42f88691126000c6ee83c109320004015820119820e9417843c18e4e05346fa82a5269e0b0c6f685130a320f046fb449b806a224215cc2a50db60894021934e83ff0b246e382c31bda0a046fc826d1bba1b8c0a68df504fe3304015816d04861b0c26586fd11a6223c39686be829b0b246e382a50dba05346608c6d2719053615c8df10592371c02582a50dba08a41ae8f7b048605b426581ff1bfe32a41c78d991bde009c0d382c3029a37b41368ddd00a622e215cc2c91b8e0a947bd827d271907fe1648dc7054a3dec0ff8ddd04da4e320ffc6c10592371c1528f7b048605b4265805303fe366401381a700ee208c44082c31bda0a047dd8df883ff1b041648dc7054a3dec121804b0dba08a40b684cb071a37bc16183a91bda0a046fc86e310c608ba0b6c2c91b8e1c9c15282b919824e3457d8243050209b413e8df91bba37c435d86e303fe37d436e804b096608a42e2835d02da37fc24d838d1bde1f641d48795254e217c472449b80960a9436e822902da12cc7c1866f20e236640d38a2909a637dc29c934e82db0d7402586dd0966171436c838f1b3237bc01381a7029a05b434c883483ff4e341648dc715f60a046fc826d1bba1b8c15c8cc100a609f46f88243054a00ac26881ff06ba126c6ff8ca9071e36646f781a7029a22e603b86991039126e1ae84d10d761f6424d86fd1b32234c1c688b9258e37ba0ffc7270592371c15c938d15f609f41408df9198213446f881ff1bfe0ddc5a14afb8592371c39382a515f637e4603934e95f70ae466082c91b8e0a947bd8df509a23ecc0238221072637c41358afa9f670ae466082c91b8e0a947bd8df509a200ac9c687271b3222449a748e98cde48a2448cf7b1bea1b0c02192eb044237fc1ae85c71f66224447487d90f290ae615c938d858637b215cc2c91b8e0a9401e872704fe4d3c09c82b89f0f026c668c01101b90ae653880dc83ff0a9492a8ca90db647c48cd82430046012c01e93a7260a33446d3826d04fa0ae46fd8da51c664e3471e92e51bd207fc053848b0dc6014c03b881d10be2044953814d074a3e1c70b42b9857236646fa8df91be237742689425034e014c44ac895104601da9d3c243054a34549178d2f1a5232cc6d3826d04fa1b0c6968d1d1a4a134402981a700ee207c447872d09314d3e9a78d1f056e34ba9d1cdc7056e375a9cac2c9055e37ea9c7c2850372104a668ccd105723302636c03d18d927a615a82c71b8d218e43186fc818f27a406180c715194e3671e84d11c654e2e15a8df8a69f0b3415a8dfaa6934c449a7934893d327a406489a6a69f0b041548d1ea6934c4498dcded056a3482988c2a501c54c1698282c5057237b2982cdfb0556382a917cd211a5e0ab468f5195a73a00822d8c195273a101c88281c9038a16c403f816f231d413691781cb209907ee8ca81faa60312e48765229809648a296ec2110c9e44ba96ac8b30c154b4e1ff92cd8f7a0f628d3c5e71052469a965c33b01220502908c4b90afe1562876c75321d92eee5dd91ac910f221c23e51238f9a448a18fc31f2421062e0b085ca80a301440c581aaa5630ce424352ab8cc24f7294ec31d090d49be330816103c149963388650a2df132c24b858b1a5645bc7174b618c4610140bc8b610381494604581c6a45f03b49db4675832a403433a905ca43f49643475211818604aa051c1630145221641e8884985f195c2ba8c2ea4134824326863d0b523fac9d184a302a650a4068938f20d94826326863d0b52128406b8546a26719cc39e9132a3e715843af51ed88b24b4a5fac19517e9470636893e4a3171b6ca1d517d871a3cd28b4c60b09ca07228a8c209040a0f4235fc6bf2845342e2ff85f30c0e17e48f2828909ca1c1a105c20b1c92095c685420b8416098c68547bb847618fc3dd4bf98e9e2fe49dc513f8cde127c2a2511b88ca41340e59188a20b101c878c0971ea542761919434a0f30c943a8831aa0af427434650499ef21c64073829ea07702b406f4fb9802a006c0854fb183860a140e24fad8b820d627cdc05b25b9206607888189e8f0cac4ec4f39816e042a78dcd21022a330a78cc7d127752c9e3418b269e1b0ae47284f0b8d3a4e9a77bd2ed21f93b960c993e89daf188c823448d82024a02060c1e120d203042464e7388ce0d6a6e0cdc107064d22737c3811cdd36fe1b58ef49b4f0a0482146bd80f2024c0db91868937009c35e84d10b8e126c9f886fc90a700a495388531e310efe1df93149b2f1b14165929c99df1d4c078911b0fd9329e4539007208217a43f64c9783320f5264ac66b2715324e2c6868e98fb17d4a244c5d8dca1d6c34f870498b7074c81d4c2f8ea613fc9664bf983ce220a5fac62317c32f84a13406580ca08f25f0d44903e52eee82988c0975f065c0408f5296cb1ff46444b618cd23d2c9894b4b81a6036c0104b45884e4f7a59bd2d50bb240a42a0861d2279) (ReplayFast.packedGroup 6 0x1f2c54f4fad8b863eb285dc59d0a0a449c85d508186ee0dd4468505b87f6071a72dc5fb0bfa4b222e0c5c10b7a396a81fc3a30fc6312a81ac5c10b7a1e8a72dc7e30f45355e14686dd15c9350638986d30fc61d022f8c26f25b50b9e2fe85ef03910b162188b32857f04fc09d82e6857b1c4c3ae42ad8bde17c2155c2ad057a0b141558e5a855b0ab46a082a71aad0ab615682bf1a6d40567c1918b20393fc61f78aea9f8b1a7434f875a9f4b36c42b4401d802e00740834e6f8c22416a6e0c15d159936fe80a919c97272e4c2c8858d13bd2e4e4ed8599172536c634085f90aca19423f8c4d116851b8e23e8ff10fe1099e5358267168e27343718aba9abb004c00c810697db18141eb420d9b7e39ba03bcdc106ea0dcc1bb8db0805300a41068bed00ed0096012812100e934660aa817e97f334646ae49ed81da27b2228c45117f1179e19385e701da4d9a4bcc60f12f11b260cc92d28317184c0c5462d80fa18b2223c6c5088d0dc632b8370806f1b2401b42d785ae3e9263ac613255500ce1bf803298df31bc2444c1598ea1222595c2db16550b861708c14817702ec9b74f999f2e1a9c7e24f378ce6501a775c673229d3aae19a92b6846f454411b4ea387f240fa74fd047273d3a6e33c934c8107001c0414e978d024e4a742c6172069127630a9080806f00dc24e4e4b8ef6336c8d64e47a3b609040318f989b5b196c8b1458f8b1e45c267dc829105e3dcc46393ec99e3065493c80f899d700e48bd44ab808e0e4c1104267968e16444e6424f8cde12aa122c24f048a39941288e84848b092c1228eea849f3aac74d825d1c910936126824f1e6e099c1328cf0849f09346758e9704d23a8a126c24d19f6093c1288d0299f7093467d82571db90936126825504a633f236ec6dd1d3e36b412682551ccd1b7672386dd04b2098474e4e479c8e39141338e4a9d3f09141258e9e8447088c110869f18cd46d666b91b4823f047c70352058d8a4a7a3b4d273240a1da43b68e3ca40b382c3b28e08a36b07d40eb829aa2bf068499842ef85de37ac17a8ddc85df0bec1778dfc949b29341168a64a29738a471587671c4942ce35090b298ab196c62a50f5830600840cb88f2a1df0854203828aa0a703dc9c14f67842a3d9a805c8bb12f536464e28397190131ee80e83990ba530be1c6838f0bb125eea178ae492f3058487749758812457a4b9c0011c15206e40d81aa923b185c80b900b2465242e0ae90508fdb414ca0b47b38aea195c2ef85e90d1645548204125919a20c409247b1a02a4812360c0f7276d1a6e0c481cf2369199e3a984611b21154e32d81cf0b0603bc91c914b0d8112264bc86b10d5624844c392eb1282200c4c587590f921d3487a89830b0225cc48b8489123a24f471d865b0b6a1a3c8b98625118225848dc90070f5e1fb2244c5811006262c3a687c90fae242c24486171e42230446188a7200e329c82986671e9e42443f6897501d210fc4b085e90f661ec433981a10aa624f40fc86290a0210b4218864f0d36257c4ab897b0f3e4fea4b9c97921ea260c2c08921130e4bac4a0880313161d344b9891d0c2e0d24460900720a64244074928112c125ce87a89831242261c401898b0f9225e449e865b2002116c617890712ea232463d928912e54bae49e8987124243d44c1908f1006262a87ac9871adf201c4904d6d9ada35bc1838d7a9dfb11ac8624ebf9d7e0aec72e4eb99d720aec72b4e7b832a417a220c625164d0d8e2208362930f261c21a893c98571e7c0be492192de109c49e45bf8b7e124430f8b2686f311b449043718c1e43d21b7cad11c250d9607787c90b0a39ea1b0c36106f20d941b78370925f30ac4974ef59d520ea477e4e6f9dea39bc1bb8ef4a2c7458c8c44e7b90a2242442688a90e9a1174a0c855886db1f2494b436383a646aa1b0c37906c20d8c1b68e7aa58f4e549d151b98d0a06848dc52a78fc61cfa93dc6470c82182a90bd2590d1547c6338901ca38f1ef440651359f1a407a854cf530c4a42a2896d38b1a59045e08b8cb2998b330420d8cc49147060c00394308a4b228c292506382f2418a891d217044d446e1928e9ca11310b458d50718516471c149505584823da2556c33b155941163399066a05f1d4494484b92391405e1f28448977716043a68bba868f115c3da834721213eee3da846124f53bee0c68efa9f6716443714efb80da18641f28885910a06ba74fc2471db93a560628b1499971e6489146c799962cca34dd2ab03161b1c34d4d4581e24c02665c80717c5331e3af8e3a980f19342a24afb801208a2475d281254a4b721a3c873031a0d1c80b48e587623bea46cc3ff22f1199e80388a70e9a161433348d3a71241dc31185ad1a8a024c24281c927c6070245cc041205e05fa45bc1892235224e30c9044895f12bc88081c0912346ec8f848819f3250b2434c16100da2b3445b92568dc7073c07686e290c7170c89a45cd8cbe17320c2c7850309211e6f382611b8920d60c688d89047331c6108de08f2b415470847938d521efc1ac83d48eff00ec89646fd8cb6073c42346bf80561afa371c32b018a4d722bfc06d097203c42bf81292112156236ecea304ba3a5a2e6c6110b991b060f288c10d77178434541ff845a07fa100c22d04011a66747841b1d2912be02484ae8a3314dc8c8449b8c2e)) (q (ReplayFast.packedGroup 6 0x121470d93b5002e06941b591b704260d7419c8335054a00a4714802d1a4e0b6c1688dcf1be61b14388820f10ba205c04c80a7199201b40d38da1008202d46b980ab01be144c21a872e816b37cc074830d060a31bc7158de3040a18fc378836f01da481c11e8d1907920f2c64d8aa6814f00e461292ef1bc60c146b9409986ba1b14107885910f2120c70d81a508f6215c3ec836f1c5a0e443c283f31b420e940d3835b1992004c0058098805b120c0148e29187a30e49da8017034a0dac8db835d06720cd4152847b017e076c05a82eb1be6029c08a8e2d0fb210f4060887f1b42209c0168a57019a107c21090010a42145c31a4115871e0dba05ac47b066a0ce49da8483002e06941b580291c52121470d835d059e373c6cb885910f202d43b082a31c561abc1f983a5277622fc1ad8de3241a342a05ac999016a04520edc43503ba368406280bf1c520a9406082cf1b9e1b146cb885d102e1cbc38682a3286e266408acd73022a3322060c2eb005f0e341b74029890612149da836b236e0d7419a82a505ba0b7c1698dcf1a4e37cc951802f014e216442d887910fa209c014815d07e2077c0ed80c501821cf457e40c1987a30e4210843516220a64800874f120238ac42188150ebe154406043f1890637cc0538e1b06ba11ec21e80cd06de1f5c289815525a23f5c1ad402986ba349c6e792a310b6209c0178da10746077436987e314ae03343a78513251e38aa00bc483276a0d7424282a508f600a416e82df002e386c6e78d272546216443c83f4802f00a48db8335274e0fc40cc93b5214e120c24282dd236e0ce419a91ed241a403c7f680170996202481f8ccb0e661ce40ba8236805346dc19a80eb0051132e22d895287e3116c50c40eb88b62c3a014c3350672120c8db802908f64ed41ae84851c360fc443a887710aa38a407585730ee2452c62e8e2681d703ac71284ef1c56132c4de44ef99561d9471384ef0e0f06647a9870889970a948f98d730996378c95f8cc9022a481469382db1b9d132e42f830500aa1c1a075c85f15ee26dc3a78e2b0c7e378c2658e2523e635cc07583050e0f07f46f986e11f8d132e2c885990b2e2bc4579907715dd00a68db8483066a0e949d38e29123600a450c8f31141500a62428483066a46dc1d293a71c360ce40148e2b0c7e3e9c6f183a91c260d6c93380130016055c9554029890a386c9da83a504260ce419a82a527764f1c6f1802909961c1c7e68d0b9aba0c4c6b94707859e0c1a265cc3b24ce06cc0dd86a10f0e182c685932a80530d740e08cc9071a499c0298dcf0d421aa401484cb0e0e4caa9e3cc21047607043549266a7770e9470983a91bc62fcc995c7651c4d32ae3a78a18923712142418335236e0e949d38e1b067248346558a1912361d3c13e8e2b1bc60ea47098fa706b532ae241920d1c360e9486281950c7a193c0fb801725ce378c1d48e1306b61e1465552938f7a068470c83d8a36f200c19a907ba72a2c3270cd2dd254a07da708c1790381372e02b810d0216075c8628998860f0c1c6f94d9d9f8a3e4c3af8fc5236d15e63a8857886d70ce419a89bc802f188c8a9819525261a542419427001e4f1c7dc400f97ea188c00b800f0912454c9dd8694830b0dac0c293e115a6002c1ab418586d64c840c286a12656376a568c74f20f51e561b587951bb63f2c6ca479595a20dae1b5835f1b3a0dcc1bb8dcb231638621b5ce110f2a0da41b58d9f2316388a9dac4832769367670883751b394f8656992c51b294f760818f44a78f00ec02b93bb8b4202727d3c6a91f4d36566ca8dcd06fe367a6cac37306ea36526edcddb07020ddc6e64ddb9c460dcc6ed53b98ce64fea9dac485066a2bac9da82cf06de2b461138ad31efa002c08e4227808e4c84350822686df0dbc56884171bdd4ede3e4904ca76b4ed4242833508a6116457a93a915514ed62428e1b06e6373a9d4d20d034207dc8af87931f2d4e9e22d845315ed41ee83d8a1ca54f0bb417186d30e324a9a050c35d080a14a405053a3810a07027aac1971ea94e7e2d4873d0a913b7639e867327fd39de73b825f04ca399a73bcedd04b639da876c0f121d94e5621a8a52a30319bc8c0524b8c4a42fa451c11111453af600385290676086c8384e698c9a18f406b859f0202151c01f81429ac3102492581c0824b04948d646bb905220bc7b988c70d760792158c2ab1cd23af41588d60a727108c9c6c42714d54c160c08d19073948be982922ea707110c229845915793f7e78e8fdea6af19c49ab5251880e494265ecc811ffa3f2208ec38f2589046e08d8ccd1aea0464703411b823604740918cbc8237330c08d8d7097d31a745f4536f8ce6152a9b3c12f24294d361a7878aa66b19bc83353318cda3a9a98cc6730a8d47868f0860f0c2628da180ce051c560bd41808df3286e35ca980c07726420832975d17b000e4852969c7090ed14b2611983d8a22b002488a5273a5424c62893d273086a449a7a6c5931e994ade0e993a8a4e729ac2179127a4e6449a955c1c5266a07028a7d14f07b54a7e36786cd20394a262c986fca4e710b493948cb9b7e232a93cc4591f6517b60cc85ec9197196c46552738f962d623bbc4b90df61dda723cfe51c8d45c63e5880e9f9f186c7e743e987d20fac50b516384320b8c172873b01bd453e20083bea24f) (ReplayFast.packedGroup 6 0x3fb48ca47a581ee1eb2331c0d12115148e29c82ec89d316648b943f190062f321cad0971e410afe049924a82e73dd487b4135880a41d2098d3890c3619a49cd81350262227c63c4131a71204d438488050e9216942b9939b100e04c4242813f027a0ce43a2817304b20afc5868b0f15fe148c57e425984b20b241668d3e857f1c2415f82c91b9a09ac65f42bfa5d209ac1308ce284b335ac1638e8882e71c245728b29199e387c12f8dd482634e2433481350cc61d242d28573100a4e6c403861b0b7a19fc0988f4b243605040b982ab0e8a0964a178b1507ee4c52155c2ed057e0b8a12cc7090e8a3e641558ae5165239dc67e8d0304b233820b9c6690c3604c47a5921b271204d4384939b100e22ec62e817305da0afe9d9930282e71d144bd4131857e4e2409a8709168e4e6c4039313026200543528205040e1acc9a5809f0e7e0e5c17284e882634e249cd9313057e04d43848b47100a201c3a48173026204ec945809f00b601747b08b19262e4bf41cb82ed285e355a098c17327124e6c98982bf0cd204d43318805100e186c2de867f072a0e5c3d08487262a04c43a28f8f254e02b410f81ef07e104c633f85bd2712186c402813527364c4c0b982bf100e198c1ca8397262a1c2409884e99aae30f485e942e82634e6c15f8749026a05cc30d85bd0cfe4a9c098931507e31d242d288050ebe2a921cac7090c3616f433f9183262e2ae4180c8bb15d505ce9c4939b26260afc5a38669100a30543a485a5100e16f433f830107e205cc97a839482e7201460a830107e213a49c4939b26260afc09a87090e921694403861b0b7a19fc0b983970722121c1e687a5254e04c4067910911fe2fb403347a58e8a355c3868c3c89d34e249cd9313057e04d43848b47100e1d2430d85bd0cfe04ec04f801100b63d043dc87a5072e1b74953829b18b90fc63a485a5100a1a7434f8759057e1e849c4939b262604d45a3911502fa004c8fd823d15490c0623380f8857f186c3a485a5100a19a49cd9389197a1a7434f875927664e2496981358cc619a44028c150e9216949cd861b27120cec2949337057e227c47a84e91f9232f4024869d0d3e4a7c3ac83f1027604d453193b3181223c440288070e8a0a741558a5b18d20c02531c33b25bd13a644f87a109d24c2a47ad3890c3619a49cd82bf113e0cec3318529100a1d242d28573100e3204985813b254e1d14a178b33086a23d252dc8050c3616f433f875f154a0f361e683cf110123d65318a5b0a46297244fcf8318f50afe9c486690676198c2948b470e9216949cd88070c3616f433f889f11ea4c4c15f8c9a872b45fc1ca42bfa7124e6c30d86690cc614a419d8807113e23d49898c67168e1d242d285bd0cfe04ec5b0911528522c5c15f80bb1f460a8a58bc669100e319c3a48573100a50bc58acb15163e2ccc2918b16994f22047f287c096c31d249c4939b0c3619a433185290676201c44f88f526262d1c2d285bd0cfe2d8264dc29316c33e0c64d9272968f4e249cd866316c22d1c9c48807273620143a485a50cc62d845ad857316b2148c5a648f5a37644e244fc6690c36461494f8cbc8cc710bc65545238e9a1f14331872909fe329c44f88f50a4532ae403880517aa4e6c5d987490b4a2efc9c48ba7194b3d7c454890520012f0e3a787511785326e64086af0f060e5263cd1bb202a4b149ea4c7782ee43d2633c61b25e64ecc65e41fb80c217e43288db11e7100de0fd803698bb47d41718ae4987b22ec3888ae487d30fa460d4925a142249261cc14700720512612d1ff0a0a2bba60ec61720ad306e50f8ff1167d2ffe6d483831cd92fee30f85bd24364f6250cceb9055e286258cc7810f811af60df86bc95f710248b04af3a5ce30840a04af185c2100c1d94aef800e00440724aaf855e0aec1bf8db2951317cc2fa86f694b31aac1204a199d720aa473249bd937a282e15782bb1bd926f66e482a91b8d124624884930ad2122242ec0af10b9254e63382248cbb197473749339c860aa4722491b85760abc7474891801a007c0bf927090ff006c60e487d88b2116c56e46798cf224ca43ccec105820aa46ad487790ee2ffc15a8c7890ef0aa41608bfa90eb006400580e490bb00e4072485b8b7a499242ccc31194a0c3460d48578d6e1ee401083510f15215658c8b1f14b2423c55748478376511c63b48278026001c0c14823900e2f4a40bd151091a1ec624480f88e67187c31a471180021cbc3888e0a8e5f00046fd4711854e375a386cc11285d0ac601c8ceb15110aae15582b08e0f0a6c66b86c9817207c231ac671212622448f845218ce2176228bc29d05361a7c57d44ef91224072266c15903b1132e08592150a124c62159c7131e850ac615882b305963c32159cd390566353221ec00b02b23f0a210c019001603721bec00906f9107e863829e87eb1b6c8cd43f3807a08821f8c52905250f2e71e8e33099a38e21e4c69d21bd0e5688a942924050dae00b848685b7005c57242cf872a495214cc59918a9083e9238b6e83bf1bac96d870683b711a4364411581da0262075c0eb108e3782075c0eb1c3e091c6ea40eb849609546e640cd80d60f9c41140c18312185c6d640b5838a064c7e640a7a33a16643d840998b3246c47904017866a46dc0758016805b166492c8f2080531d9469640178906))) (q (q (ReplayFast.packedGroup 6 0x34a42e38d32a1bf1a8435787408e431c843ea50bd8c4606540e250bb827a1d221a0c2a506813e1e01c8f86a15b00e48a350a3853a24ba845c5490a8e19346f0507f87e6088402381c0a0df119c2434cdf99be019282dc61f1139305e2328c170d81415e0aa923c832f03444798193032e198a81ac427171940be0e793b69d7316f475c502597662e9c44c8b0ca02b141489f473f8e7e3022809c10b03353fc619294348cf319e4848448f8c3e123ca244fef884e28927ebc7bf25913f4e47f92bc9f8710048324f8f843e19427bac489020231ba7afc16f0696435a7a3c78d27713d0e952808d11cd3ce68c882ec9e474a7c3824f0d80123c3278dd02b1f053c4624a85209a073f146814d979b2e43125e2c75117893c362849166993f0ca47a348538492214a23dc491193d0fa623d83e899fb03649cf4ab988d22ae23bbc4050eed089e1c6822699d704b467545c18da61702366c6cd2069062e330818a8b6333f42d8478f89161e3a783c5c522dd3b9631291689d57100c75540a38c26028a301c6031dc909f6102827c841701a410541198cfe41dc64a8880822f475478d8119022d3bee334861b05da0b9405787da9d8310041a144f99f6a13e2077c0ef26b93ae678e87da9d3f1efc89d4e8f8332416a56ac0ed01e22b5273bc7a12709093e94f870282f705ec1274e6f9e4e427c8354e6d8d021efc9f34e658d721e6c254814c8fdb160c3a987ec9c8b10b45ad4e3d9472420c56f4e2da29e0f52713cff91475387e2c08a2c9c370a5c5974e198e4a490c31c9013205137ee85190908a771d4c29d4a319fc61c6a2bac5751bf628c2709c5bd27663e3a6fdd1550d1d20ee2bb883a8e6b1cd49244de19f1a1d02434cbad0d29162e2c588689b2f0fec2384cfd880e02448a9489799fa0e721b8c89706e135ae0ae8b6d81224e02585cb6d045a2c2a6adc7b51e45353606c91329a7300ec8384d0b8ce64092681c66b217520b62c8861100de1bec24b9257105a136a67ed07f073501963058fe500c9225e7888acc89b3225c26c4b1d963a3c9233cc679120133862d5939099570814101828a91331bec44c407389ae1bec0394ad983320fec3de8cf508da2c940fb8e190202122456c4afd8c462bf2470c61111c12bf62038afc99371cec9594c7982ea4942634c06d0b2e3332633c1a108da1ef4592838907b51e962be87a48f6304043d84c3d88da4a4a60ac489237240b43134bcf917631725e6c46d03ed2c963de846d16492f2e3de846d22e21ffa5e4c5fd1e39067e0cf8c6494e3377c70482571985037e01c8a7101bd1b263b092ad0d9114ee078909c8a5f14bc29d8650978f004c0c9918691af0ea4700444791ae111a5e2c0f10b0a0c6c094877b045601a49af4bb98c9207c25d6c63d03e12e7e09f854896134e545844aaba72a2aaa5a9c0f125292d462da8e06965b04047e94b158df61dea33dd18d020a00822f1c44b1df513fe27f85770cca1d3c33d81d120021f242f14b058ea203c49084ad9a08e17cc9bc840101220664806939d02de03e495d802107862b5e07e8066915f03144574a99884e296a2bcc32b0af1298e2be8e3a8aaf1d442c280f10ef2155c09387272159296e1f88b888d374d44895869a87e30fc454a450b8a161c92519c7b907a927c6312897f81264df24bec215261225ee91582e491eb065c0e448418d0e20223bbc17527450fc65198841175a0fc44f888f50eee201c58b8bc48eef200c4038591018a07445e48b4f11862334421883120d205742168b53080a0704034832b02550fc65198777100e0fc44bd8841175a25f42c68b150fd617b4233848d15321d7c2d7845b1e0d25f64038bc48eef0fc4519897b10822eb43f5843512fe25f4531842d120e2d4446481350c1a188c9198bc687e30fc43bb48d38d421c0a3bbc97b146606544208bad14b6188c46988050c6e25d45cf8bcf15322ee458285890eed296e519897b10822eb45e28a5b08d62f3252dc1950cca07dc0748101165a296a4bdc8f5100e25ec3f58bcb15b22b5a5e5c8f512f6201c8478bc495fb085474f497b92f62f32469c0ff11a52ae61ff8fee946728cc54a4a998e9e482a0b9c0ed02e622ba54bc45f1f6528ce519880711e9178e4808905102a22a42f148b78f9222da2c7c0c50b1d28d694885b2878320f41e04a33978a2f2c8f08841175a28cc54b92331182401c4019001153128ce5e28bcb23c221045d68ab9146648cc46090071006400451a4ab9978a2f2c57e8ab897db0ce45ce4bcb886a2a525dbd1e910692e7623383f7090d206625c832b103121062898841178a201c47a8a949733074c826484190822a525b3d1a128092d862cc94148bbf316446094050bc2177c8374b4f8cb6474a420c841113d0b1621a82c4968f0cd42434b2d81fe2d1a52dca5b16592d1e5cc8bb7205e2e72420c97b1081296e2198bca90832eb452d8ad9108227c45e68b178cb6166484b868e9083210458a8bcc90830ffc2338841250204dc2434b158f92196c5b38457085a1ed45a788fd080a39ec5ce484187fe119c8088817201e19349d180d710812b665e6908f15b12bfea09914c94b7227c4bd8a5a95fb200c5e54a5b94b62ae680188c1200e40045e64a63a0022f3a52dc65b0d0e28d4800890711924784346497b900623d621a8bca913f109c5c447ad832a) (ReplayFast.packedGroup 6 0x3d9408183b722c51f4e21a88eb0b32021c40187d3093728e481b88c5107a2dbc24d8b0c8fa730f4043402d865616645f3874b22420de43e980e9286e4dcc0164bc7886a2cca3e8c6b90fa2448438f871305c923ae04388eb10062e4e21a89f891d711ac55688eb08d609f4401820f886a083c5864b0f810e200c1624a45886a28e2475c3f7164a11ac55688ea946342444e740878d0e021a0dbc409036d0fb612183ec89ab184426a4a2d87f631f2514c1131725068e0d193ce94433094668498f87e22912399d04f0e650eae2a083aa8aaf0cac2ab4989a1ea05f2066c3a5019924ce34f8e18830b0d740c2443d803210f205acff70169246e8ed8e46905b0ccc41648db8b862f1a423c03b108d077e0ef8bf290d7144c78348579f5a28c229dc4610a7515d632b85749033165c40c45ff8d6a215a0fdc5ff03f5205e48d89328f67119c40b479586ba1e52316c6691f9d0f8e21383e2883b1e343cf92a0876f08741d1804105c50d1621889c8810f2024043834485f316649554087810e400c4668831118a20f446188430c2e42644fd832b0b320be49518b0f0806263c19a82151fea066c10a840303a23f340ae88db20d202fc5da873d26110be604390991316262480188c31086332c1fb8467034207442188b350c5a068423389fb06562c3c035809901d207da043ca2117da400c460909516e2063419c88a710d6196c0e8845314522c3c9d78215176a021c2c6875f17821d448df87b31d36383417c841d076d28a619283e71c0a12047014a21a006230484a898f88622cd2316c335042a3f5c7939309181202fc34f926f1cde0fc21a2c809243a4a9c1a28a3a810f021c201810103363f340bf879f24d21a843548fa725be4d4c3814345868a196c4c784e914410d1632d8345064a47ac3e4845b11fa0ce45108a29142e02549d78403042a41c4515862d1f7628b21a2c65b0d0a400448288df08b647ac3e488fd06721d3c5148345275e025451589c10b1a46921a2ca212002241c464890510ce240c437845b23d61d3c50b822d1fe20c5c0748295255a1a2c30685e1068a4782956c5730b1a051406c8a2aa54f487451d8bed254d4aae1958be6a54f400448388c9169e263a34cc32b13210d161db85bd068a4c5434c52a389362dc27fac0e91fea3ea25f3c77b0ef21be4393829317ce0bb2839d0731fe14a864bc83f0a52719cc7bc88bd252539a6282859f23fe419c0eb81d51cd2008228ec0f70a394a4e14e829b182202e42a6869f0012216c2594b1d95422a5458e8a74916b189445a5291800238a2945cded2516335c60892cb17ed402680490909d7b21bc41a4be1832a2f82043c35d010e3af263ec19902de0d2ca2142b1832a0ac489281c089131224085805f18f94a2e1528ded117a1c32939c75326ea4a5a564cac9084e291a63ed15118fa0f627c4d00d1eea41727afd0970d113bce23383fb0eee205a774c48d15213ab6559908f14c139260ca90629b6f1fec74c4d499b6e3ba42e38ef28597392475682cb1a912d9e30a8b669c9716043a88e4a902b3fb401047ad87f61ef42368f5f1f121eb232fc5b90cbe2052935c19908d23fb46b08c3ca2633c2c7ed43e394ea0f8c52948b587f606640ba808d038d149645a86310a49043e985810ea25701b49b55035a06a2a7a28ec7a52256467a222c4450a3915fe19587510afd444e8989112a4cb2e0c5bd865d1711017602e8f5ca11712cc8454f4b9e963fac92bd257013549660cc84010389495e02c805d1ec12b1e3098161035529165638427148926be4d78427132927464e88427134149463119178a2a7188c8a9524b8862271a90ec43114351176550845d14912d7e34f921c957b330c70482631b91147655e851d16bd2af622e8abc9fa74abc7e944e7851608cc127410f99020a4c14584e70dd6043a924c5ab28792af622b8abc9fcf06647f3456f8ade15b42f986390d2948ae3a78aa0a417482c035806f1451482e4f08071131d48165428071140d480e2138a84a3f7109c52949d38b1a274a169c2d3117947160c4861721e5038e29e80e28d971b2c8a486e527e60af243dc71310f524d68e289348fef04b43fb51f1971647b62138a9aa3d3427c3c58f268b772e442dd51c5884e259a7cec0112389254e2138b848da31c644a941bf84e21b420dbc05b036e0ffc0df93428da31b447ce47818f024a828eac4f50c4d33460038cd0a3a70a9414f51b9893e043a16ac0af05aa470a8dbc03d2589037615280dc980f18f460351b18b6a4b042db4b938b2e2e4a8d0d26906a9466e1dc847087db0fa41f68a24a32b08ec11c869d000e089260fc2390476004460f4a5594aa08b453b51918022002404f5139817644e28c3c2a50539461634292d483f322cc0fc517f851a1bc496f50ada15a0a4a8b9c7830e4145c69ca8a54a2df16d42a242db850e0b6c1a142d185a246f28b4c1b924d5038e09e82df01c5276e2cc89daa2ab1b5c16e8c6ca27b44ec17149db8b1a164c4ed43ab8daa44f2117c3ab045d1b1637086c510a53e8e3918571098a4d125cdc4431f452a4e3a78a928b7716ec5cd85891755453e2c489e6977b1d3c3a88bbc958b2b1407680f713a92b164d780f1158944fe07680f713452a4e3a88a929e633cc453a513b8e321c8c89cc0e705453e8e22d8a7c9a671c8c7d14d299a2a)) (q (ReplayFast.packedGroup 6 0x4d60168405032a3d4c384811d007e1c1c09a81378862355a09ac23919a247d44e3411d805a101473d87771eea0654806906307e2183c420803f0cb613dc03c809104721c2409b820309f604d482e867501f217cc2fa81bb0336435c21f848301d20404096811d069e1d7c37b875b1e4e44cc1748b91052a38dc3458dc3118221943b2877306311d6e384802d032a1c1c11286d70a9248bc5c88b291c6d04de2028e7b01221c2403c82391eea06548318137087e120c36e875b0376228409a475ba07e3f340cd812d091e0bb466b44f7880a39ec3bb8f75032a403483183f10c1e07040ae816f102a0cec655875b004213dc07e82352596051c2b9868b11863d3c8f1878d11de4d6429e89c101c9205620281c102de39ec3bb8f75032a4034384881504060e6407c875b0042120c57984f705c223ba40ac405038205bc73d87771eea04dc21f8483102a1d6c45d88a192a225343048948902b183c973823b028e1aa42b9835b0d163d4444b4137880a39ec3bb860f032a418c86281f7090e03e431e864d020204dc097820922ce225c5c890e88fa722ec8f28fdb25b21c123d6c68525ce2ee498a46bda41a0dec0fb868504fa22ec38490b323ca3c8c3e090b111450dee8c58f95008e0dea35bc0851eea065434290c503ee03e432481010d5a1adc3e086bc8f2750e40a0476183e243ac7ab475ba0ea17cc0ca900d03822b5c81e46b184121a9410186b70f460e72351c6a9079249a2304c7c9190d06ae3ad81aa891f04cc09686dd18b900fe01f848f0bff10b4910448f8bfe00b40ca846703ee4044327803f225e0ffc61e8fed15723f5c30484890ac2076c02f8f2d0ec247448a8900f1006123c07486490d0a2e749ce87ad063a1f4c13686a30b1e1d04158908b125e25522ffc02d007e2ae4808864f225e0ffc2338195187a3f5c3049151201e07dc401848f07e247440ed805f0f7a19347f6920d0d0e1ac41ac8f7d1eda488435a85ff02ce49ac8f1923d00923d3c81888c313b646b2358c02d007e2ae4808864f225e0ffc2338195187a3f5c3049151122e1eb2304c19508ce07dc8088ef31fc6490201fc42d007d16de0ca846707fe48348af879320b500fe016819508ce07dc807920d07fe4544808803f22be017c2db90652446257c94345b78cb600b401f85b708ce0ffc906915f032a1e4c0fb9011039a0fc479288c3108618240ae81e1090e3e5c19a80c3163518260ca846703ee0ffc9068fed22a2071497c83590d6a358432945b78422273201fc687005a06541ff88090422119c0fb80e9202207347f6920d22a2196c8278b9d0f660fc418e803f0c123c940ae848911862334468867b108620c43c686ab0d620784477875b018612442b9812900d23d4c2db873d12ad1ece0ca84671fda07dc8088b9d02ea00fa304c211202206542338fed03ee48341ff91510912245c33d403f8c9a0ffc0e28609038217cc31283d92552015c95f82750912027419f928d007e3b72108c467241a0ffc8a881951cf63bcc7c487b327521e4c0e481c1008e0cec97c829311a60d62016c42d0422109c0168b3e842310b4016944b04211f4e242833518791f465899009163d084621682108e733cbc1ac4211842200b484c8b5a813301ac19980988a4f16f499a4493884e2e1a108c02d085a287a0d5c74f08c23bd477c404d886a40d2016ca23005a074447587d30fa201343e590031186228430b842713b206ac54c879f20d64ee43938b830b324734062815d1e22149a0d5d0031186210c4bc81610f1a41a49dc8a2e809b23ac3e887cb0fa6185c0e8804d144600b43428427035616f43cf867120d64ee45c1858d0422124c10a83372279124e2138b5d08222be448590d08357109c5ae818d2006231441e8617153225e40b091cb0f1a41440d583dd15f201a49938215066e497c8384211817e4f1459b404d91d611b40d087bd27861f443e587ff03a2332c511802d0d0a1a1c3e99003123e230c46393b910863d3c46f8493153201340b0818b092a42dc10881f71fda1fa432490e70e72205479391930dca1bbc085860b00ae475240ac42712c641a448944938fa2288c3e593b9005a109c519906a809b1f4c80188c31e9e210c3e888eb123e11b40d087bd27861f2c3ff81d11996288c32d868715320584937818b017e1254249804d1e4e23bc0f9404d88da06843de93c30de21bbc5928c6707b60f741c3834b183a01a40268ad71029124e2498c1494671c9c23687bd0f961ffc3a581a12786332c4b78b831e4e16343788779164a0c941fc8af894633e0c79c4a2f884e2e0a511c427005a4f7a48fc78d0f3e25e454c48eb805a4f2a3e9c02d1fdd1f4601693aa8d330d34519449b88d62f521bccb7307ce2c42081ca3113f5021e13e8a70805b021c40188eb086a00b42cc835d0a520fdc24d402d91d60cac043846b100610d43e98b0f066a23ac0168215169e230443288cd1062231c46f81030b323fd47978fcd02ba0de21ead11720e10de630b88eb161e021c2358b4f118a20f419a84350b32200c5b7818d08a607440d591411b15040e2cc81130d32288c22982f91fea362c5e2874b06260c345178e991f463ad2016c46b169e231c46f88cd1062085419a802d08d606847eb87bd07aa0d348a88215066a044c401891f0fa20be434f874b0ea230241bc8a2f0da6) (ReplayFast.packedGroup 6 0x30c08e836f1e6a45f414792690d524d6208ec26d00be09046ed86a924d21f4208dc02d011a1024243408d807e046c0468069023a11fc0de411d82361214016811b011a1a148628649036e01a40dd408d8236120408d848500160474016819503ee00fc04693a7199238146f181231c4a47cc9e6408d8016046c08e802d007e1a1c862864902260654342808d03560c8c53841ab8e1218948e0408da18a192420281950d0a22ec4048709011a18943e9411d807e09f208dc11d0906046c005803f005a06540d58069037b30840ddc137001506ae0e481c11ea6187c79a8709104e08e40dd411b823a120c08e803f0cb600b4005819520c60fc408d8c2100d204da08dc483032a3d4c38481c102ba183c3438f2511a2230c3c68f4f03560e3408d81bb849a0cac57a8e0311ae377a08dc1130c7e08e497391b1023506ae0e0816f02ea06540e485f3112e49a410486a90d5e1ad47d3823b0c1250dc09ac2ef2041047601f802d032a1a14862920d03ee3fb432481350376015c08e848704fa06ac075803d273106ae00581130355047608e8708837704d40168195241a002c089803f039207047a9861f0e12060c023848704fa03ac0d5c017067d04d6016819503ee03a40059063090e0fc418e8f25119a20c409a8069030b16640944135805a06540fb84870016418c1f88f25118e237c4618f4f1086183c343880901d243140e6865b03823d4c0ae88d103c2172c3c680c311de1c9c18e858f0b3204d43be8b2909a21cf45ca4137805a06545a78599065623348d780e91bbe2a9418286c91bd904d65a78599119a20c494e8128823b42cc91d8ee48017002c03c842d1399023686286490c7a065404687090c4a1af40e14103832a431490681f704fa18f432680fd0202040c45d408da18a09f404688ba80f300b47ba8195201a002c420803f0cb601e420490f112ea024419d916127a6183430f808120e213ec023898920aa075434e86a903e208a43d481011a9a2e4434588c1200e40047224081800e004c4c44079805a00fc0408079023a020403c802d1082002c01f8687090203fc38483391eea0654862920d03ee09f431e864d01fa040408188bb23f2253c884410384063e54884814923fa16ba03cc02d01fe1c244208339032a4034005803f020601e40428c21026a1b7409b819b1f1210b44a34137825a47dc247413586723e548db9123273235340cd90d7245a50e2081c0ff0e120ce40ca81c903821e4c30f923d002608e4126818515d50206016803f0102040c08ec4810d6d040e0408485010200b40058841007e040c24081950e0e4314906827d0c7a19240468353023a22ec5728aed1d862bda08ec1950d0a1c2484d86250239040e0408481010200b40ca87070016210401f8685218a48340fb827d0c7a1924080875f011a040c0de811d11764e9c572874f1dc63b341538e80823b1c2485991e51e461f0491e84ed0291040e016909b0e1222ec0d5408d8c9e18f492a923f0fd10206016819501020234099848303ed023601681950392187c00581c1279239ec384803f0356040c0c180130119040e003808d847203aa040c02d1cf61c24005803f010230841f98136810300b473d8709001600b40ca81c90c3e07049e4803f0e0e02040c18013047204da040c007008208e45e7400b823a196c016803f10820654202906307e204d411a860f032a1014831800b21e24e7419a821506321a2c34485730b02276c4ee86730e7a463428281bb10e1002e20289fb0c1e245c0ca82df01020234312800b02ba05bc0818901120e0d147a788c903e2478c919864f03ae1e349dc891500410d160748bbb0c1e24044838f4f1192172c3459233092a15cc1a2867b097a4ce427843458996279216fc4f70b26278211ac11d2495002e0e28625013a002c01e8fcc826b00b409a8235090610140e08345040606540fb8335023a27ec08e82df0862243a1a2c135046a0cd408e8345005a065409a8235090607dc19a840503820e6414788ab0ec10e660168195026a08d424181f7066a10140e08f530df24cf499f8674846b00b40ca8405023a00fc4208f5305ba08541a2802d080a1d6c1488195023a07040b78175007e21047a982dd042a0e341cc84a522ae1a1c3a7876118de07c432781d711de1e2c010887b046a46c479489db1c751d8601f805f14b20b7a3adc02d032a00fc42084051ea607040b7817505ba085425281c90be61be499e82710c1219d6016819502de05d433d811d080a418c1f882df13de27241908e4a8c1306543b042df805a05d40b7811d032a101483183f101d219ec5dd843113850b768388fa905264c2c145823503e24d644774135805a101408e81c1108204d41cc82df09060cfc86282dd11dd0b7e016840503820e640ca8f5320c613ec38483f1023a183c420803f0cb60b7c27b857313b619cc9dc873d24250b7e8ca824d035710c45724135805a10140e0817502de06547a9811d20c60fc43078841007e196c09a8483218a07dc13e891705be19ec10486ad0d6624640d5891085bf193431e833f0d0e16d416f916713b613de34583199182401c08142df8c9a18f416f903b11de06ee8b68544826b00b420281951ea61c240e08175023a210401f865b090e10fc09a81bb117626dc4df8609137106ee97388bf03e20b8c172873d2075))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c2df87bd08d2076c7a086991fca08f42f8869107461e8417741bd8392008c16f8435006206f40bc8feb15be429c5d38b6716dd0bbe341840524e211a43de8b2703b63a3c7a086f51e32132216fc841037a00c430f85bd004610d44fc898515be128c16f8ba716de185494442df8d0606640ed87bd208e01920dec1bd004610d422c8e3c858b2b849ed8a3a85631a344608c5920122b020c2cb2111ee2cd2018c031049a200c0c242a7a7821a3213dc2b31f8e0b92132c333236509360de803187e200c46df8f2484833cfc4f84235852e06fe190928a806300c440181bf039310b48ef41bf8062200c0df41c3a7f21edc48d41bf837e2e4c1f88f2511823dcc8a6808d0d0e4e8419c82c4837f00c440181bd804606ee21a8ade806300c40d5c0a5029f423c72240a5804601462168aba806300c4028908f014a27ea065c4db1dce099478040a587e23c944608f73229a423c5b883f1080a17b479288c51136230c7a7908f03a2183c32d8687175214742c9845917824a0c2188b3506724e849cb8bb5159a125c0ae937f09ad01460118ae10062014401189b080a302943e480230cb62b043da845711fa2b3c07f8050814b008c32d85ed1ebe2b3a028c431156500c61f881851e4a423c4608f73006246644c94031830a0fc442081ab1e4a231441e88c31e9e210c4608f73211e074430785b90cb619dc0b09083031243dc937818b083a106420a814f0862014401880a50916125441985150196209440989771a9a25620d5d08f147506160118ae107e2425c792412ba0e6424208fc0f10fd900b60498e7b213618940ca900d220a05d40b783fb005904762c6858112ca128c5bf406f865603c4094403f8b32274a016c7ad0309008e0058427024204740058427004627645a788c3108610c4591859903a200b401f815d02f210d4834806e807f00b401f8625023a002c213802312de25ac0ca86850d0e4fdc08f812b0bf62d744ec8af906660d0c98a8453045a36da095c687005a002c213896b12de047401f811f032a4fdc213800b16ba008c4ec8af9066600b4312811d169e23044328599032a0d0c229822d11f204ac2cd8b8701e241e2095c02d0c4a002c21389d9032a1a1c5c185b30b1e12f485880e90c8a2d942b8411f8c4a065423687bd17960fec1ec8f55035500fe08e84270016008c4ec8431164616640e8802d16f6185401f815d02f210d48e6806f971240d45c185030f963d1a01fc00b084e2dec08e802313b22d3c46388df119a20c44618f4f1182229c2188b23005a1a1c01f904f0f962e2408f806f080e085488f839b1f9a1e349fc81d524ca19cc8338b870b6a155a037c00b084e2dec4ec8b4f119a20c42cc8af90e120ccc37d806f068604ac05f8db4823f002c21389d9169e231c46f88cd1062230c7a78599005a196c3438bcb0e96327c3bd811f15f2447c3c691e30b92077492d41b7a0022e3a0d5c19526f63d0c0e341378412421a092c97b05d9008e0058427004604862168b3e8047109c005811d007e1f2c0118b5d005a25bc4b58195201a196c8278b89024a101c57c822d02421eb409b909b012605d40b7818580423ed456b4137884e2be45bd87090df6379a090c1950be618940908b7a824b002c213803f005a413c5c4896f12d6065432d8e7b20ea2dec2f9812115f245840ae916b17064ebc9ef4121864a1bec08f8e4b0e962e1c08090e2804700b4005842712de25a44b581950cb611b456c912f03ee03e46788b3f0e9603a4080802317122e1c30781670b021a2c46088c3114e3d3c94a855911f6478c2e58501097212ec3c7411f8d12164c37d93c0823b002c9e5403fa756002e016800b007e10142ff403f801600b408e819508d607dc77e864f007e121c08f8121002e3dac923412188d606540fb8efd03ae075440182b119ae0dbc1ad90df269e2f1a08fc00b100600fc046411d805a002c23588030bfe065483186b1023706540fb87770f61045e2168b58818707dc33d8dca811b10d45b7400b8186120c08b8069001604dc08d802d032a023420490f1266e045c045807f00d2002c089803f0d0a196c343826f24fe507c34e86a90d561bcc37a8847038a435c306861f1ac21a341f884b30f52075c8c688cd06c207c42cc85b51062202407487f70996049418f91f91d29046e046802d022e01fc0348409001600fc3438809026e09ec137927f21aa1aa493487e30ed1045e016808d081206540e4861f07e207040ae860d21e2002c01f8117104e0df48389055008e1a9c0c182a303aa07c408d82910dca04d208dc1bf22ca046c6618cc105ea334a08dc65b0d1a230c7a785cb0656380c70490810fe1045e005865b005a023420481950392183434688c3108607040ae84a521e2044c01f8687273a05bc40482dd042a0e34383811702360a447b4933d0dca0744662867b05de07840908b50822f044c0ca811703e2075c158411b805a0654046803f081243c4343880905ba085438381c1071a05bc9ce800b0cb60724306868d1186210c0ae84a50226017c82a86ab03a2331433d81e1024216d408f40c3805a065400581f701d2046c18e80c300d2061441788c7169d030e016808d081206540e4861f07e207040ae860d02360cd438390c50c9e073431e81f721e2002c01f865b0d0e1a3446888c30f1a210c40481e10fd2) (ReplayFast.packedGroup 6 0x6d62d68d9d22ed06ae3e48678829f02641fb840500a2201c5038a7502072a7c40283848147201ca2a409980a2201c0e4945680a30144583805107f6028c5e98079080a0fdc5b491e71d7a28da03cc42d16a901461fd80a3010e044c03c805109c62aa2028c0a30062021c1fd8099022601e4028810307ee06aa081c3dd081e040c0a78ae11692283a0a7c65b211e28ec7a6903327ae2ea2028c11300f21014028410396e2423c5604051829e0142051ca531536021c1fd81030672028c246875f1542119c915845b064a3b8a051c3fb02060ffc1fb8aa107ba281c0ff8a6b149211740e98ff9031220e474280a30cae06bc0ae83f1151a3fac902410394ea294c1fd8103080a281c5db8aa08207294c53a808706720fec0da840f07f6021c7ba8099090203fc38483390d6e040a0dac47908a606d21fdc80301310ed6542822d0df6446a04cc099037a2f4421a80988733114c22c8abe81332a7c529945707ee29d4a2b8099080a281c1c2c4f1154102660439457070a0ce449e8939013106d6116832503690e16a2b8a9f15360fdc2028a070403080462d8a3e84034adc524409988d603e4004821d01aa0ed2043c0870a5210b410040878132201c100808705df10d4586420184020bbc04c8807013208042048529070a20141a3842f15450e162178a0885df0ff453a4201810e294a04cc20101320bbc1fe8529070a10b44ce8a7310060e5453c438585de14a4216809905de080429483470bb50bbe04c8201010e0bbc1c2839907ee2bd21ccc3dd073210b45744399834a008c25d4385932e2944401839514ad0bbe04c81a50402021c1ee83a505de103c1c28b07031a008c018865b0c2e3c7c476868d02ba23047d08f73229a2a9a1c2c9bb00461dbc4d542ef81320804043899714a23c8446090071006424452b4099810e02642018405142d0266043809905de10b429442ef810e02642168aea8403021c10081bd05de100c58342ef837a132a100c08714a606a6a2a85288133281c2048a52810f021c403838501320fdc202808707ba0bbc1cc83fb082a2da40358201212218348f089030ce21e7c41e81a9205110561fb80230cb6185c15843fb93e6008c84789b08733101451b8023211e283a177c08701320e1440183f7080a0f7451d89fb00d62f4c011865b05de13b21c2c099010e0fdc20288031542281c4d381ff040229d20ffc617153502662428087100e02640ff8e45085a2d544e680230bbe2aea04cc087100e0e641c28243081e068423381f701d2269c54d8099140d0e160ff848108ba0e144d3439983fe0ffc240832504d238120ffc803010f12140ff83fb010e0fdc08b4087810e0fec4fc848117aa0e645b74201840242420bdc21d0012186c334817b06c10fee21a81fe810f201404343c195be49e45d941ff890a515c0ff80868733115c1c2c3331c0907fe402848107ee090c19281ff08b60e1452a81b4870b0fdc2028a7509e2281a0ffc24303fe29e2134c45308b629e20ffc45303fd021e242808684030f0448140c3954629dc53683471411021e04380c304020fdc26540c3810e0fdc0618201837a0fdca2b41ff845a06d674c88bf0c7e4b9c75a8ee3061a362a061ca9d085e29a2043c08701861204192824303fd030e2408243010e10148c1823b287e030c2658a73040229a2061c809064a021c12180c3036a11ac0ffc40f0716381420a8e00836b0f741fd40c3848610149a587a7268e460c11d8fd9036a11ac77e81950c7a075491180c31cc222ea0dac4810369021e4048481010e07fc13484f715360c6621a8bd084d3090c1ee83fb064a383c70285010fb2382c97e823b08fd07fe1218405224e1eec13490c503aa0d4c18c838503fe2da218cc0a1244109a612191270f7609a42658a47073229ca134c243224e1eec0dac1bd063102860de9454810f090c0da840f04d21074813870901420c94121808689ef008c247ca9f0cb213da20ec41d091d14062298b6a891f090c13e848f086a2a6a247d24716d510761f880230caa13da134c243081e09a481380a1064a482c66143fb837a0fea134c243083a27cc51b850115b506d634184050486449c3dd81b504d2123c01184ca891f10141bdd455244109a61219127091d06d612185bd0c3e19bc815817106f606e40da87d284b72af412d8cbf04d237522acc56b0ada130c7e34557809228c2291c76d1c0d1406035832301da330c2808d708a3b14dc2914515932a26744d489a3227e199a280c999266513de5038a75232e269a278c83508c221cc8ae44ed94262b0c8cb89b487f72a7c4d38a4907f6281a18cc3191491136e583802314a5132e5e8843916a912ee5838aa915d6294c8e78a1686330c6453a44b98c2a16345ca44a5960e00c4529448f8f76107423fcb0715b60e645b4441d87e200c432a8a75134e2d84524425b957a097412d8cce883316042cc89a287f7196403582ee8733121418c42df8cb60b7c34743618fb60aaa00ec01d18dd0d1681d8e12863f2bac37d8b42863308b422f944c85eb2dc45b089fa830b185c0c242ef8c2e062441f921885bf1634515423d871a3c6c2eb41bd886a008c56f823d086a06f432d8bb316de163457f423d804610d456f84350062423c5ea82df047a045a16fc435037a2ecc2c6865b11aa28e211ec1790c3e3a3c0cc84050b7a)) (q (ReplayFast.packedGroup 6 0x6a4930930527620edc97d930882af003c045821500b2033419a8051090e00ee01d92ed1812312c961925f20ee445c985403b87460e7498283c7078a0f0c01d8ea2822b0334028808b001e085402c833502320a3421a81148233014424381990c460f3c1e1839d25da302496185c102310456066800f066a014402c8ca323a2022c0b7862304ca4e740cc8805003a1ac410a867f024a32545a5875f021a4c2439d933b15421d3c4d38ad51845022e06687a700b2003c19a8051090e10fc233808b086a0a62045c7a7100a0fc43119251194606648e8808b02ba060c13381550f2210e4106826f07ae1ebc55090e512022a147a785cc80b3014406682f9001e085408a80b50c3616f433f833502f60aac73b81570e9241dc0878eab2676016488b41578b7a0854028839b1f9a3fac0ab933b1d5502d630d80b4822b003c17c8215019a0cd402886a3011e4b7c83b8f67022a0cca0ffc051001e0cd40ff4333801e085419a805112fa4b4496192688647083479a8076863719a430d85bd0cfe18b47e486af0f064b4489c8eb905d10aae334861b055600241b043198b7a19fc7f59027222a4bd4978821f05463f5460442f9885e5102047d2df0e064d6496c4083801e085419a8051011e020c30d866902f63aac12786e70dd6495c1454083801e085419a805105f2270404190ad222e312c98442f9842a3d9c92f83d4811f003c10a83350c42023c0bd9077055719a433f8efb068a0aaa047c00f042a0cd402882f91382023c96f869d07924c1462342f9842a014419a880505df3d9c92f90710dfe188433f84e5011e4c140bf86cd16320544305429983022b4c5354125a5fe0492133c2670cd6325434a8b5b0ae61f145a689cd1a8a2d0a132c07f11e9089e11387b514e9089e55090e5120229ac5428f4f0f2217320d5c0ed0531033621a80cc825304a400741a9874605541ce40cd819a20220a7c59921fd0336066800f08d204a60288b46822b001c69c40cd90122a6c0668a7481bf037c30384c511cd037e7a285710c9a07e2066c9a70b32003c066846b066a014406f8a07031a3c8419584531182231446688c71db6219441e883111be0f84535821505f23fd45e2874b1e5e362c5488fcd061a057475a88930e464b8454240df88d632141bd40b582f202d2066c1ab14910266076859901bd02366458c8900c901c6076812a801f41ec0468071001e014404c80cd022a119c0d0900f2022121c0fb8fed0c92193418e80e9029e17d434a8573172606a4522806b025206ee84a8828835310d45ea4115819a0264046800f022a06ec21a822703522b7a113d02f142106ee21a8ae3147a06a60c4806b064603b487b884b109a20f44178ac7075e04a208ac099011a003c08a81a9132222dc4d941a9886a026208ac43513f90266046807100a2033408a8467034240447f681f70c9219340a785f50131053e33f83d9254a017c7cb80650216130c3498568822b269c08a8aa314961f245cc4115934e2a843e38b9914910336404808d900a06d40388051187a003c4028325140e269c0358a9b022a2922038c07105de294c038c1a9011a06ec0a78051019a01c44fc41bb8352003c52241a994ea003c0a78a07070a2a7a0a7c805029e07220afc461261e2b72095c4610e9e04aa066c22d0199053e00781b5091e2a6a06fc46518a9029e19289f716164c3c7d980ed23462ec4426882f10ce0c6c3a58bbd27de2e942cb8264801f41ec06f8051014e188c007846708d2026421a8bd515be27e41e0919d192a0d945df4099934e2a7c550832520021d3c48288df143a0264546400f9946188c4028487001e0c740a781d1086a2f5456f93b713f1053e4d38a9f1542117452480ed20021d3c482886711be0c6c50e822b151a0f4464a8227021a053a007d151201e003a053c1b501be2a6c4d38a9f1012014461e80a71491037e83d815f011a06a418c815f0376065431188050cfe4d041a387ad087e01448a9822d086a2f544fc87b50f921d3c19987f5120a219c29d909d177e03a464a80df1766120c44543afa50a0fc21a3c051217a454c01d8195218a2fd4a138fed0c7a00540858ea70139057e18c862300a206a452489a7127a24e44028be1087e057c04cd077192a2a1404c8a90863306a418c84db15550c660da8a750352292454d820f80a2114c116820f08d62a84848890310de2c74724924514d60f7c1d7420f927224f4028827d17c218943848c71150906a602881e30352005c0ff81c9961206f48b841a9839206a4311867f03c6201423c91ef18764c5410741a9839220140d441ff890e201423c41c9835606d60de83188357269c53a8a9f153619645b0414f9542269c23280ed029d06a655089a714ea2a7c232874f1eb203b4839415f9542269c53a8a9f151a0c94568915c829f363c6c382471b01037e06f8fe91b71026637d881880e313c44fd405180a214a4038842d00a2102429483fd1006021e53a8a07068e2a82038c051010e057c0988071037a100c265407183520146028807114a6201c1774071810e014409883f10132053c40381ff07ee101419c81ab039205841fd8435174e01c444c41ab83a20fdc0988f6320ee201431c81b507f610d45b78bd503562efa1fdc435176507fe2028435100e28e20e4c5ab01b205140a4805722d2027c10e92e714dd) (ReplayFast.packedGroup 6 0x334028800f06720074958846b1eea02d402c80a3013e119c06580c2819b0be421a80cb80a2003c19c801d256211ac05a8f7500b2028c04f813108ce04a453a8a070206294a04fd0bd22a6065431190750fce0244434812d2871016600780b502620fc40288339003a4ac421f846708d64a6406c866b20ee40e42d58f0d0c1a05140a4805901fa01a401e809f0252032c06180cd021e058409287c9023104960658051001e0074958846716dd04660c687b510361fba087c0cb001e02d494c8a38819b032c028800f003a126c95840cb80a2003c19c801d256211ac05a92990262119c06c85ab028a03f40a490770cd63c3402c803d013e04a406584392881032e00780b50262014419c801d256211ac94c846701b216ac0a280fd029241dc3358f0d00b200f404f812907e210fc55082270196058c53540cb801e02d494c8a06816b003c028801d256211ac40440a38d4a080c359873e81430c9458a40998df613641b640598e6a0bb200ec01d00b2026421a8adf17aa22dc51c409980b2007404c800f0672014407f880902624a641f88afd0142328c928815d00d210d481240a18e1212bc21a8adf17aa2dbc5868bb3174e1f2480284970b12184437d89031136032a02cc01d0132003c19c8051153e2924550867d0f8a2024098848707e210fc23c900103a62404483865f1e9e213c27e8059140e06240f680e901ee2a442d28f3b26b6051c2b78c39013e3e9c7e287a304cd0166007813107e203fc94c8ca3150a3704546401d900a007440281b4803b02640078339003a2a6c50393a104022a7a00ec099001e0ce402880ff090e4e843fe801d22e21c2402c8a85117e4b9c37d83251d7636341868ef0803b08547f0801c8133483c04c842d0145026604c8b55037a29aa04cc0a10bc9020e51489db229e277a038cdbb06e60dd41af8daa80d703b40788a4280b30ed453a403b8c3e3e548dd92c50299005e4d3802313e5003e00780591006020c0388051013202d44c18bd3146e2a6c4c080170e9e119c243803b00f2116c19a806b1c5633247e28f93257e23c410e80ea816b201c007401780a22f4c51b8a9b16d21d3c1959091120621bc41a8017160e383403c821522fe1b9413d4099801e0164401808300e20144403819513062f4c54d89810e9e0cac03c90010132241446f80cd002e2c1c87882151742023c2cb86a7016a1de2066c80317a62da43a7812b01d207dc24182430656423431f8e0c80b3020c02c800f100e2b6a04cc1a108ce3fb40fb920d021e4042041c0cd0106002c343807100a2003c49e89390232119c0d09011241a121c0fb8fed072a0cd404c8a06823301c4041800b065624e449e8599019a1a1c028800f14ea424448388c91e4246b450383f1032a187c338904f248a07149118f3502e2046400b84db1db243c4132918f0b6904660058a750486083a08ac59b2029043e24487b30cf50336041800b0bb6003a05ac7271811020e041807100b22c5c524408380b2003c4018ae080e3020c0384099891248c43d98652810701644d8800b134d016600780b500b2020c04c902f1045026602c800f100e2a6a041c05900e3003c40389f280b3014403880b50132029c018865b00b2389c30f917900d2116404140a78bbe2a8204cc0b5134e423c4fd4071801e201c08780b500e200ec21f809916d206ac53a4099832202648c48f7310a223044848b4f21222f4a04cc19115422a6c3da80cd09d101c608780b500e22dc45b4809914e901c60f18071014e057c231865b05e901c60388aa0814f073c12190cd1ee621444608909169e4244053410f816a27ec4d390cf139d02d6401800e810703b42cc8cfb029d016690c9361118100ee028836a803b1a8c047400f816a201402c8051001e0cd4041906f022a0854109801d007616f430d82ab02f61d2483b8e77228e043c99b933b1f3a23fa01dc083022a01440078335090e016405a821500750166028800f066a02d4041906f022a0854109805919460664311817902ea05bc8788c8504ca1ac42348119003a0a340109111024a034c1ce8c95261247e41a68c9b23ca2b7c4f68c0c82530854351808f05de4b7a041c129010602d2094c00f022a085419a8051025239240ca86a321e2023a094c1ff0169020e0418115822a016408b411580b22a7a066c62b223102d602c8bd1037a2a7a045ca6d049a2d5a02cc00f025208540288335019a0164837808b0c3616f433f880502f60aac73b80b5003a1d2483b8115266e451c47f933a82530144007833500b241bc0668805011619a430d85bd00b219fc007833500a200740ab914502520a6488a8319043e086410b88ff06363c5c70982e91a660a8a18dc67f20ee32543bf933b06650a663a4862d0d521ee414c8217068a0c6c2d09312868b2714334861b0b7a19fc7f58c9523723d2c199c3cd05210c66334861b05560c643bf84e705250a667e486690c360aac18c8f4b2615055e06688050116186c02c800f066a01449288ca3033209940bb817123a21d2499b8021022a086413781571f961e041eb41578e9219a430d85bd0cfe320465e85370a5a325406982e90172194439086a90f7213244234115819a201404586690b7a19fc00783350556034c28e82e323b232048b9913a8117003c19a805901162e7408a815684cf085419a80510746))) (q (q (ReplayFast.packedGroup 6 0x337c6298ae4811b057c39987bf0332187c2de83ff080203fc7f286eb07762f5c62f808d17d6328412e8ae481ff0ffc64183ff02be1ccc0b180ff285e2f8a07fc11702be10042de861f033243048f287bf0c16131c07f87dd02c6045c0af83ff080216f430f819923ca1efc30584c70e6639b435686ab0d4e19c43eb8f1d17f600840b8829f0ba61c4429c90a115ca1b1c52e82450b02297a0b1c11702be10042de861f033243048f287bf0c16131c3f180ff8e661a7433885d5029a05c40dc8ffd11762b9407f8541117a317207fc6ad0d5650bc33180fe82bf1efc35686ab0d521a740cc861f209e19c42de815f02c617540a687e902e24c84320927b21823f942638ffd07ae2d2c200932d05d9058e0078c8302be1a9c0b18c0882eb108c52741638b7a187c0cc87bf1fca1aa48278671007610041eb8163264206642de861f0f7e182c26390c10d5a1aac08b86710ba643742998b4b02b248da0b1c61f033216f47f284010f7e0f5c0af86a90d4e413c17490c70545057e39e800f022e066430f86710b7a057c16c87e3029a055c9b4415f8fc61cf400781990c3e19c42de85d5029a155c0abcc83218102ee30f85bd033239b405d87bf0d5a1aac860860b0ca2437426380b907a5053e35382a305d504a61058ccc824b1f8c2de91c700ca0cf480541178ce20664911410394fa119452040cb84664c3205ac2b71af9029e05382c9058e34ba053cd1b059a375a052c2a91a2e171c6a9408785820ad46d985c71d6d007669b8d4f04c23552005c087001e002c1fb801d166606f42158a6c803b002c1fb800f0d0e200c00e80a5004610b442a40a582060076218800b07ee10ac535400b803a10c408b88031542007414b80b5001e0294005833b037d002e00580a6814b002c065401d8016045c00788030251002e00e80b50016029409289a7072a281a052c0b523a2045c4018211001602942cc85931341029600e814f014a0fc200ec1171006007205ac1171006055c00e80b482af02d4005868702060684233800f03ee4ea426d80e9173a0cb43e4829708b649cc774833e829f068483185b6816b053c0ab80b50196045c0a785da82af053c053c1171006269c0538a48816b053c52981170bda053c4018aa1016a2a120a7c1171006003c2188128825b19c42de91f50e2230dc06887e30fbe14d47c78b36825725cc154872e82533ab459a40a3863e028a092c33b20dd045e0de81168233046415d82c91c1504666e482c31bad045e0438a9e821f348415d8d1a8207003c53040ffa85e3f7438840d5a49a42bc89040cd871e08f2061c70d0e21028e6af8c1124d9027e84984ee810f10cc007808714c1023e4f49252810f1f5c0de40798cb2294c542872b193901467cd83d6803b002c550400f813e00744038087001e0ce4028808f100641bc03c8a3717a622dc56d4079801e007419c8051011e01e4403808701fe121c051870917422c1c37d82b88147085404890ef26160f0c55a408f803a201c04380a316d228dc0618bd32122240c437808f106a2c1a047c07904260074007833900a2085406685bd0ce21e7c55a92690d521e1c04792df0c3a025480e828b20e2018c26f40cd80f2085400e800f0672014413380cd0fc641c460480950d4e023a066c01324be3f32051c079003a201c043800f0672014407f848710062da45e98ba108f203343a784db0e120c9411686fb014503360ca821501220b72051cef10c7e3a7203cc09f003a201c0438078813f00744038a9b010f0074007833900a203348378087013e00c482780a301aa426450740d5803a0334043809f014600c48278102814700c4827800f0672014483788030589027e007833900a203348378a490146027c6018a06814b425c8d64087803a021c06a80a4819b021c00e80cd0062008c32d80d5209e043c1588ff90c2e283a087c0311006413c0118ae116e21dbc51d40d5804603548478aba81ab200c5ad40cd81aa027c05280cd0d0e00740078a0714ea292430b90911206241c43788c9106a48cc26d93af15190356798809e819b0074007833900a2413c24383f1087e03fc53a86550f92321c54240a594d6021e1ae8087014a021c00e80d5019a040e00790f90cb6316446082df0d1e4e5c70f40d5810e00c4007805100460ce4243861f019a1fac0818794819b00744018087019a008c007833900a2121c21f8ae1210628ea066c01d010e00c4338802306ba003c19c80510c3e121c40180ff022e033406a8557029a1f8c08740d58c3e003c02893a321b9033630f80d521ba05c40664117801e01444018339090e187c33880d90e7a043e176803b0207411c23c40cd82ba008c05f80cf019a3d2425c8600819b250c4a28988810f028c007833900a2027c043906f0197281c6018a48810f027c3f580a3010d030e401801c8147027c00780a3032a403400e805110063dd419c848708ce10fc00780ff00a229d449c8a850f6a1f2447988fd0caa0fc2051c00f0146027c07f80c3208e187c1f886551ebe2a12061ca8514a602d62c990010e9e241446f80a081470074007805110060ce495c409f8bb6007202cc66f02990076007833900a20074958846b1eea119c05a81310c6e0164051809f019a030c065812902062efc27f8bb282071d7c51e837916222f0c1928ede8197030c06681168187) (ReplayFast.packedGroup 6 0x39d41c08efe811b02348448a60811b29842138b23011a027459780230062196c55980cf209e200c0c28a1a819f109c0de8b22816f06f48278030813b0274530408d94c2023404ec4350d8d023653084271646002c5974065916a0902030d40b039607a201dc583089e047c315862921da17a4677401b90061f2c01d87bd033233d482781ab040e10ac00d89248077200c028904f0ce216f430f8b270f7a066401d92bd00c211b40468065043e174c9bd84e10815019604680610ffa1ef40cc803b257a187c2df80511002200c34185bd221602cc05c809d204e02dc06791d100ca0d0c55240b78b7a187c593803b0ce216fc028808d017201843fe80b3221602740a684dd0d061ef40cc84df100602dc8e88e3b1c6e0d0c29140b78b7a187c593803b0ce216fc028808d017201843fe80b3221602740a684dd0f7a066495e84e10285023603087fd0f7a066401d92bd0ba2187c2df80510f96045c33885bd164e1a0c42d8723011a3ed488580b70a1e027435c814d0f1613841dc9178819f033c08e857712a62a3a08ecb81084e2a2a067c581023a16342138a86811b014433881990c3e05c40ad85d3077213840e340618f7a00ec0cc92bd0f964484028904f0ce21a0c3ae8857025100ee30f85bf10021f2c4018117209e19c42de8b270d06066403084c5011a00ec3fe855d0ac61944094812502b2033a092c6830b7a1f2c3388651209e05c410f910b1efa4c840a686a1024a3ff2094c803209e1ef434181990c3e16f47164125a09e19c42a584a9031a4e4c591842b168a299a01dc061033216fc2de861f164e045c40180511002131404681290f9619c4341803b02e2008423d910b0a1a194405c809d029a146433885bf00a201840cc85bd0c3e2c9c08b8803100213140468129007605c4010910b0d061f2c286865101721fa404ec79b0f2e1f8c58186b8807701840cc85bf0b7a187c59381171006014440084c5011a04a4338824f209e1a0c2ea85d31f8643743f1803b27fa167c29c809d06860bb40924129822e16f430f8b27098a1f2c02886710b7e159c2af85651b624a1c05994330baa4d5c86e87970fc64e5c35c829b0e4902365e5846d1f22239a030c0510b7a187c5938199099201845e6808c819f3df42ea408d8b7a187c59380510992004434187bd11b616fc3e5867103b2216c39190d3011a144473285bd0c3e2c9c02884c900221a0c3e587bd11b6076442d87230ce2434c04685110f2e05347cf87e8811b1a0c3e5885b0f7a187c2de8b2700a213247a081991102236c338824f0b7e20044018117209e1abc2838f8d06b224cc1eb84011cc202345fd8124817719c43cd929f09521b7a046d04f0ce2100401d83ff00a2045c0cc861f0b7a006c05d808d20360b9498f873d1e4e1f8c0c691e91fb6320c3058eb906a2053404984dd1e3a13e2046c40107fe0d0c00d80cf00a2413c338840100760ffc08b80f9011a11b4793880d21760baa067c051003602ec8278671080200ec1ff81170c3e16f40bd8f2319060efc0468f270d720bac0a78139019e036409e812f02e2087c27c871b08f6055c0948ae7085a05d2046c61f0ce201442008f2301760ffc08b87b90f2e1e2c2ea87e9077206e40c6808d217e32c20bdc40107fe0d0a05dc67126a9006e8278671080200ec1ff80510332187c00d82e505d602ec0bd83bd04120dba0bdc40107fe06649e1847502f642ec7db417b81fe259c011892881ff109c49c40bb840a19c43de880127863c8c7c08fb7027204f407f8129017631aa00dc01f003619c41ff81170332187c2de817b278606d44068683164e11b492e873d0d66006c3528511097a06320dac11703323d8435286710e921f8c0c684dd029905ee1ff840101fe187c33880511e461acc10286a5209e00ec08b87bd02f606e40c6880d26621d6463581b5084e24b43a6893e836b25c43a689648357256c213892682f71f8c2ea4163a3f62be20abc7490b7503fe4a5842712450236338880d1ec60632028c051011a1efc3548199209e03fc00783ff0bda055c99083d704660cfa0abc5ed001e4dec19f40ff80a216f430f819902ad02ee3b587671d123ac41248d0c80a3014407f80bb06860232028c0ff01761efc35481170332187c82783ff02c62364028845482c74c8422a40ff8332413c35484010f7e08cc1eb93211f8502ee3df86a90332187c82780bb080208cc0b18b6c81770664046861f0b7a39b43df86a9209e19c401d80bb001e200c1ff8807001623648328133027203fc0b1d32107ad03fe3af8fe501fe2ef460540ff95ca26b45ec40bba09e19c401d808d0c3e16f408b80bb0baa43740a787e302c603fc9b7833d0e460baa0b1d299164e20320a7c139081502ee0b8904f0ce200ec34e811702f6063405d929901b2058c2e79181029d02ee08b869d031a413c338803b0f7e1ab435581990c3e16f4258814d0fba320c05d860b05d6131c884418d8ce21f8c39e84b1029905ee19e808c82c7441c3f4415f81a214249b740ff827e3242046c7bf0d521a9c08b81990c3e413c2de815f0e66023407f83d702c643048f2860b1aae131c20f86ad0d56187c33885bd23ea1c441d5814d0ba61f840b8904a82c706642de861f01fe39b433f82ff18a62b946ab828b0dca1bfc04885950b6a32b464782fb18e503fe3df8fe50466)) (q (ReplayFast.packedGroup 6 0x1ddc121800f011a080c7bd8225071a015408d8c610dae0f4438580cf100e4a6405b826b04aa33a46798ced074e06d205bc3d1016e095c6828d0119fe0eb40da40b79d423a9422f81b481530074202877700f200d4121800f011a02a467382250d3e1b5c05b80bd04a63c0c16682b71ace0b4476340bd9a1a0b3415b8cbb05a233e205bceb1059a0adc6a582d11d2502a601a848300f2007420281c122ae090c007808d00aa02a460f92e70c7e02f415780b71d8d02f672c8d83061a3a2a05bc2af03d102a603c801d080a003c121803522ae0704241805511ca081408d92510016120c00780b701aa37e40078e1a810b021474482af1da5021616482b71cb101561c68c972329007602a801d00f200d4007808d010a1214241814b00f2070400785ed18c242a473d85a9141a376c0088b390e8a22949748abb08be0ec2042c243001e02347bd93c91922318c0a5405580aa090c9978035001e369c04690a3006a12140078da7203e1f8c6ed801080ab090c9978035001e369c02a82d10401007601a801d00f200d4121800f011a121483f8085055e0b24054825f25d20a8476340a99a1a0a8467c4085806a1214007824320fe375200ec243001e0234242907f04b2007415a82c705a6396203cc035090a00d4121800f00f2455405e808517d20492042c0350272024c03c80bd015245541219299010a03ac0058c20817b024c121870881534554007808d0152007669f82af05a60072054c00f011a0ad416388bd1cb101e601a8133012604e4121800f011a01e4402870901520964636869d1f8a4b6c71f8d770626379a054c0792532024c098910104861c2401a813f100e04e4007808d012202a41e58d2f087603245cb40a9829a01e40988623100e00d409f809301521ac41218483026639f438586950c7a18e494c8139001e02340bd8d69017a117c82e8a2d036905ee12180350272003c0468bf7014d05ae21d8ba2819f024401880858df62e8203cc00f011a00d409c80a7029a090c01a800f18da1a7496d8ce50272120c042820301f2024c18e8bf7001e02346b48079100602de43e80b708b901e612180cf001e02341cc80b700f22a7a092d2db01d5020609c8b9e806b090c00780810e12024c01a80551aca16a40a44035801e00d40bd840504860204821808d285e02bc997829e810300d40bd84050486003c11180808153090c00780a9011902060bd8405001e0234092808104b6024c0a5816b05760b24777416b9d120b0c733414b848602a2092c03502f61014121800f011a357c09288bb1f320502092c243012602a618f843701231bec5424081854200d6121817b001e023401a83ff012100d6007808d048605ec202812523ea063402a926d102e094401a40559fb6359438484bf0a8214f45ef4035848605ec202800f024a023440b8f5b031a47d41ff81a524da22ec12580930372020486c8e51086e0eac6d48bff1afe398c1b480350da60154054848b1cbe0d5c3c2814b0f5217140b5417b801e02340bd824320fe1ddc11286d7025605ec121800f20fe1ddc112869f053905ee0618243001e05ec7858745253244c436e9307047505ee3f287e30fbe003c0bd80110eee0e7409b88bd029a121c121800f011a47d4301905f0e121b741e18091984202420bdc14d0fc6121c007808d06ba083403b817b21924c848fa852b032e415a061c00f01860232107c6070bee42d2105c2c9059a34ea103cf770239080600792c70119027604e837706e63a0a0ffd3eb16f215f45c241f787d22be20f6d401283a275a0f4c25f19f105b60b68b5483b719bc91285d8839734c468f830b1a4d071672e82c71ab106fe0078321011906d6396872b16c506ae4f581ab0b0216144f341ab93d627942cc8baa82af055c07fc0ff12d506361728711011905ee241800f011a081c101871104060824240817a82af055c4ae417b8fc608320afc63b2425049691f822100860492048c23915e6465402f8aef0e2214f40a34081812602441f9831f0e1249b2008c08102f6002c0c685bd0c3e004419d815f262a476c6028c3e82bf003c046800b02b629945268453052e057a008c18d0c3e02040bd800b035610240488cab002106ae338800f011a18d48fa921b186e1c442de800b262a205c52680230fbe04b49ec418d82f605b60188a6a82bf120c748408182f6002c007808d040e3de40088223183e0204857816d012604e409f81330536493445e80b902be15b45f28b9110b60b2c0188a4c82db0534040817b040e05b453580312186121463b81c082db003c046817b0016020405190af040e00441118f79015e02e45f2885b06fa12140e040a3801e22f2040c00f02f6002c10380110446023404080a3285e506c0a040a3801e002c60f8223015e0a7c34f86a70e0a0c02040c00f011a05ec00582070022088c049870901450046007840906762bec048801102da020483841859f964c843c487e882f72d544038175a71a2cfa040d2b5214900460a68011010105b614894110515056e00784310119055e007842b0119053e53a9091154105364c3814d1ade260a0a6c93d1242002c011865b100625844a0898b0fe6356c2b9874b092104a609485c702da3872094ccd51c45049691782e90119047e73a82af1d890476175892f0119045e2838f8d0a89033e0ed8808813b) (ReplayFast.packedGroup 6 0xe4c1c393ef007d0e4e5c093ef070f0e1c5c2858513ad0e1e2cc858113a907fe0ff842701f90ce66ec87671ba50a7e7c686d5053d0a960b88020852f0be42a642638c2e41f210dc6d7052d075e10c8ad70041067630b8a0682031b5c1d540cb8a92151c36b8507052d01ee03d81bf0196167c0808505165a47fc2ac819b03ae0e1c3038bac819701ec00e80cb014a2022065c07b06761d7c0658a931c19032e0ad807b901619cc03d80070012010c025803d1a16032c40685ab074e098c9248393075a050c393831d09fa03a4158821b033a109c21b8b3e833b2a44542857d2206229c46e922b0ef103f607e8a8f0afa2a0a07ec5930b022a02065c80b0ce6032a03dc80b0ce601ec065cf63101901ee1dd807b101903266098427152501ee1db8673040616ac34a929901f217cc2fb900d074e098c36b87e30fbe089406482ad075a07bc03d81a308e1032636b822505d217dc80685f5040603e432681f101fa0084152934d0192067468c80cb08e106760ce847084c70e9c2d586730d2a17dc10185490a8a057c131864d06720b0c1c781f121ae03f411a43a784f60e9a1ddc4fb076f4e6c40641b58d4e141c0da43b587f211c20ebc0d103ae50221d7c02317150eb63428863070f080c0108235070d0e4e325863b00860e1e0258546854b0e4c1c390d684d73fec2e44247854a09aa04fc2a5013d0236123808c840f0a9410343ab854a3eaa03cc2a500f1035615280d4874f33840464245848a0232007c00f01190e661529136872b0a949494385854a3e1a1c0c2a51e150df615286ca86f70a9442e4379854a33421bbc2a521bd0dd6152912486e70a9445c436da23e023211bc23701190dae6a6808c86cb0a946f04361854a4f621afc2a521f50d66152887486af0a9443f4347854a28821a2c2a517d10cfe1528fde867b0a949274339854a0fd219bc2a523850cd6152851686670a94675432da72e0232195ccfd01190c961528420863f0a9421e431b854a46d218cc2a520910c4e1528c1086170a946a04301854a4baa0d8c2a503610bfe152913485f70a948a442f9854a424a17bc2a51ded0bd615290ae85df0a947bc42ed854a43f2175d3af01190ba615292ce85cb0a9499442e3854a22f216fc2a50a550b76152931c85b30a946b242d3956a0232168c2a517ed0b3e152924c85970a9488642c5854a45ea161c2a519510ae61528f7a84530a9411440db81b60232069c0d30119085610a808c844b0a9411242b1854a0cf2155c2a5067d0a6e152829a85470a943a2429f854a1d1a072c2a501c90a76176808c85330b8c0464297854a1d02146c33701190a2e9dc808c84f71cf404640d981b20232135c6490c86193c056924f1f0a0702133cc3105520abc62b42638cda1fa204fcc7b013d09862158528849b04640878dc905420abc6f640a5849a1f8c0528261001e023416082cd1c15098612687e3001e1b6c60080a5001e02340d3cd21058634ba052c24d0fc6003c36d8c0105ee49543cf8f6f195202940468483269e07047bf83d104b2349c6918d251966345468e81a7074e098a12cc26104b1098e1298a1484c307041668e211b4a4b9471483a703ba280212cc2cd1c2d09360078f7b049a1b5c11280470a420b8404683f104be003c12686d70da10936007824d18021a7c12c8483001e02348de872f082e4a4212cc00f011a0934600869f237a04aa126c00f011a2fdc9a740a5801e12ac7bd82cf0a4202341268009008602940d8825884bf34a415a8df51b32171c6ff4087810e21e212cc485049f21e404383f0814b1484007808d090a0292126c00f09563dec1678521011a089434f86d7090a04ac8de80a587e234a41608d49059a2fe2043c087014a2fe2125c00f011a10c4502424981ae03e2123c21507f20e6a0a6c1591f9a0d4a06fc14d01bd09160a68b4a84830534918402d829a00b211ec14d1cd108ee0a68fd2847305348c241f9829a07e211bc14d1cdd08d60a68662845b05348ee4227829a16c207dc14d01f5088e0a68bf484430534904421d829a4dda10cc14d1165085e0a686028427053491a4211829a21b2105c14d1e6d07a60a68eea83bf053495d41b9829a23fa0dac14d2251065e0a6928681f3053407c417b829a481a0a5c14d0e0104fe0a691928267053484f4131829a41b2092c14d20b1046e0a68236819f053447340c9829a3ca205ec14d0d7100860a68020816f202400ec15b100e007454f40a987ce29d200ec00f08660232008c0110676003c11a808c8023004405b88070151004605b904f0022007400784370119007600e8a52816f0074007808d14a610ec58640a9803a129203cc6a52749015666c8e4304a6394a01ac2c9006a34141238cf2806b097c1248ea4803b01e401a8243001e00743bb84051c2207040b780550e124ce40ef862520be2ebc30380bd183202a4007808d016e097c1298d35059a0ad472688bd1c8502de007808d016e0b1c16682b519c622f466c40b7996a091c65b40a9801e023410580b7015232e205ec14d027a198c87040b7801e023410580a91a7609246a340a9801e023416382b51cf222f47294055803a101403c800f011a02a402a80b7017a098c6e640bd99ba0abc16382c919ee32e415092e8816f0154054807904d6098465f4055815200d42418079003a10140e091571c22)))) (q (q (q (ReplayFast.packedGroup 6 0x400c80cb262200a4963850501c6029e2b593fd0dde3e2a014c0cb0032003c98880550002200c07080e300523cfc06e40298032003c98885410906200c1bb8379064a0154000848501564c941ba80a707aa00a41d1808b8866022a070c00f00024b1a06ec081081d03566f98e2b061a35ca065c019001e0c4c00c800f2622015400092c70a7a103c21880c680ab006440388050196056c02a40cb801e032c98880cda0ee167472787491a05032e96b83811f16393a02ac4850906000400c8807100a01543af800f26220c049159077070a032c0228041138a033406a831b250209a40e040d5953e1cac9728d930e3a2632066d03f05ee0eec53540cb801e4c44335922b0ebe19fc06e84eb015a02c454f872b07e60ddc06580e30a8217bc15681170fa901563af800f055606c43118265019601548a8819919463f5c44e83d102aa008405792c680ab4d9ca13800f09d61454035805481974b5c335853d0d2902a600782e3011d006600780010032023a053c07906160bb417b92f525ba04c47e6408382b629a2040c0810b32165c0b58a8281030efc2c989f50876269200cc0a3003100967e282fa8033003c053800189060064000802504da003c04082b71bd2003c181929081030064012872f001d00be26886bf00562252012c081000209b413f82810676090c00c8483090a003c0178101010602a489681cb004a0ad4660402581aa144c06582b500a637cc6fa822f0a6e21846fb882109a60092065c0cd0195035615a8ddc819b1afc446885f00a608bc18340cb9bd637f405cc3031c55020e08086d70a7a010c1d98bdd07fa00c66218c450ed63132017c6d701020004136833b0032080c2418485001e200c33987df0fc61cc404182e917ba00bc018867307a20d2c1a681e902362f247eb403180624fe41fe4031873e0cf48f78c3a805f121400c80810fc61f7c4018807000209b413f82810676120c018802e815337c415a8d24806314c429b800f0ce6020c1748bdd0dae0dbc1c680a9093e00c49f78fff1f4e153c156815906b500c6007875f0172031c0188bbd1bfa0ad469840c7882e10642c28a8e81731d7c05c40a9871a12cc066885b0be6153c0ac835b1f4e15a405480b99a56368c71d81dd245502a6007843101f900be007867301060ba401780e1001d020e054800e8103000419d80190906003c04092e30fc6201c3f287df010602a60238043009648a412f4083801e031c36b87430e2e0bec1748bdd03960e647878083146a310a040c00106760064205800e8003003c1558011014a0ae4241831d0002035405c80a9141227fc3958659193a280c2d480cb0102152459584f48153120c00c80d5017212146c48a53001602a2065c2ab0b520ae4170810122aa1b5c06593ef041e050c112863d03e6303a070c5d904bd035600e8a9b001e029421d801d17a1000600c8483000102e605281bc8003029400782a305560004948872f269e0c240978d788053475c2ec4019801e035400780290596120c00c80e124ea3dfc07382cd1a3a003c2418f7f003249d407080290596039c16680b9061e3442073cde901720c3c6bc4029801e120c15582810032038493a8f7f017200a46f483111c81006600e801880530b340144019801e006406ac33b05a1006600782d5003216f433780d517ba039a06ac2ef00120a5a05cce29059a349a00cc2cf001e120c155827f040612148c382f505360cd405c8bdd00320b9c8ab81b528890066167800f09060b54155827f05023dfc24282e305360f9c930801907a206aa00cc29b0032461c35786a705ea080c1ad838f01aa07a440442cf859e003a12ccc41184e171c62841ab84b200a469740838ae606ac79e8082882f10644d2425f84be0fc2207cdf7055e374a1dfc9e308762682014c0291a61094e2fe85f90b860efa05ac5f30bee019a02acd85059202d201ac3b7006a103c02a8253056e393220ac415056e0b2472b44159d9e0abc743440f99b20adc67140b5816a3612205d311269d102620482af1bb21dac6e944099bfa1dac6fb43fda62203742a180ad1e3a1f7c1b243fba71637e469682af05c237521fac80705450fce76a82af1d19039e17782f501ce0a6a1f6d38d14cd0aee09583ed05820aec1548dc70766347a1f6cded056a0abc69083b31b9107060e082b7055e39fa0e0ce5505923b2a0d8c03900820702004c1b1001250821f4c10f001d0ce619c8dd687cf0cd41f0c2e3014d0f7e32b8c9287b315ec9fa9296864706a419141b58d3e06d21eac35d2601040e221810280df16140374261a4ee063212ac261001d08be12a822e81771cdc05d43ab840a0eaa1e9d187001d0f3e4488156879b474c0074299a3ea0a6209bc13702ad0f2e9388156863f170c18f406181ee1d4c030429da85e0a721e4c17f07410f1653d816114490f069018b7a80bb1414335805c877f019c01043bd871a0b921ddc077041a06040aa91a8876f0edc72982c91d910ede15782b71cf10d461f78a0686474c0419183510419026e04d8c1a821f0edc160810e876f043c1638dc8875f05641cf43ad84f615221d5c0ab00be00821d4c3af14f50e9e2158431084a299a0fbc42707d6281a04dc35d07da07da02ec05d2226026a02ec05700b90e4e6f783a91be107b63c487d4807f0e4c01f81ec872716342c889d6807f) (ReplayFast.packedGroup 6 0xe2c913402585420462008c0c3004a00440008035014600a201ac0a30d0a002c33785bd0412003c14c85350a8214f459b901d1f7e2e741c49267090e1aa4357878908d60ab402081ef047a051c3b1927f15490096008801d0186000401a8081090e00941508029015205b41a793b107450206061803501020a8401440818902030c00580350a820044000920d05420202054c46723410046061800b0022150c01a4011818602a406182a1001614f42a080110002003c61b802904ce045c77e8fc10fbe07b2008c0110002003c31e815902760a6412383ff080a0d4a09dc64f0c86192431e83188187000406140fd81fa187c13241319f3e0a7a096cd771af61d946bc41298ff207ea08fc1671531043e0099215033504060e881d3148103f60bb82a481f707dc53d40e7a38e0f5a01ec03d1105039644f8a9481c700049b140e187821bec0b140dd9706109c54640c7818e109c1c340d588b62e3a065c45b144d01463cd879700a202f205bc1b907b502ce062866511c22b3424b8524801b0824006801f079102c638a87d4815731d4422926e814f0cc419789d8814b16142cb8b7680c31194030409f87e60adc1648e5c8083010419e866f1a31020e0418260811722a42ad40838e3e1c4c0c64079a04e1f8c08a405f8bf217ec37b8b0080ab30c415a82a917f9012602a8e55058e012202ac2b5009335441578d3c808f2a840118bd2806b00041f4400b801e00d493a800b0002043a01ed007029d00d60418035001e0d1416f82dd0546002c00082990dae02943f287df0fc602f417d871700924d2402a80470452100c02f803c808f0a6400792290096011c127405f801e4d2414c822900be01e40ac8153073d01e614c800f00f20fc40bf808680f3022c04f405fa536432c0a0829100be01e2045c5f30c3a16bc07d857080ab003c005887705be0b741a282990dae02f438b82a31f1a216c2e183f122b24214043403d85be0b741a282990dae02f438b82fb028a052402b803d012a08a403c80551f4a16ea03cc0b3032e0ebc0ec4049801e000400893488073071415a82af1a8500d6000800f05460d1416f82dd00160a6436b80a504aa02f417d84870fca0c846f68685056a2ff46b18f8d061a07bc689400b801e4c44005803901ca00d4342900d0bfa012201ac00f2622002c09d82a3068a0b7c01c80e5015a0dec09c835700f200d404a82e1005101e60078a190dae02f43f28054806b003c005803901ca4c4400891910546201c1ab83590b7600d434085f90091002e0079311014e010c072835f0dae0bec03c800b015a1a047a285f9013901e60568685201a17f404e400b801e029c021931105c20cec151808b0dae0d1417d880306ae04cc00e80e5015a02c400892b900162ef4125807906e6313c42d4079801e0a8c04580a707660b843f193110676341c86883f1096a01e2053c2a1001e0a8c988801106b2000461b82670fca1f7c3f18049067e2cdc022808081170a842428af1137a003a041c3f5001d01e60948d990552366a02ac0551f1a323c1548c7e80ab30c41548c8c806b15cc1c2822d156203442dd4029840200d436987e30002003c1338299186e01e41518381013a00a402a8f2b04420bda02ac0010532080401a87e3001e0a8c29e8a1906160152014c001001e0a6410080350fc60a8c29e8a1905da1c541c080290616099c61b833d05ee3fac7958055a4da1dd43b58082806b0004007803504020a64014805504ce30dc243808b067a193c3fc87df264602760148f8d06ca1d0c3ef8fc081170e8c15d40839d7e0abc7354035801e08040008299005201541338c3726220c942a08035080a020c3ef833d166e0202041c05500020a6401a8405001e0de420190b907ee080498885410a7a0c941c0823f1fb622ec04087490391020614c800f07e24ec4040405580020a64100800f00aa00a459b83f1096a02065058dd080ab00440008299008201542409305001e080461b8267009200d400e812d06ee4e84934405580020a640208035003a02fc0078267186e08042438aad07ee00a402480d1043e3f043ef838103920bfc936824d04b6097412882f11b89012601482a30fbe0d8201ac0010576003a014c7e50a860a8a012c35d041a3efc03b4019809203ea000c00f00320c4c01484850906020405b80010676006409c812f010608043f287df001e00d408f809d00aa009416c83b115d62f741d18859067d015601a8483000200a40408019027a04bc10080550ebe035201ac01d010200d443e800b23dd020e04080b70002003c3f192c6806b00a400c812f027212142418081016e0cec000800f250209f404187e30069020e0408029003204bc24181f50c9e18f49408485016e000400781370fd2092416f91a106dd02060008081001e0c4c1f04081805200040078081027a023a040c80300520cec000800f010208041c082bd1fb610241fd800e81030004007808f001e12140008029003a04bc1a38803258e4b5c03c850527fa150c2a082350ad60c2c19181a90be6407404540558a0a029a01ac1c1006a4e9a014c019001e0c4c007801906f20c940008485005202ac992837501c2038c6ca840f00aa002c01185991f9a266a02ac00f0002006407080e3081e121401480ab06ea365498880cb00aa020c1d187e306164fbc0404029801e)) (q (ReplayFast.packedGroup 6 0x4184007880d0f960a2c0ba8d95035a0ee4a1f404f801e05d4007827b023a063406c8013009e2034066810f02ae091402d806300e23df41dd4063801e013c06c827b101a033408781870359017e7be81ac80b742f431191751f6d013e00788010f9611b405a828b287e06b2017d243002a082c02f8a89005d00de21389a715422a1453a85e3140d00d66cf8e211b9a37c4019c447006500be263860b00c61bda015c07102e9004e015827b001e00dc08e818d002600bc05a8423001e0ea2017c157048a013c06d8fbd0306034c007867302ea4e1c29c80350f2e00bc07e8794805f036ca238673270e187c34280d302ae086405d9077267614e413d8801019a003c0d280d9271e3b04400800f01a6036c0ab82190d0a144c653875f08e202642388c1301aa3aa46848f05005e3c22015c0370d0a004c13d811d01b6034c06c800f0102200404f8219048a016c1cb828b11de00ac3238d9702fe364473b861b093e08dc29c84c71fca3d843df86ed21b611c404c89d91826029475780b91da102662138443245638aa02dc24501a6036c10c805b015e05fc1ce802b1cee08dc74f91a080b709ec400800f048a19cc3119153270e05e4111826520ee0334034805b0ae61c2421f8099084e03ac52940998782039457c8b87171e184404c409f801e03fa040c03702ba003c084878d0f3e0ea404091ec80ff041409f92c0806f003c01b80f904f60474009809f048a003c06c803701b6063405780bd03063ebc1a1861f01b6511c00780d901a609ec07e807f080209cc14392f7018616d4262810721d5030e0af8c070a4e045a05ec27b023a036c00980af013e091400780d9006e034c33983970f3a1e641c88baf0db20144132807f0bde17cc0ef80c31ee20a3c3788133017a2034283804322dd030e13d800f023a036406980c32362041e33987dd00a5030e86d8116813f09ec08e80370026027c2b9800f126a055c00a815d01b6034c083817902121e3428180c28213003c07c410781b6003c05780f9a20e0a2a061ca991261027e13d8037002a003c08e80d901a6041c001c9350006164c06385991e7e2742001c205000637da028c00f04f6047406c8343031900be12b802e806f00dc3e687cf04f620040078475023a03640c683430026036c069867301ce14e40288209030a0e247e59267048a046c64086df26ca4ec4144915680a309ec08e86730026039c29c80370f9e036c061809f02ae060c7de80510069039e3a49387276100de13d811d01b206340098801001e11d41a180d3043e19fc06d8673051602bc7e593870a5e030c72d9446802709ec00980371002033201ec0e7173629ec01e847c81cf109c54c89d901ce20ac48081270b2e40045be40e78cc2210c0e881e080ab0fb49c689cb00aa2adc4678b40813f09ec007811d01b206341a180db01a60fe404f82d281872004007847306dd00de13d811d01b2043c0098801001e055423a836e8027054c0aa81510b86007c009827b023a036c06980d9031a003c339851301621a0c3e5828b208a14bc32885330186042407c83430486039c16d8273072e13d408b87bd016e10043fe81810672171401b8e331c621dc47174117a70611bc0ff8e2481cf003c073800f04ee13d40ff8df70836385207cc15102aa003c1a18275050a039e073938308de03266b98df3060a378a061c013202502d61f6938d00462cf2058c00f101902be615817e815b1d7c4ec8c13014a31342978e3a815305440bf821703664f4a04fc79f015206641e781b8810b047406c85ab010a027c3b5841481530d0c05483d70f7e03fc10e40a9840a08cc10e40a387ca112c6fd40878f1a1e7c040c8d101c901ee2138a7e80eb30dc133833c80b304bc09c80b480ab109c59d400981f20022029cd5d021a076483340438eaa142a020c28d052500d60be8059030500ae35486a102660a2a014ce251bca0c3c6ba40258ebe032401c401d8862109453d40118c8a3aca005c3a102ad0026162817a800300040df80110012002c1508e0b015e003c6838337079a1c7c70687690ece2d7c2d48e06801700040088009004a003a004c001001e04ac0058513002214f42a08009137a0b845788243003a0aa46fb8df5006a330409184cf005637741388028805700ac029839300ea207440f885f111e07f434b8498806b0a0c014c7751bf10076000800f02560044170801d04de377c01483331ae100a600083051bd900760078001002204ac005853d1c0e2bc424382e1003a09c401487fd026900a61598134803b3824148876b1c1a1ff443d40118002003c00e800f0002028c0088e0b058234ba008c2cd034d00260148159002200240218209015a0084007800b06f20764109807a805300241508009001e00440058029077a150c59b83f10dae002c2a08001001e096404e8c33055230d2004c0350016002439883d2806b003c000801d86424c6a004c00f002200d4005853f0012000410d837705ae1c5443b8055026205641ad801d274100d6000801100120e34007800b005200d41f880a3010d00d63378c2e8013002c008800f00520ba447482e505f200041278009001d00a61618785071e1f8c3d582f903b50046000800f002200a414c829d0e321f8c176402980221e14000800f01861f8c01a848718a60a84014846b1ce602c418f40358fc6) (ReplayFast.packedGroup 6 0x3d3c937851b03ba172a004c2070519001e0178737001e000c00987e30fbe001c00a853d0a82035c068800b0012409c27a809300fa003401040098006003c01787370fc61f7c00a800b0012004c29e840f01fe08d41a381fe80170bcc2e1801f01390026009801501a2035c01785410a6a14f43ef87e3001e000c3399299100232040068695055a007c073903f074207648cd8008800f00bc3f18013001e000c01580070dca343c9ac8287057a0df40d481370746141425e92630032342a003c02b005e1f7c3f180130e62003c001800726b23f6c9f78287026e082c0058039004a00a440087511522109c0118b84800f000c01580070561002e2d48fd10e6e0bcc06b80d1027204bc00582530139001e37486ad0d5200bc0158fd10fbe1f8c0098731001e19cc143814b051206a41d180150a8208d4003812f00b2019c80e80a880171f8c06b800b0fbe007c11a83470a821cc481380331f6a4ec403e84f3207e0e84310880d006a343c2088bcb03b100d603e8fb5029609e41fc81d708de32c200fc2f302a6007a019c2f3042205bc00fc31f0741002e00f9339267e002c09b93ad080e05fa009c003068226f2007c00f006600040018035253210dc07d8013076e1f8c1dd4013801e4a64001867f0066004c14c818d04ce035c3f187df1f8250a4190803c8027000c000800f2532104c2d5867f0066004c0ab80e304e600dc0979039273617cc02c81811eba08d43af80850fc61f7c18f8366806f103408e80250fc61d2431b818102060d9c1dc8048801f00cc00080030ce600bc3f187df001e00dc053803d955e2ffa01bc0750531003e000800e806b0004009880c806700040ba402fa58e000a009c803002500ae4de8002805311bc9c18048802b023c0014013874e000a007c341000700543e5828b0006004c13d811d01b2063400780290f3200bc015834b011a0d0a015c27b023a06340098003002a20043e5828b00521e743cc800f01b2036c01785c3003e00ac34180d30ce600cc1cd84cd0a5e419c0da81250ffe4e0c06393bc805f036c06980d9001e00bc1028245006a0d6c1b7403584620d0a017c03307963f340dc92cc80574834017802b00670e2c1b7402fa41a08141d5817a80572c947e64029802a1f2c14588010006004c0078029241a017c05a4029802a1f2c145801304f6047406c818d001e00a41a181751b2a06b4200943e805300543e588010d06000c009827b023a034c06c818d001e19cc28987d7005605d46ca81ad04e63eb4266852f20ce014c06380288057026c209803480170824005401580a209ec0018013001e144c3eb802b0e1e0052015c27b023a03640098003005623bc14587c30f9a0634017831d01b6034c05f800f00660e8c1d0880d07ba0a1c1fc828504123f241ad81f9022203a47f9803d006e0f1452d4037831a0c7401b403384f623bc0ab821903e500be007836d005e4e344e58b41218a04048268ab6805f01dc1b3840106a900ae015835d00a2090c007803301aa000c13d85130fae00ba019c02b06ba09ec02882430006144c3eb8443005f37cc6e78e29088e4f42015c02b04f61f740018013023a034c06c800f0ce605d40198443005e3eb47be8053022207548224033885a29ea015c27b031a01440018013023a036c06980d9001e00cc01f80430056055c1398285101a103405b81b90c0a1ebc0d18f5d019e06b402a4043807e09ec0c680510006004c08e800f011a0e6c139804301b6003c07f817a80871114064403f806609ec3ee878d0006004c08e80db01a602fc00786730a261f5c104803f0f3e00542218b9b0196296c05581cd03f2040201fc7851f5a3df439c815920ce2fbc3af852f0e1e452a019c67304f6047406d87dd031a004c00180510066082410b800f101a188c7d840338066101c1cd4033801e509c0158401270600bc0ba403194f6109c1a8402f805e36bc1b48e70805f0dfc6de40159c5236846e780331be5000e009827b023a03640278015005e1f2c236800307363f349fc81d5208a043a001c04f005e1f2c14587990f3a003c13d811d002a004c1c590d7000603fc03f8244800700bc400827b023a0364007804f031a00541a1840700261f2c145838b21ae09cc142824305b61ff4921906b0ff6036c0698673000600c40cf8245126a008c096892d01e22432018c10b1f72130437b821c80071ff43fd85b522da189c6038031000604a47dc8238800707c40018218805f004c027827b031a047406c801501624efc17980db001e033483b8b31021e010c1e5839b07463f3412283c3078e1f743ce916d074a00bc921820b06861ba414486e1034607bc05684272456390471a8dd91bd600fc6694043801e0ed41a1403f8d86214a00ac673001e09ec027811d01a6036401f84750f961ff4021828b0f3a016c9928057106e014c00a846f160230a46248c2d17b60e94362405b8ce6456c74b84c303b2007c10e403f801e09ec027818d023a036402d8475001e0404598843f063a036405f827b10021f2c01f906b00c601ac4eb899f158a3152035c43f158a4d72031c31d001e26bc5208ac9131e1984562921e80b70634598800f023a02fc213805b135e018c086806b0259018e213800f031a26bc598810d00d609dc6b6405b884e10fc4d38427063a074c548858501dd013e009804f001e))) (q (q (ReplayFast.packedGroup 6 0x1c9c3f4878d084a4e4c195906b092a013a00dc00100160ca42c080f1084a09ec14593930f1a41ac072860f0caa09ac90b8495017e0eb2001c03f001600cc001857b0c2a011c22783d924fa0d22008c011009215dc2be801a8093154466380458002002c020c801085240d200dc03320ee00f2008c00b084e15cc00d8011134e03c490888fb0066169c01e401b9152241400584271492004402085a70006006a020c00b084e269c01e800b084e03c441d8a9f11522414400801ba0022a82008c00b084e29242d685ab0066000c01e8ca51541002e0008a7b0092276400580430022006c56583a90b5a16ac01a803d09fe2e3a00dc00b00861d44000800b008603dc53d81cf002215cc02489d9003600fc2d685ab006600f43d292010d36229c5ae8a2511ba3b5c05080248037073c32d923903ca17842f591c90d150046000800b008629ec00d8b8f182600441d4804115950046000800b0036304c0088043009227643368f630ebe298c0194041839e00de07b80610d82305c317884d0bd2022a00dc0111002000401f83a91596006c01b8b5c80370004005804307522b2c07b803f002229ec2c0875100824714072801b144901063078f2521e623042f5910e802300040268a7a8017000402489d914f6002c2d28011144a4e1c336804c8023000402489d9001616940208a7b00a22b2c0e7818923320584424884b10863d3c41e926f03162b1c05f849500d24db40198acd007a19ac811400b8002203c000803f001601445658a7b0082183c0088033008a46b422c8dad031e23047b9919f01ea03cc0e786612506231444d804913b225a44b6804b02ca204440e8053007a125c03984d480a710c4196404b800229ec020800b007e10b459f8011006601244ec916b195e021c01e8431092a0daa022d1ad118a20f44618f4f0c1e19840c480c1238a062c56382fd062a13441534011800200fc0058051159629ec020860f0dfa2d748d688c118b22e3c02489d908b2000425e80c118aa2894074801108810106000800b00a22b2c02489d914f603fc07280410066014c01f80370cb61a3c5ae88c10096011201bc0010092276453d845f006d014e000805301c9012e2d184bd00961ef411d404b8c3a022488e4041800203940058051159601244ec8a7b008228940b4803f0c2a1bf45ae804b003600aa025c001009227640b4803f0c2a002c53d865b0d1623040288acb008b31645c740418002002c0288acb14f6014c01f865b11a9002e0008a7b0082002c400804c801700040208051159601244ec8a7b171e002c01e9299116e2892005c00b0b1200ca020c00b0066164c01f400b800215cc0288acb0092276453d80ff097a002c01f865b0b1a00f479f93ef01d2471451280410c4a024c15f84a31182230c27986e501ca3dcc7a784950d9e183c85585cb0e0a35ac5ae400b80020144565804913b229ec02980e50cc2011402a86390cd63acc01e89f101d22894309800a808b00042b9804913b23d8c004c621097a0224279804b008a128425390bf255e18e433691771f264a3c004829c80ab00040248f6313b1014e000804902d22762028c0010092276431b83a8809f09ac0724049809200fc2cc800100920ea45658a7b007e013c4658032809f0004027804907522b2c0768a7b007e196c25e8051007a166c6218b61238a2d745128441101901460008a7b00920ea456581cf007e196c07686bb115d013e000804907522b2c01f8a7b00861d442a94049800229ec0248043009e15e401e404f80020124021907700662c1440c857f115a22a437d8a2510a220c448280250c4601bc034804f1596468c7f38b5c809f000401a9153171e10048488b5c809300040898049007a19ac83b859d270e00cc02e8c69144901260008a7b018a144c08985910092188475385a1097a18e4695892b0ad5012600085910226327c53d80c500660124512912b02e620a45659007006a06da024c001009e039453d8051159600d4405904f00910146000927914f5013e0008a7b018a00cc2c88113193e144c07f85c510d602cc416858b0d26057408f8025144a2cfc92c822715962a5c5ae40498002109c09040438002124c54840418002109c07f8b4f07be3c9424e89d9007a03942518032807f00048f8403d8002037201cc58d2286336c1ef40378002109c07f81cf219a3dcc460849d07be420c8d580331706289425180e4806b00040018a7b000200d40018435171900d6000880100060ea2003c28d0049000e214842700062a7c4008a9a8007109c54f93930066000c22187cb0d06164c194888707c6109410a8001084e29d401986150d0e00d42c9849d06522a3446088c3110e001c4538f4f07ba0f941ca8a0705d60a2c8278017010e2a54582815d0caa225c548814d27f2411201ac6570c2a161c34588cd1112230c7a78427202e112450383dd209e0dc454a40038002110c3e58687084e2f2c3a58593093a0ca444388c11186231c1ee88651e9e237c592842501421de41159393004a1c9c18b821520d60a540018a9506e22a32019c001078100be10a804080570004407402980d202540d783ef004b00040b1402386523cca00fc00110150066000828d05464a644074015832605bc0e3401380022dd42c6859300f5003e000880c801b1d543ab821c8017073c87b88491086) (ReplayFast.packedGroup 5 0x1684007800b084e269c0038015002d001e0058427149200d40038aa0802f002c21389a70026000400b81e30ae60014005842700222a8423b85e700d2494200bc00b01da11346b9800b084e113400180430ac238ac3a780111541004e000800b000a010400940158016109c1ee84011e2a064453a40138002202c002866d270d0046000800b00820012007c0050c46000c0218c9500020d0c0058427134e0c9c0028003008600f42c880251c0e168438480911c110036000870901c212b4789400982d21694311800912fd001e80080010006010c0ca918d000a007c33693870ae64cc40198623192a00f4005842715421d3c07f8901120a3d3c46f80a1004a089c1f6800701ca488c98980fd02e210041209018800f2b341c1865c800b000401f80030086002c213893b126e110c0158007149210949c98423001a03943078f2506c623044628a751ee6226c8ce919f17e222c44d380e901e603d450385eb031e0cb4032803d0066004c24b916b09ae009c002400d8016109c0068ff915421f2c2128443209e1e7c503828b04c6163401e400d8002002c21384250886000c02186550cae039401e904f065a281c4d3859904c5001e000803f0006010c00e8007008e400448388c907be1274792803d0066039413d8114800f0004005803f2726007421384430652000c02180ff006a12f400388c3119a231c7a7888911be11f41ee800d007a195c0078bcb27ba29d41f1891d042a281c0ca8625012e413c00a93f718f2039412080210c1e225c06f8c650386499a007c001007e00f42c68003008600d43e5800b065203fc3a587570eaa1de410e87270fd223bc31c87fd205a07d487393bc801b1f2c9f7800d0515001e000800300860f7c792803d00f20392001c00b0006001c01f844d01ee16043a8923903d6414c9f685eb0c621552003c00b084e000c022922b15420184319803680071d440058427149200440038573000600fc00785a9007a0004005842708860ca407f83df0072238c46088c5119a1dec453883d11121be4820847d0bd617749c983dd005a281c0188029005e0092007c0010016109c194802b0ae6000c01f8551002e16cc07886730076238c55080230f961c9c3f4878d001e230446188cd114e3d3c4188b53024e13f405f854d092a127c2e480e4801f000400584271e423c9450380e5209e108c1f640078002004400584271492003c407803f0b02000c00d803d000e005c0788574800f0004005842708860ca4024819d140e48cc48e88cd14ea00e4444846d08fa3b8401880068093000400580ff005a4e4a00dc0010016109c3e5801b134e19cc2c088e30046)) (q (ReplayFast.packedGroup 3 0x1de410a80bf0a3e1c9c26b811d096e1c8c3648570801f002c2138007140e06ec64c400d800a000c021800b084e00244d38007140e41dc2ce803300ba31a2004c001000a002c02080010012001400180432662202a004c00b084e000c02180050c6e292422685a50652001c5038033001200940088aa10e9e11440f383eb11ba4e34006803d0b124dc43bc828d042a1c9c0418eec801b000440580030086007419640098016109c0038a07006618640c4844d07de481444240078002001400180430016001c94c85a502d200f407293870cda0024194903500661ca42c484971c72381c00c800c800f000c02180050026) (q (ReplayFast.packedGroup 1 0xca40038a07014629d43a7844f007a164400180430066186403691a71492068400780e90f9240043718903120a00749c98031113620bc46f80252256) (ReplayFast.packedGroup 0 0x40058427000a000c0218009134e00340088aa110164cc4000800b084e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28753 : (runProg 6 (evenMask 217) (s28753,get4 s28753 0) p28753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h56 h60 h64 h78 h80 h87 h93 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28753 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3293 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1447,Z6064,Z1447,Z1447⟩,⟨(R u107 Z2236 107),(R (R Z7332 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z176,Z3613,Z176,Z176⟩,⟨Z1028,(R Z5158 u78 78),Z1028,Z1028⟩,⟨(R u128 Z1658 128),Z6432,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7465,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,⟨(R u23 Z1158 23),Z5402,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 Z1904 45),Z6840,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2670,Z7749,Z2670,Z2670⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4698 u60 60) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1325 30),Z5763,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u56 Z2057 56),Z7074,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R (R Z4999 u60 60) u124 124),Z930,Z930⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6156,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u107 Z2273 107),(R (R Z7358 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z192,Z3672,Z192,Z192⟩,⟨(R Z1093 u93 93),(R (R (R Z5191 u60 60) u78 78) u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1770,Z6612,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z7523,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z366,(R Z4124 u78 78),Z366,Z366⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5451 u60 60) u124 124),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1963,(R (R Z6920 u16 16) u80 80),Z1963,Z1963⟩,(R u113 Z2725 113)⟩,⟨⟨(R u107 Z557 107),(R Z4759 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1358 u94 94),(R (R Z5808 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2080,(R (R Z7180 u16 16) u80 80),Z2080,Z2080⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u87 87),(R Z5063 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u29 Z1573 29),(R (R Z6266 u16 16) u80 80),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2320 109),(R (R Z7392 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z249,Z3758,Z249,Z249⟩,⟨(R u30 Z1109 30),(R (R Z5255 u60 60) u124 124),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u107 Z1819 107),(R (R Z6766 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z7576,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4244 u60 60) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5616,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1988,Z6942,Z1988,Z1988⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z612 u80 80),Z4804,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1395,(R (R Z5851 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7255,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1004,Z1004⟩,⟨(R u23 Z1590 23),Z6332,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2336 45),Z7424,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1140,(R (R Z5311 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1867,Z6788,Z1867,Z1867⟩,⟨Z2575,Z7661,Z2575,Z2575⟩⟩,⟨⟨Z472,(R (R Z4504 u60 60) u124 124),Z472,Z472⟩,⟨Z1309,(R (R Z5684 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2032,Z6978,Z2032,Z2032⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R Z693 u16 16),(R (R Z4873 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1416,Z5976,Z1416,Z1416⟩,⟨(R u43 Z2214 43),(R (R Z7310 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4919 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1456,Z6088,Z1456,Z1456⟩,⟨(R u107 Z2240 107),(R (R Z7338 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z180,Z3619,Z180,Z180⟩,⟨Z1034,(R Z5166 u78 78),Z1034,Z1034⟩,⟨Z1678,Z6462,Z1678,Z1678⟩,⟨(R Z2456 u64 64),Z7479,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z348,Z3886,Z348,Z348⟩,⟨(R u23 Z1162 23),Z5410,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1925 109),Z6860,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7809,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4726 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1336,(R (R Z5776 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u56 Z2061 56),Z7103,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R (R Z5026 u60 60) u124 124),Z934,Z934⟩,⟨(R u30 (R u29 Z1523 29) 30),(R (R Z6234 u16 16) u80 80),(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u45 Z2299 45),(R (R Z7373 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1097 30),(R (R Z5205 u60 60) u124 124),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1774,Z6656,Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z7543,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4150 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z5478 u60 60) u124 124),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1967,(R (R Z6925 u16 16) u80 80),Z1967,Z1967⟩,(R u56 Z2748 56)⟩,⟨⟨(R Z586 u16 16),(R Z4767 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1362,(R (R Z5815 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2088,Z7190,Z2088,Z2088⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R (R (R Z5070 u60 60) u78 78) u124 124),Z992,Z992⟩,⟨(R u23 Z1577 23),(R (R Z6278 u16 16) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2324 109),Z7405,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨(R u30 Z1113 30),Z5272,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1833,(R (R Z6771 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z7593,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4266,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1278,Z5630,Z1278,Z1278⟩,⟨Z1992,Z6953,Z1992,Z1992⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z616 u80 80),Z4812,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1400,Z5856,Z1400,Z1400⟩,⟨Z2176,(R (R Z7295 u16 16) u80 80),Z2176,Z2176⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨Z141,Z3553,Z141,Z141⟩,⟨Z1008,(R Z5122 u78 78),Z1008,Z1008⟩,⟨Z1605,Z6352,Z1605,Z1605⟩,⟨(R u109 Z2356 109),Z7430,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R Z1145 u94 94),Z5347,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1876,Z6795,Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z7669,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z480,(R (R Z4577 u60 60) u124 124),Z480,Z480⟩,⟨(R u30 Z1313 30),(R (R Z5699 u60 60) u124 124),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2043,Z7012,Z2043,Z2043⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z748 u16 16),(R (R Z4880 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1424,Z6000,Z1424,Z1424⟩,⟨(R u43 Z2222 43),(R (R Z7316 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,Z4935,Z906,Z906⟩,⟨(R Z1464 u124 124),Z6112,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2244 43),(R (R Z7343 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z184,Z3637,Z184,Z184⟩,⟨Z1040,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6476,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7493,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),Z4002,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1166 23),Z5417,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1939,(R (R Z6885 u16 16) u80 80),Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z7819,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4749,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,Z5789,Z1343,Z1343⟩,⟨(R u56 Z2065 56),Z7149,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R (R Z5044 u60 60) u124 124),Z970,Z970⟩,⟨(R u30 (R u29 Z1527 29) 30),(R (R Z6242 u16 16) u80 80),(R u30 (R u29 Z1527 29) 30),(R u30 (R u29 Z1527 29) 30)⟩,⟨(R u45 Z2310 45),(R (R Z7378 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,Z5217,Z1101,Z1101⟩,⟨Z1780,Z6680,Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z7557,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z383,(R Z4166 u78 78),Z383,Z383⟩,⟨(R u56 Z1217 56),Z5502,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1975,(R (R Z6929 u16 16) u80 80),Z1975,Z1975⟩,Z2768⟩,⟨⟨(R Z591 u16 16),(R (R Z4781 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1382,Z5831,Z1382,Z1382⟩,⟨(R Z2098 u120 120),Z7200,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,(R Z5083 u78 78),Z996,Z996⟩,⟨Z1582,(R (R Z6286 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z7411,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z277,Z3773,Z277,Z277⟩,⟨Z1124,Z5285,Z1124,Z1124⟩,⟨Z1853,(R (R Z6775 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7620,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,Z5641,Z1296,Z1296⟩,⟨Z1996,Z6963,Z1996,Z1996⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4859,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1407,(R (R Z5866 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2202,(R (R Z7300 u16 16) u80 80),Z2202,Z2202⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z161,Z3578,Z161,Z161⟩,⟨Z1019,(R Z5131 u78 78),Z1019,Z1019⟩,⟨(R (R Z1620 u87 87) u93 93),Z6372,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2361 109),Z7436,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3866,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1150 23),Z5355,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1884,Z6801,Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z7679,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z4586,Z489,Z489⟩,⟨Z1317,(R (R Z5706 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2048,(R (R Z7056 u16 16) u80 80),Z2048,Z2048⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z772 u80 80),(R (R Z4891 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1434,Z6020,Z1434,Z1434⟩,⟨(R u107 Z2227 107),(R (R Z7322 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z4951,Z922,Z922⟩,⟨(R u30 (R u29 Z1470 29) 30),Z6132,(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u43 Z2251 43),(R (R Z7351 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z188,Z3653,Z188,Z188⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z5182 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1754,Z6548,Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z7504,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z359,Z4046,Z359,Z359⟩,⟨(R u23 Z1172 23),Z5438,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1955,Z6905,Z1955,Z1955⟩,(R u113 Z2714 113)⟩,⟨⟨(R u107 Z548 107),(R Z4753 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1353,Z5796,Z1353,Z1353⟩,⟨(R u56 Z2069 56),(R (R Z7175 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u87 87),(R (R Z5054 u60 60) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u30 Z1538 30),(R (R Z6261 u16 16) u80 80),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2315 109),(R (R Z7384 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨(R u43 Z1789 43),Z6721,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),Z7572,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z391,(R (R (R Z4178 u60 60) u78 78) u124 124),Z391,Z391⟩,⟨Z1241,(R (R Z5595 u60 60) u124 124),Z1241,Z1241⟩,⟨Z1982,Z6934,Z1982,Z1982⟩,Z2778⟩,⟨⟨Z605,Z4790,Z605,Z605⟩,⟨Z1387,Z5842,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7236,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1000,(R Z5089 u78 78),Z1000,Z1000⟩,⟨(R u29 (R u23 Z1586 23) 29),Z6304,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2332 45),Z7418,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,⟨Z1131,(R (R Z5300 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1862,Z6780,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z7637,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4365,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1305 u93 93),(R (R Z5650 u60 60) u124 124),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2021,Z6968,Z2021,Z2021⟩,(R Z2834 u120 120)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4865 u60 60) u124 124),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1411,Z5960,Z1411,Z1411⟩,⟨Z2206,(R (R Z7304 u16 16) u80 80),Z2206,Z2206⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨Z172,Z3585,Z172,Z172⟩,⟨Z1024,(R Z5137 u78 78),Z1024,Z1024⟩,⟨(R (R Z1624 u87 87) u93 93),Z6404,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7449,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨(R u23 Z1154 23),(R (R Z5379 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1888,Z6813,Z1888,Z1888⟩,⟨Z2628,Z7709,Z2628,Z2628⟩⟩,⟨⟨Z501,(R (R Z4664 u60 60) u124 124),Z501,Z501⟩,⟨Z1321,Z5756,Z1321,Z1321⟩,⟨Z2053,(R (R Z7064 u16 16) u80 80),Z2053,Z2053⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z776,(R (R Z4901 u60 60) u124 124),Z776,Z776⟩,⟨Z1441,Z6048,Z1441,Z1441⟩,⟨(R u107 Z2232 107),(R (R Z7327 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3294 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1450,Z6070,Z1450,Z1450⟩,⟨(R u107 Z2237 107),(R (R Z7333 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z177,Z3614,Z177,Z177⟩,⟨Z1031,(R Z5160 u78 78),Z1031,Z1031⟩,⟨(R u128 Z1660 128),Z6436,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7466,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨(R u23 Z1159 23),(R (R Z5405 u60 60) u124 124),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1913,Z6843,Z1913,Z1913⟩,⟨(R (R Z2675 u120 120) u124 124),Z7759,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4700 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1326 30),(R (R Z5765 u60 60) u124 124),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2058,Z7077,Z2058,Z2058⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨Z35,Z3359,Z35,Z35⟩,⟨Z931,Z5000,Z931,Z931⟩,⟨(R u30 (R u29 Z1520 29) 30),Z6158,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u107 Z2275 107),(R (R Z7360 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z193,Z3675,Z193,Z193⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5192 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1771,Z6616,Z1771,Z1771⟩,⟨(R u113 Z2509 113),Z7526,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z372,(R Z4126 u78 78),Z372,Z372⟩,⟨(R u23 Z1207 23),(R (R Z5470 u60 60) u124 124),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1964,(R (R Z6921 u16 16) u80 80),Z1964,Z1964⟩,(R u113 Z2726 113)⟩,⟨⟨(R u107 Z558 107),(R Z4761 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1359 u94 94),Z5809,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2082,(R (R Z7182 u16 16) u80 80),Z2082,Z2082⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R Z5066 u78 78),Z989,Z989⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z6270 u16 16) u80 80),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2321 109),Z7398,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z261,Z3759,Z261,Z261⟩,⟨(R u30 Z1110 30),Z5257,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u107 Z1827 107),(R (R Z6767 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z7580,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4250,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5622 u60 60) u124 124),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1989,Z6943,Z1989,Z1989⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z613 u80 80),Z4806,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1397,Z5852,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7279,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R Z5101 u78 78),Z1005,Z1005⟩,⟨Z1591,Z6336,Z1591,Z1591⟩,⟨(R u45 Z2337 45),Z7427,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3831,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1142 u94 94),Z5312,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1869,Z6789,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7664,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,Z4560,Z475,Z475⟩,⟨Z1310,Z5685,Z1310,Z1310⟩,⟨Z2034,Z6979,Z2034,Z2034⟩,(R Z2839 u87 87)⟩,⟨⟨Z724,Z4874,Z724,Z724⟩,⟨Z1418,Z5980,Z1418,Z1418⟩,⟨(R u43 Z2216 43),(R (R Z7312 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4921,Z883,Z883⟩,⟨(R Z1461 u124 124),Z6092,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u107 Z2241 107),(R (R Z7339 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z181,Z3620,Z181,Z181⟩,⟨Z1036,(R Z5167 u78 78),Z1036,Z1036⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6464,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z7480,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z3962 u60 60) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1163 23),Z5411,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z1930 109),Z6869,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7813,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4728 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1337,(R (R Z5780 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2062,Z7110,Z2062,Z2062⟩,Z2942⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3393,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R (R Z5033 u60 60) u124 124),Z936,Z936⟩,⟨(R u30 (R u29 Z1524 29) 30),(R (R Z6236 u16 16) u80 80),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u45 Z2300 45),(R (R Z7374 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,Z5206,Z1098,Z1098⟩,⟨Z1775,Z6660,Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z7552,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4160 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5489,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1969,(R (R Z6926 u16 16) u80 80),Z1969,Z1969⟩,(R u56 Z2749 56)⟩,⟨⟨(R Z587 u16 16),Z4768,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1365,Z5818,Z1365,Z1365⟩,⟨Z2090,Z7191,Z2090,Z2090⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R Z5071 u78 78),Z993,Z993⟩,⟨Z1579,(R (R Z6280 u16 16) u80 80),Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z7406,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z1114,(R (R Z5274 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1837,(R (R Z6772 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z7608,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z406,Z4274,Z406,Z406⟩,⟨Z1283,Z5633,Z1283,Z1283⟩,⟨Z1993,Z6954,Z1993,Z1993⟩,Z2787⟩,⟨⟨(R Z617 u80 80),Z4828,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1401,(R (R Z5860 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2177,(R (R Z7296 u16 16) u80 80),Z2177,Z2177⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z158,Z3572,Z158,Z158⟩,⟨Z1009,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1009,Z1009⟩,⟨Z1608,Z6356,Z1608,Z1608⟩,⟨(R u109 Z2357 109),Z7431,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u23 Z306 23),Z3848,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1146 u94 94),(R (R Z5349 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1877,Z6796,Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7673,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z481,(R (R Z4578 u60 60) u124 124),Z481,Z481⟩,⟨(R u30 Z1314 30),Z5700,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2044,Z7027,Z2044,Z2044⟩,(R u56 Z2846 56)⟩,⟨⟨(R Z749 u16 16),Z4884,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1425,Z6008,Z1425,Z1425⟩,⟨(R u43 Z2223 43),(R (R Z7317 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4936,Z908,Z908⟩,⟨(R Z1465 u124 124),Z6116,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u43 Z2246 43),(R (R Z7345 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨Z1041,(R Z5177 u78 78),Z1041,Z1041⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6484,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2478 128),Z7496,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,⟨(R u23 Z1167 23),Z5431,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1943,Z6889,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4750,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1347,Z5791,Z1347,Z1347⟩,⟨(R u56 Z2066 56),Z7167,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3401,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z5045,Z971,Z971⟩,⟨(R u30 (R u29 Z1528 29) 30),(R (R Z6244 u16 16) u80 80),(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u45 Z2311 45),(R (R Z7379 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3710,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1102,(R (R Z5219 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1781,(R (R Z6715 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u113 Z2517 113),Z7558,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z385,(R Z4168 u78 78),Z385,Z385⟩,⟨(R u56 Z1220 56),(R (R Z5506 u60 60) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1976,(R (R Z6930 u16 16) u80 80),Z1976,Z1976⟩,Z2769⟩,⟨⟨Z593,Z4782,Z593,Z593⟩,⟨Z1383,(R (R Z5835 u60 60) u124 124),Z1383,Z1383⟩,⟨(R Z2099 u120 120),Z7215,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R (R (R Z5085 u60 60) u78 78) u124 124),Z997,Z997⟩,⟨(R u29 (R u23 Z1583 23) 29),Z6296,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨Z2329,Z7413,Z2329,Z2329⟩⟩,⟨⟨Z283,Z3794,Z283,Z283⟩,⟨Z1125,(R (R Z5289 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1856,(R (R Z6776 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z7623,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4312,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1301 u93 93),Z5642,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2017,Z6964,Z2017,Z2017⟩,(R u23 Z2807 23)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4860,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1408,(R (R Z5867 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2203,(R (R Z7301 u16 16) u80 80),Z2203,Z2203⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z162,Z3579,Z162,Z162⟩,⟨Z1020,(R Z5133 u78 78),Z1020,Z1020⟩,⟨(R Z1621 u93 93),Z6380,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2363 109),Z7442,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u23 Z314 23),Z3868,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1151 23),Z5358,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1885,Z6802,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z7683,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,(R (R Z4612 u60 60) u124 124),Z495,Z495⟩,⟨(R u30 Z1318 30),Z5707,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2049,(R (R Z7060 u16 16) u80 80),Z2049,Z2049⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z773 u80 80),(R (R Z4895 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1435 u60 60),Z6032,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2228 107),(R (R Z7324 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3339,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,(R (R Z4963 u60 60) u124 124),Z923,Z923⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6138,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u107 Z2269 107),(R (R Z7354 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z189,Z3654,Z189,Z189⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z5184 u60 60) u78 78) u124 124),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1755,Z6552,Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z7506,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z360,Z4058,Z360,Z360⟩,⟨(R u23 Z1173 23),(R (R Z5440 u60 60) u124 124),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1956,(R (R Z6917 u16 16) u80 80),Z1956,Z1956⟩,(R u113 Z2718 113)⟩,⟨⟨(R u107 Z551 107),(R Z4755 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1354 u94 94),Z5797,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2076,(R (R Z7176 u16 16) u80 80),Z2076,Z2076⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u87 87),(R (R Z5055 u60 60) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u30 Z1539 30),(R (R Z6262 u16 16) u80 80),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2316 109),(R (R Z7385 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1106 30),(R (R Z5244 u60 60) u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u43 Z1801 43),Z6726,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),Z7573,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z392,(R (R (R Z4179 u60 60) u78 78) u124 124),Z392,Z392⟩,⟨Z1244,Z5610,Z1244,Z1244⟩,⟨Z1984,Z6936,Z1984,Z1984⟩,Z2779⟩,⟨⟨Z606,Z4794,Z606,Z606⟩,⟨Z1391,(R (R Z5844 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7238,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,(R Z5094 u78 78),Z1001,Z1001⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6308,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2333 45),Z7419,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1133,(R (R Z5304 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1863,Z6781,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z7644,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z4430,Z455,Z455⟩,⟨(R Z1306 u93 93),(R (R Z5651 u60 60) u124 124),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2022,Z6969,Z2022,Z2022⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u30 Z679 30),Z4868,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1412,(R (R Z5966 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u43 Z2210 43),(R (R Z7305 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z173,Z3601,Z173,Z173⟩,⟨Z1025,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1025,Z1025⟩,⟨Z1625,Z6412,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7451,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨(R u23 Z1155 23),(R (R Z5387 u60 60) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1889,Z6819,Z1889,Z1889⟩,⟨(R u56 Z2647 56),Z7743,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z505,(R (R Z4684 u60 60) u124 124),Z505,Z505⟩,⟨Z1322,(R (R Z5758 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2054,(R (R Z7065 u16 16) u80 80),Z2054,Z2054⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4902 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1442,Z6052,Z1442,Z1442⟩,⟨(R u107 Z2233 107),(R (R Z7328 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3300 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1451,Z6072,Z1451,Z1451⟩,⟨(R u107 Z2238 107),(R (R Z7335 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z178,Z3616,Z178,Z178⟩,⟨Z1032,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1032,Z1032⟩,⟨(R u128 Z1669 128),Z6440,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7474,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z344,Z3884,Z344,Z344⟩,⟨(R u23 Z1160 23),Z5407,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1918 109),Z6844,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7800,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4722 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,Z5769,Z1327,Z1327⟩,⟨(R u56 Z2059 56),Z7078,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R (R Z5018 u60 60) u124 124),Z932,Z932⟩,⟨(R u30 (R u29 Z1521 29) 30),Z6160,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u107 Z2277 107),(R (R Z7371 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5196,Z1095,Z1095⟩,⟨Z1772,Z6618,Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z7527,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4130 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5474,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1965,(R (R Z6922 u16 16) u80 80),Z1965,Z1965⟩,Z2731⟩,⟨⟨Z565,(R Z4763 u78 78),Z565,Z565⟩,⟨Z1360,Z5810,Z1360,Z1360⟩,⟨Z2084,(R (R Z7184 u16 16) u80 80),Z2084,Z2084⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R Z5067 u78 78),Z990,Z990⟩,⟨(R u29 Z1575 29),(R (R Z6274 u16 16) u80 80),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2322 109),Z7399,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z262,Z3760,Z262,Z262⟩,⟨Z1111,Z5270,Z1111,Z1111⟩,⟨(R u107 Z1828 107),(R (R Z6768 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z7589,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4252,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,Z5627,Z1254,Z1254⟩,⟨Z1990,Z6947,Z1990,Z1990⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z614 u80 80),Z4808,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1398,(R (R Z5854 u60 60) u124 124),Z1398,Z1398⟩,⟨Z2155,(R (R Z7293 u16 16) u80 80),Z2155,Z2155⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,(R Z5115 u78 78),Z1006,Z1006⟩,⟨(R u23 Z1592 23),Z6340,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2338 45),Z7428,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3842,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1143 u94 94),(R (R Z5324 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1873,Z6790,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z7665,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z477,Z4562,Z477,Z477⟩,⟨Z1311,(R (R Z5690 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2035,Z6980,Z2035,Z2035⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z746 u16 16),Z4876,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1419,Z5984,Z1419,Z1419⟩,⟨(R u43 Z2218 43),(R (R Z7314 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,Z4930,Z904,Z904⟩,⟨(R Z1462 u124 124),(R (R Z6106 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2242,(R (R Z7340 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z182,Z3632,Z182,Z182⟩,⟨Z1037,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1037,Z1037⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6470,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7483,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z350 u87 87),(R Z3978 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1164 23),(R (R Z5415 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z1931 109),Z6874,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z7815,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z522 43),(R Z4733 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1341,(R (R Z5786 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u56 Z2063 56),Z7113,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3394,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z941 23),(R (R Z5039 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u30 (R u29 Z1525 29) 30),(R (R Z6238 u16 16) u80 80),(R u30 (R u29 Z1525 29) 30),(R u30 (R u29 Z1525 29) 30)⟩,⟨(R u45 Z2301 45),(R (R Z7375 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1099,Z5207,Z1099,Z1099⟩,⟨Z1778,Z6664,Z1778,Z1778⟩,⟨(R u113 Z2514 113),Z7553,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z380,(R Z4162 u78 78),Z380,Z380⟩,⟨(R u56 Z1214 56),(R (R Z5496 u60 60) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1970,(R (R Z6927 u16 16) u80 80),Z1970,Z1970⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z588 u16 16),Z4769,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,(R (R Z5825 u60 60) u124 124),Z1371,Z1371⟩,⟨Z2093,Z7192,Z2093,Z2093⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨Z87,Z3464,Z87,Z87⟩,⟨Z994,(R Z5075 u78 78),Z994,Z994⟩,⟨(R u23 Z1580 23),(R (R Z6282 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2326 109),Z7407,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z272,Z3764,Z272,Z272⟩,⟨(R u30 Z1115 30),Z5276,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1849,(R (R Z6773 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z7609,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4278,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1284,(R (R Z5635 u60 60) u124 124),Z1284,Z1284⟩,⟨Z1994,Z6959,Z1994,Z1994⟩,(R u56 Z2795 56)⟩,⟨⟨Z618,(R (R Z4835 u60 60) u124 124),Z618,Z618⟩,⟨Z1403,(R (R Z5861 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2178,(R (R Z7297 u16 16) u80 80),Z2178,Z2178⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z159,Z3574,Z159,Z159⟩,⟨Z1016,(R Z5125 u78 78),Z1016,Z1016⟩,⟨Z1617,Z6360,Z1617,Z1617⟩,⟨(R u109 Z2358 109),Z7432,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3854,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1147 u94 94),Z5351,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1880,Z6798,Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z7675,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,(R (R Z4579 u60 60) u124 124),Z483,Z483⟩,⟨Z1315,Z5701,Z1315,Z1315⟩,⟨Z2046,(R (R Z7054 u16 16) u80 80),Z2046,Z2046⟩,(R u56 Z2847 56)⟩,⟨⟨Z750,Z4887,Z750,Z750⟩,⟨Z1427,Z6012,Z1427,Z1427⟩,⟨(R u43 Z2224 43),(R (R Z7320 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4940,Z920,Z920⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6120,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u43 Z2247 43),(R (R Z7347 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z186,Z3641,Z186,Z186⟩,⟨Z1042,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1042,Z1042⟩,⟨Z1731,Z6528,Z1731,Z1731⟩,⟨(R Z2483 u80 80),Z7501,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z354,Z4018,Z354,Z354⟩,⟨(R u23 Z1168 23),Z5435,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1950,(R (R Z6901 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u113 Z2712 113),Z7838,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4751 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1348,(R (R Z5793 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2067,(R (R Z7173 u16 16) u80 80),Z2067,Z2067⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,Z5046,Z972,Z972⟩,⟨(R u30 (R u29 Z1529 29) 30),(R (R Z6248 u16 16) u80 80),(R u30 (R u29 Z1529 29) 30),(R u30 (R u29 Z1529 29) 30)⟩,⟨(R u45 Z2312 45),(R (R Z7380 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3712,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1103 30),Z5221,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1782,Z6716,Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z7570,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z386,(R Z4170 u78 78),Z386,Z386⟩,⟨Z1238,(R (R Z5507 u60 60) u124 124),Z1238,Z1238⟩,⟨Z1979,Z6932,Z1979,Z1979⟩,Z2770⟩,⟨⟨Z594,Z4783,Z594,Z594⟩,⟨Z1385,(R (R Z5836 u60 60) u124 124),Z1385,Z1385⟩,⟨(R Z2100 u120 120),Z7233,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,(R Z5086 u78 78),Z998,Z998⟩,⟨(R u29 Z1584 29),Z6300,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2330 45),Z7415,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z285,Z3800,Z285,Z285⟩,⟨Z1127,(R (R Z5295 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1858,(R (R Z6777 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z7627,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4340,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1302 u93 93),(R (R Z5644 u60 60) u124 124),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2018,Z6966,Z2018,Z2018⟩,Z2827⟩,⟨⟨(R u109 Z657 109),Z4861,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1409,(R (R Z5872 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2204,(R (R Z7302 u16 16) u80 80),Z2204,Z2204⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨Z164,Z3581,Z164,Z164⟩,⟨Z1021,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1021,Z1021⟩,⟨(R (R Z1622 u87 87) u93 93),Z6384,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2381 u78 78),Z7445,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u23 Z317 23),Z3873,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1152 23),(R (R Z5360 u60 60) u124 124),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1886,Z6803,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z7695,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,(R (R Z4640 u60 60) u124 124),Z499,Z499⟩,⟨(R u30 Z1319 30),Z5753,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2051,(R (R Z7062 u16 16) u80 80),Z2051,Z2051⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z774 u80 80),Z4896,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1439 u60 60),(R (R Z6040 u16 16) u80 80),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2229 107),(R (R Z7325 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3351,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z4965,Z926,Z926⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6140,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u107 Z2270 107),(R (R Z7355 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z190,Z3668,Z190,Z190⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5185 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1756,Z6556,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z7507,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z363,(R (R Z4112 u60 60) u124 124),Z363,Z363⟩,⟨Z1201,Z5441,Z1201,Z1201⟩,⟨Z1959,(R (R Z6918 u16 16) u80 80),Z1959,Z1959⟩,(R u113 Z2719 113)⟩,⟨⟨(R u107 Z554 107),(R Z4756 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1355 u94 94),(R (R Z5804 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2077,(R (R Z7177 u16 16) u80 80),Z2077,Z2077⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u87 87),Z5056,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u30 Z1545 30),(R (R Z6263 u16 16) u80 80),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u109 Z2317 109),(R (R Z7388 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨Z1107,Z5248,Z1107,Z1107⟩,⟨(R u107 Z1815 107),(R (R Z6732 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z7574,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z395,(R (R (R Z4180 u60 60) u78 78) u124 124),Z395,Z395⟩,⟨(R (R Z1249 u87 87) u120 120),Z5612,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1985,Z6938,Z1985,Z1985⟩,Z2780⟩,⟨⟨Z607,(R (R Z4796 u60 60) u124 124),Z607,Z607⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7240,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1002,(R Z5095 u78 78),Z1002,Z1002⟩,⟨(R u29 Z1588 29),Z6312,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2334 45),Z7420,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3826,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,Z5306,Z1134,Z1134⟩,⟨Z1864,Z6783,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z7647,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,(R (R Z4458 u60 60) u124 124),Z459,Z459⟩,⟨Z1307,(R (R Z5669 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2028,Z6975,Z2028,Z2028⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u30 Z688 30),Z4869,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1413,(R (R Z5968 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u43 Z2212 43),(R (R Z7307 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨Z174,Z3602,Z174,Z174⟩,⟨Z1026,(R Z5156 u78 78),Z1026,Z1026⟩,⟨(R (R Z1650 u16 16) u64 64),Z6420,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7463,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨(R u23 Z1156 23),(R (R Z5394 u60 60) u124 124),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1890,Z6824,Z1890,Z1890⟩,⟨(R Z2652 u60 60),Z7745,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4686,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,Z5760,Z1323,Z1323⟩,⟨(R u56 Z2055 56),Z7069,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4903,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1444,Z6054,Z1444,Z1444⟩,⟨(R u107 Z2234 107),(R (R Z7329 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3306 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1453,Z6084,Z1453,Z1453⟩,⟨(R u107 Z2239 107),(R (R Z7337 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z179,Z3618,Z179,Z179⟩,⟨Z1033,(R Z5165 u78 78),Z1033,Z1033⟩,⟨(R (R Z1672 u80 80) u94 94),Z6456,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2435,Z7475,Z2435,Z2435⟩⟩,⟨⟨(R Z347 u87 87),Z3885,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1161 23),(R (R Z5409 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1924 109),Z6858,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u120 120),Z7805,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z512,(R (R Z4724 u60 60) u124 124),Z512,Z512⟩,⟨Z1335,(R (R Z5771 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2060,Z7087,Z2060,Z2060⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,Z5020,Z933,Z933⟩,⟨(R u30 (R u29 Z1522 29) 30),(R (R Z6170 u16 16) u80 80),(R u30 (R u29 Z1522 29) 30),(R u30 (R u29 Z1522 29) 30)⟩,⟨(R Z2294 u124 124),(R (R Z7372 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z5199,Z1096,Z1096⟩,⟨Z1773,Z6620,Z1773,Z1773⟩,⟨(R u113 Z2511 113),Z7541,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4138 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1209 23),Z5476,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1966,(R (R Z6924 u16 16) u80 80),Z1966,Z1966⟩,Z2734⟩,⟨⟨Z579,(R (R (R Z4765 u60 60) u78 78) u124 124),Z579,Z579⟩,⟨Z1361,(R (R Z5814 u60 60) u124 124),Z1361,Z1361⟩,⟨Z2086,(R (R Z7186 u16 16) u80 80),Z2086,Z2086⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z991,(R Z5068 u78 78),Z991,Z991⟩,⟨(R u29 Z1576 29),(R (R Z6276 u16 16) u80 80),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2323 109),Z7401,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z263,Z3761,Z263,Z263⟩,⟨(R u30 Z1112 30),Z5271,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z1830 107),(R (R Z6769 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),Z7592,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4262,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z5629 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1991,Z6949,Z1991,Z1991⟩,Z2785⟩,⟨⟨Z615,(R (R Z4810 u60 60) u124 124),Z615,Z615⟩,⟨Z1399,Z5855,Z1399,Z1399⟩,⟨Z2175,(R (R Z7294 u16 16) u80 80),Z2175,Z2175⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨Z139,Z3540,Z139,Z139⟩,⟨Z1007,(R Z5117 u78 78),Z1007,Z1007⟩,⟨Z1604,Z6344,Z1604,Z1604⟩,⟨(R u45 Z2339 45),Z7429,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3843,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1144,Z5342,Z1144,Z1144⟩,⟨Z1875,Z6794,Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z7668,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,Z4570,Z478,Z478⟩,⟨(R u30 Z1312 30),(R (R Z5695 u60 60) u124 124),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2041,Z6996,Z2041,Z2041⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z747 u16 16),Z4878,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1421,Z5992,Z1421,Z1421⟩,⟨(R u43 Z2221 43),(R (R Z7315 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R (R Z4934 u60 60) u124 124),Z905,Z905⟩,⟨(R Z1463 u124 124),(R (R Z6108 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u43 Z2243 43),(R (R Z7341 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z183,Z3633,Z183,Z183⟩,⟨Z1039,(R Z5173 u78 78),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6472,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7489,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),Z3992,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1165 23),(R (R Z5416 u60 60) u124 124),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u109 Z1936 109),Z6875,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),Z7818,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4748 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1342,(R (R Z5787 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2064,Z7129,Z2064,Z2064⟩,Z2956⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z5040,Z960,Z960⟩,⟨(R u30 (R u29 Z1526 29) 30),(R (R Z6240 u16 16) u80 80),(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u45 Z2309 45),(R (R Z7377 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1100 30),Z5209,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1779,Z6676,Z1779,Z1779⟩,⟨(R u113 Z2515 113),Z7554,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z382,(R Z4164 u78 78),Z382,Z382⟩,⟨(R u56 Z1216 56),(R (R Z5500 u60 60) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1973,(R (R Z6928 u16 16) u80 80),Z1973,Z1973⟩,Z2759⟩,⟨⟨(R Z590 u16 16),Z4774,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1381,(R (R Z5829 u60 60) u124 124),Z1381,Z1381⟩,⟨(R Z2096 u120 120),Z7194,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2999⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨Z995,(R Z5078 u78 78),Z995,Z995⟩,⟨(R u23 Z1581 23),(R (R Z6284 u16 16) u80 80),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2327 109),Z7408,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨Z1122,(R (R Z5282 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1850,(R (R Z6774 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z7619,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z429,(R (R Z4302 u60 60) u124 124),Z429,Z429⟩,⟨Z1290,(R (R Z5640 u60 60) u124 124),Z1290,Z1290⟩,⟨Z1995,Z6961,Z1995,Z1995⟩,(R u56 (R u23 Z2796 23) 56)⟩,⟨⟨(R u45 Z622 45),(R (R Z4846 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1404,Z5862,Z1404,Z1404⟩,⟨Z2201,(R (R Z7299 u16 16) u80 80),Z2201,Z2201⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z160,Z3575,Z160,Z160⟩,⟨Z1018,(R Z5130 u78 78),Z1018,Z1018⟩,⟨(R (R Z1619 u87 87) u93 93),Z6364,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2360 109),Z7434,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨(R u23 Z1149 23),Z5354,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1882,Z6800,Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z7678,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,(R (R Z4580 u60 60) u124 124),Z488,Z488⟩,⟨Z1316,(R (R Z5705 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2047,(R (R Z7055 u16 16) u80 80),Z2047,Z2047⟩,(R u56 Z2850 56)⟩,⟨⟨Z764,Z4888,Z764,Z764⟩,⟨Z1430,Z6016,Z1430,Z1430⟩,⟨(R u107 Z2226 107),(R (R Z7321 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R (R Z4949 u60 60) u124 124),Z921,Z921⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6124,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u43 Z2249 43),(R (R Z7349 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z187,Z3652,Z187,Z187⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z5181 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1742,Z6540,Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z7502,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z356,(R (R Z4040 u60 60) u124 124),Z356,Z356⟩,⟨(R u23 Z1170 23),Z5436,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1953,Z6904,Z1953,Z1953⟩,(R u113 Z2713 113)⟩,⟨⟨(R u107 Z547 107),(R Z4752 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1349,Z5794,Z1349,Z1349⟩,⟨(R u56 Z2068 56),(R (R Z7174 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2978⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R Z5048 u60 60) u124 124),Z982,Z982⟩,⟨(R u30 Z1536 30),(R (R Z6256 u16 16) u80 80),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2313 109),(R (R Z7383 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1104 30),Z5237,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1784,Z6717,Z1784,Z1784⟩,⟨(R u113 Z2519 113),Z7571,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z389,(R (R (R Z4177 u60 60) u78 78) u124 124),Z389,Z389⟩,⟨Z1239,Z5593,Z1239,Z1239⟩,⟨Z1981,Z6933,Z1981,Z1981⟩,Z2777⟩,⟨⟨Z599,Z4787,Z599,Z599⟩,⟨Z1386,(R (R Z5840 u60 60) u124 124),Z1386,Z1386⟩,⟨(R Z2101 u120 120),Z7234,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R Z5087 u78 78),Z999,Z999⟩,⟨(R u29 Z1585 29),Z6302,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2331 45),Z7417,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨Z1859,Z6779,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z7635,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4360 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,Z5645,Z1304,Z1304⟩,⟨Z2020,Z6967,Z2020,Z2020⟩,Z2830⟩,⟨⟨(R u109 Z659 109),Z4863,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1410,Z5956,Z1410,Z1410⟩,⟨Z2205,(R (R Z7303 u16 16) u80 80),Z2205,Z2205⟩,Z3158⟩⟩,⟨⟨⟨Z165,Z3582,Z165,Z165⟩,⟨Z1022,(R Z5136 u78 78),Z1022,Z1022⟩,⟨(R Z1623 u87 87),Z6392,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7448,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3874,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1153 23),Z5362,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1887,Z6808,Z1887,Z1887⟩,⟨Z2626,Z7708,Z2626,Z2626⟩⟩,⟨⟨Z500,Z4645,Z500,Z500⟩,⟨(R u30 Z1320 30),Z5754,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u56 Z2052 56),(R (R Z7063 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z775 u80 80),Z4897,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1440,Z6044,Z1440,Z1440⟩,⟨(R u107 Z2230 107),(R (R Z7326 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R (R Z4988 u60 60) u124 124),Z927,Z927⟩,⟨(R u30 (R u29 Z1474 29) 30),Z6152,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u107 Z2272 107),(R (R Z7357 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z191,Z3671,Z191,Z191⟩,⟨(R Z1091 u87 87),(R (R (R Z5190 u60 60) u78 78) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,Z6560,Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z7514,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z365,Z4116,Z365,Z365⟩,⟨(R u23 Z1204 23),Z5442,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1962,(R (R Z6919 u16 16) u80 80),Z1962,Z1962⟩,(R u113 Z2720 113)⟩,⟨⟨(R u107 Z556 107),(R Z4758 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1356 u94 94),Z5806,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2079,(R (R Z7178 u16 16) u80 80),Z2079,Z2079⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5061 u78 78),Z986,Z986⟩,⟨Z1572,(R (R Z6264 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R (R Z7389 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1108,Z5253,Z1108,Z1108⟩,⟨(R u107 Z1818 107),(R (R Z6764 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z7575,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z398,(R Z4186 u78 78),Z398,Z398⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5614 u60 60) u124 124),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1986,Z6941,Z1986,Z1986⟩,(R Z2781 u120 120)⟩,⟨⟨Z611,Z4798,Z611,Z611⟩,⟨Z1394,(R (R Z5850 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7246,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R Z5097 u78 78),Z1003,Z1003⟩,⟨(R u23 Z1589 23),Z6320,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2335 45),Z7423,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3829,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1137,(R (R Z5310 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1866,Z6785,Z1866,Z1866⟩,⟨Z2574,Z7649,Z2574,Z2574⟩⟩,⟨⟨Z471,(R (R Z4460 u60 60) u124 124),Z471,Z471⟩,⟨(R u30 Z1308 30),Z5671,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2029,Z6977,Z2029,Z2029⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u30 Z691 30),Z4871,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1415,Z5972,Z1415,Z1415⟩,⟨(R u43 Z2213 43),(R (R Z7308 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨Z175,Z3603,Z175,Z175⟩,⟨Z1027,(R Z5157 u78 78),Z1027,Z1027⟩,⟨Z1656,Z6428,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7464,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,⟨(R u23 Z1157 23),(R (R Z5400 u60 60) u124 124),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z1892 45),Z6829,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z7746,Z2664,Z2664⟩⟩,⟨⟨(R Z507 u78 78),Z4688,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1324 30),Z5761,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2056,Z7070,Z2056,Z2056⟩,(R u49 Z2902 49)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1445,Z6056,Z1445,Z1445⟩,⟨(R u107 Z2235 107),(R (R Z7330 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28753 ok28753)
