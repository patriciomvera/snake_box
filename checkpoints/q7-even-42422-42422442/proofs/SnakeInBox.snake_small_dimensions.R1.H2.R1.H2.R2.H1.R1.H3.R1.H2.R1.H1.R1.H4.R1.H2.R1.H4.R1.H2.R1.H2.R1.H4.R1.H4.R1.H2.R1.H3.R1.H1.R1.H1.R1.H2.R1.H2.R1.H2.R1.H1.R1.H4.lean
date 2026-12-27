import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927820693310242832) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 12214730806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 1098955282677432332) (lf 44535388872717) (lf 44535388872717)) (lf 16846332147)) (node (node (lf 84122371432581) (lf 954846689523630104) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611185293) (lf 918834387863830582) (lf 11611185293) (lf 11611185293)) (node (lf 101553901283135817486237712) (lf 1098976176351641650) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3490077)) (node (node (lf 44531361898505) (lf 12080021532) (lf 44531361898505) (lf 44531361898505)) (node (lf 104465887019174) (lf 116011094343692) (lf 104465887019174) (lf 104465887019174)) (node (lf 6241820701) (lf 103365233541158) (lf 6241820701) (lf 6241820701)) (lf 3424597)) (node (node (lf 10805780617) (lf 7527091324072197799966) (lf 10805780617) (lf 10805780617)) (node (lf 614467) (lf 738665109437841416) (lf 614467) (lf 614467)) (lf 16040911047) (lf 13087244316))) (node (node (node (lf 1204363) (lf 6715389541134645952528) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 112163608428616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 846766899428884494) (lf 121509793800333) (lf 121509793800333)) (lf 2056315)) (node (node (lf 5033517067) (lf 6715371531134182948888) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 954865383100809274) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711230546) (lf 936853186835775550) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3326247)) (node (node (lf 10805715085) (lf 918834384642424860) (lf 10805715085) (lf 10805715085)) (node (lf 11511056563710483300376) (lf 950357389050527782) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 942181) (lf 855787294702420010) (lf 942181) (lf 942181)) (lf 3211625)) (node (node (lf 1279072873654468620) (lf 86869740617758) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 7674647250169005228040) (lf 117111747289221) (lf 117111747289221)) (lf 15638241449) (lf 12080930868))) (node (node (node (lf 13221568645) (lf 7527091316375616405520) (lf 13221568645) (lf 13221568645)) (node (lf 15637749927) (lf 1015920) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 801730904363253796) (lf 131405666967751) (lf 131405666967751)) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 6863008534118911098904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133602945163411) (lf 113258019799104) (lf 133602945163411) (lf 133602945163411)) (node (lf 14094483606) (lf 8560036937906308562980) (lf 14094483606) (lf 14094483606)) (lf 3359035)) (node (node (lf 14295441541) (lf 109957605818396) (lf 14295441541) (lf 14295441541)) (node (lf 138001528610987) (lf 14161510456) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990851) (lf 107764756545592) (lf 1990851) (lf 1990851)) (lf 3195253)) (node (node (lf 855771900802187414) (lf 810740298346299432) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 44535120437257) (lf 9002947931467330224136) (lf 44535120437257) (lf 44535120437257)) (lf 15772246187) (lf 1335420))) (node (node (node (lf 11208351879) (lf 918813496337596432) (lf 11208351879) (lf 11208351879)) (node (lf 837764100167843978) (lf 98964368916532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412361) (lf 1044926383753330726) (lf 53331750412361) (lf 53331750412361)) (lf 3162383)) (node (node (lf 9961593089371192508422) (lf 954846691403137048) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702322573477) (lf 112157703012428) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 936838887815708708) (lf 2056413) (lf 2056413)) (lf 3293509)) (node (node (lf 10671546515) (lf 98966650126366) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 846753704886501384) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241477) (lf 1062963873886077008) (lf 15638241477) (lf 15638241477)) (lf 9664225296)) (node (node (lf 1466531) (lf 100067638165556) (lf 1466531) (lf 1466531)) (node (lf 1044949476249747652) (lf 7010501415318493364236) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1957999) (lf 10939760704)))) (node (node (node (node (lf 155655) (lf 86871082516496) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 112162668904506) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 1044938477039058956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007157)) (node (node (lf 92919001391241) (lf 86871619387416) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218125) (lf 100063075106870) (lf 15906218125) (lf 15906218125)) (node (lf 114912724066449) (lf 114359947362360) (lf 114912724066449) (lf 114912724066449)) (lf 3490079)) (node (node (lf 1225023080250834952) (lf 13422362652) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 855784546461073558) (lf 950352989393338382) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 855787294433984550) (lf 14832804045) (lf 14832804045)) (lf 3490139)) (node (node (lf 1946378251) (lf 7379535385880762466334) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 8560027915313891016712) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 819744752982736926))) (node (node (node (lf 1597587) (lf 9664200720) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 8707628892800135020558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056379)) (node (node (lf 13624254603) (lf 100065759117336) (lf 13624254603) (lf 13624254603)) (node (lf 92484965266054652776169490) (lf 102262903799866) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482325) (lf 1062957274937262148) (lf 16443482325) (lf 16443482325)) (lf 3260715)) (node (node (lf 14027071633) (lf 102258876825628) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 116011094589482) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 1062952877561839658) (lf 1892581) (lf 1892581)) (lf 3178861)) (node (node (lf 10551960965571011592206) (lf 918821192918990878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 1044909887320424456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449976939) (lf 13087752250))) (node (node (node (lf 1351813) (lf 7379535378184181071888) (lf 1351813) (lf 1351813)) (node (lf 128104447385737) (lf 819754094670823476) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813078204559) (lf 882795697656070180) (lf 113813078204559) (lf 113813078204559)) (lf 3326211)) (node (node (lf 112709673787525) (lf 819738703387082776) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 8322285632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 846770199440212004) (lf 6510288969) (lf 6510288969)) (lf 3350935)) (node (node (lf 116558434287748) (lf 954876376337989660) (lf 116558434287748) (lf 116558434287748)) (node (lf 9224227824150620029098) (lf 116011228954686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 134153036005432) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 88521357598865) (lf 819747497601056808) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527523827993837576) (lf 747685508469276684) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 68727060930637) (lf 107214598307894))) (node (node (node (lf 7305658333200028598407) (lf 79172354179088) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 837769592691966006) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 93469226237994) (lf 62127843434513) (lf 62127843434513)) (lf 3326223)) (node (node (lf 113809185431687) (lf 83571206127640) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443220149) (lf 113257214640206) (lf 16443220149) (lf 16443220149)) (node (lf 1728667) (lf 855787294299766820) (lf 1728667) (lf 1728667)) (lf 3293515)) (node (node (lf 12282159239) (lf 109961766567966) (lf 12282159239) (lf 12282159239)) (node (lf 1432179320012849182) (lf 738678308946083848) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15906676901) (lf 1071984267280367720) (lf 15906676901) (lf 15906676901)) (lf 878288798956634136)) (node (node (lf 88255274414894044227608610) (lf 112162266251316) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1044949476249731208) (lf 7674593209172499939340) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040911055) (lf 116561319788628)))) (node (node (node (node (lf 1138821) (lf 7379409277394614468624) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 12483264570) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 738678309348737038) (lf 130305886871749) (lf 130305886871749)) (lf 16443662549)) (node (node (lf 6198790635083801870468) (lf 711652308303462424) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709974640019669132) (lf 900822186498523194) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 104466222415934) (lf 114912656949392) (lf 114912656949392)) (lf 3227941)) (node (node (lf 88520417992841) (lf 786460) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737953558569) (lf 116011631378500) (lf 35737953558569) (lf 35737953558569)) (node (lf 778271) (lf 1062952877293404198) (lf 778271) (lf 778271)) (lf 3440993)) (node (node (lf 10671579275) (lf 837756399626174494) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 7674593206973476683784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282160193960349040680) (lf 107212987695134))) (node (node (node (lf 2483101701) (lf 9664462864) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 116562057658446) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 936826793187803150) (lf 1695823) (lf 1695823)) (lf 1711436586065756252)) (node (node (lf 11476885643) (lf 112160387203096) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 109958679560256) (lf 102816619602099) (lf 102816619602099)) (node (lf 729159) (lf 1098992669026058320) (lf 729159) (lf 729159)) (lf 3162419)) (node (node (lf 1269907) (lf 112155286831132) (lf 1269907) (lf 1269907)) (node (lf 105016045559979) (lf 1044951123436044330) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876131) (lf 855787295239290930) (lf 1876131) (lf 1876131)) (lf 3285391)) (node (node (lf 88521357615255) (lf 86868935573534) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503794375) (lf 936852085713534984) (lf 15503794375) (lf 15503794375)) (lf 16040960235) (lf 13691543628))) (node (node (node (lf 1006706695) (lf 927820693310537744) (lf 1006706695) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 837768495059386420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 936862535504150670) (lf 1071946882005975076) (lf 936862535504150670) (lf 936862535504150670)) (lf 3211529)) (node (node (lf 918813498284261508) (lf 837753101091291160) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579237) (lf 918844282663174216) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007709) (lf 846774597486788644) (lf 1007709) (lf 1007709)) (lf 3473729)) (node (node (lf 1237015) (lf 7516979228) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 129756533588076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 1062953978281427006) (lf 7852630117) (lf 7852630117)) (lf 3441021)) (node (node (lf 10805772432) (lf 92367298756648) (lf 10805772432) (lf 10805772432)) (node (lf 110514274869385) (lf 855771899526365196) (lf 110514274869385) (lf 110514274869385)) (lf 110016382146554406048989228) (lf 107214866972730))) (node (node (node (lf 40134926082057) (lf 774702701744455704) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 927841584031465526) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 936842191719497770) (lf 62128917192781) (lf 62128917192781)) (lf 3522833)) (node (node (lf 711647915559436422) (lf 918821190502694940) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930803) (lf 116556554960980) (lf 34638441930803) (lf 34638441930803)) (node (lf 1126020867216195738) (lf 1062952877159186468) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3359055)) (node (node (lf 1261038683667218440) (lf 10604118046) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819292319) (lf 103364831543304) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041038983332) (lf 8781713156148537688168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 92369915805724)) (node (node (lf 99517413531813) (lf 12080611380) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772262603) (lf 7010528436916257636364) (lf 15772262603) (lf 15772262603)) (lf 62129856913489) (lf 83572547584016)))) (node (node (node (node (lf 1138823) (lf 711647914283483152) (lf 1138823) (lf 1138823)) (node (lf 819747502366670982) (lf 14227767360) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724033677) (lf 103364831592462) (lf 114912724033677) (lf 114912724033677)) (lf 16443416757)) (node (node (lf 1138699) (lf 7822131139562495524888) (lf 1138699) (lf 1138699)) (node (lf 11544101008) (lf 918836586887086138) (lf 11544101008) (lf 11544101008)) (node (lf 1990867) (lf 129754989854828) (lf 1990867) (lf 1990867)) (lf 3162407)) (node (node (lf 114909770817679) (lf 837768490630152220) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737953542169) (lf 950357388916310052) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348688) (lf 9002812842170206535722) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539297)) (node (node (lf 837756402512576650) (lf 927828389891932190) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 7674611221371986198536) (lf 112713432342661) (lf 112713432342661)) (lf 13282160193960214593576) (lf 107213658521640))) (node (node (node (lf 4630814725) (lf 6862999522521609830416) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 14227996756) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 1062952875682791438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056383)) (node (node (lf 24740957921293) (lf 10201464856) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213615283) (lf 112157702848576) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038938879508502) (lf 6567788577942053109796) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3424565)) (node (node (lf 12147957907) (lf 8322023452) (lf 12147957907) (lf 12147957907)) (node (lf 103916399648923) (lf 116010422566962) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 9002947954557074407474) (lf 1892515) (lf 1892515)) (lf 3457393)) (node (node (lf 105014166282383) (lf 11274813480) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503777927) (lf 7674728314962298044424) (lf 15503777927) (lf 15503777927)) (lf 16846282987) (lf 14228676692))) (node (node (node (lf 10134560903) (lf 7527172381168909221904) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 954862084565925940) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 91270202982438) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 918828891648401540) (lf 918817893310365720) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1387172460461703204) (lf 109958679756872) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1007643) (lf 8707664933691781955620) (lf 1007643) (lf 1007643)) (lf 3178821)) (node (node (lf 10268893331) (lf 6715371534432717832222) (lf 10268893331) (lf 10268893331)) (node (lf 12685099180) (lf 1062965523690389572) (lf 12685099180) (lf 12685099180)) (node (lf 7852564517) (lf 1044942878306795588) (lf 7852564517) (lf 7852564517)) (lf 3383707)) (node (node (lf 417827) (lf 11543642156) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 1062937482385784844) (lf 128107132035269) (lf 128107132035269)) (lf 130307833233612) (lf 116559171977280))) (node (node (node (lf 79791760605869319544422404) (lf 837753097467166744) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992683) (lf 7527172402059630149686) (lf 12684992683) (lf 12684992683)) (node (lf 53331750363153) (lf 97867272749106) (lf 53331750363153) (lf 53331750363153)) (lf 3375389)) (node (node (lf 927828394254614662) (lf 11274616860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 65425170178103) (lf 116011094310920) (lf 65425170178103) (lf 65425170178103)) (node (lf 8389402717) (lf 9002947946860493013028) (lf 8389402717) (lf 8389402717)) (lf 3539279)) (node (node (lf 1261056277933662216) (lf 810734800788160542) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 175926223028280) (lf 1062937482117349384) (lf 175926223028280) (lf 175926223028280)) (lf 7449927719) (lf 107214597963804)) (node (node (lf 125906229469349) (lf 112162400469046) (lf 125906229469349) (lf 125906229469349)) (node (lf 8634004080183119200394) (lf 801717703244398604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1657386792662171728) (lf 684626315713904656))))) (node (node (node (node (node (lf 90117) (lf 79171279880208) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 12214829110) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 855787292689154060) (lf 59928820162573) (lf 59928820162573)) (lf 16443662515)) (node (node (lf 92918464454789) (lf 83569326391320) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906218149) (lf 927841585239539766) (lf 15906218149) (lf 15906218149)) (node (lf 114912858317001) (lf 12617777208) (lf 114912858317001) (lf 114912858317001)) (lf 3522845)) (node (node (lf 44531361882121) (lf 12214255644) (lf 44531361882121) (lf 44531361882121)) (node (lf 104465887019158) (lf 950367282910494732) (lf 104465887019158) (lf 104465887019158)) (node (lf 8389369933) (lf 936839987327336486) (lf 8389369933) (lf 8389369933)) (lf 3359063)) (node (node (lf 87971199107208) (lf 819742000042917918) (lf 87971199107208) (lf 87971199107208)) (node (lf 1614019) (lf 846766899026231304) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 756694358199435294))) (node (node (node (lf 1335435) (lf 98965710602256) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 846767998940528654) (lf 130305886822541) (lf 130305886822541)) (lf 8389615675)) (node (node (lf 9597722763) (lf 756688304577249304) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 954865383906115642) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262509879364) (lf 1062953976402378814) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3162411)) (node (node (lf 14026940557) (lf 927841584031383580) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 116011094556710) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 882808892466692138) (lf 876647) (lf 876647)) (lf 3228009)) (node (node (lf 1279072873654468620) (lf 7527172388865490616350) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 7822338331541218279556) (lf 9002812823478508863496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638012073) (lf 13087703092))) (node (node (node (lf 1155205) (lf 819734303461523472) (lf 1155205) (lf 1155205)) (node (lf 128104447402121) (lf 6863008549512073887796) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858267791) (lf 90170691354660) (lf 114912858267791) (lf 114912858267791)) (lf 3227907)) (node (node (lf 81000834017453136196747268) (lf 819738699360550936) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 133603213598867) (lf 116554675683392) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288981) (lf 8781397866791225835556) (lf 6510288981) (lf 6510288981)) (lf 3391803)) (node (node (lf 14295670937) (lf 927853678659469340) (lf 14295670937) (lf 14295670937)) (node (lf 102816351084699) (lf 129756532932664) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 114361826410552) (lf 1990819) (lf 1990819)) (lf 3277173)) (node (node (lf 855771900802187406) (lf 810740299420041256) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 57729259970569) (lf 846754804666581004) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610) (lf 1597564))) (node (node (node (lf 13355835527) (lf 927820694518611984) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204834) (lf 837769590544482358) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62127843434569) (lf 1062940782262845478) (lf 62127843434569) (lf 62127843434569)) (lf 3211535)) (node (node (lf 87420906365067) (lf 954846692208443416) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154611) (lf 112158508318796) (lf 16443154611) (lf 16443154611)) (node (lf 1810587) (lf 1044925280483213348) (lf 1810587) (lf 1810587)) (lf 3342661)) (node (node (lf 12282159251) (lf 100066161770526) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 7231754255613330292744) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241445) (lf 1071971073140834384) (lf 15638241445) (lf 15638241445)) (lf 13087408144)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 7231862344203410636812) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856897103) (lf 13087244352)))) (node (node (node (node (lf 155659) (lf 6641539514444890226704) (lf 155659) (lf 155659)) (node (lf 10846928731713944436742) (lf 116560715481146) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082885) (lf 1062952875548573708) (lf 114912724082885) (lf 114912724082885)) (lf 68727329169461)) (node (node (lf 110511187435657) (lf 6641539518842936737816) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 100063880413238) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791199944) (lf 127554087092280) (lf 114912791199944) (lf 114912791199944)) (lf 3522847)) (node (node (lf 79724190736521) (lf 13690830876) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 116009483894820) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832795852) (lf 882808892198256678) (lf 14832795852) (lf 14832795852)) (lf 3318163)) (node (node (lf 3959660571) (lf 7527109338470707314718) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 8781388844198808289288) (lf 46734412161093) (lf 46734412161093)) (lf 62129454227529) (lf 878301993499017246))) (node (node (node (lf 7158066364012550996100) (lf 109960827043856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 13690994764) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 8781415869095107444750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846315707)) (node (node (lf 10403045515) (lf 102264782405656) (lf 10403045515) (lf 10403045515)) (node (lf 92487031319406406334308386) (lf 927851479636181056) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443416773) (lf 1098986071956291652) (lf 16443416773) (lf 16443416773)) (lf 3309867)) (node (node (lf 7674566190327676371080) (lf 900822184887795740) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751532957909018) (lf 950363986388828202) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 1071960076816597034) (lf 1925349) (lf 1925349)) (lf 3195245)) (node (node (lf 10551960982613777399830) (lf 954849988864278558) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 1071931485487300616) (lf 1630279) (lf 1630279)) (lf 7315742763) (lf 1335360))) (node (node (node (lf 1613957) (lf 837748703044780048) (lf 1613957) (lf 1613957)) (node (lf 15637749897) (lf 7527109350565335220276) (lf 15637749897) (lf 15637749897)) (node (lf 131405532717199) (lf 936838893184614436) (lf 131405532717199) (lf 131405532717199)) (lf 3350935)) (node (node (lf 112711552868493) (lf 7527109335172172431384) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061900174174208146) (lf 8322416704) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288921) (lf 7010528450110397169700) (lf 6510288921) (lf 6510288921)) (lf 3375425)) (node (node (lf 116560313385106) (lf 113256140750876) (lf 116560313385106) (lf 116560313385106)) (node (lf 9224227824150620029082) (lf 116011631607876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1044949469739221048) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 88521290481808) (lf 837761893963087912) (lf 88521290481808) (lf 88521290481808)) (node (lf 99135754527527676485877768) (lf 765699906978791436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727060930605) (lf 102265520652346))) (node (node (node (lf 1122313) (lf 79173159485456) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 837769594571014198) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 103365502828586) (lf 53331750395977) (lf 53331750395977)) (lf 3375377)) (node (node (lf 113810124972175) (lf 10603446300) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154597) (lf 113258019946574) (lf 16443154597) (lf 16443154597)) (node (lf 2056395) (lf 882808892064038948) (lf 2056395) (lf 2056395)) (lf 3391821)) (node (node (lf 6715326495144419672198) (lf 112160789856286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309471) (lf 747685508200841224) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547845) (lf 1071986466303623276) (lf 16443547845) (lf 16443547845)) (lf 13087473688)) (node (node (lf 88255274378863047984037892) (lf 116560312827956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 8707610877302113878028) (lf 5302231115) (lf 5302231115)) (lf 131407344877774) (lf 13087244384)))) (node (node (node (node (lf 1204357) (lf 7526983229984559317008) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 13422362688) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713566560397) (lf 747685508603494414) (lf 112713566560397) (lf 112713566560397)) (lf 16443662517)) (node (node (lf 7379382255801213173892) (lf 7379409281792660979736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611218065) (lf 900822187572265018) (lf 11611218065) (lf 11611218065)) (node (lf 696403) (lf 107764757299268) (lf 696403) (lf 696403)) (lf 3260709)) (node (node (lf 9731956873) (lf 917532) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 116012436684880) (lf 35737953558553) (lf 35737953558553)) (node (lf 12986944728738600517712) (lf 8707800042780114944038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473761)) (node (node (lf 12550660251) (lf 837756400431480862) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 8560036922513145774088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 108807456308923179341512744) (lf 107212987924510))) (node (node (node (lf 4630585349) (lf 9664593936) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 13825212494) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 882808890587643918) (lf 61028331806735) (lf 61028331806735)) (lf 1711436586065690716)) (node (node (lf 13624500363) (lf 113259898847256) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 109959484866624) (lf 100617462112403) (lf 100617462112403)) (node (lf 974937) (lf 1062977066146562152) (lf 974937) (lf 974937)) (lf 3195187)) (node (node (lf 1466515) (lf 116553870213148) (lf 1466515) (lf 1466515)) (node (lf 105016045559963) (lf 1062965521945559082) (lf 105016045559963) (lf 105016045559963)) (node (lf 1925351) (lf 936852088532107314) (lf 1925351) (lf 1925351)) (lf 3342703)) (node (node (lf 88521357615247) (lf 86869740879902) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512007) (lf 1044938476770623496) (lf 13490512007) (lf 13490512007)) (lf 16846266603) (lf 13691805772))) (node (node (node (lf 2617319431) (lf 79171280175120) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 900818887963639860) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1071971074416656526) (lf 1098968479770247204) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 837753101896597528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864371) (lf 7822347338732888768584) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 7231925407792333471780) (lf 761883) (lf 761883)) (lf 3506497)) (node (node (lf 2080579607) (lf 8322285596) (lf 2080579607) (lf 2080579607)) (node (lf 103916399665325) (lf 130856045215854) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315693637) (lf 1071961177536184382) (lf 7315693637) (lf 7315693637)) (lf 3473789)) (node (node (lf 303139) (lf 11543248940) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 882793497290637324) (lf 128107132035271) (lf 128107132035271)) (lf 110016824868412175078228012) (lf 109962102112320))) (node (node (node (lf 79790579942186610048679940) (lf 10200776728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351139264859291684) (lf 954863182198341686) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 53331750395921) (lf 1044928582776586282) (lf 53331750395921) (lf 53331750395921)) (lf 3375385)) (node (node (lf 927820697673220230) (lf 86867861291036) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772796967) (lf 8322416736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1071960076413943844) (lf 1810525) (lf 1810525)) (lf 3408207)) (node (node (lf 1261056275853262856) (lf 10604216350) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015844192414) (lf 882793497022201864) (lf 105015844192414) (lf 105015844192414)) (lf 1892455) (lf 1335324)) (node (node (lf 95119098552453) (lf 102266795671606) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980235) (lf 8560054939110678544396) (lf 13758980235) (lf 13758980235)) (lf 62129722695761) (lf 6641512492847125954576)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999074) (lf 786496) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306960662733) (lf 882793497424855054) (lf 130306960662733) (lf 130306960662733)) (lf 1103514964915290292)) (node (node (lf 1006739467) (lf 711652311524687896) (lf 1006739467) (lf 1006739467)) (node (lf 1409168) (lf 927843784262795322) (lf 1409168) (lf 1409168)) (node (lf 1728659) (lf 130854501482606) (lf 1728659) (lf 1728659)) (lf 3211559)) (node (node (lf 14026940559) (lf 98960341893148) (lf 14026940559) (lf 14026940559)) (node (lf 31339638497305) (lf 116009483042852) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457315920) (lf 936842186350592042) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195235)) (node (node (lf 156132597514252) (lf 954849988058808350) (lf 156132597514252) (lf 156132597514252)) (node (lf 125908377215173) (lf 8560054936911655288840) (lf 125908377215173) (lf 125908377215173)) (lf 15638257865) (lf 954855490918711336))) (node (node (node (lf 9463472261) (lf 810727102059282448) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 14228095060) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 8560172033800502018062) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1958079)) (node (node (lf 42333143965709) (lf 10201563160) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602810945683) (lf 112158508154944) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728711) (lf 747687701855387684) (lf 1728711) (lf 1728711)) (lf 3359031)) (node (node (lf 14295441555) (lf 918844280247222300) (lf 14295441555) (lf 14295441555)) (node (lf 138001394393267) (lf 116011094655026) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 9003074055346641010738) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 87421577519247) (lf 112161460944936) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486430125394151096454) (lf 8560172030501967134728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943819) (lf 1335392))) (node (node (node (lf 11208302727) (lf 900799096754339856) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 954862085371232308) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412365) (lf 103365234393126) (lf 53331750412365) (lf 53331750412365)) (lf 3195149)) (node (node (lf 1171471) (lf 918817894384107544) (lf 1171471) (lf 1171471)) (node (lf 12685058227) (lf 109959485063240) (lf 12685058227) (lf 12685058227)) (node (lf 104576584825608356753915930) (lf 8781451909986754379812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195205)) (node (node (lf 10671562903) (lf 7527028273677414498334) (lf 10671562903) (lf 10671562903)) (node (lf 103916332548268) (lf 1062965524495695952) (lf 103916332548268) (lf 103916332548268)) (node (lf 6778560549) (lf 1062957276816310340) (lf 6778560549) (lf 6778560549)) (lf 878285499884830736)) (node (node (lf 1351843) (lf 11543740460) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 6567779557548658819084) (lf 114912455598217) (lf 114912455598217)) (lf 130307833233580) (lf 10939531328))) (node (node (node (lf 84122371432583) (lf 83567178907672) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234445) (lf 900819987475267638) (lf 11611234445) (lf 11611234445)) (node (lf 62127843385361) (lf 103366039699506) (lf 62127843385361) (lf 62127843385361)) (lf 3391773)) (node (node (lf 1187857) (lf 918826688060915740) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 950373879711924232) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321693) (lf 9003074047650059616292) (lf 6510321693) (lf 6510321693)) (lf 3211601)) (node (node (lf 10805780631) (lf 810734801861902366) (lf 10805780631) (lf 10805780631)) (node (lf 21475369022) (lf 1098966279136378888) (lf 21475369022) (lf 21475369022)) (lf 16040927463) (lf 10939269148)) (node (node (lf 99517413499013) (lf 113261912113206) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 9002812825677532119052) (lf 1679437) (lf 1679437)) (lf 1657386792662138960) (lf 9663905808))))) (node (node (node (node (node (lf 155653) (lf 79173158928400) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 12482773050) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 882808890453426188) (lf 59928551661581) (lf 59928551661581)) (lf 16846315699)) (node (node (lf 110510650499205) (lf 83570400133144) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992653) (lf 954863183003811894) (lf 12684992653) (lf 12684992653)) (node (lf 114912858316945) (lf 104464342564920) (lf 114912858316945) (lf 114912858316945)) (lf 3359007)) (node (node (lf 1225023080250851340) (lf 12482723868) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 100617260679318) (lf 950373879980359692) (lf 100617260679318) (lf 100617260679318)) (node (lf 6241755165) (lf 1044926379994841126) (lf 6241755165) (lf 6241755165)) (lf 3424599)) (node (node (lf 1269787) (lf 819742001921966110) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 7231862342004387381256) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 10940039198))) (node (node (node (lf 1597579) (lf 100065222246416) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 13422559304) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 846770197963816974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056435)) (node (node (lf 10403029131) (lf 94568200896536) (lf 10403029131) (lf 10403029131)) (node (lf 30240126951443) (lf 102262098362426) (lf 30240126951443) (lf 30240126951443)) (node (lf 134705007206597) (lf 936856485370658884) (lf 134705007206597) (lf 134705007206597)) (lf 3195179)) (node (node (lf 10805715081) (lf 100062001020956) (lf 10805715081) (lf 10805715081)) (node (lf 34638576115755) (lf 950357389318963242) (lf 34638576115755) (lf 34638576115755)) (node (lf 942183) (lf 936852087995236394) (lf 942183) (lf 942183)) (lf 3309929)) (node (node (lf 156136825397260) (lf 900806794409476126) (lf 156136825397260) (lf 156136825397260)) (node (lf 8412634141899923931268) (lf 103363220275208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1049465172316979368) (lf 12215148598))) (node (node (node (lf 11074117765) (lf 819734305340571664) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 7379517383576880857140) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967695) (lf 103365100175396) (lf 131405666967695) (lf 131405666967695)) (lf 3252619)) (node (node (lf 112709673787531) (lf 7379517368183718068248) (lf 112709673787531) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 116556554731584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973385289) (lf 6567806592340562624548) (lf 5973385289) (lf 5973385289)) (lf 3506491)) (node (node (lf 14295670917) (lf 112156629106716) (lf 14295670917) (lf 14295670917)) (node (lf 138001260109995) (lf 134154579509304) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 127555966140472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 855771900802154638) (lf 819747495453573160) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 57729796874249) (lf 8707502790911056789516) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 98966986031156))) (node (node (node (lf 11208417415) (lf 927820695592353808) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 7379535399074901999670) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 1098969579281874982) (lf 62128917192783) (lf 62128917192783)) (lf 3244303)) (node (node (lf 113809185431691) (lf 83570400690200) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058213) (lf 112158508449868) (lf 12685058213) (lf 12685058213)) (node (lf 1728715) (lf 1062939679261130788) (lf 1728715) (lf 1728715)) (lf 3424585)) (node (node (lf 10671546503) (lf 102265185058846) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 7674476113383164837896) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443613413) (lf 1098992670905106512) (lf 16443613413) (lf 16443613413)) (lf 89619861864464)) (node (node (lf 24741763391493) (lf 12080119860) (lf 24741763391493) (lf 24741763391493)) (node (lf 1044945627757707400) (lf 9002749775282748817420) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13503521126143666995278) (lf 109964250021960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715326490739862650896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192706764834) (lf 12483035194) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130306155323595) (lf 1071960074803331084) (lf 130306155323595) (lf 130306155323595)) (lf 13724936101522781798452)) (node (node (lf 110512261177481) (lf 6715326495137909162008) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884133) (lf 102261024358458) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912791199888) (lf 129753110380600) (lf 114912791199888) (lf 114912791199888)) (lf 3178789)) (node (node (lf 9731956877) (lf 13825064988) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 116009886548010) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 936852087726800934) (lf 794719) (lf 794719)) (lf 3375457)) (node (node (lf 3959676955) (lf 7822257243650597011486) (lf 3959676955) (lf 3959676955)) (node (lf 97926090784102505085681668) (lf 747672308692598792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129453998121) (lf 900809546275553310))) (node (node (node (lf 1089541) (lf 112159850332176) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 13691125836) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 9002812826777043746830) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846250171)) (node (node (lf 11476787339) (lf 10201071640) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 954873077803057216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653364932) (lf 1044949473497514064) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326251)) (node (node (lf 1204243) (lf 102261024309276) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 950367284923760682) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 8707718980185845383210) (lf 1990885) (lf 1990885)) (lf 3244397)) (node (node (lf 10551960982613777399822) (lf 954849989938020382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 855787292420718600) (lf 5302198343) (lf 5302198343)) (lf 7449960523) (lf 1597504))) (node (node (node (lf 13221798021) (lf 900799095143661584) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 837768493180338228) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532684431) (lf 1044925284241702948) (lf 131405532684431) (lf 131405532684431)) (lf 3514795)) (node (node (lf 112711552835717) (lf 7822257240352062128152) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929061901273685835922) (lf 7600977402648716738632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973286937) (lf 9002776810074652622884) (lf 5973286937) (lf 5973286937)) (lf 3408193)) (node (node (lf 116560313335940) (lf 116555749425180) (lf 116560313335940) (lf 116560313335940)) (node (lf 9224227824150619963546) (lf 116012436914256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 1062963868517138488) (lf 7047258181) (lf 7047258181)) (lf 3391869)) (node (node (lf 10805821592) (lf 918826688061112360) (lf 10805821592) (lf 10805821592)) (node (lf 114912455614661) (lf 87970325921804) (lf 114912455614661) (lf 114912455614661)) (lf 62129722466349) (lf 954865386523361338))) (node (node (node (lf 22541666230281) (lf 79173159616528) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 900819985864589366) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418185) (lf 855777398426681386) (lf 62127843418185) (lf 62127843418185)) (lf 3408145)) (node (node (lf 113810124955787) (lf 810734797835190300) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098981675319574692) (lf 116555749523540) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 936852087592583204) (lf 1663131) (lf 1663131)) (lf 3457357)) (node (node (lf 1253401) (lf 116558836432926) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 765699906710355976) (lf 12819325111) (lf 12819325111)) (node (lf 16443547813) (lf 1099008064067895404) (lf 16443547813) (lf 16443547813)) (lf 107212585041944)) (node (node (lf 88255274414891845003001860) (lf 12080382004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291179273090748661770) (lf 765688906225369100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856946281) (lf 684626310076760080)))) (node (node (node (node (lf 1335429) (lf 7600770206279531741200) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 13690830912) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301381) (lf 765699907113009166) (lf 121510062301381) (lf 121510062301381)) (lf 16443547861)) (node (node (lf 7379454313395251101828) (lf 7526983234382605828120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11544101008) (lf 900822188377571386) (lf 11544101008) (lf 11544101008)) (node (lf 1745107) (lf 114361827065936) (lf 1745107) (lf 1745107)) (lf 3309861)) (node (node (lf 114908697059465) (lf 1015836) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772715033) (lf 129756533358700) (lf 31339772715033) (lf 31339772715033)) (node (lf 12986944728738600517712) (lf 8707908129171172032550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490145)) (node (node (lf 12550627475) (lf 900806791725056030) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 8781397851398063046664) (lf 117111747322053) (lf 117111747322053)) (lf 13282128667113555558440) (lf 13087604776))) (node (node (node (lf 2483134469) (lf 9664692240) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 13825441870) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 936852086116188174) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1711436585663037532)) (node (node (lf 7453250302387237781643) (lf 116558433779736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 927853678659469376) (lf 133602945179827) (lf 133602945179827)) (node (lf 729111) (lf 1099005863165591656) (lf 729111) (lf 729111)) (lf 3227955)) (node (node (lf 12013723795) (lf 6442975260) (lf 12013723795) (lf 12013723795)) (node (lf 138001528627387) (lf 1071972721200316458) (lf 138001528627387) (lf 138001528627387)) (node (lf 1990887) (lf 1062952878098710578) (lf 1990887) (lf 1990887)) (lf 3375473)) (node (node (lf 105014166282395) (lf 86869741010974) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503843527) (lf 1062952875280138248) (lf 15503843527) (lf 15503843527)) (lf 15906726091) (lf 13826023502))) (node (node (node (lf 2617368583) (lf 79172353916944) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 918833286473154612) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1071971074416623758) (lf 765703206855852070) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293449)) (node (node (lf 918828891648401546) (lf 900803493190172696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 927851481917931592) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007691) (lf 7674647265562168016932) (lf 1007691) (lf 1007691)) (lf 3522881)) (node (node (lf 3691192343) (lf 8322416668) (lf 3691192343) (lf 3691192343)) (node (lf 103916332548268) (lf 134154580099188) (lf 103916332548268) (lf 103916332548268)) (node (lf 7315693605) (lf 1098982775300456510) (lf 7315693605) (lf 7315693605)) (lf 3506557)) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 936836692819181580) (lf 114912455614601) (lf 114912455614601)) (lf 130307900154029) (lf 112163272884288))) (node (node (node (lf 79791760533807327459983364) (lf 810731499300290584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351139264859242508) (lf 100062001102902) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 62127843418129) (lf 1062942981286101034) (lf 62127843418129) (lf 62127843418129)) (lf 3408153)) (node (node (lf 927828394321764490) (lf 86868935032860) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638441930791) (lf 116009215262728) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321749) (lf 1098981674178215972) (lf 6510321749) (lf 6510321749)) (lf 3457359)) (node (node (lf 1261056277933662230) (lf 6715425577628246376478) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 175926223028280) (lf 936836692550746120) (lf 175926223028280) (lf 175926223028280)) (lf 7449944167) (lf 1597468)) (node (node (lf 125905692598437) (lf 12214337590) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 8707628891700623392780) (lf 15772278987) (lf 15772278987)) (lf 13577312605488510992464) (lf 6715299469142098378768)))) (node (node (node (node (lf 1335431) (lf 6862945479326081286160) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 917568) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 1098966279539032078) (lf 121510062301325) (lf 121510062301325)) (lf 2007273)) (node (node (lf 2885787659) (lf 711652312329994264) (lf 2885787659) (lf 2885787659)) (node (lf 1376400) (lf 927843785336537146) (lf 1376400) (lf 1376400)) (node (lf 1744981) (lf 134153036365940) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 9731940489) (lf 837769590141796380) (lf 9731940489) (lf 9731940489)) (node (lf 35737953443865) (lf 1098994318561935396) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 1062942977796014122) (lf 843877) (lf 843877)) (lf 3228003)) (node (node (lf 1279072873654468620) (lf 86867861569566) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111478853765) (lf 8707628889501600137224) (lf 117111478853765) (lf 117111478853765)) (lf 15638257833) (lf 92369916264488))) (node (node (node (lf 1122437) (lf 810727104206766096) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 917600) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967755) (lf 747687708834709540) (lf 131405666967755) (lf 131405666967755)) (lf 16779165886)) (node (node (lf 42334217707533) (lf 6862999526919656341528) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619585683) (lf 113256140750912) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728663) (lf 846768000416923684) (lf 1728663) (lf 1728663)) (lf 3178809)) (node (node (lf 14295670931) (lf 927851479636181020) (lf 14295670931) (lf 14295670931)) (node (lf 105015911276715) (lf 1062965522482430002) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 9003083062545895768114) (lf 1925315) (lf 1925315)) (lf 3506545)) (node (node (lf 105014031999119) (lf 116559507521576) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 8560226073697495678984) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 1597536))) (node (node (node (lf 13355786375) (lf 7600977371862391160848) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 98963563479092) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434573) (lf 882796797167697958) (lf 62127843434573) (lf 62127843434573)) (lf 3244301)) (node (node (lf 43432789811215) (lf 918817895189413912) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460787) (lf 927853679867445324) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810643) (lf 9002812838871671652388) (lf 1810643) (lf 1810643)) (lf 3227973)) (node (node (lf 10268893319) (lf 94568603549726) (lf 10268893319) (lf 10268893319)) (node (lf 12685050028) (lf 1099008065611399276) (lf 12685050028) (lf 12685050028)) (node (lf 15906709733) (lf 1071964476071067716) (lf 15906709733) (lf 15906709733)) (lf 734173610343907344)) (node (node (lf 1368227) (lf 7527091331768779194412) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 738667308461096972) (lf 128106595131529) (lf 128106595131529)) (lf 130307833036972) (lf 10939662400))) (node (node (node (lf 110510650499207) (lf 900803493189877784) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218155) (lf 900819989354315830) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192721) (lf 936846589766008882) (lf 62128917192721) (lf 62128917192721)) (lf 3440925)) (node (node (lf 9346855575561) (lf 11543085084) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 116009215295500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 846774597621006374) (lf 6241820749) (lf 6241820749)) (lf 3342673)) (node (node (lf 10268893321) (lf 6863008537417445982238) (lf 10268893321) (lf 10268893321)) (node (lf 21475369016) (lf 6125057697579801018376) (lf 21475369016) (lf 21475369016)) (lf 15638257863) (lf 10939531292)) (node (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710733) (lf 103363488710668) (lf 59928551710733) (lf 59928551710733)) (lf 1657386792527921232) (lf 837748699420655632))))) (node (node (node (node (node (lf 90119) (lf 6346391609265000529936) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 109963645616186) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 936852085981970444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1126034063570387122)) (node (node (lf 92919001325701) (lf 83571205439512) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906349229) (lf 954863184882860086) (lf 15906349229) (lf 15906349229)) (node (lf 114912858284177) (lf 107762877497400) (lf 114912858284177) (lf 114912858284177)) (lf 3408159)) (node (node (lf 1225023080250851336) (lf 524316) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 104465886920854) (lf 1062965519932293132) (lf 104465886920854) (lf 104465886920854)) (node (lf 8389369885) (lf 1071947978161717286) (lf 8389369885) (lf 8389369885)) (lf 3391835)) (node (node (lf 2080612379) (lf 837756396404949022) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 7674584199774221926408) (lf 1663171) (lf 1663171)) (lf 1071984270166769830) (lf 13087522846))) (node (node (node (lf 1335443) (lf 102264245534736) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 113263388508236) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 8560054940210190172174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056427)) (node (node (lf 11476770955) (lf 98966247473176) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 102262903668794) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832804037) (lf 1044942876427747396) (lf 14832804037) (lf 14832804037)) (lf 3244331)) (node (node (lf 14026940553) (lf 100063880069148) (lf 14026940553) (lf 14026940553)) (node (lf 11584834533905444192282) (lf 116009885696042) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106994141370981130044981282) (lf 1044938479052324906) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342697)) (node (node (lf 1302559) (lf 7600977379558972555294) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 936823494652919816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1925227) (lf 13087719478))) (node (node (node (lf 13221601413) (lf 837748699823554576) (lf 13221601413) (lf 13221601413)) (node (lf 15637749925) (lf 7527091336166825705524) (lf 15637749925) (lf 15637749925)) (node (lf 131405532717255) (lf 855774099891798052) (lf 131405532717255) (lf 131405532717255)) (lf 3285391)) (node (node (lf 112711552835723) (lf 7527091320773662916632) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061901273753084066) (lf 7516979264) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973385241) (lf 765702100364902436) (lf 5973385241) (lf 5973385241)) (lf 3162431)) (node (node (lf 98966248243332) (lf 112158508154908) (lf 98966248243332) (lf 98966248243332)) (node (lf 7010609527555859234970) (lf 104466221785150) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 129754989428792) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 855771350710796430) (lf 7822239234749645635624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99135754527527676485877828) (lf 738678309214519308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68727060930661) (lf 837769597188259894))) (node (node (node (lf 13356032135) (lf 927820696397660176) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 7527109351664846848054) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 801734202898137130) (lf 53331750412305) (lf 53331750412305)) (lf 3293455)) (node (node (lf 87420906365063) (lf 83571205996568) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460773) (lf 954876378217087054) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056403) (lf 1071946878650089508) (lf 2056403) (lf 2056403)) (lf 3490121)) (node (node (lf 12282224791) (lf 10603724830) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 720654014831771656) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676933) (lf 1062977068025610344) (lf 15906676933) (lf 15906676933)) (lf 107212048171024)) (node (node (lf 88253503491431971867082756) (lf 109963242962996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044949476249747592) (lf 846767998806310924) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040943823) (lf 116559172304980)))) (node (node (node (node (lf 1106053) (lf 6862900443329807499280) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 12483166266) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 8707718963693170966540) (lf 114912724082829) (lf 114912724082829)) (lf 13724904574675183108148)) (node (node (lf 110512261243017) (lf 6862900447727854010392) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 7600959380553625829434) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912791167120) (lf 134151156957240) (lf 114912791167120) (lf 114912791167120)) (lf 3195173)) (node (node (lf 114908697059469) (lf 14227767324) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772813337) (lf 14161510560) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 1044938478783889446) (lf 778319) (lf 778319)) (lf 3408225)) (node (node (lf 10671579283) (lf 837756398552432670) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 846767998537875464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282160193960349040712) (lf 900827138461597726))) (node (node (node (lf 872488965) (lf 116557896908816) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 13691224140) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 103363622928398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1711436586065756268)) (node (node (lf 13624270987) (lf 109961363914776) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 109957605818432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729171) (lf 1062963872007028816) (lf 729171) (lf 729171)) (lf 3391789)) (node (node (lf 1237139) (lf 102262903357468) (lf 1237139) (lf 1237139)) (node (lf 105016045559987) (lf 950373881993625642) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876163) (lf 103366038847538) (lf 1876163) (lf 1876163)) (lf 3342701)) (node (node (lf 10551960982613777367054) (lf 954849990743326750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 882808890184990728) (lf 13893181639) (lf 13893181639)) (lf 7449960491) (lf 13423370312))) (node (node (node (lf 1105927) (lf 918813493921579024) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 837768494254080052) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656582) (lf 1062939682751217700) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3178761)) (node (node (lf 774698310208405636) (lf 837753100017549336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 918844281589432392) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 801730897383931940) (lf 761931) (lf 761931)) (lf 3440961)) (node (node (lf 116560313385092) (lf 116556554731548) (lf 116560313385092) (lf 116560313385092)) (node (lf 9224218816401005428890) (lf 127557510332520) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258149) (lf 1044939579771912254) (lf 7047258149) (lf 7047258149)) (lf 3416479)) (node (node (lf 10805821584) (lf 92366493450280) (lf 10805821584) (lf 10805821584)) (node (lf 128106595147973) (lf 103364831576076) (lf 128106595147973) (lf 128106595147973)) (lf 68726792233005) (lf 102265520914490))) (node (node (node (lf 40133852274697) (lf 711652306021744664) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 918834384642506806) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 882798996190953514) (lf 44535388905489) (lf 44535388905489)) (lf 3457297)) (node (node (lf 113810124955783) (lf 86865713807388) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 116556554829908) (lf 1499191) (lf 1499191)) (node (lf 2056347) (lf 1044938478649671716) (lf 2056347) (lf 2056347)) (lf 3490125)) (node (node (lf 31337759301641) (lf 10603986974) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325087) (lf 87970057486344) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 8707800059272789360708) (lf 15369543845) (lf 15369543845)) (lf 107212987154460)) (node (node (lf 88255274414894044026257412) (lf 12080513076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893214411) (lf 846770197829599244) (lf 13893214411) (lf 13893214411)) (lf 62129856946257) (lf 5829855753602429288464)))) (node (node (node (node (lf 1597573) (lf 711647913478176784) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 13825065024) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306155323589) (lf 87970460139534) (lf 130306155323589) (lf 130306155323589)) (lf 16443547829)) (node (node (lf 7379454317793297612932) (lf 7600770210677578252312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1409192) (lf 918836585008037946) (lf 1409192) (lf 1409192)) (node (lf 1728707) (lf 127555966599272) (lf 1728707) (lf 1728707)) (lf 3326245)) (node (node (lf 10805715087) (lf 819754091852234780) (lf 10805715087) (lf 10805715087)) (node (lf 35737953542185) (lf 950352990869733412) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348696) (lf 801734195918815274) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3514795)) (node (node (lf 12550627467) (lf 918821190502973470) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 846770197561163784) (lf 125907840344261) (lf 125907840344261)) (lf 13282160193960348811304) (lf 837761900606865448))) (node (node (node (lf 4630618117) (lf 6715425569931664982032) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 14227865684) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 1044938477173276686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2056431)) (node (node (lf 1155085) (lf 10201333784) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 112156629106752) (lf 102816485367955) (lf 102816485367955)) (node (lf 581655) (lf 1099008062188847212) (lf 581655) (lf 581655)) (lf 3277107)) (node (node (lf 12013756563) (lf 7516717084) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1098994318964588586) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 1098981675117740082) (lf 1892547) (lf 1892547)) (lf 3408241)) (node (node (lf 88521357582479) (lf 100066832859176) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893165191) (lf 7674701293364533772296) (lf 13893165191) (lf 13893165191)) (lf 15906726059) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 79173159223312) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 954862083492184116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071970524325265550) (lf 801732003874881574) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3326217)) (node (node (lf 918828891447050372) (lf 7527172385566955733016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 954873079682203720) (lf 64325255864357) (lf 64325255864357)) (node (lf 614427) (lf 8560090981101837107236) (lf 614427) (lf 614427)) (lf 3547567)) (node (node (lf 3691241495) (lf 92369580261406) (lf 3691241495) (lf 3691241495)) (node (lf 12685099188) (lf 950373883738456132) (lf 12685099188) (lf 12685099188)) (node (lf 7852564549) (lf 936856487249707076) (lf 7852564549) (lf 7852564549)) (lf 3539325)) (node (node (lf 352291) (lf 11543511084) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 1044923083876270092) (lf 128106595147913) (lf 128106595147913)) (lf 130307497500845) (lf 113260637044800))) (node (node (node (lf 79791760605864921497911300) (lf 819738698689249304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 100063880151094) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192777) (lf 1098971778305130538) (lf 62128917192777) (lf 62128917192777)) (lf 3424537)) (node (node (lf 927828394321764486) (lf 86869740339228) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638441930775) (lf 950352988990685192) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510321741) (lf 8707718976887310499876) (lf 6510321741) (lf 6510321741)) (lf 3490127)) (node (node (lf 10330573028832560988168) (lf 6862999530218191224862) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028280) (lf 1044923083607834632) (lf 175926223028280) (lf 175926223028280)) (lf 7047274535) (lf 100066497314844)) (node (node (lf 99517145063557) (lf 109963377180726) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893197963) (lf 8781415867995595816972) (lf 13893197963) (lf 13893197963)) (lf 1657386792662171752) (lf 7526956208386795044880)))) (node (node (node (node (lf 1597575) (lf 7600815242275805528080) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1015872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629957) (lf 6567779558648170446862) (lf 130306960629957) (lf 130306960629957)) (lf 1999080)) (node (node (lf 2885804043) (lf 92369177608216) (lf 2885804043) (lf 2885804043)) (node (lf 11544101008) (lf 954865382027067450) (lf 11544101008) (lf 11544101008)) (node (lf 12544200349672429731908) (lf 882809991307231294) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3309863)) (node (node (lf 114908697043081) (lf 100059853537308) (lf 114908697043081) (lf 114908697043081)) (node (lf 11511025036863824265240) (lf 950352991003951142) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 876645) (lf 1098971775351849002) (lf 876645) (lf 876645)) (lf 3178857)) (node (node (lf 156136825397274) (lf 86868935311390) (lf 156136825397274) (lf 156136825397274)) (node (lf 125908377247941) (lf 8781415865796572561416) (lf 125908377247941) (lf 125908377247941)) (lf 15638241481) (lf 92369916395560))) (node (node (node (lf 11074084997) (lf 819734301314039824) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 1015904) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300559) (lf 765702107344224292) (lf 114912858300559) (lf 114912858300559)) (lf 3162371)) (node (node (lf 42334217805837) (lf 810731503327019032) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213631667) (lf 113257214492736) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 7674593222366639472676) (lf 1630359) (lf 1630359)) (lf 3211577)) (node (node (lf 12147957893) (lf 954873077803057180) (lf 12147957893) (lf 12147957893)) (node (lf 105015911211163) (lf 1098994319501459506) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925283) (lf 104466221613112) (lf 1925283) (lf 1925283)) (lf 3178869)) (node (node (lf 720663361889681550) (lf 11275305000) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 57729796874309) (lf 8707800026287440527368) (lf 57729796874309) (lf 57729796874309)) (lf 16846250155) (lf 1597552))) (node (node (node (lf 10134610055) (lf 918813495263854608) (lf 10134610055) (lf 10134610055)) (node (lf 129204227498123) (lf 98964368785460) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523155985) (lf 936839992696242214) (lf 44535523155985) (lf 44535523155985)) (lf 3293453)) (node (node (lf 9961376916589078724614) (lf 954846690329395224) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12148170917) (lf 927853680941187148) (lf 12148170917) (lf 12148170917)) (node (lf 1810635) (lf 103365099323428) (lf 1810635) (lf 1810635)) (lf 3260741)) (node (node (lf 12282175639) (lf 6715389548831227346974) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 720652915320127496) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1044949475376562256) (lf 16443580645) (lf 16443580645)) (lf 878288798419763216)) (node (node (lf 1400995) (lf 918828888426643500) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 846766899294666764) (lf 128107132035209) (lf 128107132035209)) (lf 130307430383788) (lf 13087146048))) (node (node (node (lf 92919001325703) (lf 918817891967795224) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992677) (lf 918834385984782390) (lf 12684992677) (lf 12684992677)) (node (lf 101553310987325458780586000) (lf 1044932980823097394) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3473693)) (node (node (lf 44531361898509) (lf 819749693805658140) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617327796375) (lf 950352989259120652) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 9002812839971183280166) (lf 8389369941) (lf 8389369941)) (lf 3391829)) (node (node (lf 88520954929289) (lf 819741997895434270) (lf 88520954929289) (lf 88520954929289)) (node (lf 565315) (lf 6567779555349635563528) (lf 565315) (lf 565315)) (lf 15638257831) (lf 13087014940)) (node (node (lf 6641602578041397330052) (lf 12214599734) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 1062926485121597452) (lf 59928820162629) (lf 59928820162629)) (lf 7852679219) (lf 918813493921284112))))))
set_option maxRecDepth 524288 in
private def p24960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39d624c84f09ce715fc2d24e7180de05ca737c3ab079539b62b182009c5f13ec7174e4d85420c0a342c6cb0da61d6438b86850e2a39340d5468b9c5e054c38c81ab0dae1a2a735cc83193a0b5c6224e6989f6132c71781751ccf1c4433bc7470ced385670a81aa8e9b1d3c3a686329ccb1b2c36987590e2e1a1438a81ab09a6145a721ce430d09398e22285ea9cc3189c312854481af010c0a3802101ad38e624c86250c0d1a263448e3906f5397e314836f0c7939760758450895b0e542564e5b8aba176a72cc4950959395e38b8714858b04cc1624e558316067a33ace190ce938360c381531c1a06aa339c67302e9394e0a98e289ca30c4c1bc4e4f8bc217ea726c4b50a2d392e30986170a89387e2498e1e9c930ac41a34e478c4618c2722c2a31a61390e3ac870c9c83064407181be8dff131c24986fe9c7f35dc71ec3791c771c5471cc7170da538de0b38e3585620c0a719c1931af60d2c0b08167059138c61b581671af538be26585169c5b0ebc1f34e2b8e9e1d32714c51106c606340d547518ea21c042504e278e1e35da712c0bb0b922f62711c6311b1a35da380c7470e01388624984c3094236546bb46ff894205d437f874f0ce9387e25087010e8e19f40cf4d8d9b1a1d3270ec4950c2a16e42a24e1b9b1e067a70cc74f0cf5385e1b28d7d1c2b0de4709c6850eb21b2a708c15f0605383e0c38d7d1c1b067c705c6850eb219e2704c191038107ae01c81ea9c0f029c6d8469980ee1a643a4864e9bdb07742c28dec826f14ec29f81370595381602180d69c071ac43464e0183a60aa400281ee9bff04340674def85ea15e46f740d9816213c206ac0d50022036217fc2ff17620b6c1ae4b998b6e098a17fcbb105fe0cbc16d835685ff2ec413c82ff173137d60f08df4977316bc6f94b658afe09046da46a580aa074c352820f0a3a148c0f48bb91be51a960e986990d361d243a5868d0d4a07a428f8df285ff09a46df8b8703a60a1c1428bbf05fe2d926fec0f11bf7017c2604df582660b8c6dc4df3813e09526f8c5a30c3d37be0e9822504192f060568264977b0fec0604bb98d461a32370c70b0dc119066e9868c85ff16ac04e864105fd2ede0998043028d2e4621084f08e530ecc0154645813a030a290c36306c225d217fc09d1b7e2e1c0e982ff04aa16ac2908bbe85ff1a9c32286b505fe2e443468dbf170e00d42908bbf0aaa2e141128ba68a430a1c5d842ff8db21a346df8b87006a2edc6f78bbd0afe14845d082ff059e37c45c28df517721ca45df8dfb1be62f026fdcbb90446180c2ae837f0b4a0ef41c8849d0c351ca61bf8dbf170e1a3401a8b8504461ca436c85ab080a174c1c78bc1077a157c2d24df5859e37d45e08df9826637de02584ab029937d66df8b871be70b5c5d34df1859e36fc5c385470ab2156c5e08bb90c062bee255861a85ff15fc0ee8dbf170e074c57d81ef03ce151c2ad8223177216946d282ff00ca087a290c68d1b7e2e1c01a81d3064a37c40f7852105560bc45d34df19b7e2e1c1688ba69bdf1a346df8b87006a153c5c28233174d37b6033821e9bd716142604d978096365a391c7450e4537a62d885da9bcf065c0ca802a8cb71d2c32d4de58d4e1a746d6463f8c7e00326f1c2f513c137860ea82f30555377e2df84f09bbb1d043a5872087530e0c21183a89bb7076c02482e5040d107e20f841109e11ac63a486b09bb313ac2154dd787060ea26eac06709811d0e2bd85a48e631cc43a14dbb893a183a145c1db008a0a2c0ff4db580c20872397c1db1b69177e0ed85de8c8319046dd464b8c961cba6e9c7490d3137460ed804d0ade08122e9c55106fe00dc20283930c16174a6e4cdc90d311a76322869c9b9f0e14031844d0b020eea6e6c5ab04a5085e2a2802b042e00ac6e5c169060d3726320871f0b21371e34d8dc58e961a9235bc5b704c9191e32386b68d7b1ac43a486bc9b871a8c32c4dc1870601342b783a68d471d2435146b38e961aca6ccc1d9045a0bcc6cc8009055936fe6df82e5176136fe0248dbf03b6081c217c5630ada187a214c42f09be10a26dfc27f1761197e385865e9b7b197436ec7450db936ee35182549b73180c1654db783b601342b782028d231d143484db58ada180c1658013040d1c76322871d0a4d36ce0568db18b7a09926d7c5d10d461d2439445df858a0b1c009852d040d17762ee852b0bbd36b60eb8055041d03de3ac868481eb03d400c80f69b57014c2bb820e9b5302cc2784da7892a13026d2c3cf0981368e2de85ea9b4318b431585449b3f36040e38d9d832200aa6cdc3b1076608826ccc5770421365e1c184ab0ad60ea22dcc5bb0b7213c26cac70f0b331d3c37f45978b3214742cb4d93832202d26c8c7010e8e19f26c7c67b1b1b1d3c3874a89951217245454d8b87ee115a37bc1db03ba0932326c64d0ded36261d783ef090611426c3c3af08a936162de82668ce71a143ac86728df7062c19543498db61d2c37d4347869213bc1a34d838aea16bc2f24d8182c2063c0e34d7f88ea02ec0824d7d8a22061c6ba4d7b8326070217ec30b06c20a8c17e4d7586ca35d26bcc5f10bde359a6bbc50d098613d428b4d7582ae06aa6b9c50d08fa132c28d40a98996144a052c0a5015213c25f1c13305912e160e981ea96c72e1401a803116c52e165f1802f1709) (q (ReplayFast.packedGroup 6 0x2cc1324f51808a081a7a7c5b10a893d361588f4b8c520d2a0d4c0dd035210e27a4c6e30d2d3d1e2f485e70a893d160c880ed037d3d0e1dd84c09e830fcc2164f3f9e5e363c28b4f3d9cae145a79dc0a3019d3ce6314863c9e6f0ebc2274f359c823b22799c70f1dbf38647158ede9e6313542044f2f830e067a796c7551e57395c28c4f2989da10aa793c0e900553c961d3856708553c8e03082209e4302240c14f1f830a071a78ec2bf0c0d3c6e2d085449e3315bc6eb46f58dea1c4a78bc15b030537ce22d8df28353135c0d44f15875e1232789c5e10c793c461b881c09e1f059c1b883029e1b13ac216439b8c2a0e6c72c4f0b86e218f2784c4090dda19fa783c01b028d3c16020803b08513c0e02180ce9e030fc42a24705856a181a2d4c5a90a92164c2e887050e410d161a284f09dff00f40494efd8042051a77dc62909e13be60568db087f316e422583f89def0ebc2284ef587e6109a779c04107453bc62b285da9ddf0fc4278474982d21d22776c4fb0a2e061c38680f703513bae04685a302ed3ba675685990e1e145a773cead0b321c3c28a4ee5886a17d4326c64d0e793b8e09881be9dc305840154edf9d4218c25d0c5890c3d2e1e5d082d1170d3b761f7844e9cd30eb421d4e6589ae10da711c54f1709365628a8d95094136fe2c1822085ff0bfc6df82ec9c4315841d24e1f8a0e391a6e5c2131b9538762e485f49c1b01342b782069be70fac21a4dcd9c321c9a6d5c2b106012e661f78450881b103427847598b460fa23a7c3af07c102a618a80a88e970174260439f873e39623a4c16300551d1e3088e1c8e8b13e471147418a1a39a239dc50d1cc914462888e0c8e67140470f46858a1a1a12395c4f51c411c9e283819e83d7156c0f5471b83be2e6238bc1d51be51c2e1178daa8e13075c6e641ad8a2206b2105c1d50415146e286851a855b076415642ab83b20aaa157c1d9055d0aa60ec82a8841f0754107420d83aa083212ac1d704a909460eb825084af075c12b425383ae094a12cc1d704b10e3e1bf838e87230dfc1c8438d86fe0e321c9c37f072507a60e981e883df074c0f744378a1e10da251c493094514662868518835314440d441af8a2206ba21dc50f087510d628784348873143c21c41ed83a607b20f3c1d303cd136e38b84da8d031c5c34046e78e2e1b9a321c7450c85194e3a286528a4f1d2c29347078e961d0236dc74b0db51a3e3a5868e8e0b1d2c39546ed8e761bb2337c73b0cdd12e63a384b88d731d1c35c46498e9e1922375c74f0dd51abe3a786ae8d831d6436046c98d921cca37ec6c90e4d1ba636486fc8dc71b2437143ed8e160fb2333c70b0ccd195638586548c7f1d2431f46c78e921b1a330c7490cc1149e38d852689b71c2426d46498e0e136a25cc70509710fb637483ec801b192400646438c86003276dc5770423075410845138a1a144a76cc157035714440d545158a1a1452256c50909593b5e0ad81c09aeb14446ba42c583c20b125dcc1d717712f060ef8bc09b6b07746da4e0783be381a6dcc1e11b711cbe170872e9b3707746cd4ed58b06368a6c2c1df1b09081e0ed8206840b076c10243a787060e9a303c4990c0d08060ed82008407076c10141ff83b607fa10fc1dd043d08860ee822084c3077c130421d83ba087210dc1dd043508660ee821887f30e1c1fc43a387060e8a1d2c38307490eee1c283ba84cf077c133426383be098a132c1df04c92e1e6df8b8697430bfc5d042cb83c20b2a166c1e105990b260f082c8858f07841634be383c22f8a769c15f03053a361b58e8c96cb07745b24ed1876213020bbc3af090e0f9a054c155099614340bb8e6701513b3e1f7842a9d9b182430f4ecb845e32f2764c183027639f2763c3d709813b161b5816706053b0e05b83891d83171421447518c161d4274dc50d062a3a6a75fc5071ca93aee3058eba8ddf1d5438b86ee8ea3124c28387510c6138be2868e2e9d7b038c073802a9d77141c70f4eb982b639da28bc50d0a2d3ade2808e549cdb076c7364eb589863ad26c8c485084919ee33d86cc8dcb1d1c372449f892639546c8849e8daf13340bb46838dae1a0a75ac4fb0a1a145c759c70f0cf71d3c33d8e548d6b1d1435a4eb18936130272ec3af090e3972757c0c900553ab6249849e9d3f3a7c1be4eab9c321b32335c6b70cd50676282819c8de31bc41764e9986da3a62754c4fb030e1a2e288868a9b63077c6d84ea782a605d2752c19707e613c2410c82101762772751c4ab07d1128624984a08de3012410146718dae19c235bc7590de105e60ef86b682e305e425a81709d431364268819e9d3f05d4367c6770d9d12b624a84ac9d3b02ec22f81048e731cec39c4e9b82aa39a274cc2b11c2136ce6d98e5e9d2f06140cf4e95898e05d2749c15b039206fc0c180e3027239f238ac7150e2e1b4c1be4e158a223852709c36302a60de47098e289d2338ac3664e8f8a0e067c33a81749b6718a41b681931b663a3209ec145027a00aa746c1671d17064c0e3419d81760672744c3ef09e13a1e276842c9d0b1a0438b87549d07111407a4e8186da38d273fc08b030539f6040807b00551b0e3a786c28d771d6435d47038eb21c0c25c46d58dae1b5237ac73b0de936ce6d9834c9cf70d841bc4e7985461bea73bc36f1af5144e26484770a25) (ReplayFast.packedGroup 6 0x3e162818f848e530e1439450b787162a8a85ac1d500a61a623a6c6cd09b21d32859c36513fd42c62728456a15f08841da858308ad42b66f5821ea157028c85250a982be0c1a853c27d0bb9429602b80f09e33013478c50a38092081284ac04921292fbe5f782eca14304cc165509f8432086c0328dea816702cc133509d8766369a10bc1e1057a085a836d06d0ea538861ec8e20a137159c2da85d8a133015c048503d8ada0a0481e50978a5a14ec2ec50958ad2081a793c0e51e4d424e12d834ca1230edc22b508f875e369a53eca7d00de2112846cd8d1c8d3c561f28f1507d13df62b38f7ca1170ebc78d5089847e016c04a50879fce3e242ec4da98c5236a41a650859d4e399e7338fae86ef0ddc748862e9e633a441bd44d18c66134479850838b9218ba840cd511a520c9469a507f8b9a17e283ec15d00d141ee0f081dd0609218e24c82cb06091de623a847108ba218a27ec49309fa19223bbc7790eee00aa7f1c7890f1600aa77bc4871ded3b961f583ad1dc91bfe30586fe9f1b140c7c64f5b82aa3d6a3a2c60b0e892b565668ad49fa700f47e94b9385a62e4a47fc4f511fd34161b68d049e9b0db47a643ed87020fb2194c56b06510fde1fb8fe29f9b00fc7e65079815a0982788c1671e2107ae0e981eaa0ef09f438d50758a7614d42f586050c793b9e26184f51dcd41ce1758f80a0e30ae471c4fb388aa114c1db8fb2a0df144c23b871320db1ce42fe506b88c20eb421a4447888e17aa1fcc4f1015e0fe2834cebb09b21d42720c1c902b6060c7208e7ca0cf13d42618f3ea0cb125c1c284c0a0c7351c6b682d719e1418604485a49ef33de43aa505f82fa130282ec2450405416e1c1838507c93e9e7d3818299933324692433f867e13c282cc383070a022c1f146f1848e1bc282bc247207d415624b838520a7057c260505182ce0c1a827c5011c1d41361a981f105d93c6e07283f708a10ca625583a6864f0ca426c83268e67167478d4635898e1cca317c62f09a218d2825c5cb0bf1412628c8e430359411e26884d90d150ea60238567075141163e087c30a89410e16f834aa08307840ef834e8e17170c2a241d583aa1c2a7d5cfab0b2136560228d94a07f158c81ec045040540ee38a8d76a07315fc10d50378bfe0aba124c563049240d601f8202a067195434a43df87be0252818c5ab04a9380e1548e0303dd40be2c1821aa05b018410c502b92ce285c06e88289b0710cc6c1502980b60862813c05b204b15fc10e502382da01ca810c0fd00a201ca80fc641200d2ab62648aaca03b15642ff860ca037007c2a246858d0a0dea80cc0532005405e11f805b202b160c10e42ab864a0bc4155501385ea0832808c09f04a9403e0298210a01b03ec07a500b8c8207a2804c5af04a9401e02a9002a00b12ac7f050038af2083a800c5d50a893ffe0568d849eb3130c7ac4ffd8b263fee37e86a09ff3160c6da4ff7806a079a7fac4ab05d93fce0188b849fe316dc13e8bc09cc716c42c18e629fdf00d45c24fed80ee3fae37186569fd3180c1644ad595aa2b442308ade959b11c4232847715992b5622d846b15a93f9e2d885d89fcb01640be80969fc703b46c94fe187ba158402083a68a2b132423085149fbf13247de4fdd8992146a6f0c0611f7d34161a98f4c998313ec71e85169753168430f4b938bfe37825c4cb9319c633041158b8897272ea4112823117252ea65d482271a093f6e39c87129fb32ddc63082271899025e01e80969faf06041264cc999da09ac6034bef82660b325efcfd719922fbc1368bde999309bc6644fd7981633c41358d289fab004401081489a43003c00d814898073544690826f18053f4e0c080909b2b15a410148ff89863652410c82111fd3f463388718999309c46644fcf8b7a098a7aecf5d1ca93f3612281fe9f9700840a64f23808605320d1c505017e068a0d2c5831e45066e0cd84d303493f1625f816102ca3f142284fc989ee14527e3c0ef1f8b03b40154fc3808e028c06845378a6e14f42f54fc18a5617aa7dfc2210b0618f27dec4f90a293ee67dc8e589f7739640998fb98096051a7dbcdeb04413ed66c08fb5038e367c27683b708a13ed625f816508a23ece1fb802a9d7b3e8475e8d9d9f4207140e181651b393ec605180f29f5f132c28b4fad8b263eae37e86969f53064c0e14fa7897e0f927d2c48907d13d5e7ab8ed89f470edc07484509f43063c0b081c09f3f182c3954f9d9e920e3a7cdc1530e813e662c980771f2f19543924f958e1e38ba7c9c44509193e460aa87408873116c1f584389f1f06541644ee182ca3b82339c4c7030e19ca7c6c5c90c4618ca7c5c2a306ce34c226dc4db0ea91bfe27f86fe8ce7055c3398ed89f13189c31e4f878d2219727c2c5cf0c653e0e097816a9f0301247bfc56d040d3df60258dd69ef715f4260417582aa05d27bcce570a293dde008826484a3027c1284f7584ba15127b9c18b0a0e06827b8c47d0a313cbe27d8f2e9edf0d940ab873b06f13db60478ed29c4f1a8c12a46c58d021b120a7ce191c4d052e0a7801302953dae37a843a9ed31d5434087269ecf0afc158861a801b1b8c0064f65815a00aa7b1c445091d3d8628081871c37386c7174f5f9d7e3d766c78e2e9eb70c3c0ba40a7814e09927acc4f50a293d5e7218d769eab182c7234f538b82))) (q (ReplayFast.packedGroup 6 0x30c6e18254a38f07840ef8350a38b126416551c382b606fa057c0af01e5470687b896306c225926decdbd018546fe0ae874aa1d314a487451bd87aa01741dd4a998ab22a621b3ca0512ce0d9c4fa4325864a0bec4f9512f898216e489751bb82be056c1b94e3786d638da6b4cd691af2357c2f68d609ad3358c6b485f31ad546e6090810d037d39060ad81831c82044c77151b7846208ac65e4cd1a36e0b4c16b8cd0a36f337c16a8d2e9cdb091c73650938056379c84951b58616385a8d9c501033d447e234911ea363072475c4e038a8a368430986bd8572181a18fc31f0d7a4642700d1210b29002e70086a704ae000c0058e029c031a4435a8e00a01f00c48078641170946be13f8fcca35b15541388feea23b141c88e51ab88e214628d4ced3007a05328d3c5290afe186c30f4fc9848240926c6cd8d1f911bee31186fa9e7b3cf41bd51a59dde15128d1c0670439461e27c84cb1e7a461a8d0c0c7019a00aa8cfd0f30c520d346e58de69bcb379438b470b892e126427284e70e15453e8a7863ca33b15841d350118b5640428cdc3ff07820e3a8ccc12301a9465e648832518d546562d58256843f15fc6f6821f00ca130280fd01f03d9464e00c80110129024600c8011012146462ff82aca2fb00cc8be8076a31f027c5dc80e10cce1aaa8c6c54f03d9462e11281ec800f083c0038254a313059c31e84ef038d461e1898e7a82eb0c4c0ba4ef5811614241ca848902820f8c09d8729018a3bd28c2c3b107c9460e1718be2a303006c01080f2833304c40cc517fa1e214628bed03303d545ee282850715c5427e84f907ca093061c824517989623f467e88104a2ef374c358900f0a4a0ab27f5cfeb071d45d66c78ebea2e71d5472b8f58a2e3158c102516f893612540a6516d8c060b1a851c2eb214545ae028802f01fa01da8b4c5490aee0f142f98592a08715340ea838f0db61a6a726c0ad04cd3786233914c9a9300440794d37832618a472f8ef9069912de172904287973efc6f08165038d05be26684b702de0f2a67acd3719ea0b446a4432b8e1a1b04726832aa2cf13fc28846ff86321bfa74ece191d7d1d3e6f58f428e6b16fc13144cf89061d3a258c4f708e6146221ac7350e7a1adc72b85190a36133c25884348cd719ac74e51658262051a8b1c4950932186a88dc479223545860178549080a457e1e1838ea2bb03ec8958aaf08f62b1a8adc36502ae061c3444e939d26063c72051598e2a3dc28abc05b047e08728aac4fb0a2d454e6f38e88a2a305a4181507b82be41ea1bac30b06e9453e2cf859b1cc1447e35b80f7223d453627c8518a137007401180f09c2713e4891439f8c2a0e7a2e0c3191c251046208909a816717040594e33a1e638ca8a5c747095943b68768426a2930fc42e1508d89f2423486242e185c24496301861a835b13e489241a981ba119c0d6851906be1c3431e80f70d6e17840d450dba1b61c628a3c241053945167f08041074e15ac30f4fdd88f23f728a1c31706f906b62338519035a1c325d3c59b07620f825c3cb87174d3dbe1858f6ea28315b430d4e439c86146289fc32f060d44f615e83028c5b18ac316913b8e66187a10bc2bf042d44e624d8499059144c639c904aa1231824395508589960c4c7b743b5876a1142555c3ef21211186555846115612aae23b8aaa9ccb172c89841af89964212054c071015106b635b80f701ba06bc0d684b71cc944de26590c4a117121c845513587e602d2899c82f08fa28e2898c4650bf144ae895884d08fa2ac2897c5810bd544b6216842907de123a895c47908ee2152894c485224f0fbc22951259b1a18ca87bc36321ed432e1f790cb08ad448e311911d8b9618ca0d4d11d0351448636d87208353119c0d4511f81ba06a488ec4b7087539d61f785e91ce9446e03781069ceb15146d08e74a23341ac55f446188ee118279fc4fb1e7d2aae2328aaaa22f012c1f1511587063962889c015004e051a230c461157d44462358a12a21f09b4635510d806215540f6510b8aaa07a2194c04b0651441e07b8477220d442623b851aa20f1c347ee51058d921a82881c49b09e13cf679e86d2a203055c1b281aea1ff38ec6bb50fd83c2077418450fb9c323a8287cce431af943de1b289f2a1eb3f6c2fd4ca18c763282879c1e103be0d1a77dc3f3032e3bea878c70f1c323cba877c043029143b62b385da9d0b3a143194b99890a2e62875c29306b943a629985da951f2a3c23b846115392a3e547846515252b4e569847708c22b9a569cad708ca2b4a873c53f0bb543966e8842ca1c712241ca84269bf7018c6fd468b89f21a2a842c4f92109438602b802aa16f0dec75581a0953300c40f64a95952a42dc54c50df8c12413286ec12705393c967928426a1b71b541bd4ec1816e3b020f7c55b03dd4366367837ca1af02e40d050d589aa18c2869c3651205434603080f08d131a240d550cf8b92141c05d84750342134633f86830dda1d5c26850cd9a0a09941a84fa5872a022c7d250cb897613c2864c3950e5201f41f14f318c463cc431850c786c6278a862c4f90a2d19362fd864d0875430e0af8f392183110426043fd87fa18ca203c5030c66135420350bf8e721d4a85ecdcf09813c2605d8f09033925462e48950a1770d8c1b28a42a13b057484e4f158b123c5285cc36d1e71) (q (ReplayFast.packedGroup 6 0x18369018dac855f2d9c2bb852501260794137809104d22f2c5b5860d047231645e4804505ce319415782cf05a63d4462b852d02662f8c76981468c1b02440f2826f01262d9c306857716d6014404f85250446154c0eb8269178e484c609838f233630561fd91991895304e1bf86d90dc618fc32b812d00f205b40218147059e0ba41578c528c1b15d42bb82230aa62dac3068bc7182230f4628810d00c23ec42228c4b0be644848cd460d8aee09a411c8bc90c1a304a5b3cc1516ce088c2a981e504de09a462a82391792304c2ca80450146043439080d30db639ca62ac091182a07941378269178e3044086829a982b088c5b6855303ca09bc04882691b5a305439087250db619541c783fb16d6014403b80fb18aa08e406a8bc698ab03545e44c158446154c2ca4b6b97962dac11c8b68979708fc1228c3c96db154c34d920d0d412d9e111858f03ca09bc04882690d2609145e38c11162b00ec08e8f3a8d2709a45b48b5f16ce18360228dfe81270244622809304460914123823916e2325c62d858f8aee0f0c0198553208607542e68ffc812717140488c45012647ea1ebc7250b1d024e81e8c9d04d2011481f8c9703fe0b3c16f8c8318f60f5c1de83c301262dc21ebc5ff04d20abc5b88391823a0a7a157c553006608dc157838f0b9e17343068ddd0b2d0abe36f86e10e621c9430685cb0b2d07960488c3f04d20e44635822307ae31bc2a981e5077a024461f85c504d20b9473691af047231cc5b68c550aee48042ca8bcb0e42011415743d7812230fc13483d683cb024461f826903ca31bc1ebc56f1bb631aa0f2c091187e0f5c1238c73047231542bb81e50a92088c6358b6d07860e2413482e5009247f42ca8bcb0e420abe36d82ae87af024461f8269072301240ff82e518d50c7e0298577045e0842157c03307860e446e4849d07f605340108e0483cb024461f8269007e17147e6824501260b948fd4093823a3fb2048c26d04e22f2c1578b6d023a00ec2e28b15221e078c1349213182a0b3c04880050072079465482e905b60354067920b18ce106400c80210bfe31c41eb8cb30be6024c1de84ad0b2e052438f816d02fa023c6e986b1063e366417790ad18a9024e00c9193012608fc0b68c5505e60c7a1ebc24b07ba464a048c26d04e22f2c1578b6d023a00ec2e28b1504d2033c3498c730496464c04883d720bd1a4e2e2910f182a09b4174920b05b6319c2ff827117960abc5b6803b04d2047406782cf03c6484c2aa823303da1a3434986971ba61ac439886fd1b32407462a85cb047e165c1de91929fdb464c0674e7387f60e3a60ac5c5221e09a41ae466b80aa19aa157c26d04e22f2c2aa85c503c609a40358031055e485490982311ce6010c7f68c7123360f043708c150d2a035406781ed00420fcc16b814d084a12a463b4fed8086048c06a80cf07f61074010814d028e12741c981831cb21b840af86951fd207b41688c669ce7078c90982310b8a0abc90a803104da09c45e5855504d20b3c88686950dc2466c6388123053531b61208e72982b03ec0868123182a31c40288fed23350abe13485c5221e09b41388bcb2436485c023803100d615540f1921f03da1a34349873124260abc63b82e924390abe358816d24420b6c63385ff243212740a48021025a04c409780cf23220abc8dc82ef05e20c8c1b98c6ca44305b40a58147093a04cc63392198bfe183a90bc26d04e22f2c023803100d615542e282692432487c0f686950caa485c039521f859e487490582d718d1487602384ab029a052c0ac8182a43708c4634521981f6011c06a8f3b083230540808c70a42f014460a8dff814637fa90acca91891484e621826d18d148461349072a41f1b8c32b8078a41b1b6c37e838f0b9a164a8fdd1fb179d482e63b826d196d2c56586826d162932a6654826d18dd32ce639826d1965443e8878c98a0bb00fc82e5209867204da903cc6b04d63112902c53b0c3547f61348ddb05ca151c2b491fca4073fec2ca51fd84d239b4017804903fe088c11c920104de32cc65491fd18c615dc02985950e421c9436d8655071e02f403b520198ea31cc6378c5522c20f0c2bb8e00a3ff09a42ee51fd99660f0c65451fb993209bc6355121a242165a8fcc26901a93dfe1de809285cf0b9c7bf51f7827e00aa8fac3190e8147ce0c391f189f61a127a4cf4903d547be03080f2a3db3c442778f0aa3d707440e7815b1d1519ce1b283130ce547a628083630a21479e77084c0a3cb063434451e389f602e48ec46438c86199406f4f8586323a3a377c6ef0c65068e0d184d91f090d161a18344a3c314042504171863205c40cd86cf9c321b341be417182060df436781709d873b0c31951df8326056c0e481c0a3bb3dec2d251db9fd2187a8eccfd10a31432606484ed09c612248718ef50262459406290c90279032627684e309120e6406484269f8710647e150a38ada428a8ebc2df0589457e0f081dd060137262a6915e8e2f064c314836f0699001e2bc85af000d148e6e986a31b5a148c38b466b9b92083a21bc3eb0cd610da5b1c03316c540be817863ca3ab15742ec51d38a120e54212431f85a60c7a302d13917c6181427851d1811e060a71ece3d1c5d473e24684ad091d34ee1688d3aa39b007401180f2a3970fcc07951c99f7e09326e1c5ab013a) (ReplayFast.packedGroup 6 0x143e2838ebf0d061d5c72344db85260d621f5c6230a1e0fac26d477f86e246223b7c16703a2071228ac5150f591db66688cf48e7f023c2d1905a8d0f1a1c3bf85070fd51a1e27c876e8a2b1a1c28a876d0f261cfc24b838510da414c3e4486d831a0d8c3f2c1570d111e4e28a86870d161db236cc1c90db11e4675f878f9c321e06366837a8e7f1e4428ac7b50f021f9428a87930f6a1e043f2851520ca054471480f70e1a1dbc39f4515a0ca05441c2849720a6005c0148025003e21b47f1836121b613e428a85191bc21e3c22c90590ebd21b61b191e48fcb1a1c3b547818d0e1a2c3b5477786c20dea3b7c4fb0f011cfe3da85150fca146422c846708ca4164436468b82b64192343c73f0d0e1dbc3c98e9d0e1e38bc3c8468786c61a1c3c08ea90fd51a1e0c683630d16394c3438e191d7e1dfa39fc7770e7e1e0475b8e190e1e35dc3f5473f8eee131c3ba8eb71c321c3c86287bc8c1f183c713873e8eef1ddc3dc4b5f863a0df23bbcb5f20ca05441c1816d002e00a40a386191cb213cc3bb831316e61fac3a087808eef005c0148025003e1f247ae877696e7461c189877f1caa3aac73d4b6d8c32051a5b5c5371cbd2d9e8878c4496bf059c8324b0b89ce1302522cbdd17da09b45ff474f85ae2a622b6cf331c5d0b862b682e08e6306e4852472984ee417238fc4f922e63d52378c14d001e352236fd07505911b660ad8f208daf0f9c1f483990e511aee27684248c8f191c25846b5817612c46c7819a8d67012c71046a98a2e12d471444db89b63e32349c3191d4d19d62668e708cd737543a74635830e18d20d5c1871e5e382c0d546479b1e067227fc243204d0cd627f83348c1b180c8c1459798c208cc61e42fd8d760bf2293c6f105d90f5e29a82cb06050e4675b86751d290d6e0198dc882d7007c014816b20c90cd626284a085cf46dc5c742ab891210aa100c0710dad07fe2658f5a83cb3c9c7d940df86c23912069c18702a63a3a052ce191d6d024602a8dad01be199c34f400584d202440698c45000a0d72006c4191c41001604881e504de034c5e3800d1892484c622826903aa312c05280fb023a04345b48c1106b6001206ad0230291001604f80510b560ba4629820101aa001432786a304b10016002807703fe30f416d8b9318810016167800505b640dc620428b8be60f1411b85968403027c2d586470d5209620ffc3bd078a31342b08c6c81ab088c14b40a58122079413780d3178e003462480472426311458585ab04d203540678421013202941ac82cf06460cec19a8c41188e096435386b5055617fc5b341d78aee08b433540d3801a0794137826903ae07fc5e980d3194a048c02282e705ca0802069c26904de2f4c82b8ca7008a0b9c65585510be60b946ff828b235e306c11c8b7318ba0f1406941ff83ae09a42b78dda83af00342e2826923f6324c641856f1b6e41747a88223048e08e45b88c9718b615dc02981d5192a45a438f8dd304220bcc16f8c7a83ab048c20c80d481af374c0ea40d38aee08bc2c98ffb1b59024e091807584d20a6a006c0d30122035c626921303ca09bc5e381ff012609a40eb82db05d2314c167826904de2f1c0218dff182201440068c410bfe01d414f8223048230f4179820b0d361acc5c9835b86460d6203ac0430066154c07d812318960f048cd86df0dc61cc432b807502da36ec0a441d7808637fc00685ab029a12740eb86d90d46304404f8bcb06b5075e0198553233630541c9400d8066154c1bf81d7004204b4067810d02463044625809f00a200348cd40d783fe00cc06980930aa60794137826907222f5c645804505ce32d46ed82e50a5a0a2c111823918c20f5c63f82d305e6149c0a580d7028e12741fd812d072645dc36c452798c2322c63f82f3196a0b4c03583891f4e3b4c52283c1195a048c10043d782662f8c8508147065e42a21c8c093055f09a42b18dda853309a482b41ff81a6024c0f2826f04d207fc1078b5f20ae2dda107c2e5235d07fe0488b690122034c626826903ca09bc5e3824b0721034e049855307120dfc0f2826f0b56024413480d3077a0f0c1df81d705322f1c5b48c4b03fe010c06a80cf1e7610740108099232630441118b6b00aa15dc107869b1b8a149c12c8323055e0ba41ad42af98a639642ff814d05b6310214cc2e520e601248d78b5f16ea07fc100c0d5019e10740108e59029907fe08e812316e9034e157809303ca034c137826905320b940ff91af0402003c5af8529043a163c5e4429985ca0a2a14ac2690529034e15781e504de02441348bc70c1a30f4349858901a608742c1829881a70e24007801900b6034c0918c4b07d20ffc510429996da31441eb83ff1896048c14c43d78aa60f5c1c74b6d80662da408e80d487af15d42f686e107ad1a4e1fd81e5012209a4157826f178e1a4c6088b6d01f604745b4803300a23724371865700ee08dc6214bcb864609625b6c269055e0a52349c10d05291836048860d16d2163e117858e8c1b183404881e504de2f1c08e8c4304de2f1c01d857704d208b45b68dad1e763042306c577012207941378bc70aa609a4016803316d2047479d8c11242608b430642af8aa60794137809104d2088c157802d00662dac2bb8693178e2da408e8f3b0c1a30425b3c2e918a51a4e5b585770446154c13782450d26)))) (q (q (ReplayFast.packedGroup 6 0x52414d84bd023a04840c140018a3a0004292407385ba187a000c07915ee08c457f851d00e6000458f84950afe09045b28b090a7a35240b68d21043914f6328868f15320ba459b452585d2187a28ec073092a126c28e8aff006a05340a5803d009605b457b8b2d0462156c0f686950caa35245848525165a156c0398aff006a08c40f686950dc2000458f8b3322c22d945984525850e0d72039c2cf05ae0b4459b8b250c3a2cc4119851d15fe126c6fb853d165a01cc57b451d808645ba039c7ad1666187459883c304e21c22000c209000201cc16782d11796218c594832f164901ce0008225092a147434a865500e6156c2aa85590a9e2cb45998b3716620ea47f08aff15ee00d40298b2b00ee0ab61de832880e7000403982f3164a1264177849b059a0cbc594407380e62bfc28e868d0d62374c11282ad15ee014c10542ad841a082c292800900aa0ab45848b2503c22d62039c07900e514f624a849b007a0b8c0a64079961a125424d803d10b101ce28e8079165a00e434a86550d1a374c0008225092a2bdc0298b2b00e605b4594814b05b62c9417982110af22cba06ac4e5092a137456840798d2a195403c8aff00961a5c37e8001044a125429e80d515ee3f841ed8ef31662105c2bb8b330b2217b4597c63b1669035601a8001044a125424d805301aa2cae07e8b090f7a2c3229ec07915fe00d4112804b165e2bfc34b86fd0d2a1954272849509ba14f459885770b2a0ef4568cf25074514f624a8fe1233a2bdc1de80530a7901e634b86fd0d2a19541128495008e2cac5978ad116623f848ce8af7077a00c4029807902da1202595c047092a003420c8b31074615dc1de859495a312541d48b330aee17cc2c8451d95a21472000c00115a315642a78b370c3a2cc2000c0010d361a3c25e8209060e2f2c28ed18b005a00c457b8ad11619000625e8209060e2f2c59582f5044a12545df86b10d1a000476d8211166214748c5803900622cb47f08af68003089424a800100a6462c8c68af70ab62cc47f08b2c995f01541054bcb859e0b4489c8b24977f2cac17a8225041a2ca459582f5044a14945df8b25055a00241054bbf897a0824183849909360b6c1644b598076125c24d80a321c12b4624a849b10b306040a44481892a126c8774349871e0d2424045e58af2401c88285e48f8710cc3dfd0070d3e199c07047bd8372045c0e747b98aea00c411a83c51f5a2e123d9c2d71a751ebe2028b568f5b15948b147a988062d623d3c47908fa2b4200fc01f004a03c23d1c08f1c591e563ca847508e2216a3cac85908fa2b3a224c4bb089213c23bac0ad01e11dae01881e70ec740cc03c4709880a31522ecc20b1b8e1c221a0c5af2032371c12a433f86820cfa29ec10300ed146e0998148835b06b428d452f83263d2a068c7c301a21efc3de8515070e0e14297878701d6397422b84510f5e178422c8d991b2a3f7a297c7ad01a21efc3de8515070e0e143b187af08ee14bc3d984850f4611443ba87a901b60d8c5e5452f8a5e14f43df87bd0f8603443d687630f5e11dc7ef87130e721c3c715870d01ee14541c3838507f63e342e485d90f521dac3ca84570bc217e23cac51501b6111488090b90f4d1dae28a8383070e0e14228844f195e35bc2f081110bea0f0c5df47638a2a0e1c2438ef720b2036c3b584cb02a63bb43ba473f8a2a0e0c2d184ce81a31d8c3dc87750e7e03423b1c49d002e00a43ba81490e7f1efc3de87ad0e7e1ebc63f870d01ee1e5239fc7bd0f5a1cfc3dc8d770e1a03dc3ba87630f2b41543d38d7d0d161e1a3b1c7bd0e7e1ee46bb87750e1e16643b58cbb0c1237c414e473f8f7a1d8c3d687bf08fa1f0c8a687190daa1cfc068c7c30ec61efc00b853d004a14bc3ba868703a21ecc2ec80d11c491cfe82a873f0f4e1e546d4c31106f921b62848e588f4714541c3838508a203ac3c3852f0a7a1ef406d83830f8621b43ba84e30a121ee426190691dda1e8c0ab8b6d0f4d366628a84850f7e17243d94d958e261ce42fc410f8146043c22291ee86cf47041b34d3786de34da6c7c0332085315601c8c549a9300bc8104731815a1cc267ac4c71d59338e2a9919a90c7126c43143938ab60e4a3a7c2310e9d33462d88e5a96c701ac5b1410b821642aa65dc4c723c132d627d917a99670a0482b4cad851e36521cfc509073d32a62f38e74994f0db48614ca5832e36a2431c4bd10c531fe264910898e7132c7534c718a12438a1c9c0390725319e110875380ca3752376c47322f1135628286ed09ae1354742819c8ddb141405d84091e121bb426c87530c6531860c684f90d0931760ab81aa98af18ac78e4c558ab63e740f54c5198a23e1c8d64c51806a100c07f80c0982b48242dc4c1399c608bc65d439d873a0e6428541c189e212f40e04bed8a5648125eec45b10c92f5e0ef8011004a02b46ce4bd38aaa3fca5e5c4fb209110d623284351cc91d462618750979313ec2b64bc7a3d63ea25b6c36d0c520ac429e802521992dae2638537862643640ba45158f7a14dc28a87a88a6f2dac29b87868f6b05545e346878706005c014850916da396229bc6870f6a14dc85c87ad0eea1e9c3df8d7d08ca390a5e3c3130e812e4e750863296ef37343874b7589f6067a5b9c6090a1d21b621284270196176a3f5c1c902b639fa3c9c361216d) (q (ReplayFast.packedGroup 6 0x65627681951bee10b210dc21b22a208725dfcc4b19120b4463e4b7780924284296820496b713e47c684711e592c7e1b08e79163e0dd25acc36318c12d1e2848f40966f010c7038de716611bc68c086f0881311d42e48408966b0fbc6c84b3388e23872598c62906a10676283847501761724204819c8a37052c28d82ec965b09c46284b25964a2cb4665826f17c12cb6138826d17e12c966078cf704d634b2589ca4504de09c4663426384c632941324b118a0e3b7a297c36f0a5d045602b8445022a2bd257ec553006e0e3a2d4c5ed0b512bd605680f294eb15a4141905d082e29d24ccc2cf02991eb64cc81170982044c02581830f5929d61418dc11b6e091c1f34a738a9e08d45c24a21910611c44424999822e046c2608999162526561178994933f0a4c2d2499989822664086811b09ca1374213811307c6045c57a8b11078210045104999821a045c57e4995805e42d241fc10d1f610aee15d86069057286c4b78a3713fe413c48846938d2627b23a8c00517b231d41358c4e8e8b142474446ef874e1b0e2848ece8c87158c12385a48bc7178c51684771441178e235847310550a362b4828d1bb5102626b84d90dde10222d6c18b219d14867dc814a87db465c63d439b801e3c1a104c47d04110b1e2388d8d1f1908262838b770a3100b62f185ad0c8600b4312862906ae1d14361820905de0b1c50d863905463e2c0c586210ea218e469886370a0e13ac63d8a191b9a1c3c6978519218a0bd422c84c919fa0e6c4cf899508ca3cdc4cc439b83ba138429084e702b607246f5912b07363982104c6390d861d142f185ad0c86062c01686270412188453a875114e6280428384eb1b9a1c3c28c851308b211f42388a6d107e0fb4537491989924232476c4c31d7522f62e48ac68f03085418347458c86178c2d6802d14363d7c456471d9b9a3e52361c02d13c919260088efc89a3141c0ce85c901761342321c02d0c5228122f1c02d120d16b60168a1e8a4305ec83243ed98e2474c25680cb1de10e0627d8f5c83b3004c04a40a189960c4c1b08cc0805b00b44f8802d0c520d5c31284ef0c42190c16387450a4218dc31c8ed7039224044f689e313c2208c1b08d53168e34c43c081d9031613e42868e190d8638ac32490d7033a0cb43188633070216b405082550bfe154435386ab0d5a1c741f6864b0bc61742290c629005a190c2908643005a22f44b0862922b6290c6308a48917b190c314802d1232245c476818d0fc91d16321802d13c200b43a28313114d1d16314802d0e8a22f45928875031639ec6e686cc964b18a40168745117a461c4f648bd923222f45268977862638f23a2c36113c5148629090bb12ed190e3a2802d0c52190c86389608c870d7c32147458c520d5c31c8c910c7218dc10481cd03a21b1608b877e835f37ac63340df9caa2642016c6290c4a42843148357005a06bc06f8639165a34c40e882d305a2355467490a306ff0a4c83940df8c7218943138629214205ec06f8d311a7e419418582d305a2355467481db214641cc3998d4f140218dc6a985ed05063542152cebf0d8a1bea0d7c02d0c520d5c31c8c90805b0a94314835709de00b41bf87451e2206bc5928b3111123d7c4b74b31965e223a592c62906c622ac2838187033e19f433b8629063231cc50641af964a0c644758363035e24b2597c31919052c9643c836310dd1d163a2837f03991d161af84ef005a059c0e38b2b06ff18a4312835f01be00b217dcdeb22ad0826312862901bf4284708402d841218a41ab8625058e0d7c01680df13fa00b431082a50c520d5c31282c706be037c3a289fe841318a41ab8625058e0d7c01680df0c4e13841048e5907061e9430f876d0e663742104c62906ae0a9431282c7005a0d7c06f86090a1e240a016cb31165e2c941af8b350412138427781c702b636047dc86290c4a0b1c1ab830b1a5e0764255802d06fe3502104cb2f061618a431282c706ae2ccc10482fa96672cbc1858b31166a2cdc0db862906ae189431384e70982419468081dd1bd637b45998544966f18a41ab8c8285f734bc17d8d00966b18a48e04b338c2a2ea2598c2a50c521884598874514192cc63148a0a965f18a44f94b258c5243da3e0ce19033d0cae0249170854b2c9415289150c520d5c31b89730c5228441b1818701a21f0431286270c4218e469f8d5306160c6450188bb0e66057c5208a3f1a9e0cac2f884fb0a312c96152862906ae25cc4df8317164a0d8c596c6391a7d2cae08b81d0964f01846f5821c854b2c9c1524b29a1da1772593c3710c87059c312862921420c0a152c62914060c2c31282c706ae28441518d2e805b0c2c6178d2f054a051c0168043007a2ff45d2809b01fa01443214b258c52284258fc6c10d952c5e24d91c4961b17248368f8c8f5f19ac18347a98f521ebc5ad4b09837204640e74aff89ca125426e8f191b820f64215449783be126424b85b70ad2151257bcba90a8916462bb85908f5310043d4485990b21a32568c22b0681216635190308f5b125424d81488003000458b87ad00022c5c8398001162e2164431c2470c3d21660008b170092080c2b1861e8f5b09fc594470982363d8a29ec57b0a7900060008b268dc30f0c6c7400180022ca229ec499092e15747a7451d8b6217aa000c00100f3010c14284950936) (ReplayFast.packedGroup 6 0x62445b449f832635ec0e184bd0a15062605284c703120da61b48e2f0e1e1c4470c86771d6e0e460ba89f286d327fc0aa8313072228320c4c4c7014a127c71787110cee05d45008a030a0238bc387859919ea131c388867702ea1c6436a8e2b1c320c8c0d380fb1d422dd40cd911d0c66062401b85c901821964363836906f5127e05283fd96d627fa08cc0eb173102960528e1f07fa13f424f88bb0986140428b870f1c56166470c837102ce067c7568ea1033606141c481190c6513f628088d911ba232c26191750a2d0ff670f80a50a02127c28684c30a2e1c3c70c8e2b0fa223a446886231ee6062c1fe84fc8fa311c426185010a2e1c3c2cc8e191caa3ab46ee88d2893f22dc052c7d11c3e389424f8a3d1c5e389c38780a51551127e712849f1c5e1c3c70c8eb71422389e2808e2f0e1e166467a83891c5638641b881671d422dd40cd8633030a046605b85c51e22071c08c8428893f131c1b88501141a3adc24f868307121d5c51f8623224618cc4eb85c5019610a41498129181d38965158e2f0e1e386475b8a089c3f0dc40b38e8b022e35ea54ac583060d142e28583f88fa3131c280849d1c3e1f4451e8e2f0e1e38642cc8eb719ea2aa46ee840103351f461fd84c706e2059c87e849d1c4a38bc39584710e1e1c4c3048ee71c321ce475b8ddd0fa22a5430f85891c9e453a712ca0d1d6e1a0c3ab8f8d147d387e71b814a8d271a4c70ec88920ce22da3c7c363030e1e3c0cf46938d26387470f49b193621ed45004e1f898e25bc71787110cee05d44b14e1d893a38740a549b5936a41a44bd4e1d8d2625bc717872b0e1e182470c8eb7146236ae1b68dab18a22bde6f88ba918da187a349cf610d262bdc705c673151642cc8b34693830e131c280819f0cfa19dc349460b93da182c51f4af7a3d228341b690b91b56457c2c180d118a22bdc29586350c12187c6f88c6c95ef392c62b8af69c0f22a48da88a69c0b11c42fc4ded8b3e3d1a6eecea1033610140d64bff8b923a840d64a319e5e25923c9c18b0f25183e0c581a08b8f0dbc5e3432d9c5e1c3435b843914610a9e283818b0c460d846ee8e7b163e1b2c36686c11c3238ac37d832d1ee6387c31982a70b5602742e3860e8bbb141c69640bf84d202fc2ee812117fd377628391231d220df256bc609174111ae238846b15ad376e0ae81829b9b034475e46ed81b61bb26cac5390a7e17aa69dc0bb0dd9134605d840909a113562e4847509a9068e7158e1903451e6e48787598eb234ec6ca879b13d620bc27d8a391b933acc7b849eb86e2056c87e81c913d60714075851493d70dc40e48ebd01023b4a3cdc75913fa13ec50c836105fa1e6c4178d8f14711e6e6ca8d3b13d607240ad90650db23a4c78b85310a7207740ed879b1b8f35bc2cb4dad8c76326a6ccc4fb1ee136564b687591b1a28626c8c82f1b1f436c7b844eb89c213ac213468586c61a12354c6791c3203dc38786a89b1b0d8c0c591f09ae73acc28c47e9890a10a23f3c7e70fd23a4a6b7c08b20c134ee3ac838111691d663ac890e95a717ec7308f128eb31d6450549bd86e23844016863d0bc217ec2c487b79bea187a3accd3b14521d643db84fb12da28e47188e8d1c6e3b140e482bd105e26f485c49c78de22c447a38609175126f62f080db08fa3dc48ec8713016e1ce42fc814d0de21714025844508511ede27d89c7143218a46b7882f137a25b43db80d1147244cc0c98eb906de0f2c72f8bc71ee2036c38991e30e72275456981f11fad26f627d89fd147226f418891589adf46c44b649c79432271c6b78d72938f25b48d8882f147227ac27d89c722b1362e1859158938f0c5c18589c69ae720bc4f584fb1472456418589fc9adf1b644b647598eb234ea6aacf2b0da5354e50091b514b11d663ac8e99143227f4511c36523e51d666a9815f030e069c27d90b906da384418382bd0b0646a40e78c7d01120534025819f09f6386438791550a32132422c8759144531f663e821c9aa728644f591b513f934ee4878a0b1a7622d40a590b906da36ac2c1915f1c5e1c4c39c870f1c5628ec0688a3918a22b4c30f86091c9618bc2de85cb1c920d4c4ea4d4f8e1e455269dc8b51a7627f2569c5e10b1218742d085a30bf641c47a38ad29a7734ec4874d41818a3aba69dce2f0e321b546608a189a6312fc7454d2da1ae136488e4cc186260df2259c8b513fa38bc388867703fe27aa17ec30b06c2330473d84b509660bf43654d1d8c462c7a0bbc08b02ed339689e91a8971b359c677827118112c4e11a8ba4889308a45c640af80c612ec2788449015d27167a4839291473b2c5c148a191460c6418588a09147271418788a2948b2c4c68e8a4504d6339267ec531208933de02985771f3133a61e1899499970e141c3844f0a2932ee7bb82028583150c01582c10c0d32be8b7905e993b006c63ec00f029906fe05881be90b3027442c91ac819f008400980ce98eb00447e54b1985a62c62638c181189b00f40a34597989a165c62c4c4d98e2322c1128c4c98e308a41168c4298cf11f47e88d7298c30f641944c2f985e0c02628cdab21720ac4617c5830435303e0b3830723da3fe40e24bf18c4606b25bbcbe116ee37d47354b7796ee2f866418c7b05a20b4c64e90a318892f660768d8a84a309446e38cae979713b4271828121c9))) (q (q (ReplayFast.packedGroup 6 0xbe417b82f506be12e41d58b0b0982126c24c84e9059a0f2c59044d189a219cc41245658cfa0c1a268c37b06c2209a16cc4c30a02145c38987390e321b5472f85e105b2131623e849f8bf6162417dd0910c3d0b6671b882505b236a440d42d986de18a471b81930796471c09c8bc70d160b6403f8087005602b444f8716817302e451e40f59e8e03d20bac7331d9902e60408017093a02e40ba81cf093e057c8d48ed3093604cc17d8304893f1ddc0bac15b02ea0dc47088307093e451c3db449f82ea0dc4016863d02b60c1c33d8e1120f61a2c280849d178e0af415f9147202e187c7b38df70de23c8c2b28445089a38b42149053093e13144358adb15c611ec1c58b56898b036c24e9069138e1314336885b1afe2b3a24fc83d14be294c52a847b09a105d64ff860b093e05d2305c15b03260dbc72f8bc70c1614bc598827906b9182e89c84c1089a460436f449f93da182c185849e8cff0c4418589c082eb2a9c52f8a8b03160d840ba40b98102005c28080b90cfe3a643c5896e8cff02e433f444f8c5212f425f815d0056379c12d83f3018e13c41a78291016a0ae42ea85d7083603d42a285e9089d19fe4ff915b12dd02e633980b88cfb19ec785877f09ce2c9a33dc37102b6160c7fc821d038e019c27490528ce70dc4708815b1d3237d4250c307228e187a05cc9ff0a0202e41b0867b06f502e6506836f1cbe2f1c0d280b885b30dbc3148193238e397c34584b7049a18742bd85a1053641c42a283530b7a1c5a05cc36f178e0a74418836f0c52064c75c8181096e02e412684c50b46289205cca3f1cbe17841b786290326471c3458501093a02e433e867f0d061c0439c8757094219cc30489d720e2187c5d483530af63d1c6d18716817328fc1b786290326471c72f868b033a066c51580b70172275c1a981f10a5e1c5c15c85bd0e6609347f8808f228a04542144081802e020416c86bd0f761f16261906713691eee36c91b103920d5c4f58a010f2f2ddc641831113851af600b86bd0f2e1e7e36c81c90d163a4c78b85310a7207740ed8dc70f3d1e5e4b88a0f16b2290235ed1b106d33a6450084c30a02145c38680f71afa25c216cca3d0103005c16c83690102130c28085170e1e386435cce55146102061b485010986145c3878e190d161ae426185010a2e1c443728357098642440e486d90fd63c5c5bb861f13ce01ac0408caf0b1211dc73746b983921b647498f170a6214e40ee81db1ade165c72a879686d346c424e83690cf2057c1b68e11060e0af415f91a718fa1cac3048af68cf3130c28085170e1a03dc33c81871aea27844768a028cf325847cf897286d3424474c91b10986140428b87130e721c6436a870d01ee187c8388369094603442c48da906f61e941af8f390bc217ec23b846513ee37b44fd44a392ae35f44db43698c3e162474c91b10b460dec1af8f390bc217ec23b896922b627da16cc0170d7a0b643dd836913d625ba1b4c357066a0da44c143358db207243458b770f8a390216cd1b10cf21ddc1b690b91c220a8415e85e102be061c280849d060e160c63e8223033e19f433f86830d721c0439c8757147e182c4f68673066a0b64251908318a91dde24e882a8d7b005c35e87770f7728fc3cec4cf14191e2e3c78a0c8eef25bc39fc6d903921a2c74987eb0a6214e40ee81db0f3a16942cb46bd9d3219e4263c187098e27fa33cd1b112dd19ce2e586358c5e2b5c2fb44cf86c61e42263c3650fc9127e1be83fd96221b321b4c9b3131e34744bc40a5a17e17e200bc0171c3a005c05281d1116e0da478881850986140428b870f1c3246ca1b4c8b703a2130c28085170e321b543bb81930c520dbc1e584c30a02145c38c86d511520dec1be82f50616316c44f88a682eb46cc7558374802f029400b8175147a3d844b8417582ea005c1b48e2f0e1e386475b8a312172178471787130e721c3c7158e190e5618247b084c70a02067c750818507fa11f45d085fa87fb2064834911d10163414403436986d225bc8f48a0c86d325bc0c390b90bc20db42808635033e182430586790f7603444188c57223e31445198ba91e8d05d600b84c70a0212741b483fd1c5e1cac7b0870f0e221c643048e191c5619dc36a81750f161e244c2880d20d217741bd9159033e25d44af835f063a06144ac849f1d6e25f224fc1f11be218a435e8353069a09746908eff0e6647221fece0b12dd0da64d88673140105be33a847b02dd005e0e8801706d2059c1b891ed1e22071470484e9073a1134260439d81e601841834369898e0da200bc1d1093a18a41b78e5f1c6235ec7d4849f02a2229422283fd0296397c22284bf073a005c1c1873f21320f8a1cec1930c5212f474483ef1cbe179c2f4836f238e3f14725839d0d7a37b426743fd898e0ff451f8e2f0e821c44189867714fa05ca1fec50107fa38bc3878e190b3238ac0cd8ea11d8633d2452c36f1af605947d08fa91c62064c57a8717166241d4164889f86a60a6a349ca8f154a2a3c5488a8f08c62a6a27ec53b0bd506262cd85ea814b1a4c052818909fa227c0c488b8913f130c28085170e321b5444f877791521ddc455489f8986140428b87d18e261ce438c86d5117622a472f85e10fa20df41888293113d1f46452837d1cca412c18888b308ee227c77588ae8d8f03ac89444fd8d26) (ReplayFast.packedGroup 6 0x386471588bb0d0317245c9419b83361a04368878b9c5e1c4433b8a0103fe27ba368ce2f0e1e38642658701140638bc388867703fe27c2340c9f91c5e1c4433b81ff13d1066e72f85e1145628f4340862706fa1b343688e191c561ce40cd85890c3e18248418a3e833717ec2fb840303351a0614986808eef114428a46819cbe46c41ae87170b7a192413240bfa36232d471b80bf0d021a0c45c91b108e21f4428c4683a36222c2340ce5f0bc238dc30c86811c5e1c6436a86830eee330450047779c5e1c6436a870f1c32132c5af89bf0e0311c45ff46838d0238bc38987390e1e187c2c482930d0629040d189d88d0711c4599907f13b51a063408e2f0e321b545af89ba8d0337c41498a2d0d021ed454046819c5e1c4c39c87b514f2277423b904a817f18648d88a3f116e0dbc72f8e370c52064c51591c7017e19e671b867906fa1b4439c86cd1c5628f472f85e10b9218d205fd0710bc237c45d4861f210e162405f87c91512280453d8f4708da3b9454140bf862628f42e48c8d1a8e02fc1a989d68cf30c4c18e89c8865b01cc65a801714520cb434186810e0227ac33c470193fa282c17e8a5916b6296a340caed15de2a7c7c687550d023952341c017065a28a425986830cf319e4717870f1c5628ec5058f8d147119e6470867911c51a0e3cf868b0fce2d6c3e68e928cf32d6c46644b3802e28da196ca292362397c2f08a3709663a3406d80eb065a22d2259ca370cf246c42594679a36238dc51b88b50f6a27f219ac5c91c0903265b984ac80e7005c03981c90db2056c1fd91b113d6032424a814309720d5c62d833509f62ddc4f182c51caa31ec70c86cd13c20bcc73d4335a3620cd2064c9eb23621d6433f8a9f13fa1cfc3118b1f14ad01ce03983fb0d061254343839f019222dc380802d0eee059c1b890fd0c7a13043c586110e063d1c33c478b8a1212b47dc8dcf1b011dde1c886090c221c0c3bb88c911822464462477791560bf445347038a120e7c3438495072a1d5c889854521923bba380c619072312b445584fb1caa38643878517099222ba064c3fb0d061a1c38080c909f638bc3878e191d2e00b428484951d1213c41f8877707211af605089e281930fec34186870e021424381818f1f7236e4787916513fe032435e470387f61a0c3438701005a142424a8e8909e20fc4381877782ce0dc431e8a950bd51c0e1fd86830a1212543438701005a13c41f8839f222627fc38186110956151435e875789122e9a381c4ad0d791c0624a8619095a1c040c281910eae1c0c27d8e1a8eaf12540b3837121fa0da409e821309711c063808703072313ec2658e2f0e1e1c4470c86771caa0e42381c6bd13fd1c060b3837106d2071c075866a8d7b14dc2668a9115b20a9c56d4683802e19b233cc66b06d10a9e00b8313054d19ce3ac88de80e70dbc339801700e6387c33c467f8eb22bba33ec0cb01c60fcc12d8d928cf70fec33646798c52064c1fd866d092a142427883f3092a397c1b78673032614242dc85eb0b0213040b081650c5214548e38ee10742396409e8fe90a5e09e40df467381d634c408c407387f6005c039866d8eb228da039ce5f0c52064c24a850909e216e47a985eb0e2e06fc2bd807306b918c68ba8d768c4f19fc4e48317149118961388bce8c431374272842c8c1713a40e340ed81de03b48fb45dd81a200aa2b2c35f1e79143618c8f9089fb12e418244d19072450c40e416f8b1205ba262c4a1085210ac1cb8f00897313046f591a28947057c71a8ce48943175c800449f9c3238ac2ee43278d820c9a249c12502263ea2227cd810591103e120836986e2414217cc3530e2d06fe1b7819306a106766c28fff037d05d6207841d09e1037e00d81591e8502e66c688aa810314d427e4017802e020405c817501be06743e240df8102005c05c8175033a130c28083690a2e1c3c70c8f2f01bd06760ce82f90986140428b870f1c3227bc7cf8e5515510be60ce84c30a02145c38c86d506fa1344500830b13dd06762618501033a145c38c86d506f60bdc3398a0085ef0d84507419d82b6130c28685010926064c314836f1c6e0f2c50085170e1a1c6436a837b06fa0bd417c82f70e060eac260889f164505d605c8081002e05d40e7819d093e140424e8679235204cc708835f1b1d067626185010a2e1c3c70c819d089e363c1af91c11c22057c17184a0889f3cbc404419d8986140428b870d01ee3a64178819d08fa3a6431484c30a02145c38987391b1e0d7c79c85e10bf6162430f86170c26258c0d480d10f4a3d1c4fd419d8272130c28085170e1a03dc6be87190daa3a64178870f1c563864388850d092645646c78da905f20bdc25180d112e61e1425c813f0bba06741d5895d12d60d4c0f88b0f089e1302178c8251afa20220bac0b90102005c0ba84c5093e11f40ad84c30a02145c38987390e22124c17889bd13c23e7c50144c58986140428b87130e72397c2f084c5093d13461b7815b060e451c17d449f90463e7c41a4175810205d414e42d982b615920bac017010202e426185010a2e1c3c70c87190daa0b642688d8f06be182c34586731caa11f426185010a2e1c3c7158a6b0f8e127c31e86210c4e18940ba8630893f130c28085170e261ce42f0849e8c17056c26185010a2e1c4424982f185de14348ac8d8f05e2)) (q (ReplayFast.packedGroup 6 0x68e0b889ac8337005c039819b03461d640ffc1ff1476282c27d86a91d7d07fe0ff89ae8347005c0cd807313562bbc2678a9e8337005c039819b146e0ac485c8e9906da30bc51d88b50eb238bc3878a391c56068c84190df13a907fe4d68b5b131906864d78aef0cfe2a1c57884fb08e2390c6be419b947205c63368a3b146e27f44b6847121f245320b7c7590ce626ac54283131c2d04de8c08d8080e705c4039819a817738bc18c871480e701cc0d0816f017607fc1c8818b028600b434584fb073a0dc4708863d06d20b64109813705ee191c516439d89f637245004391828613ec4f98a0f05ef11f47b887130e7226f20ffc143005a1a2c413882506e2384431e836905b2084c09b883510662d6c416416f8176056c0a1816f028613ec0ff836105fa363c4f741ff89f607fc17b8a4f15520dd479e86d30992395c5498de1211e2a720ffd1590616278a0b7c82705fa208a05dc39d017613ec50088251ee21c3c70c88a91caa280427d8f710e321b5438886770dca29ac2c2837d0f6e0c645218619095a187c0b78a6481770e7427d8409086e0d846c780bb014207fa05dc409086e13ec1b08d8f01420e4446d80bb0f2510de21b88ab02aa47d435e443789f60e4421b831322b2283a21bc4fb11a21b4446543918c321ed41c84409904e028417e84090c321fca204c82709f602841c887f90da21fda0d0c0730342102421b815b028600b424a84c10d1610e44ff83711c2218f41b48067026e28fc51e85ad145504de24a815b0982160487e8143026d10e60ad8143005a1254260868b14d22a943e78aa706e2384431e85070b020da42c28067152e04de28481370bd611340a08d9e826f04dc2dc4437873a27fa204ca3f141a0fe61b08790873b12540b384c106e207448f681c51c1211341ce41a180e620c20cdc171002e01cc41784b30eb202ec27d84b10e1e386430781a115461024550406380c6113457a4171802e01cc0b8819b0c4d0eee24a839f0a120be66d091a4833712542e38e5f01b6178417c83bb07f2059c0cd43f989f6280423885190e1e1c6470c8e2b0ce21a046bf884487770be427d8e5f0bc218a40c9836f238e171c06d84950776056c75c868b09820eac2268dcf0b021bd41fc8437093e3dc423e87130e7217ec0c084a71e2910de3ad88608777171c06d8e5f03a21a0c7188e771f26210450088c702a211f48fa8c67192a478c523835310410be672f85c701b6125417c843702ce0eea21bc5051402210c2c28a8a85f3397c2f0862903260dbc8e385c701b6125417c815b0d1613041d5844d1b9e160437a8a7f15c23e4c42f8add08d20da432684b90b120a9c0478ea285f3171c0e886831c6229fa0b8c01700e6189c17c849500e6171c72f80db0bc205c421b815b033713042268d3b0a0a066c33c88648337116c0cd84388cf3141423885190e1a1c3c35b8e191c5610e43408866886f0fec2e38e5f1f260bbc0d280db03a234ec41984711942317c17a8c8882e301cc2e380db1cbe12540b8815b077713041d5844d10620eec574845f086d0eee28284750b0a10dc575417180e60fec2e38e5f1f26074441880bb077623945798313191205c42378a5d15b218646f88678877711d464a83bb17a90be631384950326171c1b786291cbe036c8e385e10dda1a1c0ad868b09820eac22685811b9e368c37a8cb505f2127c7b8847d0e1a1adc21d8a26893f2b9456f8de108ce3daa17ccadd15c62b84234843b0de61be424f86d513be0df417c830b14a91a1e37685c703a21a0c65a8a2b11620c4c8ac8a2c8d070dbc6bd8165032618a48e38e5f0d0e1a0a376ce5f0bc20dbc0c98629238e171c06d84950dda056c34584c1075611342c08dcf0dea32d4430885f0eb7217439fc4651ed6146237ac50922951bb61b781930c52471c72f85c703a235ec0b286ed0f6a1d6c34187f68ddb0dbc6bd8165032618a48e38e5f10be1d9c341c39f0a12070465491ca8cf728045438a850a0e16143ac4627905e19ec65a8a290176189c2c28aef0dda171a313c82f0cf628a435a8aec8b0b02ec20490ce87770a1414d432d862627fa15ac31913c10a9e24a8df10f5d066e37a8518817f11c428c870f1c3238ac340407380e632d419680bf056a00b40cd89eb06e218f42f082a707761e7c24a816709820eac717870d0d6e37cc2c2862707022aa2313ce2f0e1e38640b38f5f153a1c9c0758f1e8b0b38bc3878e1909961c041c08a10877722c45178f5f14110a9e5158a3d147e28340c58f691f19066e05f8073065a0ad41ab8cb503360a9c1dd8585140207fc36c81c90f2d161623886d1039232540938f16877727e450482fd13d10a9e45b86d90c4e0df43668a2b147a28fc7158f8d1419066e0cd82a71c5e132c3c5870f0f8a386438041ff917e280417e88d08337066c0ff838114cd07fe71787110cee07fc0508a4a856b125430c868302ce0dc483290fd09820da4181861f0b0a019c25c82b51be2168473083bb1e8e18f2341c143196a1a0c39f879f01a222c43d88e928e7f1cfc45b46838d061edc3dd87c59406028450847bb9c5e1c3c70c84cb0e02280417b89768f6f27e40508a088d07066c153ca3d147e27fc1898a0d1f1a3a4473d419b94fe2a5c57182a715c102fe1968073196a46c405f8e1f033622dc341879f91721b4623885190e1e) (ReplayFast.packedGroup 6 0xbc20b7c5090eba1d7c24a851918fe11944088815213a05048a9416b82d605bc27d915b1402066c8ac82b51c0d066e0c387f5108a20dc0a984cb1f0905be0ff816b92de13ec0b5816f140222344ba831922b105be27d87b51136362c445416b8fde2034286880a81bf191c3ac40a180e6029400b80a1028620bc33d915b03450286050840903fd028603980a5002e037c0d6816b0141037e41781a102de13544d640bb89923cfa052c0730336086c05d8391014a037c82a907b00ce0a94153c4fb1e5e1aa450742a5830e13ec152868514210a9683d80bf09f63cbc3c78e1914121c3c77a8c7f140d037e05280df140246d44f740df81be280c8da89f081bf02fc06f91b50f4a27e477a89f721e231fa06fc7a113d2278477a8d7d220e279a052c971014a25cc83d905500ce057c27d849501be12e4183830506be0a841bd8f3d0d961b4c26486c11cae1bec28c898908e23bd44c540dfa0f6415403380df0c12143c4b240df828204ec83d905500ce057c27d8df11752187c05f80df1e4e0a941af863b1e7a3ecc264848513450a96636830681bf37c424a82a70cd60d7c18282a1054a2592052c97312c202941ab8373238234fc1858962814b258401680df05ee0dd4052808b090e187471640a58946185430886091e7218742f0837f014a25aa1bfc4850f0e3d1c3c487830f1a0c2c23b858d1a950dd627d80bf12d61254284848507de3a247d1813b0282065c74b83831fc638643c186cd1b510bde06f896106ea18241bf82f706be0ff41bd42f78c1213ec79c861d0bc23e9417b80a58b9211c4052908286ff258406f83750c22182428a802d092a127c1af8f3908d614241bf85390b0213040ac815d1fd212c41ae81411bce00ac12d8b30896305ec5f0437f8bd6368c2d885b9099a0dfc1ae446b89f60bdc5668f2d21050dfe27180cb03290dd627d80bf05ee12b430f849f06be3ce42bd846a81bf258404484b106ea037c25186150c223ce430e85e70bd21bdc80d84b286eb02244b084fb0b463e9484e84b306be0dfc6cd83e708b2146438787191c3238ac36a868106ea26021bfc08906fe0932259c02d1f7e12ca266c3471f1e0d3206fc961093e0d7c79c84b10112187406f8583096709341498f8081bf125406f8fe90c76368c87583468963258405f8df10c3e167423584a3096243ac87944b1a1d612c21c1c4950a1212141f7886d1d123e8c1c18de6896304ec0a0896b092a142424283ef10da32947d18383005511ae24a80df08d63ce4251c35f093f258c4b483751c7631fa235c4fb0c7617ac6d1853b05922cc474b8e190e1e31fc4b442f79302269c17b895a80cf1254829815f00cd0e4651f80bb00e6066c10d896f0f3a12541c8905502be414c83d8066872327b48da89fe80cf0db485c8303060e2a5415f80670282379c1b1c36309521d1a1b1c307092a12e45d48f47054d034e45d81531d5247d41b18a508177066c10d807301a602ec1c880b9817210e60a98ea923ea431a1c8c3910871116e530821311d110e645d815323ea27c21c8c391073b22e40a991f513dd0e4627d802d07f20e7430486110c2a381c1b690b90bc20e448af80d111623d1c38188b308b622ba1cec3f91c0e0db405f82d9116102fe27d80be8177034c4b980bb06ae0e7421bc9910702226a1cec02d065a18243088bc9111e2d6c846843711290cb601681cd065a0e74447432d89f612542658e2f0e1e386474b8701065a1424256886d1d1213c42058e550d263252196c381131502ee196897b0176226a196c4fb005a0cb41b690b90bc210e430486110c2a0e448af8bc90ed222547a38703112e224c22dcc7f0e1a1c3c35b8e2b21aa41aa21cc2d91112132c717870f1c321c044b544378e0610da196c32d111110de2648892865b1ed44b140d3839a25bc069832d11ce2a9c2e08a5e865b0d5c19683630a0e144445b432d949a2cbc46740d3947e25bc0ff8a3d030e0cb4304861101a628ac7b4908281a700b438188b713da289418c84cd01a50cb685c85e106da0b6451585c9065a2e842fb432d8a0e061c3e0873685b314247dc8fbb025e0c0a10dc19b0286066c03982d9065a086c1fc80b88437102430c9071043510261fc84fb1c1e22a21fcd0f11c5d0cb60b589730c320cb4447889b073b2d6c44a84ad112645d463f432d9c5e1c3c70c84fb0d710286050832d111e0fe444640a1913a264c0508984865b38bc3878e1909f61ed472a897c82d71864838816b04370ac41b68e8121720c048af81690b06086c5d48145065a138c88a8de6865b42e41b682b10c522db41a88f471b4505ae4b9861920e205ac30f888909f6132c196857b0aca3ce2196c97109f638bc3878e191d2e132c3808785077625aa17bc4651aaa36a216cc19b035a050c51f879d0c3236ac0ffc8b72166061c0a9832d1c2906b6039896e83573cbc0d58e19096a353a0cdc017033601cc259875903fe1d6427d81ad135e0bdc57841ad82e206b43ac84fb05b20e441b68e1109460af40c0814d1e5e012c70c870f0a32116422d846b15ce0ebc1f1439189f611c428c870f0e2638ac39c90830c12187c2c490b90bc22cca16cc75909f602fc4d641ad8eb213ec0d682d905ef11c48bf42d994b22384109c15323e906b63ac89af135a226423885c9099638bc0d690fb0e1d05c60d181711aa5))))) (q (q (q (ReplayFast.packedGroup 6 0x38bc3878e191c561f1c1a989d31d4244744e78e9b14011f1e5318e9b13951f063e088ac8f8b274453b8e9b12711f061c089068f77034439947b78c32187a382c6130e09135e26b8a1a8c5f034473044d7943e22b426587b713a6135c30490c50e1e38ac31785cb05ed17d6314836f032618741e5824d09260a6a26bc7b706b2274c6f884cb218a1c3c3898e2b0e72135c17b8ba109f2172c2fa86330bc23ce41af904712cd135e26590c50e261ce43878e190e1a1adc6f890710c520dbc0c98e5f238e178430f85890b4217d449b8ab10fbe2dd47a384d7223117d62e585f508ee284a3dbc907143e0d4c50287b7115a062c717870f1c3246cc50c47b786a6281430c8df122ea38bc86284c911a91ed6438835310f11ec647e835312091ebe1a98a048f4f13e470984651ef11e9628387a48a07446c49543eb8a060faa3d2cd990e1e38647158d2c8f43005c4fa444f9d1a113a18ac9d1062a29da189c31310ea0c2c43b431386260c6448b418d831a24a23cfcacb002e25523cec9a1002e23da3cbc035203d1e56537831513991e4e00b89048f23005c480478f908e005c3fe478d9a8210a23c5caf503451e261b281570dd51d3616d83028dd7172c1bd868909a61d32039c31d00e5101e3758e2b080d1e1e30e824c8f0b005c4854783802e23aa3bec01712291dde00b89028ed3005c4394767802e23e23afc01712111c9e0a984cb1dd9183e30787268ebb12c4434475b984a09ac61047158e2a2d82398ca152222286a381c7030ef91c9e6af8bb10786355a38acb9704d62e0a381c0170fb50e1e0b08ee2870b0e141c387768e03005c55e40d587ba01042d280d51fca3dea37dccef181209ac69346a98d522dc237cc75320491bce20c8d5a8a4709a4132426d84da148a376c3bd09211b4608b8c988d9f04a464c46cd9aa21ef464c46c18242326235ec57b08811aee41486b9802e1fea291c5230d1a2f4a354cbcf01fa306217bc2f712251a4e02c874a8d0f138c35d450f80a6143a342cbe717fa08ac5b044e189c23762341c4e11e191a062718f288cff056c0e3467b88262e4233cca1b0ce7005c488466d8ac61d0a326cb97176a09bc5b04647844a351a322d1e71bf9190616b8d648c4f11ec3ca42e78c4e0b9c68046278c4e089c8db8cde8c4f2e0c1128ba48b9f0c8c8b645ad8b5a173c6a2822519dd1896030883e8c1f183c6ac83c5175d183e1df83c1176516e62dc8d668b9f173c2d645858b0a35822f2c5e519de2e0c11b8cde8bcb17941188233176517965898d448b9f08b41148cde8b8330e45e18271184116e6677826d1a4d16b66878cbd046634022d4cd6119da09c460345859a4a09b4676456d9dc2071a2b2c3ff138914563a483048a230374475450f805e01da286c6a3000d04466a88111193114162ba85791a1d1406803864103d50e961de83a481e303ec07844d183d6356a08fc26b023d133e2d5826f1bc9133613b85bd1975131e2de80a687bf014408080e08487047c7c38fee823f00d432240a784f6029a02dc05b048600ec08f83de896711cc3d344b197ba2182251d16b1f2e164a24fc56905064172235c5230d1a07aa22dc0371b7a0e3a223c2f51db511062228da28873241c4828361120503763fd80dd121910262048ac8816702cc6ef443792a625444a24409917a2ada002c00519310ff664c862518890f5e67882d11a690e760998f2287230e442e585cd15750e4656585cf15710e0e6798c0d04d634aa1bfc0c51d9205640ae8d4086eb005c50b433386660ce418143638b9228a2196c01714090bf600b8a1e85ef005c50e42f1802e279216cc01714350afe00b8966856b005c45642a78a1210b2152c227201d086e6658fb28427185c5d4420986e2303a0ffc26d10b106fe04d8b2c835b046c7c941a98be2360a0d1c629037d06860188a728337101457e411182221cc20b8c50119e905be0198ce2801b011c006416b82363a0a069c36d233d024604f8090817f15d42d440b988661792052c5b9088d02866d291dc80e701b45b74017814201cc0528017043605bc0e780bf030e037c24a802d09f602e441a8d8d01a6057c7699053027646fc0b5835703362aa2069c4fb005a06a4069845b217217841b68f7108fa1c4c39c915f0bf6162430f86110c2a03447a38a348173125401684fb02e206841ab80b902be3b4c829813b03360a9a0d0c4950342061c104839c82e313ec0b881a31e5e386435486cd0e1e212c2688c7f1eda21220d1c4390fe105c624a817103433b4c8df816a82e31fc41098822817f02fc4b98495005a13ec0e7880902e2057c7699053027646fc0b5835712e2066e6c7847d06be325431e83d7088246f20b8c17106ae10dc27d8f71065a1c3c3048e2b1792391c447417189f60db40b8889b0ada1ad430482d9135105c68ac8961063222220b7ca3f002e01cc05280a1043625bc51b8495039e05bc76991bf0f3a05ae0a0905520f6057c1b690b91bce05aa0b7c18713da22dc18c86cf0e4d05ae7088a95057e0d8a06fc0df105d02fe4d784fb105e1d642c289ac8143005c03980a5014205ac0b880bf02de13ec0cd915b140243c47b8419b944620920b7c0a100e6029400b816b02e2131c05fc96312de02fc27d8961061645644b840bf805a25bc27d88171032202c05f82fd1026203c0b7870d01ee) (q (ReplayFast.packedGroup 6 0x53c0cf908f1c321c3c28c8d9908ce2afa064c18b027a056c00b885510ae3ad406f80c9211e213c0b8885085c307840ed82ec829f13ec0cf814f01bd0ad627d8017225635ca0aac51308ee163487a4145802e1eac09e815b20ca0ea409ec017027a0ad47178155099605120aac15503a238c41c042659b020b2a12bc5ab1b5e095a0e0c4950e8904de09b86de82e71f24183417187d612bc163415582aa005c09e82b5099638bc0a2c7110cee05120aace1f070104f609e82f0828b3d6c4fa413d84ca0e040c6871704b618a471b819306de0f2c19180170f820ad471787130e7205140e885c71cbe39dc02f8af500c6112c2f08151097a11140e089f502aa0b84284813d0fbe1f5419a87e282ab38bc38886770e1e1664265801702e21d040b9838900d60f8c8958ca105ea317a0a2c38104ca38dc00b82b50f4205541498a1f0646005c3e08e5f0bc23a6c30c8e2f0e261ce43cc89cf028a149c4e6415584ca0e0415a8323002e1f0471b818d0a5e0ae438b825d1cbe1e8418a8a1902aa3a6c1498e2f0e821cac30485e10e261ce400b89cf05f61e54293cba116650bee00b87991c5e1c3c2cc81710712032c17d857b0bd612843f442e18a160fec3ac4145892a064c33e814505c204f41dc91e6814315840504315802e29dc0aa8e2f0e2219dc562872b0e82182418a8df1156619d4149885685c3186424a8509073e41c417c426587020a5c00b8e370646063429787171cbe1f042de8265004a0cc430c82e10be90e0615a801707022812292c0d10279019e82a80668a07063460a44db831a2fba1c2c3851f690bfe0c682fe8627005c189426d844e09b226cc0fb0c4d135e0c68ff4896b06347a642ed831a0bb21aec18d06b90d560c6835486af06341ab419589c606521fac18d0a4d0ea60e48e4080cf41ec0334361845e33da160c54105810d6653a8f1886a70a0c5e54331a0e244ea190c4c309962202174c9d3002e23f216ec99d002e23ca14dc4e31d0d079617e8914831b0794339818c841304a434081c683cb08240f2818d002e0a6c1ac8e9905ba23dc493836502ae0dec39d84c30286253a16ece99002e1e0c86982f709f2005c79e84b50dd623f214dc18d002e079448a8353002e1e0c5ac89048413063400b8915031a0a6c1ac862906460794104836d21721c148af87cd04260bdc00b82dd099621ca16ec5e1002e4314389873901a21ec47a38e651219082600b8209110a280484288f484130c8c00b8209002e21bc3da878910ed0a6e0c6801703ca24541a98017120a1da400b84cb218a1c3407b8e5311d507960c6801703ca1a2c190829b06a60794174818d002e050c345832105ba24bc40289270f3e253c1b084f51b1d0b7627c835302861a2c00b843905ba0c8636c8e9303921dc43e781dd03b6165a16ecf3d098636444a641e5831a07941ac8e3705ba005c4438927099614da16ec01705ba21ca172ca2110fd0b7600b82098996431438c86d51982240a0f2c18d002e09a41a982e503a207943c7892f0f6a13e426585170e3219c4190837102ce3c3c10481c505ba37c406d85028643132c28b87190daa0c820f2c18d05ca005c48a81d103ca0dc40b38f0f23da082478881c505ba37c46e784e909810b961a9818d002e0b944824321802e10e4728891c85cb063400b8915031a0b940b3836905261f2400b887311f2243c87f8b5e85cb07940c6429fa30e21ca0f2c0170ed2461c481418d9436287c26b818d053e050c0af8e990e9a0d7c17281ab120d063650d818d06a6079414b42e5930e23bc318899a85b7130c556418d853e135c1b3896705b606ac0c642db828606ac26c8f571265079650d84d7064207940ee81db0fc21f743e584f906a6274c3bd85cb0f4a1d94044824d0b12168c83787d283cb034426d829b0a4a136c1ac82db06620d7c26b89d3053e18ec2d18629027218748388733027e0ea426c83f50b8a0b9422c81e508c10fd61d485c322920fd456a839105c913664bf81ab123d0ea649c81ab0f390b9627c914d0e1a1c3c07b8e191c5618cc26c8ea11db223ba16dc52505ca136c1ac8f390c3a41c439985bd09ae084c7a38cd113a60ea4790875102ba0b6c59b43a98b4611842c489d3025209040908a4507522c9417a8a77140229b427c85cb20dd136e3d7832186460a7c1b98320875332fc689827117d10c8626d832309ae088c14f816d059e0d640e7826903e2050c1b38c85188e0c8435f868f1fee07ac8858bd1193e0ea465144db8646136a174c37102b61d3214fc4d70d160ba43e087d11d261f145468353053d1f1626b868b05d21f0474987c48fa3286c26b82e90db21f123e0c1e103be1f023e2c907143e281417b882906a61e944e947c183461f2a174ca1b143e0ba426b868b02861f0426187c5053a1f3e74987eb0a6214e42d242e989ae1a2c0a187c10db21f3c50f832306b2130c3e285a322563d643878e1917e2171413c82e905b63afc71c877b126e18ec31c8733058e452449847cf943e135c10986d90d16050c3e084c30f8a16242ce85a322563d6438787131c321ce475f877b15a624da3e2c61f0c1242323e0cac312661f640c58e9301bd135e50d87c50f82135c50287cd86da31423e4c49509711f163e28a1a87f30fe43ce47c7a2ea43123e2c8ad09ae1f143e084d70f8e24a41a982968f8f) (ReplayFast.packedGroup 6 0x76c31d818d041207dc6e683130dd61c5c0e18679019217d43188dcb087204846014209852e070e06582770506070c0fd863b03b60c4c37585f504123732189c0e30f81070e1498283019637441a984290252046c31d81c2861f0c4c43d891b061e247a171c32105c51f467468e8b1b0212fc1648119010117d608b80e703b637347d0804d023617d23e7c1db009a17d42b4853105051f362b48530864304f419047cb8f8a252c23189408f8b11dc232893c8f8303143dac19122691ec62a683c306c1170e18d89ce84d309a42e1453184d237a2174c2690a61034606882e887030e04174413d827a0ba239fc73f05d1009601282e88f5f09a487447a584d240d23d0c2691e05128625082e882f309a40bc435386a60ba23cfc2691629033e13480ce84c709a4131479d84d2396a3ccc26916511e561348cd08f1f09a46ff478d84d241720eac26903a91e261348e0c87eb09a41fa478384d239b23bdc2691a6d1cd613487348ef309a47a9477184d2425238dc2690e351d9e82682e8849309a4124476584d23f3a3aec2691df11d661348db08eaf09a483c475184d236ca3a6c26917811d261348db68e5f09a439745df84d2177a2eac5d505d10a3e14782e885070a0c17441fb83f60ba2103c269040d09fe13f82e885030a041744285850a0ba2144c28905d1033606682e884ef09dc174427d84fa0ba213dc27b05d1097612e82e884f309e4174425f84be0ba2063c0c705d107c60f882e8840709a4101429784d20a5a130c26904c1175e2eb82e883eb07d417441fd83fa0ba22edc2690bb50d76134835c86ab09a41aa429385260ba212dc25b05d1032e06582e88e8f24b41518924896312c46628ccd05a6331a286cdd30a191d1611590188e830e6c04b41f38b7a1512068c0d103e50e060688380827b034409e417181a205c239fc0d123411cee0688fc680570344015433181a20cc2322c0d10c891cce06891e68adb03442b6437f81a20dfa17cc0d105f1128606884a0877703441dd470181a2350237ac0d11e4d1bae0688ee08dbf034474940d381a2034a36bc0d11c0518b6068862c842f034410b46bf81a21d2235ec0d11bcd1ade0688d9c8d6b03447a3468b81a2392a33ec0d11cf919d606887468c8303446d0463181a2367a2a2c0d10a8914c629890e68c5712f40c1462782b237da2fac0d10f19150614382cf0eda2f8c2f1804b09be15040ad814b1cb2142484b45418bc6003c2a08f8289bf150430f82cf058a178c021829100221db45f1862b067a18f42e1907509be012c00785350a5a3e0c2fa8e5d133d17d63b68291067a0a746f881d11f521af421480f50b4a350a21ec63d087a41d226fc2cf09be178c0258e590a82052a2f1c2cf0eda04cc2a081468b8736c414845a58c8233b22ccca0114ee1724537459791420c3418b831b118510de4cb801711e1102621b8017081116461de85a48a8305ec735446188c22abc55e8463158d14fe895915d10a50a1e143835c85ab14e458d8b4505aa2ce229cc53916322c7229cc2d105ae2cfa29bcfa11c620b240d145278a4e300416a8bf88a4f0b4416b8bfa8a2f156c01c8233077e3e748c644b18962347c1688d1889630b5c16a8d1688e7090437c445f88be2efa233ccd519f20b4c670445f896211cc28b845f08ce2b8228bc75d09631de4258846508d2217a258c77910ba11f456e447395d212c42398ade8a2b00f488b430983ba07841b88167061113663d580170ee513562a1853f0a7233f2262c5291f8112ce06881df1ec912be1db80e920f90bc61788900895b2e54683823119850a461488bdf05d111be1878f9a88973c1436b443b845a164206fc0df079611741f5c70112950f2e55b80171289037e23280df08e2005c4a143a988ca11c4513438183be3dd219ac76713710cb60648678862b04a424842fb85aa310a171c4cb099221f215ec4f9057a3ebc3f6413d8196142409e42c789920b1a0cfc61910d900a600980290266145207ac0f5033d07ce0fa81f3042d03d625982e2803f426c00f80f485c7136456c846f15c102ce0598266858b0b143b6407f80fe376a16dc13305d90ad615a8368857b4534862847d0996221215ad0b91ff23a320eccec723b9067e2f188308313399c639402b810a01f43a4802b057a0c22012c0250032004401081888317119423e8800831343cc849406980d217720a7c47116663f6c8a6414588e243c48a6413d872a12b43ab84890c22131200dc01b03b103b6585863c819305140c9818901f604f40ad80c9002e03b483285c70f82397c6d380db0bc20eac6e7844d0b021bd40a786b51571053e00b847d1b321c3435b843b1582135455a40ed8312051409e80fb0b8e032400b87c1029e397c0ad9065031a04e4297871701da368c2bd82e30c3d062609e80c903120cb40ad84fb002e46c42e38e5f1b4e215406d85e1089a0eac39f8850831304f40ad80c9002e0cb483291b10b8e1f0472f818b105e215c7cf883b031a04e429787171a6e097409f82e31f8e062430f418b802e0b6c09e80c9065a056c27d90652362171c3e08e5f105e215c426912b01b617846e7851720d21304386883b09361adc73480ed10a105c60ad8f34829f005c50c89e51f3e287a0a2c0170192281206fc47108ca1f5c77a8ab4819305140c5813d02b613ec00b82b50192))) (q (q (ReplayFast.packedGroup 6 0xa3c1de81db050209dc1418001084a15a42a88b508ad3125424d84bb0afe1c2c80b829d20720f8c0948ed30291154625e830516962d0459d8b011646154c04e840505e6116c2a1c01714dd109625d83e107ca049c102829903e20a7200ac56300290a6610282eb0c3e081417580490ac637c41014205897608141f283e30f06091c13f8b0f02520a72102c03f048a10bc102428f884a0a3c24484e50976137414c842d0a86127c1f24543848e0a5214cc42505320a3c212848909760f9429fc2450529109627284dd05020a0c216428f89ca12ec26e8425084e0f8c1f08249051d14e6238847d0ffd055e0ab8cce8a6f1eec12645279f421cec35b45118f5e16c428e83ef0f31133e1e1835b0066483a0c5c4cf031611a44a544f7893604c420f44cf8316200a265cc8d18c608ac5bc4069897a12ec24d8068895f30f41158b68894308dc6a3448d8eb62f0a233c5690092080a06cc779067e0362130d1030bb903663bc873501b20982225d1ff0521111e3c8891a863b1afc75885dc84030c74100443b86de3ea2206c4f723550fe626c862c8283150c0a0411f84d6047a121c26b04850fd61b785368053008401443d581f61442162c2cf05890d4601987b0839308b42234171839205c2170c3090ea107be01c81ee83af077c0eb428b80f612ba10dc1e10c06151200ac2e107e9004e00880150026112a00dcd870036086a0a0c68b20e103de0a080f683e7092c089829c83b31af41a741d78af607ca0d6c10d17bd055e3b6835d0eda055c142835082af0eec3b6828719b2076466b815719b617b417b4157877633740ec8cd70eda0a1c66c848d096216ac2a882cf035a055c60f81d708ce100c2e8872d0e460a2c21d8b7f202e32e20ebc11b0b85055e1438cd903ae32e480b8b7f046e027407e83d51a92055c32743d582da0c64206829310a906b61dd81d919ae1234258876d050e33642f9846707aa0fec20281ad19a6307c1fc86a70ca6128418a8c4089430ef41ed8b7f046e45aa1fcc1ad2022307a1eac76d07760a1c24684b103b2335c66c85f308ce0fe404e82cf09960f521fcccd9005e00dc5bf8cd3024e405c1ed8cb9091e08b42bb8445099e307a1eac09d07f107663b68287091a12c41dd8cd919ba14e416783d50942076466d85270a7d076604e85ab20121a9c356869d0dba192c2e98cd30ac20f646368cb90e8a2dfc1258fe503b114fe04e853f19a600dc1fcc0c101f6170c60f80fd07f1170e22291cf0de114fe2b083d90e860a4c125848f16fe11140178c1f01fa0302250c3bb0eda0a1c66c83d5091a12c404e80b708ce128429380c1005e00dc5bf8cd3049603562b080d48a4f0eec3b6828719b21234258809d0997055c32c44a181f6040c07f8b7f1882307c12580571fa50f561fd840507a9123613c876c87f331042508b7e87ab100c66986b308cd0eee3b682d705a20eec1ea82f7037e09e468c41bf86a21db414387b305a20b5c1fc8ba3037e044c24641bf985a132c0938d39037e17bc1128d3d202e33fa265c4a1190112360ff845f84460a721fcc28707f21eca0abc6a302ae46521fcc23103fd0f563b6828507770d743b643518a4e132a03cc52306a201e41ab832f0c1a057c769823f060d0d4624289070cf218244568bc907f10656320838106a101e613f8293031a136429180790a7e0d5c30e82c10c2a18441cd8287050a06541dd90b90d6a123422f43bb892a0b047c18da71f6e093477f83d5211e117a0cac4ab0952184424a839b0c921364896819507763b448c28f83007a1afa03cc2c10a4618740c684d900fe176414982dd177e124424785c307de01e439f841d026200b427845d9a3a2023c0ac8df71f4d170e1fd8609050e0ca489684a90cf21cac3cd453f831a052a291c293039d134e02985d8890b005c24244cb97b60b4c5f24349877e00dc2a68348894306040e8434988020d22171c62f0c79025e04b8fe50e950b7629f80df05c60b72242c0df11d510362e188b885f7323c17d8c78823f00d404e811f0cba196434886a3170a147c12a43799962322416b8c4a86cb38e4250433388361032190c4e722720d42171c2e308fa11e44d242e3902211dc40b417388c2005c3e540df81be055e191835681bf037c3394153a27e0c1206fc77d02a6037c3c9815702be06341b690b9060e05cc64e9014857b057c183861f02e63274812415781be1e4c0a9815f066613641b690b90f020c1c0ab8af7095219d20abc01705823e7c48740df81be1dda0a9c67305821da418c815309963a7a07bc13b0bb9037e339836505820c2c1ae815706f21b4c72b8e1509a6061400b84d9210a3dbc28c80f701be221c17282e30579037e0c682c11ede1324016801712263dc4238846501be1f2c0e0893a81bf0634016835d002e13641908801027a037a190c1c1121503de1b2815705820c2c1bc86cb1ede13243698e571c2a134c28c8e3f01ee440406d8017127e244c2388465145236244a443138e1e1c4c71587390c690b060c682f0841300c40f341c38c76070c19085230eba1f342fa8d81041219e436c8717062618dc06487c10e5e177c1658dcb01020b0424287ce8f831c5c7878439061e34fa3aec35d0385148e3ae87650fa20d7429743218c7618dc0e183210b7a148c3b28191096d0c860e187cd06410d4e08b8d808643) (ReplayFast.packedGroup 6 0x6340cb819d035604940c441ab849a18ec2c18dcd0bd604a41c2419d8b3a1e542f582910c7604842934197831a077c3a687590eca0064008836f0a5e124c0cb82b90a6d06560ed81f9032a3bac35a85e90c26190c30f41979b7e0dc40b38630832b07c42f082f70cf2032448a84351219062631d8dcc82a70634149810d098a14c4148414f86120dc478781671b9a0d5c3c08fa1033a071407590750a3a0b2c0fb81ad052504d678782b302ce0dc46e581d10e021b140e182930eca04a408b8305038e138c28840f9943603d60648906814b0a4c19a4097844e2eaa015c1311e45007e07c80a5026a00ac2d1861d0356025c160818d06ae0d741438323066e0c4407a8c6d04960a4c0a781cf003e0b24177838a829f06ac30e802b0b4603e4052835706ba0a1c07a83110bc20cbc19c83f9097a0b042c48293039e0b741bc843d09e213cc17b85fb0e7a395c28c867881eb0c441978135031a0b040ad816705920b4c1428293178e0744222814b0d8603d41bc40a581f200ac2d1861d0356025c0c68357065e0c440528e8b1b9e13042079138814b0d5c18885a309b2029426e814f18ae054c35a866a829f0d741ab831109ba04cc19782c1031a0b241499075039e0b748608378814b0ce42ce818d029e44e430280a50981053e2ce824106b103e6015861d0356025c2ce835706ba03e40d1852302ae0b02015c35700563ce472f81888057187404b863b0056065c3a18193031a0d742bd80f90642087c0d1829d029e0d4c7d0414f831a053c16440f987020cdc71c402b8c76025c3a1857b050e0d7430e81ab0b1200ac1ae82850c760634016829d205e03e471c82c3029f020484583af090e136428a81470516177207cc63b0bc20a1c1ae84d90a8a06fc2dd819509c60aac17b84850cf2287c0a78a14805709e40c6832309b20b041778c570d6a0a7415e81cd0736192480a80f900560e2a0dfc18d17c502ee00b8967142602ec33c41ab855e09fa0cbc2b506ad055e17d81570776314a0bdce8d04c9025e1ab85630aba157c2b08097035616842cf82a7052e0bdc79c818d04f20a1429682c1053a13140cb815905922cc425884e302f62cd419a81bf05f5065e14e91df031a00b48178f3904f20a1426c82c117c60cd459882d50962138c09881970982430459a867d037e12143988dcf06a906fe0ab81bf062e0c342cc8cfa854f025c0c685a10356157c15e41ab86ae0dbc0c4c35f090a286c48381ab12cd025e1ae809706ae09e4296818d0346168415a8be2812f15842af855d0ac614b4160818d039a167c0a5839b012e0a9c17d813321422f8c5db8337189a0c8c1778a4503123f241c542a786ba06342cf839b1f9216843a0855d0abe15842cf818d0582158c0e6814b012e0a140c4827906ae0c8c1c582ef0b42165a0c4c11b239e124421f82a6812f0634160855f0ac607342cf814b092a12741cd85610aba06241bc85a1012e165c1ab835d05de0c8c85c8279202a0ffc2028b7b05ae2da2202c405187a12bc2698c3e880b0b5c118856519550ffe65b82d7189d06260e6855f0ac60b0417d81cd0ac2157c2ae8563058206340998bb7189a10a41bc8bcd191a321c5b78521080610241e084f3086e062446b438b8716310c6348c17191a31641368b6e87170e2c16b8c77183a2dec65b826d18c90e2e6088c3d095e094461f435989b2315c0a98545097a140a1aacb871a36340c6708c3104da3532169c32f20e9055e16b82d302ad0c461978f38860b0d5414840bd878602f2147c0310ec63fca09bc137034508de1178c3c845b08b411b8b7c8453228c11a8229171d02f62bb859507861c8439286db0caa0d6c05e850e8397072c002428d9ace1b846ad40dda056005c06e424980ae1772000c28f0001005611c829c800312f425d81fd092a370400a800109ca13742168a29049212443d6848b08ae076c24c842f0d6909263d48b03160e0ffc582420f848e0a5a00ac28308ce484443140018002127c24a849b00920054107828308ce08e41238223051a127c24a81fd1b82120409091f902da0fec5a58af9169e2c8c02984ce841f18ac0a4401580020a0c2338239097612f40ed849f00920054124820f0f5a01d2107c4e909ca083a124c239048e0a0c25d84970eca161a00ac2830ee20b7c2338239048e0a3427484e7097612dc1a784970c76161a000c49509360054000420f816a01a200ac04905be0532000c00116862cf400a82c104fe0b4c9088b5c802b2d44000c0010472428c0fe861f0afe190a000c495093601241ac820f051e00545808277092a07f46e0800109ca13742168551013a2c8c57c8b4b04922b445a0424983fa0f0c5a78b53048e19b200ac20f097a0c1427284dd092a07f46e0828f085a2c8c59d8b4124220bcc5808b4b16aa2be420282d314f2291c1e18015169d083e27284dd092a07f46e0828f085a0914851820f0492187a107c20f048a109424a81fd1b8209dc0008551071612f41828310884b12540fe8dc116950c465a08b3b16460c441798542862323ec498831112410a3e1408cb32422187a0fec1fd009a125424d828f06b306340a642998ade1e32147c28f05d607f424d8df6851f07f4147849509760d645a8428f83fa0a3c6f88748851f17140fe828115fe187a102c017128d07f6102829903fa07c416f8049031a)) (q (ReplayFast.packedGroup 6 0x30e40b080cf044608fc1258d611ad2344405c85a70b5e029a067c013013e2ed40608c3919e200bc8fc81d502c20fec6ad8223047e351c01c855b1a22401c80f869b059e0f5c36d839d093a0e4a04fc013018230e4678802f0062027c14a80cf23f2088c1fd8195034607546b38d5b0a9e15d41e18e0106b5068e009822304823444803869b0d1e1b6c0068d5b0ab60e4c02181ed093a26620cac013187217840178d61224e04042198851002e200204fc01304f634a404f8bb90d4e1aac34886670342359c0ca81eb1ab600346b0819d88660f7a0cac0130355038601780748183004c61c8cf118160a4406080e1176a03f40a0c02f0d750386070812d805e092c14e40e1805e117c00980e11ab6359c6788c0b005e04b45da80fd00a20f0c03a917c825b00bc096823f053904d6017829c825b004c6788d67181600d40178d11200e1a6c34780751c4503860098cf11ace153c6058035013600bc6a3823301c22ed407e80510ec204b403b83bd026a0ca46b6412d802633c46a38233181600d40e9864f0ca218fc347812d231a0b3c6fb9062826b004c07e8d47006a026c017874f0d2a197c64c831500ea2ef2070c01319e200bc02083db2112344480f832920c5030600981df1872302c04d85e1005e358407f843301822ed40708d671ad20d246ad80411a8e08cc0de8d11047e006e00d881e81c3004c0608bb51872302c6b080ff013613fc0a08d108183004c61c8d61181603fc04d80c11ace004c6b08b5101c2088c11386f91a2103860098c3916a206f42398d108183153c2ba85f1046a0f14251402f802606b40608d67033a30e40ca8bb500a203ec0cb81291ac2068c60583c522d6193c330809b01c2004c0ca8bb5033a30e40d18c0b035a03046b38197025235841e2916b0cae1bf40178cf10a9e0a4421884331ad6368c2b985948183004c0178cf101822ed409a81ab8462351a09ac013026a06740d1802f01822ed42b08d5b0a8e302c6788035187206ac0c6c3c108023fac8b540c1802600bc678819d1872068c605809b01f6049c27f8d611a2203046b581418c8e06f2060c013033a30e427f8d1100aa049c6b081350ac2092c6ad81a3181600bc678803501f61314218840101360384331865b052e030209ac013034600bc1488b5108e6344409a82230526351c0c68d6b0b7a15ec0eb8765028218ec30e8d5118ae418c6f1418d8026067461c81a31816026c07d81ba826b004c0c68013033a30e45a884731a2200bc67881a31816026c07d8227026a35ac0ddc1bd035504d6009802f19e22d442398d11044e068c605819d18721d0c1de916b0c3a19446b690630d1e2a6205ec0550f7d00be0098195176a068c60580fb017a3444017856f0ac6356c6748d66817b06b411c8334805f06ec00981a3181606545da802f033a30e40288049035a03ec1019211040e091c6b682cf05be351c6b38d35017a15dc2a582f30bfe356c10881350d360ef43838dbb1b8106f602a87c283770a4c19a81ad8026063400981ad1ace088c0dd8d110456351a0ddc01316a21be20d6c013094106ae3678d608347004c360419d80261b42053c0a71a5106360c68bb4832f004c64c4195802606360928c988317004c64b418980262dc2002c013000905de00983fc82e3004c5b340bb81762e240b88449170105c611a8c1282cb00ec051824882c3047414a41538b0219d20a7c20f050504de2db85da81bf0b34164825b03f61772057c2b70bb901e603f80f6803f099c6c28f8880270d74009801f00f2037c16080af066a0c5c18d88ac81bf0a741ae827f04f20a14143801f01be04a40938bcd191631a46218b6f046a07fc64640df86ba09e41428013015e007c06f8357039a0c8c5e68c8b18d232242a4809d0be6100c12b40df850e073464640bd8a9a02f205dcb89046608b2009c01306ae0d741b78e8d1b02007c0c6827923b6068a009c32d015e063400f814f036e059c0b0816500260d5c1ae830f1cbe02ec72f861f19123fa4222878a8177063407580810175004e0a7832d015e007c0a981bd037606dc25e8151031a13641ab835d005a397c1438137147a004c075808101bd004e22c8803031611d423d85270796004c4a0413785ee0d7414384d9058211f409b850b02e21fb441786ff100905c622c80eb1b9a004c3e2413782e203ac09b41718316070429c4153829e06f40db832d09b2007c49b8935050e1164238846508fa20a40758dcd08c2004c55a414f815e0d5c5958e7681bf0d5c0c681b7017709e41fa40af81760cb405740bb803e0d7403c829d01760bf405740bb815e037c00f850705ee0b6405d837508ca45fa09bc4d902e604f41d440bb82ee02ea06fc2bf015f241c06f88eb0cf2053c05784d902e102be0a780af02b60d5c0c6802d06de171c31e8da700c6113409b414f815e241c160890f20760c2c48140af803e187c1ab8ec5031a27ac19d80af1ece15ac746836b0c120a1c378839d0e560bdc79c894f105e178422284f91ee20c4c2148362815f3a340c9815b1b4e12a4057407980f2187a09ac0530d320c7a041c1950526063436c814f0a7616f42d885e70e2e04d414881530106136c0908619070e05220a7c19709b204d4041818901d6054a041c18d001e020c6df824d00861e54148413589b2063438b86d9029e04d4090844a8313) (ReplayFast.packedGroup 6 0x4c61b40d780263082067c01317850306009834e817b004c1a340b980263492053c01318d5028e0098d26813f004c60c409180262e92031c0131a7d016e2e5800280ab004c5a4404f8026357a022c17305ed00fe1f783b4807b004c64a403b802635a201cc013188900d60098c82806317cc001402f819223fc499401581de1ad4555400f80260d7c1a38366801b0cb421c40098d7e0c0a003ce5f04cd000e0a08013002a30e40018bb503e600246b340038026000c6b58015187203840068c0b000e00bc5a881031ac23264222816b0f7a0a7404091cd230200c4056806315ea003c3224031802635446888d2905221c5c0f8905105960c9469a40098026005461c800d000635ac004811521ba091414840098026005461c8057000e34442bb8039000635ac070800d1816358464c87bd1aa200ec6788291006a388c7ff868d0d2e0c8c6e986b10dfa351c17a809f039200c40048d5b0552010469a84b3056e0bc201dc02f0075005600980e1001a302c0038d11005e015407e8bb5002a00ee122829c802b004c0018d6b181600bc6788035002a0a741258d671a8e016c3468dd3039218ec6a8400d8026065c01d8bb501c2004c0038d111a8e08ac02980031ad6131c694828119e200f46b3800d18721ef46a882f504161a6c347820903d60b3c83183d71ab612ac1ce400d802611ac0808d5b001a358201ec1a101ae1a3201dc013032e000c6b584c71a52001c688802f01c20a046788015053a092c6b38d470aee153c01d8d510f7a30e435282cf07ae06045db403b8026351c678803b05ea30e4106809f201500ee0098cf11a8e089417a86a504a2418c1eb83231be900c62a783bf0a2e11d42c940158026191a003c013000635ac0179017176a03840038015003630e407e8c0b1932004c0018d6b202e2ed40178015003630e40288cf1228e359c2a7829d044607440b6828f077a0f0c37984908037004c2c1810f08820a42003c013000635ac80b8bb50b0635840818101181630e464c86251b6a2d946b383c50026358401781d105ee1e8c23e915d002e2502001c02f000e006c00182390529000e0098d11003600bc14a8013007600c45da803d1ac200e400382471ace35e41e2803f187202e40de851f00060d8201fc013007a35840188bb5000e091c6b383c5007600fc4ca8c0a807f004c00d8007007600c45da803d1ac2091c6bc8d6706a2356c026878e8077004c0188bb5003600f46b08007020604046058c39008a1e3a018c01b000e00bc29f401b802600f46b08039000e00bc5a8804f1816006c01d8103176a326413b8031048a00fc3de8d292132351c6a885af013a05fc12a8b270d4e344434e90128077004c003803b176a00e40178245103500ee00980911a22004c0038277007634a2048c039000e00bc11c881a8037004c0278c0b007a358401c80070bc200bc61c809b086603fc05e8d1100362ed4028918f04ee34a200dc1db007e08ec00d404f8502001a01ec007007a038413b403d802600e40038d29032e04d4122824704722ed46b38d110a0a00ec80c86a10dfa00f40278d5b0a9a0f0c2ca404f800e00bc026856f0f12375c0a181d0807b004c0038d29026a09145da82391a2200e480c869f0caa1a6c6e2803b048e14140cb85af005e0fec14687890832302c04e8259007a1ef461c80fd012235240d3816d039500f6009800705be420201dc0130072001c1408341013a302a003c0070073088c09a4007807200c407080068063004c2bc85750061001e009803b1816001c01c8cf1007a359c5b28d11009e1a6c3478ff703d6418c6308d5a809f004c6a38039014e33c201ec013007200ec14880ad007a2ed40038cf1005e2d442a781a10d1a1a5c6e986fd0b2a0ef41e18d5b09221054205804f014602ce27886290165028e00981b31931013e00980ad005e1dd4868804f2006344201dc013007a2ed4003803919e2038401d827b0d1a1a5c69486fd0a1a34445b28d670a9e15d42ca8013005e0f0c7e18d5a807b004c01c81f31ace00bc03a801319e2153c01c8d47013e00bc0f4868d1ba60a7411f8d110a1a37bc0888d28800f004c01c8cf11a8e001c11982250063359c5b28d10800f004c01c8031176a015c678802f007a028c6b380070d1a092c04a829507ba1342003c0130146359c0188bb5007a00e46a3809f00ae001c25982f1007a00e4017813904964262003c0130d46374c01c802f1a522d941258d11052a001a051c013007200c45da8d47013e3584678854f0aea17c47d5801319e207a40f680350f3e302a04fc01300ae0f5c26c803d026612cc0b2829080b7004c67881eb1c46079c6ad8d67200a418a018c013007233c4035803100b6027c5b28d111a8e0b9c2bc80a30ab615646ad8d6d0182079c1678df907ad03060098cf100721a346e980a79bde1b32051c013054a0bd4366409f802635842f08d671ad2153c3dc405b8026358402d8c0b0206050202dc09f007202b402d409f802600e414880a300b700bc3d0403b802606840f58d67001a356a01cc013018230e4678802f013e2ed401d80a704f634a45dc86a70d221a740678d61025a344402d90891ace0f6c6a3854f1ab608cc01c8b84825b004c3239006819f004c04f8bb50182029c13d8d2918722ee435686c9035204b46b340a78026178404f8bb50182)))) (q (q (ReplayFast.packedGroup 6 0x46c0fb80e119d20442080c0b1018a006c07e86bb02e2004c0948101021e03f44ca818a82031aec00d8101002505c60a781358162031400d820f0006004c09a810100e904d609a81f903ce07a403a80fb132904d603a80fb023604d40cd86e30cae05c40708111045e143a0b8c19b0dc6195c8b5813784460a5a09ac2090b1e0842080c129046d031611c8296816301d406282b30596006c058814f0025031606285b70f3a031400d8013032e05e438d91ff08363bea062c075026a000c00d80c50162004a062c271041e06aa058c1290311011e0808103019d011608a825903a5006e03a80b10242048c02282f7003632cc01d84c70009006e0588229024204340918047008a000c17b85cd0b9607fc26a8421018a104c09b85610b4609042ce801b074e01a4317837f09e206648b281710686135a09bc0030076131c15585f3055d02c6022800305ee172c2e681ff016206f40bb81ad00060a942f985ef04f204dc2b0857b04d2368c008908b0ddd06f643187488163011400182f70ad648440d68203026e16f414b80b10c06086c0eb8583049902c60229211035a000c17b85cb0b9a07fc101813704d202c43b281770379080e2f6861d04f106f6270863b02fd05de0948176826f070c13881bc808b01d409b82030492159c8ff87af08220ba429885db082e0e541d085b30652187c321822d09ee011437a8452826f159c09b42038ace080c02583a68407080c20b8f7c840709242b3820305ee04dc298822d058a17c416082078b460a5a101c56723fe0e64101820705d637c212cc10101fa0502124c42323fd08161f282d483ff08141c841d5832e07541e181fe8477048c03a8280846f06240c583c303d908d60fc83510411036606c826284530bdc090811d03120cd411a8003024600f42f9818b196608a211accad045300e41188034844f00f40f683bf0315003e16f8301001d087e8dd84c0842f0f9c16a420b850610a2100c3af05a9007e3ab801f04be3932052c45908da02920fec25d04b6085a0d2c5e70bd21a2c198417b8f0a285208cc11d035903d615c81d881d73f6411a823681bf12540fe8dc08117022c16a4013802603461f482d4811f023c16a40a987de029679b82d48037006c33c40838f26281200dc0f505ee0344022808300361df400b82d5120a19e448684c9075a1e9c33c84f901be032c05485e102aa0292054c017120a19e427c862309923ef43878e2b0c66171472386090e221b9406f877301d617b41e3838910da1a0c4878f0b0e3e02a436f844681d713247de87130e7213e40aa904b01490346041801b0efa0b5417b80d10d8e037e00b89050cf20b1c48540d185ee178433c84f908ee055428983350e2644c414940a9802e2414481829f0cf1020e00d877d002e0b541b7825123623ce406f8e8b02a212fc0418459008a3c6c08c875905ca005c1498335040219dc38891371221020e1b780df1f52034479c825904a2006c3be801705aa02a476a8493025241d46d184c5089e15ec041804f066a133411440a986de3a2c25f8fa91e7246c412881190252429c78d80030eb21024149890310e613e405440df81a2006c1b78f3904a203ac6d1857b04b241d40d280e7049208ec31481171f42087c06f8083066a044c05d40d186de3ce4128801b02ce3a340758a951b45006e00b87fb0416006c1b882d501a207443b791ed0e1219e423c803c81a30dc4184816706d2034409c817b044e18f4273866b027e1cea113c36902f6050c16a8ff9042604fc1d390890e12103c009417b86e20c240b3867f0efe13a4335813f05ad03461b483711c22059c0168b170c7a42f4167817b202a180c207861e8037082c1b8816705aa18a412882590b8e089c85c80250b7a0bdc6e7847b09820da415a80d1034e398c00d420b8d72005c488877d05aa13e47ee87190daa082c00b843906f5082e16a8fdd0e3219c436a84c9002e0dbc2e38f3901b63cf41be911b034a21cc481815b05ea082c85e40a981520cd216bc63b217a43041c242d58ebe284a169c86d04c90b3e0ae8dd4859b368c0d640138026183a165c0130c990b26009848c858b004c1c14229802608a2161c0130b590b0600986fa857b004c2e042b380261c52157c0130b710aae009858483b3004c0ec42a980261a12134c01304d10a9e00985e4854b004c2d442918026178a147c01309bd0a360098dac8517004c2d2428780260b9a142c01305890096009802484ff004c354427980262e32132c0130a35098e009826284b3004c297425780260fb212ac013240d0946009871681a7004c069424980261dea11dc01321e508ce0099040845b004c664422780260b8210fc0131c6508460098be6841b004c65e420b80262c8a104c013181107fe0098b4e83f7004c68441f9802630120fbc013186507ce0098d2283db004c64941e9802635620f3c0131a1507560098b4a83a7004c61a41cb802635720e4c01316a5071e0098d628387004c60641bf8026326a0dec01319e506ee0098cea835b004c14841ab80262e0a0d4c0131a65069e0098b4c8347004c69741a1802632420cbc01315f10656009834c82ff004c1a5417380262eb20b2c0131a8905860098d0c8283004c603413580262d82099c013179d04b60098cec822b004c5d841118026308a087c01318b503fe0098d4281c3) (q (ReplayFast.packedGroup 6 0x76c026805d0ade037c17c83b9213e04ac12881cc80c3046c065827900b218a40f8821900c209dc06f841f066a0bdc0ca8117015d086625a80df0c52107c0f8833500b20bdc13b8195022e0864057c4cb007a17bc1464059822618a40658127051e01342b781db00b21ca402ec1d9226a02ba02cc04d0ade01f402c805d1b4e06aa147c0cb04f30a0c34040c9848e078a011c02301e5001600280c8823f001408f4275800a1d1a121c005048509ce002830e84e300141ea426f800a116a061c005018509ae002887284bf0014441419d800a243a0a9cd970c3d010e0fa81e2807f14d4294826b0c36097c2ce916305ee136413181bd02a6010c06382710e6600fc1378187033909be23d826e807f00fc6d3805f01e109c62c0803a82a7097c17b8263037a14d4294826b0c3614242ce916309b21a04214842b0d860e840c383f308f609bc0a9803a84df001426c8733201a0f540e9426b84be14d429984d90f76187a12fc25f085214d42948afb0c3e0014223825f0852374409e804b055a45bc1488f7a84bf0bdc12f826380b6079212fc1e3019509660e7803c84af11ec12ac1d10079092600289068407218c6e8415f81c22c2a019c15f006505763378739020a3b042fe407b82ba01ec0c1401782ba080a002c0171436095450a82491432079400280830f8e13240c38b7310d9092600b8a1b098603e41244255802e286c1068017143613ec07c85190e1e3864797896684933cfc4b3423588f600f2117c2f703f3116423d81f9045b11a4049422981c2085a112c417074908762bd85908437092c0f142118b2215f42bd8edc841f11f433c40bd84ae02f40414177840205dc0cd420d88e20bda0fec13d03f907162b3853082cf059c1b891ed088a07120f7c3ef03dd025634984c1012a05c2103c56b0355080e08c84c083ff0a340d041fd81c206720fcc20108a907de100821683e7038431741ef8402114207dc0fb1efd025607d809483cf03ec37641b181f606c2079c0fb01e5073e07d81ce83c703ec14e41d181f607420eac0fb052904ae09586ba82f305e435d417782ee1aea042c0850d75023604686ba80fb01f435d408b81161aea065c0cb0d7504a609486ba8237046c35d412382461aea08bc1170d75049609286ba824f049c35d411d823a1aea0dec2930d75039e07386ba81d303a435d40e381c61aea03dc07b0d75039607286ba8227044c35d41bb867a07f2007c35f001d03ae03580ea802b007400a40c984de370a019c541051d00a62618032801b00341b34027804e00a2002c0c9000902561de809483630ef424741ab877a0e9a0d2c3bd074506761f082d483370f8c16a419789060b520c6c3d905a9061e1ca82d482f3122416a4177890e0b52042c08505a905c61e882d482df0f3c16a414f879a0b52046c08d05a905161cb82d4827b166c16a413787a60b5209ac3dd05a901f603e82d482330ecc16a40e187620b5206ec4d90a8901de03b889080eb29c400b892280cf1a440f74005800a005c4b3806713ea005c178846f115a01d479c835f18b901d600b81e505ee051450a85090c521254752839f01ba006c03a80e10a621d6408c40dd802e07940a28a150f5643c427d8d990a261aec09e82d4800b050c00b80670c52259c4fa87ab115a0734754835f026a0cd430c863d06622ea406e85310b7a001206ec067002e27d44b38135066a22b4754835f0e4e1eac79c81a50526037209ac0171d3622b2033c2bf030e005c0f2871d00ce22b2090c4bb216104462d182d4812f12b404b8b8b0456339a04bc225012d04363a9821c8113022435d41018a3a0b3206cc1b101b103d65b483c31891038604487a481b306cc0da863081af12f430540cf88c6024a058c5450c8203d203bc01710dd011e30e82da806713d4774401b8066006c26380470f2a00140908074803700cc00d8075024206fa00dc01b00ea00cc0908188803700cc00d807700ea04840f68033021a048404f803d078210cc16a8d8701270dd44864077812600ca023c01b0066024c0094033803602c40198b63008e01dc06781010376035c06c80e1002608b42ae8531058a10041e0809b01fa10cc0ce86650cd21b74374838f071a11fc2ab872a81c3040401980d900ee02c406780d701fa038435d40d980ee02c406780330202035c07e86bb008e171412782730d5e1cdc088845905ee17f42c480d88223011c2db801b0f3a004a080c0750202011c00d81110026036606c91fe8223040402385b70f3903662db801b0836122416a81d501b1040609b80770162033c01982c901fa1aec135801b03e6156c5b1818d045a03860948254819f011c7f88077006601d408b825480ef01dc062c0fb00e901de35d80cf0162006c0fc801302820f0410382d4808f02c400d803316c6000c06280e100260a940b783c10dc6195c0808111008e0af4028813700ed04465b2829700ea084411180fb00a601da080c00302de1b8c32b83c104e2040c08082bd16ca0a5c10682230a1d04062a9813703190386019817700e9033e0948132818b07e413881ba8067031400d80e100ea00cc00982a9048e0cd2019c45903c604d42e280e104ea1abc39b80b1018a0844029801b03f200cc07d811b019e053c1048235078608bc03b864f1ba6401c2fc40e18162031409a8101029e006c009807501f6) (ReplayFast.packedGroup 6 0x14c40de8335202a0192026c0a102563b7425f84bb009a021600d81bc809b0cd459380648077028403e812b01ca0bdc03186c3010a06ac026803b01423b3c27982f700c6178413481bd066a055433c4085814204ac294852b0ade06b43a681bd066a36d4032407d822e02142b7801b224e0fbc038807c810b028404286c3022e449c1f7807100c606ac008804d04d201f2042c117224e0fbc03885670a62002403ec1bd066a405405d406980360022031c069022607bc03e8d95010a022c089812505ee18ec35b80630cf21194049407d80d2044c042808b00fa02840468075037a0cd404a842909d607f40f285c50baa175c13e82490c7a0d7c26c809705e20c5c1bb860905a5025e2a280b10d161c1415d83730f6a177204ac069010a022c03e80a1011a06f409a818702e201d404a81dd20523f5418e409585860cd203ac009041501a603480d1011a00240de8335042e12fc25d84b9017501a60468075014206f404a8009028a0cd403480af012e072437c40af866a0bdc00182870bde069c37c40ab84ba020a034c5d5066a01a437c8286812b10a404a8283066a066c25f84b9050d01d604680a1015601d40688009010308a40804075898a02042bd81d70a3a01d421440ab811a06f419a81ef1ff205dc0048286811b023414b40a18196047400d408d811a006a04ac4dd09ca109a03ac009035901c61db80e908a101a624c813d01b901761e580a907d5012e72f8082803300640c683890cf200a40ce84ab0c3d00fe0c580030bda07fa00cc03f0252006402581ab0ac200d6103861e803300641d081e68033079c01a803f0012106420a840b035a077c24a81d1039e056c02e8069003201840a1802c8033073c00c8d8500b101a619f8e8a80bb12540e780ad036602ca02cc1e7036203bc555403f80ba00fc004804b006a016420c81ad015a0ab403481e304fe092c30f406980ba00fc0048019037a049c19a806900df3f241434069855a187a032c0eb031101660258009034a0e9471084950a52079c02c405d8096105425381a4807f00fc0f3804b007e0e9429481a51c42002424a805985ee06f409383350b1a04347ec403f855a012c01a803f0012106420581ad03be01640de8127023618a402e86bd04c1017631481df00960174034861f067e0d142b08f390c0e075a02ec06503061f241324059835a078c12e81df00b20d14198916e80b3078c0ab876705e100fe004804b006a00fc0f38419035a077c1338d850a5616fc0d5849503623a2409881990bba1cec555403f8246012c01a8009035a06f40938267066a14ac29981ab0b22125408680ba806b159c11240318c32081a013c05701e5003e037826a801301342b7802700b200fc0078dd103b60174018800904e602440de828103a209540818bcc8063003c2b78dd105ee009c02c803f03b6187401a81cd00c600c40c54035805a00d48b691251b720da410a8f0b094a063c33a403581060bc47878273012203fc0b281a3078a0a8c13a81f708ca01d2013c00f007e009c01a800f1ba200fc0e881bc806b09cc01a4027801e01c4013400981a6096c0dd836d0011009e01f81cd05ee013400780591ba2009c30e8077831608ec0de828304fe000c0b585ed037d009e30f823d004e051a038cdd104720da2031c1cd007900fe01f805d00e2018c094407180ba003c02c86270305018e06f81cf02b60ab40a784c080c3073c06c84f0807f00fc02ec00f040500fe141800f00ba01342b7803f035614243088060807f003c6e8805d007e013406f8187011e044464e914117da07dc300814d18ea04c433d800f1ba206f42f580f3045e0112030c281007e10ac1f880dc80bb003c6e8856f009a0e94088815280b3003c1228dd0801f003c0f2817b05ee1724141800280630a0c018400f80c201342b781db00ba003c0e680590356018c07380e30a49018e030800f039a0174065806307e6064413b80b480c7003c02e80cb00c60a0c094868080c70134030800f039a076c375804d01be07c402c856f03561424007805d01960a0c09482f700c61b0c897803a80b301740bc8061001e073406581f1009a076c17b8059050609dc34091350ada1bac31d80630075016606f81b7214602aa007c05d0196018402c81f1050609dc04a800f01be0b7c05e84fd06e5003e02681db02a202840b486bf02c60fcc00780b5023610ac2848148801f0cd4026856f030a1a040bc812703561edc0c48fc900e2003c456868900ed02861b9800d0341025613b805d019601340ed80950dd606440719134812b07c4851861f00c7037c050406183e2013406f806300c2022c0be809480c707c4851806300c215bc0ed861f027a18ba055c4c102de187a031c28100c2018c02680df002e076c09c85dd07e613c40558191015e073c13f40af82f209e2030c56f009a0182031c56f009a14240d581f1066a10842718059015e01740458277226a045c0718ed3205a00341b9817303f608ac03140af8ade013428481ab01be076c09c80170bb901860a181aa80b3016402ec1f103c50166030862903e201342b780df066a01640bc84150816049c0d584f10326050c0e6818900e209aa02cc0cb0c5207c4026856f03b60a0c13b80590d020654060805d02560ac405785090356046410c836f0399086606f909e815f1a0406082b10572))) (q (q (ReplayFast.packedGroup 6 0xd60008007000a073c066801901f6011c11b402b8002001c0028029039e107406680c700fe00d424d8159027204c40c1808f036200b47444029800e0014066802922de00ac01cc02d02e900a626c8679033a001c00281e509f202dc22c800123b2146438c86710212014403587130e7207c417b8223019a031c00c83fb005223fc30482d305b605b42ee84cf006e17ec2f08058806f044408c8204806b13642ee4019800a0062012c323004900be36b8082801b0c8c0064027a0e2020a011c23301050086191907680230adc0414007800a001c2eb800103c600440fa81ac802300440568005000e000400c85d70022008c01086211bf6397c0784023888a1312010c52b1c9a010c0d64011805e001400385d7004e06b400c829b0d0614ac00081d1039e19fc0f1863b0046397c0e0826700220084109814c805f001400385d7004e00040f18223003206b4017857105ee0a6c2958617073e052c63a91c304ce00d40d8801e806b001400c80070bae188414d86830a5a329c5f1817f06be00fa017c0010b42078a013c007000a07d400bc1e30001001e0038197004d001e00b8037026600bc04d809f002e001c2218001006a03c402f80571b4e060c69040378362000201ac099005f00040038017000a00641fd81ed026600dc061865d0d2200640f682f703c6088c0f580390192091403b4007802e009c00383f717ae3d1425f863b17b1001e01a80270002065c00b80050032001c0648236800f005c01a8001000e036c13f400788b2001400c8001004e0bdc00b80330e7219bc01a81e30446065c1fd8107020a00bc003809e805f171413e85fd0786162c07a824318dd001e01380ef088a110c00b802f02ce00d400081e3000a0064341829b0c4206b40e080070a6614ec11087870c7a087c26d814a806b009c00b800103c608fc122806b0446001400c845902ce00bc00680330cde041c0f68039021e14040ff403383ca1c4c8a68678805f10ec2228e5e804f005c0998005003207b400083fb0362078c111811118aa062c01c854d04ee09bc04e80a6803f001400c800107f640341388c1118aa306a00bc017003e008e00081d1039e008c27786390cfd008e00081d10362073c0ad80050032008c274829b036a13042ea863d01c217aa011c0010362073c0e8867f06e2009c011800103c600040e881cf0cfe056c00280190222081437b8033097604647db824c804f00040e881b1039e056c00280190046078c0888205097604647db82770499008e000808f03c5007e00b8001039e001422c819707de007c1af863b0c720dbc0da8371155604840e090cb0666020c85781e509e6008c01381e30496187c3048f3101f1009e0f1824f04ee00960418787050a0bc417682a10cf23f74193870c8047073c0d681e3048e187c3048f31005e19e200fc00103a2073c0ad80d70cfe13bc860863c802f00040e881cf02b62c2400b8443088a03b200bcb09000207440e7815b000a00640d8801f0c52009400b401f800207440d8801d1612073c0ad8005003200d400f8017004e00ec7318306802f000400e80f3002e0464076401d803a008a01ac00103a206c40e781b31612056c01a803b8c7a057c1714035801a001400c86371ffe005c01380550665009e0108011000a006400081ad168e078c0f8814c802f000407980270232005c10284dd09ca14f42164033800a00041fd863b06e20dbc8eb8033097604dc19981af03c6088c01a803b038608242d780bf0aea2f146f28bea80772fd45f980bf17ed00d6002800107f600d401d80fd185230ac05f8c2680772e745cd80bf173d00d6002801900020fec01a81cb007602fc001403b977603f461d4035813a00dc13780c30aa6153432c8d150a1a35c2019c0050032081426080330ac604f43854033827a18741b24005818a000601a8033000a000401a8335024e0a9a002c001006a0bdc0bc845907f6010419a858d0076032c00c820903d20a0c13b8037000600140514041806a00ce0938084800300d4000817903ca17142c482f708b20132000c0350082032c00c8683006601242b181db006a010400c8179025206f40008277065608742c8819f05be15f402781d90c7a130410f812f029100ce031861d05e2010401a812702520064436814b0066060a031c041037a0cd401a8127025200640cf806f009f01ec69040418b1200d417b817908b200ee0f285cb009900d603182f7006a033c17b803b03ca01042c485c500c601362fe873d1cae3f7c33c4041849200d417b8063019e00ec01a82f700c602840208223037a1ebc00d851d022608fc0448245038e013c07f814103a60584135812d0b160c643cb404185ee0cd42c6804e8077018c01a803b00820bdc19a858d019e013a020c2f704c606f201dc03b037a092c00d403b814210a42b080d500c616442bf80a1052e01d41438334806b018c05080350076092c108855d0ac210a201dc03500c6028402084290ac200ea020c03500c6157401dc085042100d601a8013006a018c0928226806b018c050803b008201343618034809b018c17b803b009a06f419a858d07de044c89384510756178403583890b8a17dc39e86e70792132433c404d809a044c893804100c6028414b808900ca07143614065840e0992026c299001100ee03e803b0ace01a41f78071009a) (ReplayFast.packedGroup 5 0x140098589001a116400a4013800a187c30480130eaa395c00c401580121cf472b8014803700342034019802a19e200bc0a505ed005620682f68027420c17b4011961a0bda000c00123a9003e0008fe6801b172417b400b88ba0bda004c5fd05ed001e00082f723fe016a002c17b00030bdc00081e3001600240038005001a02a4008861e801b00640008005001a40340ad801d00160024003861f030606e4009863d01da0ab42b581f2801b000400581f900290016005800f000e0004047847b04b2021c111800b001a0014004861f0096005c78582ad0852006c0f88021001a001c1fd8141025a047c05c401b801a001400382f10b9e03fc0d4807505a204b200bc00d000e13ac018802c801700240038001002e18ec0f18019011e187c23d82590302001476b82ad001500660038001041e095200bc017001a00140038074802f00340048007002e07dc0404017802e00240038010802f002430f4015801a001c0228000801f001c000825704aa02a4116400d85ee00240008007001a095c30f800f030200461568012801f001c0008235001b00040f1800707f60034234847d045a1c0c02e8201001e074400381ef000a0334004863b03ee149c085400f8012001c0478216801b001c01e800103c600140668009000e074404780d10452085c0a28421082612ec08c84d90c5e0182005c4e30021002600480190036003c0b680070016045407f800105ee005c0968231002a0cd4120816100a61dac178858904b2084c0a18369027e00340d5802500661a940ae400b8002002c17b400f80320bdc0038001001e0cd400f88ad00da024418d82f10c3a083c17f401f85ee003c19a8019000e007c07f8115002e08c4096401f80020cd423e81d100e6097a007c01905ee0444000847b000e003c08a401984360002004c00905ed005e00380011966091c0ea80748023001c27686870512109a004c0090002002e23d811103c5002600280090502005413d8289000e02e407f812d034e000c2d58555002206a400582f308e60582008c00903c20a0400a82f100221cfc1448003000e069c09680ff04f602e430e86931bf60bfc0e9823104da0cd41208160802b001c00a4009800e01d400480158c3a0052004c00905e2187426c80270baa00043dd81e28013001c0008429001206b40f180ab0ac2138434080230222167401782f1055a005614580fe800f005c0148019003e067c26c886d0c220e7c0038005018e000409d80f700f231c40e78037002a06c2014c007000a006400f819f092a03348b28039000d007e0038005019a00a4015814b1a4205240f880350002073c1118197003d)) (q (ReplayFast.packedGroup 1 0xc00a80130b121574000800f0b4e16dc2da800b0022002405c80ff0c3a0a0c1298737051604b435380670035002e002820d0016005c51940158cf2) (ReplayFast.packedGroup 0 0x7940028007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24960 : (runProg 6 (evenMask 217) (s24960,get4 s24960 0) p24960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h74 h78 h87 h88 h92 h96 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have good : Claims4 f s24960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4761 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R (R (R Z5528 u23 23) u87 87) u120 120),Z931,Z931⟩,⟨Z1956,(R Z6999 u92 92),Z1956,Z1956⟩,(R u113 Z2924 113)⟩,⟨⟨Z178,(R Z4915 u78 78),Z178,Z178⟩,⟨(R u88 Z1133 88),(R Z5685 u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2072,(R Z7351 u16 16),Z2072,Z2072⟩,Z3456⟩,⟨⟨Z360,(R (R (R Z5102 u23 23) u78 78) u87 87),Z360,Z360⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z6066 u30 30),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2336 45),(R (R Z7522 u30 30) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3710⟩,⟨⟨(R u74 Z602 74),Z5250,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6783 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2613 113),(R (R Z4184 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z988 u87 87),(R (R Z5551 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1987,(R Z7073 u30 30),Z1987,Z1987⟩,Z3105⟩,⟨⟨(R u1 Z213 1),Z4940,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,(R Z5739 u120 120),Z1254,Z1254⟩,⟨(R Z2178 u10 10),(R Z7371 u16 16),(R Z2178 u10 10),(R Z2178 u10 10)⟩,Z3506⟩,⟨⟨(R u88 Z393 88),(R Z5130 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1439 u60 60),Z6358,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u49 Z2492 49),(R Z7597 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3794⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5275 u96 96) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1775,Z6833,Z1775,Z1775⟩,(R u124 Z2669 124),(R (R Z4370 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1022 88),(R (R (R (R Z5582 u23 23) u87 87) u120 120) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2028,(R Z7296 u16 16),Z2028,Z2028⟩,Z3318⟩,⟨⟨Z270,Z4991,Z270,Z270⟩,⟨Z1296,(R (R Z5772 u96 96) u126 126),Z1296,Z1296⟩,⟨(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),Z7406,(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123)⟩,Z3589⟩,⟨⟨(R u74 Z500 74),(R (R Z5160 u78 78) u112 112),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1507,(R (R Z6534 u30 30) u92 92),Z1507,Z1507⟩,⟨(R u113 Z2518 113),(R (R Z7734 u30 30) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3843⟩,⟨⟨(R Z773 u111 111),(R Z5347 u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1850,Z6872,Z1850,Z1850⟩,(R u113 Z2726 113),(R (R (R Z4414 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4879 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1089 u87 87),(R (R Z5648 u120 120) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2054,(R Z7315 u16 16),Z2054,Z2054⟩,Z3382⟩,⟨⟨(R Z323 u23 23),(R Z5043 u120 120),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1342,(R (R Z5828 u112 112) u120 120),Z1342,Z1342⟩,⟨(R u109 Z2316 109),(R Z7447 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3639⟩,⟨⟨(R u107 Z551 107),(R (R Z5222 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1573,(R Z6722 u30 30),Z1573,Z1573⟩,⟨(R u113 Z2551 113),(R Z7783 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3995 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5509 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1884 u108 108),Z6938,(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2787,(R (R Z4582 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4770 u23 23) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R (R Z5534 u23 23) u87 87),Z936,Z936⟩,⟨Z1967,(R Z7004 u30 30),Z1967,Z1967⟩,Z2946⟩,⟨⟨Z184,(R (R Z4923 u23 23) u87 87),Z184,Z184⟩,⟨(R u88 Z1137 88),(R (R Z5698 u112 112) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2088,(R (R Z7356 u16 16) u92 92),Z2088,Z2088⟩,Z3465⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1412 u123 123),Z6118,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2360 109),(R Z7531 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3739⟩,⟨⟨(R u45 Z627 45),Z5259,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1731,Z6788,Z1731,Z1731⟩,Z2628,Z4206⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4816 u23 23) u87 87) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R (R Z5560 u23 23) u87 87),Z993,Z993⟩,⟨Z1992,Z7103,Z1992,Z1992⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z4967 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1275,(R (R Z5748 u120 120) u126 126),Z1275,Z1275⟩,⟨(R u74 Z2200 74),(R Z7379 u16 16),(R u74 Z2200 74),(R u74 Z2200 74)⟩,Z3522⟩,⟨⟨(R u88 Z399 88),(R (R Z5138 u78 78) u96 96),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1488 u30 30),(R Z6414 u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2506 113),(R Z7601 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3810⟩,⟨⟨(R Z746 u16 16),(R Z5288 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R Z6843 u92 92),Z1782,Z1782⟩,(R u49 Z2682 49),(R (R Z4380 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4850,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1031,(R Z5593 u112 112),Z1031,Z1031⟩,⟨Z2035,(R Z7300 u16 16),Z2035,Z2035⟩,Z3327⟩,⟨⟨Z286,(R Z5000 u126 126),Z286,Z286⟩,⟨Z1304,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1304,Z1304⟩,⟨(R u43 Z2247 43),(R Z7414 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3613⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z5172 u78 78),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1514,(R Z6570 u30 30),Z1514,Z1514⟩,⟨(R u49 Z2523 49),(R (R Z7739 u30 30) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3866⟩,⟨⟨Z808,(R Z5358 u112 112),Z808,Z808⟩,⟨Z1861,(R Z6918 u16 16),Z1861,Z1861⟩,Z2748,(R Z4496 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4894 u112 112) u120 120),Z139,Z139⟩,⟨Z1095,(R Z5658 u112 112),Z1095,Z1095⟩,⟨Z2059,(R (R Z7322 u16 16) u92 92),Z2059,Z2059⟩,Z3390⟩,⟨⟨Z333,(R (R Z5052 u120 120) u126 126),Z333,Z333⟩,⟨(R u74 Z1352 74),(R (R Z5843 u112 112) u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u109 Z2324 109),(R Z7453 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3668⟩,⟨⟨(R u107 Z558 107),(R (R Z5226 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1598 u23 23) u63 63),(R Z6764 u16 16),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u113 Z2555 113),(R Z7788 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4056⟩,⟨⟨Z905,(R (R Z5513 u23 23) u87 87),Z905,Z905⟩,⟨(R Z1889 u108 108),Z6953,(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u127 Z2830 127),(R Z4688 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R (R (R Z5540 u23 23) u87 87) u126 126),Z960,Z960⟩,⟨Z1975,(R Z7053 u16 16),Z1975,Z1975⟩,(R u124 Z2975 124)⟩,⟨⟨Z188,(R Z4927 u96 96),Z188,Z188⟩,⟨Z1146,(R Z5720 u112 112),Z1146,Z1146⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z7362 u16 16) u30 30),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3491⟩,⟨⟨Z384,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z384,Z384⟩,⟨Z1418,(R Z6266 u16 16),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7535 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3760⟩,⟨⟨(R u109 Z659 109),(R Z5264 u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z6800,Z1755,Z1755⟩,(R Z2650 u60 60),(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4821 u23 23) u87 87) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R Z5566 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1996,(R Z7131 u92 92),Z1996,Z1996⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z4971 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1281,(R (R Z5757 u96 96) u120 120),Z1281,Z1281⟩,⟨(R u43 Z2212 43),(R Z7386 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3553⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5149 u78 78) u96 96),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1494,Z6430,Z1494,Z1494⟩,⟨(R u113 Z2510 113),(R Z7697 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3823⟩,⟨⟨Z751,(R (R Z5303 u112 112) u120 120),Z751,Z751⟩,⟨(R u107 Z1818 107),(R Z6850 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2708 113),(R (R Z4390 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4861 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),(R Z5606 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z2044 u111 111),(R Z7304 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3352⟩,⟨⟨(R Z295 u78 78),(R Z5008 u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1309,(R Z5792 u120 120),Z1309,Z1309⟩,⟨(R u45 Z2300 45),(R Z7435 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3617⟩,⟨⟨Z512,(R (R (R Z5183 u78 78) u112 112) u120 120),Z512,Z512⟩,⟨Z1518,(R Z6586 u30 30),Z1518,Z1518⟩,⟨(R u49 Z2527 49),(R Z7772 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3876⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z5380 u96 96) u126 126),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1867,(R Z6924 u16 16),Z1867,Z1867⟩,Z2757,(R Z4548 u126 126)⟩⟩,⟨⟨⟨Z161,(R Z4906 u78 78),Z161,Z161⟩,⟨Z1114,(R Z5665 u96 96),Z1114,Z1114⟩,⟨Z2063,(R Z7326 u16 16),Z2063,Z2063⟩,Z3399⟩,⟨⟨(R Z347 u87 87),(R Z5065 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1361,(R (R Z5858 u120 120) u126 126),Z1361,Z1361⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7457 u30 30),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3680⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R (R Z5231 u23 23) u87 87) u120 120),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u127 Z1617 127),(R (R Z6770 u16 16) u30 30),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2574,Z7843,Z2574,Z2574⟩,(R Z4126 u78 78)⟩,⟨⟨Z920,(R (R (R Z5519 u23 23) u87 87) u126 126),Z920,Z920⟩,⟨(R u109 Z1924 109),Z6963,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2846,(R (R Z4737 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4782 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z983 u87 87),(R (R (R Z5545 u23 23) u87 87) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1982,(R (R Z7059 u16 16) u30 30),Z1982,Z1982⟩,(R u124 Z2988 124)⟩,⟨⟨Z194,Z4931,Z194,Z194⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),(R Z5730 u126 126),(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7366 u16 16) u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3498⟩,⟨⟨Z388,(R Z5116 u78 78),Z388,Z388⟩,⟨Z1425,Z6306,Z1425,Z1425⟩,⟨(R (R Z2459 u16 16) u64 64),Z7586,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3764⟩,⟨⟨(R Z665 u78 78),(R Z5270 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,Z6812,Z1770,Z1770⟩,(R Z2654 u60 60),(R Z4276 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1016 88),(R (R (R Z5573 u23 23) u87 87) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2020,(R Z7141 u30 30),Z2020,Z2020⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z261,(R (R (R Z4975 u23 23) u87 87) u120 120),Z261,Z261⟩,⟨Z1287,(R (R Z5764 u96 96) u120 120),Z1287,Z1287⟩,⟨(R u43 Z2225 43),Z7400,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3566⟩,⟨⟨(R u74 Z488 74),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1498,(R Z6494 u92 92),Z1498,Z1498⟩,⟨(R u113 Z2514 113),Z7721,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3829⟩,⟨⟨Z758,(R (R (R Z5330 u23 23) u87 87) u96 96),Z758,Z758⟩,⟨(R u107 Z1830 107),Z6863,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2718 113),(R (R Z4400 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1068 u23 23),(R Z5639 u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2049,(R (R Z7310 u16 16) u92 92),Z2049,Z2049⟩,Z3372⟩,⟨⟨(R Z299 u78 78),(R Z5031 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1332 u10 10) u30 30),(R (R Z5807 u112 112) u120 120),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R u45 Z2311 45),Z7440,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3632⟩,⟨⟨(R u107 Z542 107),Z5196,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6638,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2531 49),(R Z7777 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5427 u23 23) u87 87) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R Z6928 u16 16),Z1875,Z1875⟩,(R (R Z2781 u120 120) u126 126),(R Z4566 u96 96)⟩⟩,⟨⟨⟨Z165,(R Z4910 u78 78),Z165,Z165⟩,⟨(R u88 Z1123 88),Z5672,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2067,(R (R Z7343 u16 16) u92 92),Z2067,Z2067⟩,Z3451⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1367,(R Z5994 u30 30),Z1367,Z1367⟩,⟨(R u45 Z2332 45),Z7477,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3688⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R Z5242 u112 112),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6775 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2588 49),(R Z4144 u78 78)⟩,⟨⟨Z924,(R (R Z5524 u23 23) u87 87),Z924,Z924⟩,⟨Z1939,(R Z6982 u92 92),Z1939,Z1939⟩,(R (R Z2864 u24 24) u64 64),(R Z4747 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4763 u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R (R (R Z5530 u23 23) u87 87) u126 126),Z932,Z932⟩,⟨Z1959,(R Z7001 u30 30),Z1959,Z1959⟩,(R u113 Z2928 113)⟩,⟨⟨Z179,(R (R Z4916 u78 78) u112 112),Z179,Z179⟩,⟨(R u88 Z1134 88),(R Z5688 u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2076,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2076,Z2076⟩,Z3458⟩,⟨⟨Z366,(R (R (R Z5103 u23 23) u78 78) u87 87),Z366,Z366⟩,⟨(R (R Z1409 u92 92) u123 123),Z6074,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u45 Z2337 45),(R Z7525 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3716⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5253 u112 112),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6784 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2614 113),Z4190⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4813 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,(R (R Z5553 u23 23) u87 87),Z989,Z989⟩,⟨Z1988,(R Z7086 u30 30),Z1988,Z1988⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z221 65),(R Z4942 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1255,(R Z5741 u126 126),Z1255,Z1255⟩,⟨(R Z2180 u10 10),(R Z7373 u16 16),(R Z2180 u10 10),(R Z2180 u10 10)⟩,Z3517⟩,⟨⟨(R u88 Z395 88),(R Z5131 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1466,(R Z6366 u30 30),Z1466,Z1466⟩,⟨(R u49 Z2495 49),(R Z7598 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3795⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z5277,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z1779,Z6837,Z1779,Z1779⟩,(R u124 Z2674 124),(R (R Z4372 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4844 u112 112),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1025,Z5587,Z1025,Z1025⟩,⟨Z2029,(R (R Z7297 u16 16) u92 92),Z2029,Z2029⟩,Z3321⟩,⟨⟨Z272,(R Z4992 u96 96),Z272,Z272⟩,⟨Z1299,(R (R Z5774 u96 96) u112 112),Z1299,Z1299⟩,⟨(R u43 Z2243 43),Z7408,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3591⟩,⟨⟨(R u74 Z501 74),(R Z5165 u78 78),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1509,(R Z6554 u92 92),Z1509,Z1509⟩,⟨(R u113 Z2519 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3847⟩,⟨⟨(R Z774 u111 111),(R Z5348 u120 120),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1853,(R Z6892 u30 30),Z1853,Z1853⟩,Z2731,(R (R (R Z4416 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4884 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1090 u87 87),(R Z5653 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2055,(R Z7316 u16 16),Z2055,Z2055⟩,Z3384⟩,⟨⟨Z328,(R Z5045 u126 126),Z328,Z328⟩,⟨(R u74 Z1343 74),(R (R Z5830 u112 112) u126 126),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2317 109),(R Z7448 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3641⟩,⟨⟨(R u107 Z554 107),(R (R Z5223 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1575,Z6724,Z1575,Z1575⟩,⟨(R u113 Z2552 113),(R Z7784 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z883,(R (R Z5510 u23 23) u87 87),Z883,Z883⟩,⟨(R Z1885 u108 108),Z6939,(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2793,(R (R Z4584 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u23 23),(R (R Z5536 u23 23) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1970,(R Z7005 u30 30),Z1970,Z1970⟩,Z2965⟩,⟨⟨Z185,Z4924,Z185,Z185⟩,⟨Z1138,(R (R Z5700 u112 112) u126 126),Z1138,Z1138⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z7357 u16 16) u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3467⟩,⟨⟨Z380,(R (R (R Z5107 u23 23) u78 78) u87 87),Z380,Z380⟩,⟨Z1414,(R Z6234 u16 16),Z1414,Z1414⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7532 u30 30),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3756⟩,⟨⟨(R u45 Z628 45),Z5260,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1742,Z6790,Z1742,Z1742⟩,Z2640,Z4208⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4817 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R (R (R Z5561 u23 23) u87 87) u112 112),Z997,Z997⟩,⟨Z1993,Z7104,Z1993,Z1993⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z231 65),(R (R Z4968 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1276,(R Z5754 u96 96),Z1276,Z1276⟩,⟨(R u74 Z2201 74),(R Z7381 u16 16),(R u74 Z2201 74),(R u74 Z2201 74)⟩,Z3524⟩,⟨⟨Z401,(R Z5139 u78 78),Z401,Z401⟩,⟨(R Z1489 u30 30),Z6418,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2507 113),(R Z7602 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3811⟩,⟨⟨(R Z747 u16 16),(R Z5298 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R Z6845 u92 92),Z1784,Z1784⟩,(R u49 Z2688 49),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4855 u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 Z1034 88),Z5600,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2038,(R Z7301 u16 16),Z2038,Z2038⟩,Z3328⟩,⟨⟨Z289,Z5004,Z289,Z289⟩,⟨Z1305,(R (R (R Z5784 u96 96) u120 120) u126 126),Z1305,Z1305⟩,⟨(R u43 Z2249 43),Z7415,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3614⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R Z5173 u78 78) u112 112),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1515,(R Z6574 u30 30),Z1515,Z1515⟩,⟨(R u49 Z2524 49),(R Z7754 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3868⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5363 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1862,(R Z6919 u16 16),Z1862,Z1862⟩,Z2749,(R Z4514 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4896 u112 112) u126 126),Z141,Z141⟩,⟨Z1101,(R Z5661 u126 126),Z1101,Z1101⟩,⟨Z2060,(R (R Z7323 u16 16) u30 30),Z2060,Z2060⟩,Z3392⟩,⟨⟨Z335,(R (R (R Z5059 u23 23) u78 78) u87 87),Z335,Z335⟩,⟨(R u74 Z1353 74),(R (R Z5845 u112 112) u126 126),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u109 Z2325 109),(R Z7454 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3672⟩,⟨⟨Z559,(R (R Z5227 u23 23) u87 87),Z559,Z559⟩,⟨Z1610,(R Z6765 u16 16),Z1610,Z1610⟩,⟨(R u113 Z2556 113),(R Z7791 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z906,(R (R Z5515 u23 23) u87 87),Z906,Z906⟩,⟨(R u45 Z1892 45),Z6955,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2836 u87 87) u120 120),(R (R Z4704 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R (R Z5542 u23 23) u87 87) u96 96),Z970,Z970⟩,⟨Z1976,(R Z7054 u16 16),Z1976,Z1976⟩,(R u124 Z2976 124)⟩,⟨⟨Z189,Z4928,Z189,Z189⟩,⟨(R u88 Z1239 88),(R Z5721 u120 120),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7363 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3493⟩,⟨⟨(R u88 Z385 88),(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1419,(R Z6270 u16 16),Z1419,Z1419⟩,⟨(R Z2456 u64 64),Z7553,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3761⟩,⟨⟨(R u109 Z660 109),(R Z5266 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,Z6801,Z1756,Z1756⟩,Z2651,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4822 u23 23) u87 87) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R (R (R Z5567 u23 23) u87 87) u112 112),Z1004,Z1004⟩,⟨Z2006,(R Z7138 u30 30),Z2006,Z2006⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z4972 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R (R Z5759 u96 96) u126 126),Z1283,Z1283⟩,⟨(R u43 Z2213 43),(R Z7388 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3555⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z5151 u78 78) u96 96),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1495,Z6434,Z1495,Z1495⟩,⟨(R u113 Z2511 113),(R Z7699 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3825⟩,⟨⟨Z752,(R (R Z5305 u112 112) u126 126),Z752,Z752⟩,⟨(R u107 Z1819 107),(R Z6851 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2712 113),(R (R Z4392 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4863 u96 96) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),(R Z5620 u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2046 u111 111),(R Z7305 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3353⟩,⟨⟨Z296,(R Z5010 u126 126),Z296,Z296⟩,⟨Z1311,Z5796,Z1311,Z1311⟩,⟨(R u45 Z2301 45),Z7437,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3618⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5185 u78 78) u112 112) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1550,(R Z6590 u30 30),Z1550,Z1550⟩,⟨(R u49 Z2528 49),(R Z7773 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5421 u23 23) u87 87) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,(R Z6925 u16 16),Z1869,Z1869⟩,Z2759,(R Z4554 u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4907 u23 23) u78 78) u87 87),Z162,Z162⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5666 u96 96),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2064,(R Z7327 u16 16),Z2064,Z2064⟩,Z3432⟩,⟨⟨(R Z349 u87 87),(R (R Z5068 u78 78) u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1362,(R (R (R Z5864 u112 112) u120 120) u126 126),Z1362,Z1362⟩,⟨Z2329,(R Z7458 u30 30),Z2329,Z2329⟩,Z3682⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R (R Z5233 u23 23) u87 87) u126 126),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6772 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,Z2575,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z921,(R (R Z5521 u23 23) u87 87),Z921,Z921⟩,⟨(R u109 Z1925 109),Z6966,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2852,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4785 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z984 u87 87),(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1983,(R Z7061 u16 16),Z1983,Z1983⟩,(R Z2997 u126 126)⟩,⟨⟨(R u1 Z195 1),(R Z4933 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R Z5733 u112 112),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7367 u16 16) u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3500⟩,⟨⟨(R u88 Z389 88),(R (R Z5117 u78 78) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1427,(R Z6310 u92 92),Z1427,Z1427⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7591 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3767⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R Z5271 u96 96),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨Z1771,Z6813,Z1771,Z1771⟩,(R u124 Z2662 124),Z4290⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4828 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,(R (R (R Z5575 u23 23) u87 87) u126 126),Z1018,Z1018⟩,⟨Z2021,Z7153,Z2021,Z2021⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z262,(R (R (R Z4977 u23 23) u87 87) u126 126),Z262,Z262⟩,⟨Z1290,(R (R Z5766 u96 96) u126 126),Z1290,Z1290⟩,⟨(R u107 Z2232 107),(R Z7401 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3572⟩,⟨⟨(R u74 Z489 74),(R Z5157 u78 78),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1499,(R Z6498 u30 30),Z1499,Z1499⟩,⟨(R u113 Z2515 113),Z7728,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩,⟨⟨Z761,(R (R Z5332 u23 23) u87 87),Z761,Z761⟩,⟨Z1833,Z6864,Z1833,Z1833⟩,(R u113 Z2719 113),(R (R (R Z4402 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4871 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R Z5641 u126 126),Z1076,Z1076⟩,⟨Z2051,(R (R Z7311 u16 16) u30 30),Z2051,Z2051⟩,Z3373⟩,⟨⟨Z300,(R Z5032 u120 120),Z300,Z300⟩,⟨(R u74 Z1339 74),(R (R Z5809 u112 112) u126 126),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u45 Z2312 45),Z7441,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3633⟩,⟨⟨(R u107 Z545 107),Z5200,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6658,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2532 49),(R Z7778 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3976⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5429 u23 23) u87 87) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,Z6935,Z1876,Z1876⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4570 u96 96) u112 112)⟩⟩,⟨⟨⟨Z172,(R (R Z4911 u78 78) u96 96),Z172,Z172⟩,⟨(R u88 Z1124 88),(R Z5675 u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2068,(R (R Z7344 u16 16) u30 30),Z2068,Z2068⟩,Z3452⟩,⟨⟨Z353,(R Z5080 u78 78),Z353,Z353⟩,⟨Z1371,Z6006,Z1371,Z1371⟩,⟨(R u45 Z2333 45),Z7484,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3690⟩,⟨⟨(R u74 Z592 74),(R Z5243 u120 120),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z6777 u16 16),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R u113 Z2602 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z926,(R (R Z5525 u23 23) u87 87),Z926,Z926⟩,⟨Z1943,Z6990,Z1943,Z1943⟩,(R (R Z2865 u24 24) u64 64),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4766 u78 78) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,(R (R (R Z5532 u23 23) u87 87) u96 96),Z933,Z933⟩,⟨Z1962,(R Z7002 u30 30),Z1962,Z1962⟩,(R u113 Z2937 113)⟩,⟨⟨Z180,(R (R Z4917 u78 78) u120 120),Z180,Z180⟩,⟨(R u88 Z1135 88),(R Z5693 u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2079,(R (R Z7354 u16 16) u92 92),Z2079,Z2079⟩,Z3460⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z5104 u23 23) u78 78) u87 87),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1410 u92 92) u123 123),Z6078,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u45 Z2338 45),(R Z7526 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3719⟩,⟨⟨Z618,(R Z5256 u126 126),Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6786,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2617 113),(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4814 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,(R (R (R Z5554 u23 23) u87 87) u112 112),Z991,Z991⟩,⟨Z1990,(R Z7098 u30 30),Z1990,Z1990⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z4952 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1257,(R (R Z5743 u112 112) u120 120),Z1257,Z1257⟩,⟨Z2198,(R Z7377 u16 16),Z2198,Z2198⟩,Z3519⟩,⟨⟨(R u88 Z396 88),(R (R Z5133 u78 78) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1477,Z6406,Z1477,Z1477⟩,⟨(R u49 Z2496 49),(R Z7599 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3799⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R Z5281 u120 120),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨Z1780,(R (R Z6839 u30 30) u92 92),Z1780,Z1780⟩,(R Z2677 u120 120),(R (R Z4374 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4847 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1027 88),Z5589,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2032,(R (R Z7298 u16 16) u30 30),Z2032,Z2032⟩,Z3322⟩,⟨⟨Z277,Z4993,Z277,Z277⟩,⟨Z1301,(R (R Z5777 u96 96) u126 126),Z1301,Z1301⟩,⟨(R u43 Z2244 43),Z7412,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3595⟩,⟨⟨(R u74 Z505 74),(R (R Z5167 u78 78) u112 112),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1510,(R Z6562 u92 92),Z1510,Z1510⟩,⟨(R u113 Z2521 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩,⟨⟨(R Z775 u111 111),(R Z5353 u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1856,Z6897,Z1856,Z1856⟩,Z2734,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4885 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),Z5654,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2057,(R Z7318 u16 16),Z2057,Z2057⟩,Z3385⟩,⟨⟨Z330,(R (R Z5047 u112 112) u120 120),Z330,Z330⟩,⟨(R u74 Z1350 74),(R (R Z5833 u120 120) u126 126),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u109 Z2322 109),(R Z7449 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3654⟩,⟨⟨(R u107 Z556 107),(R (R Z5224 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,Z6725,Z1578,Z1578⟩,⟨(R u113 Z2553 113),(R Z7785 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4010 u96 96)⟩,⟨⟨Z895,(R (R (R Z5511 u23 23) u87 87) u96 96),Z895,Z895⟩,⟨(R Z1887 u108 108),Z6944,(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R Z2810 u23 23),(R Z4616 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4772,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z958 u23 23),(R (R (R Z5537 u23 23) u87 87) u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1972,(R Z7006 u30 30),Z1972,Z1972⟩,(R Z2968 u60 60)⟩,⟨⟨Z186,Z4925,Z186,Z186⟩,⟨Z1139,(R (R Z5712 u96 96) u112 112),Z1139,Z1139⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z7358 u16 16) u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3488⟩,⟨⟨(R u88 Z382 88),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1415,(R Z6242 u16 16),Z1415,Z1415⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7533 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3758⟩,⟨⟨(R u45 Z634 45),Z5262,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1753,(R Z6796 u92 92),Z1753,Z1753⟩,Z2647,Z4218⟩⟩,⟨⟨⟨Z35,(R (R Z4818 u23 23) u87 87),Z35,Z35⟩,⟨Z998,(R (R (R Z5562 u23 23) u87 87) u120 120),Z998,Z998⟩,⟨Z1994,Z7126,Z1994,Z1994⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4969 u23 23) u87 87) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,(R Z5755 u96 96),Z1278,Z1278⟩,⟨(R Z2202 u108 108),(R Z7383 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3525⟩,⟨⟨Z406,(R (R Z5143 u78 78) u112 112),Z406,Z406⟩,⟨(R Z1490 u30 30),Z6422,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2508 113),Z7608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3813⟩,⟨⟨(R Z748 u16 16),(R Z5299 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6848 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2693 49),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4859 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u92 92),(R Z5603 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2041,(R Z7302 u16 16),Z2041,Z2041⟩,Z3337⟩,⟨⟨Z292,Z5006,Z292,Z292⟩,⟨Z1306,Z5789,Z1306,Z1306⟩,⟨(R u43 Z2251 43),Z7421,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3615⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z5179 u78 78) u120 120),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1516,(R Z6578 u30 30),Z1516,Z1516⟩,⟨(R u49 Z2525 49),(R Z7755 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3874⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5374 u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1864,(R (R Z6922 u16 16) u92 92),Z1864,Z1864⟩,Z2750,Z4530⟩⟩,⟨⟨⟨Z158,(R (R Z4899 u120 120) u126 126),Z158,Z158⟩,⟨Z1102,(R Z5663 u96 96),Z1102,Z1102⟩,⟨Z2061,(R Z7324 u16 16),Z2061,Z2061⟩,Z3393⟩,⟨⟨Z341,(R Z5060 u78 78),Z341,Z341⟩,⟨(R Z1355 u92 92),(R (R Z5853 u112 112) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7455 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3675⟩,⟨⟨Z565,(R (R Z5229 u23 23) u87 87),Z565,Z565⟩,⟨(R u127 Z1611 127),(R Z6766 u16 16),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2557 113),(R Z7792 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4104 u112 112)⟩,⟨⟨Z907,(R (R (R Z5516 u23 23) u87 87) u112 112),Z907,Z907⟩,⟨Z1913,(R Z6961 u92 92),Z1913,Z1913⟩,Z2841,(R Z4733 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R (R Z5543 u23 23) u87 87) u96 96),Z971,Z971⟩,⟨Z1980,(R Z7055 u16 16),Z1980,Z1980⟩,(R u124 Z2986 124)⟩,⟨⟨Z190,Z4929,Z190,Z190⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R Z5723 u126 126),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7364 u16 16) u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3495⟩,⟨⟨Z386,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),Z386,Z386⟩,⟨Z1421,(R Z6278 u16 16),Z1421,Z1421⟩,⟨(R Z2457 u16 16),Z7557,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3762⟩,⟨⟨(R u109 Z663 109),(R Z5268 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z6803,Z1768,Z1768⟩,(R Z2652 u60 60),(R (R Z4260 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4824 u23 23) u87 87) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R (R Z5570 u23 23) u87 87) u126 126),Z1005,Z1005⟩,⟨Z2017,(R Z7139 u30 30),Z2017,Z2017⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z244,(R (R Z4973 u23 23) u87 87),Z244,Z244⟩,⟨Z1284,(R Z5761 u96 96),Z1284,Z1284⟩,⟨(R u43 Z2214 43),(R Z7390 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3557⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,Z6438,Z1496,Z1496⟩,⟨(R u113 Z2512 113),(R Z7701 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3826⟩,⟨⟨Z753,(R (R Z5308 u120 120) u126 126),Z753,Z753⟩,⟨(R u107 Z1827 107),(R Z6852 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2713 113),(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4864 u96 96) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),(R Z5627 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2047 u111 111),(R Z7307 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3357⟩,⟨⟨(R Z297 u78 78),(R Z5012 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1316,(R Z5798 u120 120),Z1316,Z1316⟩,⟨(R u45 Z2309 45),Z7438,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3619⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5188 u78 78) u120 120) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6594 u30 30),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2529 49),(R Z7774 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5425 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1870,(R Z6926 u16 16),Z1870,Z1870⟩,Z2770,(R Z4560 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4908 u78 78),Z163,Z163⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z5667 u96 96) u112 112),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2065,(R Z7328 u16 16),Z2065,Z2065⟩,Z3433⟩,⟨⟨(R Z350 u87 87),(R (R Z5069 u78 78) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1365,(R Z5966 u16 16),Z1365,Z1365⟩,⟨(R u45 Z2330 45),(R Z7459 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3684⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5235,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z6773 u16 16),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,(R u49 Z2576 49),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z922,(R (R (R Z5522 u23 23) u87 87) u96 96),Z922,Z922⟩,⟨(R u109 Z1930 109),Z6967,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2861 u64 64),Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4788,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z985 u87 87),(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1984,(R Z7066 u16 16),Z1984,Z1984⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u1 Z200 1),(R Z4935 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R Z5734 u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,⟨Z2155,(R (R Z7368 u16 16) u30 30),Z2155,Z2155⟩,Z3501⟩,⟨⟨(R u88 Z391 88),(R Z5127 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1430,Z6342,Z1430,Z1430⟩,⟨(R u49 Z2490 49),(R Z7593 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3769⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R (R Z5272 u96 96) u112 112),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1772,Z6814,Z1772,Z1772⟩,(R u124 Z2663 124),(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4833 u112 112),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1019,(R (R (R (R Z5577 u23 23) u87 87) u112 112) u120 120),Z1019,Z1019⟩,⟨Z2025,(R Z7293 u16 16),Z2025,Z2025⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z263,Z4980,Z263,Z263⟩,⟨Z1292,(R (R Z5769 u96 96) u112 112),Z1292,Z1292⟩,⟨(R u107 Z2234 107),(R Z7402 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3581⟩,⟨⟨(R u74 Z495 74),(R Z5158 u78 78),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1503,Z6518,Z1503,Z1503⟩,⟨(R u113 Z2516 113),Z7730,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3831⟩,⟨⟨Z767,(R (R Z5334 u23 23) u87 87),Z767,Z767⟩,⟨Z1837,Z6869,Z1837,Z1837⟩,(R u113 Z2720 113),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,(R (R Z5643 u112 112) u120 120),Z1077,Z1077⟩,⟨Z2052,(R Z7313 u16 16),Z2052,Z2052⟩,Z3375⟩,⟨⟨Z309,(R Z5034 u126 126),Z309,Z309⟩,⟨Z1340,(R Z5818 u112 112),Z1340,Z1340⟩,⟨(R u109 Z2314 109),Z7442,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3635⟩,⟨⟨(R u107 Z547 107),(R (R Z5208 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6694,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2549 113),(R Z7779 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3982⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R Z6936 u92 92),Z1879,Z1879⟩,(R (R Z2784 u120 120) u126 126),(R (R Z4574 u96 96) u120 120)⟩⟩,⟨⟨⟨Z174,(R Z4912 u78 78),Z174,Z174⟩,⟨(R u88 Z1125 88),(R Z5678 u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2069,(R Z7347 u16 16),Z2069,Z2069⟩,Z3454⟩,⟨⟨Z354,(R (R (R Z5088 u23 23) u78 78) u87 87),Z354,Z354⟩,⟨Z1383,(R Z6038 u16 16),Z1383,Z1383⟩,⟨(R u45 Z2334 45),(R Z7513 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3696⟩,⟨⟨(R u74 Z593 74),Z5247,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z6779,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,(R u113 Z2604 113),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z927,(R (R Z5526 u23 23) u87 87),Z927,Z927⟩,⟨Z1953,(R (R Z6992 u30 30) u92 92),Z1953,Z1953⟩,(R (R Z2866 u24 24) u64 64),(R Z4757 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4769,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R Z5533 u23 23) u87 87),Z934,Z934⟩,⟨Z1964,(R Z7003 u30 30),Z1964,Z1964⟩,(R Z2942 u123 123)⟩,⟨⟨Z181,(R (R Z4919 u78 78) u126 126),Z181,Z181⟩,⟨(R u88 Z1136 88),(R Z5696 u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2082,(R (R Z7355 u16 16) u92 92),Z2082,Z2082⟩,Z3462⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1411 u92 92) u123 123),Z6086,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u45 Z2339 45),(R Z7528 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3735⟩,⟨⟨(R u45 Z622 45),(R Z5258 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6787,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2626 u123 123),(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4815 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R (R Z5559 u23 23) u87 87),Z992,Z992⟩,⟨Z1991,Z7102,Z1991,Z1991⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z4966 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,(R (R Z5745 u112 112) u126 126),Z1267,Z1267⟩,⟨(R u74 Z2199 74),(R Z7378 u16 16),(R u74 Z2199 74),(R u74 Z2199 74)⟩,Z3521⟩,⟨⟨(R u88 Z398 88),(R (R Z5136 u78 78) u126 126),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1487 u30 30),(R Z6410 u92 92),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u49 Z2505 49),(R Z7600 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3800⟩,⟨⟨Z724,Z5285,Z724,Z724⟩,⟨Z1781,(R Z6842 u92 92),Z1781,Z1781⟩,Z2681,(R (R Z4376 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4849 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1028 88),Z5590,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2034,(R Z7299 u16 16),Z2034,Z2034⟩,Z3324⟩,⟨⟨Z283,Z4994,Z283,Z283⟩,⟨Z1302,(R (R (R Z5779 u96 96) u112 112) u120 120),Z1302,Z1302⟩,⟨(R u43 Z2246 43),(R Z7413 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3606⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R (R Z5170 u78 78) u126 126),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1513,(R Z6569 u30 30),Z1513,Z1513⟩,⟨Z2522,(R (R Z7737 u30 30) u92 92),Z2522,Z2522⟩,Z3861⟩,⟨⟨(R Z776 u111 111),Z5357,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1858,(R Z6917 u16 16),Z1858,Z1858⟩,Z2745,Z4470⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4887 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),Z5655,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2058,(R Z7321 u16 16),Z2058,Z2058⟩,Z3388⟩,⟨⟨Z331,(R (R Z5049 u112 112) u126 126),Z331,Z331⟩,⟨Z1351,(R Z5839 u120 120),Z1351,Z1351⟩,⟨(R u109 Z2323 109),(R Z7450 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3658⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5225 u23 23) u87 87) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,(R Z6732 u16 16),Z1584,Z1584⟩,⟨(R u113 Z2554 113),(R Z7787 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4032 u112 112)⟩,⟨⟨Z904,(R (R Z5512 u23 23) u87 87),Z904,Z904⟩,⟨(R Z1888 u108 108),(R Z6950 u30 30),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u127 Z2827 127),(R Z4686 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R (R (R Z5538 u23 23) u87 87) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1973,Z7012,Z1973,Z1973⟩,(R Z2970 u60 60)⟩,⟨⟨Z187,Z4926,Z187,Z187⟩,⟨Z1140,Z5718,Z1140,Z1140⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z7360 u16 16) u92 92),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3489⟩,⟨⟨Z383,(R (R (R Z5109 u23 23) u78 78) u87 87),Z383,Z383⟩,⟨Z1416,(R (R Z6258 u16 16) u30 30),Z1416,Z1416⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7534 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3759⟩,⟨⟨(R u109 Z657 109),(R Z5263 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R Z6797 u30 30),Z1754,Z1754⟩,(R Z2649 u60 60),Z4220⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4820 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R (R Z5564 u23 23) u87 87) u126 126),Z999,Z999⟩,⟨Z1995,(R (R Z7128 u30 30) u92 92),Z1995,Z1995⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z4970 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1279,(R (R Z5756 u96 96) u112 112),Z1279,Z1279⟩,⟨(R u43 Z2210 43),(R Z7384 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3528⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5146 u78 78) u126 126),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1493,Z6426,Z1493,Z1493⟩,⟨(R u113 Z2509 113),(R (R Z7688 u30 30) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3817⟩,⟨⟨(R Z749 u16 16),(R Z5301 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R Z6849 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2694 49),(R (R Z4388 u23 23) u87 87)⟩⟩,⟨⟨⟨Z88,(R Z4860 u96 96),Z88,Z88⟩,⟨Z1042,(R Z5604 u120 120),Z1042,Z1042⟩,⟨(R Z2043 u111 111),(R Z7303 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3351⟩,⟨⟨(R Z294 u78 78),(R Z5007 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,(R Z5791 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z7434 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3616⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R (R Z5181 u78 78) u126 126),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1517,(R Z6582 u30 30),Z1517,Z1517⟩,⟨(R u49 Z2526 49),(R Z7771 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3875⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5378 u96 96) u120 120),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1866,(R (R Z6923 u16 16) u30 30),Z1866,Z1866⟩,Z2754,(R Z4534 u112 112)⟩⟩,⟨⟨⟨Z159,(R Z4904 u78 78),Z159,Z159⟩,⟨Z1105,(R Z5664 u96 96),Z1105,Z1105⟩,⟨Z2062,(R Z7325 u16 16),Z2062,Z2062⟩,Z3395⟩,⟨⟨Z344,(R (R Z5063 u78 78) u96 96),Z344,Z344⟩,⟨Z1360,(R (R Z5855 u112 112) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2327 109),(R Z7456 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3677⟩,⟨⟨Z573,(R (R (R Z5230 u23 23) u87 87) u112 112),Z573,Z573⟩,⟨(R u127 Z1614 127),(R (R Z6769 u16 16) u92 92),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2558 113),Z7819,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4124 u78 78)⟩,⟨⟨Z908,(R (R (R Z5517 u23 23) u87 87) u120 120),Z908,Z908⟩,⟨(R u109 Z1918 109),(R Z6962 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2843,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4780 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R (R Z5544 u23 23) u87 87) u96 96),Z982,Z982⟩,⟨Z1981,(R (R Z7058 u16 16) u92 92),Z1981,Z1981⟩,(R u124 Z2987 124)⟩,⟨⟨Z191,Z4930,Z191,Z191⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R Z5727 u112 112),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7365 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3496⟩,⟨⟨(R u88 Z387 88),(R Z5115 u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1424,Z6298,Z1424,Z1424⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7578 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3763⟩,⟨⟨(R u109 Z664 109),(R Z5269 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,(R Z6809 u30 30),Z1769,Z1769⟩,(R Z2653 u60 60),Z4270⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R (R (R Z5572 u23 23) u87 87) u112 112),Z1009,Z1009⟩,⟨Z2018,(R Z7140 u30 30),Z2018,Z2018⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z247,(R (R (R Z4974 u23 23) u87 87) u112 112),Z247,Z247⟩,⟨Z1286,(R (R Z5763 u96 96) u112 112),Z1286,Z1286⟩,⟨(R u43 Z2223 43),(R Z7393 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3559⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,Z6442,Z1497,Z1497⟩,⟨(R u113 Z2513 113),(R Z7703 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3827⟩,⟨⟨Z755,(R (R Z5328 u23 23) u87 87),Z755,Z755⟩,⟨(R u107 Z1828 107),Z6857,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2714 113),(R (R Z4398 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4866 u96 96) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1067,(R Z5638 u112 112),Z1067,Z1067⟩,⟨(R Z2048 u111 111),(R Z7309 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3359⟩,⟨⟨(R Z298 u78 78),Z5021,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,(R Z5803 u120 120),Z1322,Z1322⟩,⟨(R u45 Z2310 45),Z7439,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3620⟩,⟨⟨(R u43 Z531 43),(R (R Z5194 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6630,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2530 49),(R Z7776 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5426 u23 23) u87 87) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,(R Z6927 u16 16),Z1873,Z1873⟩,Z2779,(R Z4562 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4909 u78 78),Z164,Z164⟩,⟨(R u88 Z1122 88),(R (R Z5670 u96 96) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2066,(R Z7330 u16 16),Z2066,Z2066⟩,Z3434⟩,⟨⟨(R Z351 u87 87),(R (R Z5071 u78 78) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1366,Z5978,Z1366,Z1366⟩,⟨(R u45 Z2331 45),Z7464,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3686⟩,⟨⟨(R Z590 u16 16),Z5236,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z6774 u16 16),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,(R u49 Z2579 49),(R Z4142 u78 78)⟩,⟨⟨Z923,(R (R Z5523 u23 23) u87 87),Z923,Z923⟩,⟨(R u109 Z1931 109),Z6968,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2862 u24 24) u64 64),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126),Z986,Z986⟩,⟨Z1986,Z7071,Z1986,Z1986⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩,⟨⟨(R u1 Z206 1),(R (R Z4938 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z5738 u112 112),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R Z2177 u10 10),(R Z7370 u16 16),(R Z2177 u10 10),(R Z2177 u10 10)⟩,Z3505⟩,⟨⟨Z392,(R (R Z5128 u78 78) u96 96),Z392,Z392⟩,⟨(R Z1437 u60 60),Z6350,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2491 49),(R Z7595 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3793⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R Z5273 u96 96) u120 120),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨Z1774,Z6815,Z1774,Z1774⟩,(R u124 Z2668 124),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4839 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1021 88),(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2026,(R Z7294 u16 16),Z2026,Z2026⟩,Z3317⟩,⟨⟨Z267,(R Z4987 u120 120),Z267,Z267⟩,⟨Z1293,(R (R Z5770 u96 96) u120 120),Z1293,Z1293⟩,⟨(R u107 Z2239 107),Z7405,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3582⟩,⟨⟨(R u74 Z499 74),(R Z5159 u78 78),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1506,Z6526,Z1506,Z1506⟩,⟨(R u113 Z2517 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3842⟩,⟨⟨(R Z772 u111 111),(R (R (R Z5338 u23 23) u87 87) u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1849,Z6870,Z1849,Z1849⟩,(R u113 Z2725 113),(R (R (R Z4408 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4878 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1078,(R (R Z5645 u112 112) u126 126),Z1078,Z1078⟩,⟨Z2053,(R Z7314 u16 16),Z2053,Z2053⟩,Z3378⟩,⟨⟨(R Z321 u23 23),(R Z5042 u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u74 Z1341 74),(R Z5819 u120 120),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u109 Z2315 109),(R (R Z7444 u30 30) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3637⟩,⟨⟨(R u107 Z548 107),Z5210,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1572,(R Z6715 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2550 113),(R Z7782 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3984⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5483 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R Z6937 u30 30),Z1882,Z1882⟩,(R (R Z2786 u120 120) u126 126),(R (R Z4576 u96 96) u120 120)⟩⟩,⟨⟨⟨Z175,(R Z4913 u78 78),Z175,Z175⟩,⟨(R u88 Z1132 88),(R Z5682 u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2071,(R Z7348 u16 16),Z2071,Z2071⟩,Z3455⟩,⟨⟨Z357,(R Z5090 u78 78),Z357,Z357⟩,⟨Z1400,Z6050,Z1400,Z1400⟩,⟨(R u45 Z2335 45),Z7520,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3708⟩,⟨⟨Z596,(R Z5248 u96 96),Z596,Z596⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6782,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2605 113),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z930,(R (R (R Z5527 u23 23) u87 87) u112 112),Z930,Z930⟩,⟨Z1955,(R Z6997 u92 92),Z1955,Z1955⟩,(R u49 Z2902 49),(R Z4760 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24960 ok24960)
