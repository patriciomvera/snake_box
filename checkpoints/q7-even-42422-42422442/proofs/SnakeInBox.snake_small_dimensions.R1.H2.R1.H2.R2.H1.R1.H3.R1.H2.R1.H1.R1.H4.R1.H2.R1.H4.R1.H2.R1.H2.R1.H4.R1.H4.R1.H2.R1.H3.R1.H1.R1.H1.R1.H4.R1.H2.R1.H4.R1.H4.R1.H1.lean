import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s35900 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 88521357582479) (lf 122606285029384) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672799) (lf 87970460336142) (lf 69823216672799) (lf 69823216672799)) (lf 106994141370981130044981282)) (node (node (lf 84122371432583) (lf 11275624488) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940888539839889416) (lf 14161281132) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 118760746303684) (lf 91270203408422) (lf 118760746303684) (lf 118760746303684)) (lf 8255348851)) (node (node (lf 113809185431687) (lf 139647641436176) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602810945683) (lf 6051171642093026263048) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750395921) (lf 7010591501604692099110) (lf 53331750395921) (lf 53331750395921)) (lf 17114816699)) (node (node (lf 3691175955) (lf 112161729380396) (lf 3691175955) (lf 3691175955)) (node (lf 105015642841239) (lf 1098953083654569992) (lf 105015642841239) (lf 105015642841239)) (lf 761931) (lf 3178789))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 123156108132496) (lf 950349690724188172) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 855761999895183374) (lf 1613893) (lf 1613893)) (lf 1876069)) (node (node (lf 7379454317793297612932) (lf 12482797626) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 837764100167843978) (lf 1004407181648838694) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 101165808025656) (lf 15772278987) (lf 15772278987)) (lf 7852433461)) (node (node (lf 1225023080250851340) (lf 7822257240352062128152) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7852171315) (lf 6125057697579801018376) (lf 7852171315) (lf 7852171315)) (node (lf 134704470204565) (lf 93465736970282) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102)) (node (node (lf 31337759301641) (lf 7527172400960118521908) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 855771899526365196) (lf 3825655833) (lf 3825655833)) (lf 2056415) (lf 3195187))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 122604942393356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 87970863218708) (lf 117111747289221) (lf 117111747289221)) (lf 7449944167)) (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 950367285460631602) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939107644646129676) (lf 7010510435711887654948) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023543)) (node (node (lf 3422740499) (lf 109961766567966) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 747672311913824264) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 1098979471933636664) (lf 1827033) (lf 1827033)) (lf 3252619)) (node (node (lf 101715094446217) (lf 123157785346106) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840811) (lf 747674509326467084) (lf 3959840811) (lf 3959840811)) (lf 761941) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 122605076856846) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 765702107344224292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742763)) (node (node (lf 918828891648401546) (lf 92368640737296) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611218065) (lf 116011630952516) (lf 11611218065) (lf 11611218065)) (node (lf 100949364644900102929432590) (lf 828752498637864996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1693418338862694456)) (node (node (lf 117108257235091) (lf 109962437656616) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930791) (lf 828737105475076104) (lf 34638441930791) (lf 34638441930791)) (lf 5973385289) (lf 3293463)) (node (node (lf 12550660251) (lf 138552156323916) (lf 12550660251) (lf 12550660251)) (node (lf 8389091381) (lf 882782498147827724) (lf 8389091381) (lf 8389091381)) (lf 1827023) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 8191075032088930599054) (lf 950360685572194312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866527) (lf 6272631653468280750094) (lf 140200551866527) (lf 140200551866527)) (lf 1876163)) (node (node (lf 110512261111943) (lf 11543273516) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 950352990869733412) (lf 92919941079177) (lf 92919941079177)) (node (lf 118760746303624) (lf 882798996190953514) (lf 118760746303624) (lf 118760746303624)) (lf 16846332147)) (node (node (lf 711647915559436422) (lf 6862945483724127797272) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6863008549520194945170) (lf 639585919246123016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942163) (lf 855775195645329446) (lf 942163) (lf 942163)) (lf 2072701)) (node (node (lf 84022336846697872777953286) (lf 138550008840236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 6124958620587021942796) (lf 135802505322663) (lf 135802505322663)) (lf 1007699) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 950352989259120652) (lf 319523) (lf 319523)) (node (lf 46734143692805) (lf 1098956382189256718) (lf 46734143692805) (lf 46734143692805)) (lf 7047258149)) (node (node (lf 2885787659) (lf 13422362691) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 122606687469606) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 104464342941758) (lf 1679437) (lf 1679437)) (lf 139104664576213)) (node (node (lf 88520417992845) (lf 116558433779736) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825639461) (lf 7010501413119470108680) (lf 3825639461) (lf 3825639461)) (node (lf 9002984002601856041108) (lf 9002839868166017318962) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783935)) (node (node (lf 10330573028832560988180) (lf 112162400469046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511025036863824265240) (lf 87970326347788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1728667) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 122604942639116) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 738671708118220820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6912794663)) (node (node (lf 5167489029) (lf 15033172035) (lf 5167489029) (lf 5167489029)) (node (lf 95119165653132) (lf 950367285863284792) (lf 95119165653132) (lf 95119165653132)) (node (lf 120960038027460) (lf 747687705479266340) (lf 120960038027460) (lf 120960038027460)) (lf 8523800679)) (node (node (lf 12013756563) (lf 123155906297886) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 7010528434717234380808) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728711) (lf 882809987549134910) (lf 1728711) (lf 1728711)) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 9298059835337991585850) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610995) (lf 765688909446594572) (lf 138001528610995) (lf 138001528610995)) (lf 15101305045) (lf 3260741))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981061849222) (lf 950357387842568212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 882795697656070180) (lf 57729259986953) (lf 57729259986953)) (lf 137454725709994)) (node (node (lf 17043571204107) (lf 94567664025616) (lf 17043571204107) (lf 17043571204107)) (node (lf 11544101008) (lf 14966161512) (lf 11544101008) (lf 11544101008)) (node (lf 999912930287337614) (lf 855774096402137124) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056315)) (node (node (lf 117110136316053) (lf 123156577386536) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 855758701360300040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 794713) (lf 3473689)) (node (node (lf 221205) (lf 138552290541646) (lf 221205) (lf 221205)) (node (lf 1024053) (lf 1098955282677628940) (lf 1024053) (lf 1024053)) (lf 12986944728738600517712) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 122604673957896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019321196298398) (lf 6789149494732342476814) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1892547)) (node (node (lf 110511187370117) (lf 12080144436) (lf 110511187370117) (lf 110511187370117)) (node (lf 11342749833) (lf 1004407181514620964) (lf 11342749833) (lf 11342749833)) (node (lf 7181279307) (lf 828760198708920370) (lf 7181279307) (lf 7181279307)) (lf 9224480056519836713138)) (node (node (lf 927828394321764486) (lf 94568200896536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929061901273685835922) (lf 738678308946083848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 91266713714726) (lf 1728659) (lf 1728659)) (lf 8389566573)) (node (node (lf 12282175639) (lf 102266661453876) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 666609716033650700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1007643) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 950360685840629772) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 1098956382189502478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564549)) (node (node (lf 11476770955) (lf 13690830915) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 1004407181917274154) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 107762877825092) (lf 59928820162629) (lf 59928820162629)) (lf 139104664461493)) (node (node (lf 10805715087) (lf 7822320290746845429784) (lf 10805715087) (lf 10805715087)) (node (lf 64325255864357) (lf 738665112927502344) (lf 64325255864357) (lf 64325255864357)) (node (lf 729111) (lf 855785091249979448) (lf 729111) (lf 729111)) (lf 2089185)) (node (node (lf 88520954929301) (lf 138550679928886) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973658265) (lf 6272631652368769122316) (lf 101716973658265) (lf 101716973658265)) (lf 9224371956932425629850) (lf 3277113))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 122606285078542) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912811079) (lf 6789203541226405904404) (lf 6912811079) (lf 6912811079)) (lf 7047274569)) (node (node (lf 112711552835723) (lf 17046683683) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228210703) (lf 122607895412792) (lf 4228210703) (lf 4228210703)) (node (lf 990904631520952460) (lf 765702103988781092) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114783975)) (node (node (lf 5704425491) (lf 94569274638376) (lf 5704425491) (lf 5704425491)) (node (lf 1098979476296319140) (lf 765686710691774472) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023647) (lf 107759388131396) (lf 2023647) (lf 2023647)) (lf 3375377)) (node (node (lf 7969822190145161576584) (lf 113263120072776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 7231952416195958210572) (lf 138001260109995) (lf 138001260109995)) (lf 16980353237) (lf 3408201))) (node (node (node (lf 40133315338247) (lf 10939990040) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727112241189) (lf 1098994317488193556) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 90170691797028) (lf 57729796874249) (lf 57729796874249)) (lf 13429720636300764741676)) (node (node (lf 43432789811215) (lf 102264245534736) (lf 43432789811215) (lf 43432789811215)) (node (lf 92487031319406406334308386) (lf 720652915320127496) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523156041) (lf 90167201890340) (lf 44535523156041) (lf 44535523156041)) (lf 8523833451)) (node (node (lf 954862087250813074) (lf 9298077839840896450600) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957911) (lf 882780300735184904) (lf 101717107957911) (lf 101717107957911)) (lf 729113) (lf 3440925)) (node (node (lf 10551960965571011592206) (lf 139652204838996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341815) (lf 1098955282677858316) (lf 4228341815) (lf 4228341815)) (lf 1585320401457315920) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 123705863905425) (lf 950340894631034892) (lf 123705863905425) (lf 123705863905425)) (node (lf 614467) (lf 828740403741523982) (lf 614467) (lf 614467)) (lf 1925283)) (node (node (lf 110512261243017) (lf 13087719478) (lf 110512261243017) (lf 110512261243017)) (node (lf 90068884532266470469812234) (lf 122606553235492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 1098976176351641650) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389566565)) (node (node (lf 44531361898505) (lf 7527091320773662916632) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 87970057682952) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 882798990822244394) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139105000128732)) (node (node (lf 12282224791) (lf 116560312827956) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813337) (lf 747685508469276684) (lf 31339772813337) (lf 31339772813337)) (lf 1810635) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3178869) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 950367282910494732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 801728704534691860) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813)) (node (node (lf 13624270987) (lf 13825065027) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 116009886122026) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 10738319468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1135041812513980596)) (node (node (lf 720655664502898824) (lf 94568603549726) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987297813) (lf 6567788562548890320904) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 101162318168120) (lf 581655) (lf 581655)) (lf 3187075)) (node (node (lf 101715094462601) (lf 109963645616186) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716906541208) (lf 738667311682322444) (lf 101716906541208) (lf 101716906541208)) (lf 8389402717) (lf 3244349))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 6912663591) (lf 1004407180038225934) (lf 6912663591) (lf 6912663591)) (node (lf 13490512007) (lf 828743702276407316) (lf 13490512007) (lf 13490512007)) (lf 13282128667113555558440)) (node (node (lf 112711552835717) (lf 83572547584016) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449403407) (lf 122608298065982) (lf 7449403407) (lf 7449403407)) (node (lf 61028197523471) (lf 9002812838871671652388) (lf 61028197523471) (lf 61028197523471)) (lf 7986913385)) (node (node (lf 5704425477) (lf 9371765736944066543656) (lf 5704425477) (lf 5704425477)) (node (lf 1499191) (lf 9002812823478508863496) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 134148204118096) (lf 2023575) (lf 2023575)) (lf 3522833)) (node (node (lf 483355) (lf 139651399532616) (lf 483355) (lf 483355)) (node (lf 1126004372998013082) (lf 828739304632549388) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 778319) (lf 3293515))) (node (node (node (lf 40134926016521) (lf 10940039198) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 116009886548010) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 828753601639153702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523735147)) (node (node (lf 5301854223) (lf 113259361976336) (lf 5301854223) (lf 5301854223)) (node (lf 100617462112403) (lf 630578719991365640) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523123217) (lf 90167336337444) (lf 44535523123217) (lf 44535523123217)) (lf 16980599019)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 74774173319176) (lf 135802505339063) (lf 135802505339063)) (lf 15101272265) (lf 3440927)) (node (node (lf 86441664369572064459407374) (lf 7822338331533634011208) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341883) (lf 747685508603494414) (lf 8523341883) (lf 8523341883)) (lf 876645) (lf 3408215))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 105014166282383) (lf 1004392885984198664) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 87970460565518) (lf 8523341855) (lf 8523341855)) (lf 1892581)) (node (node (lf 110510650499207) (lf 11274838056) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940896786378440712) (lf 14966587500) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 972888033719779464) (lf 801734202898137130) (lf 972888033719779464) (lf 972888033719779464)) (lf 7852679219)) (node (node (lf 113810124972175) (lf 7527172381168909221904) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619585683) (lf 6124958618387998687240) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 828753596270444582) (lf 53331750363153) (lf 53331750363153)) (lf 16846315707)) (node (node (lf 2080563207) (lf 113261241024556) (lf 2080563207) (lf 2080563207)) (node (lf 135802505322675) (lf 1098953083654602760) (lf 135802505322675) (lf 135802505322675)) (lf 1007709) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 1004392886252634124) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412161093) (lf 855762001908449294) (lf 46734412161093) (lf 46734412161093)) (lf 7315726437)) (node (node (lf 7379454317793767399558) (lf 13087752250) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053944578930204834) (lf 950367284655325222) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893197963) (lf 101165808058424) (lf 13893197963) (lf 13893197963)) (lf 68727329169461)) (node (node (lf 1225023080250851336) (lf 109961363914776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 29140480991253) (lf 6272631650169745866760) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 93465871220778) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884494345342271550)) (node (node (lf 31337759285257) (lf 102266795671606) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 882793497290637324) (lf 3825639465) (lf 3825639465)) (lf 1826971) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 122604942589964) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 1098966279941685268) (lf 125908377182341) (lf 125908377182341)) (lf 7047274535)) (node (node (lf 1140957189) (lf 14228676692) (lf 1140957189) (lf 1140957189)) (node (lf 11611234445) (lf 122607492726834) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114897932) (lf 747687703466000420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1040503)) (node (node (lf 10134659219) (lf 112160789856286) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 747672312182259720) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 101162452615224) (lf 1777863) (lf 1777863)) (lf 3285391)) (node (node (lf 119307280490633) (lf 138550948364346) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124557991190806554) (lf 747674510937079820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8389369933) (lf 3178821))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 819747502366670982) (lf 116009215361044) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 801730904363253796) (lf 1646665) (lf 1646665)) (lf 7449960523)) (node (node (lf 918828891447050372) (lf 7600815242275805528080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417385) (lf 1098994320709419076) (lf 1417385) (lf 1417385)) (node (lf 100949364644899552838074382) (lf 828752498772082724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13872483031964266987576)) (node (node (lf 117110136283283) (lf 112161460944936) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 828737105609293832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 729173) (lf 3375385)) (node (node (lf 12550627475) (lf 139651667968076) (lf 12550627475) (lf 12550627475)) (node (lf 483373) (lf 882782499758440460) (lf 483373) (lf 483373)) (lf 2089183) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 950367282642059272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 738668409583337486) (lf 140200551833759) (lf 140200551833759)) (lf 1876131)) (node (node (lf 84122371432581) (lf 13087637548) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416524455) (lf 1004396186398179364) (lf 12416524455) (lf 12416524455)) (node (lf 118760746287240) (lf 93469226631210) (lf 118760746287240) (lf 118760746287240)) (lf 16443662515)) (node (node (lf 7600770206283894702214) (lf 92369177608216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273753084066) (lf 639585920856735752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1745107) (lf 91266445082662) (lf 1745107) (lf 1745107)) (lf 68727732084845)) (node (node (lf 10268893331) (lf 139649520484396) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 639588118269378572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 679963) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3260781) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 1004396184787566604) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 78072574181390) (lf 46734412128261) (lf 46734412128261)) (lf 7852630117)) (node (node (lf 2885804043) (lf 13423370312) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 950357389318963242) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 104464342958142) (lf 59928820162635) (lf 59928820162635)) (lf 139104664576181)) (node (node (lf 9731956877) (lf 123155503644696) (lf 9731956877) (lf 9731956877)) (node (lf 3825639445) (lf 7231862342004387381256) (lf 3825639445) (lf 3825639445)) (node (lf 9003002017000365523092) (lf 97863783284786) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443547838)) (node (node (lf 84628054252196339615170568) (lf 113261912113206) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107974313) (lf 87970326364172) (lf 101717107974313) (lf 101717107974313)) (lf 2056395) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 1098994316951322636) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 738671710131486740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781927)) (node (node (lf 5167751181) (lf 15033983072) (lf 5167751181) (lf 5167751181)) (node (lf 4228210727) (lf 116010825613368) (lf 4228210727) (lf 4228210727)) (node (lf 990904631520952460) (lf 765702101975515172) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523800631)) (node (node (lf 7748434236364146507923) (lf 138549069316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7231889363602151653384) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023635) (lf 104460584615998) (lf 2023635) (lf 2023635)) (lf 3178761)) (node (node (lf 7969714099905612644488) (lf 9298077849736501100602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 765688909715030028) (lf 105015911211163) (lf 105015911211163)) (lf 15101305037) (lf 3293509))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 950360686377500692) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 90170691551268) (lf 57729796874309) (lf 57729796874309)) (lf 68726792478797)) (node (node (lf 1140973579) (lf 6715425569931664982032) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 14966177896) (lf 1466419) (lf 1466419)) (node (lf 122059683872910) (lf 882795692287361060) (lf 122059683872910) (lf 122059683872910)) (lf 8523849851)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 855758702970912776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288921) (lf 3490073)) (node (node (lf 172045) (lf 139651802185806) (lf 172045) (lf 172045)) (node (lf 1024045) (lf 76973062553612) (lf 1024045) (lf 1024045)) (lf 12986944728738600517712) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 122604674154504) (lf 88521357598865) (lf 88521357598865)) (node (lf 139650796044446) (lf 747675610448707598) (lf 139650796044446) (lf 139650796044446)) (lf 1892515)) (node (node (lf 92919001391241) (lf 13087703092) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 90165524168740) (lf 12416524425) (lf 12416524425)) (node (lf 5167996939) (lf 855781796473192498) (lf 5167996939) (lf 5167996939)) (lf 2007157)) (node (node (lf 927828394254614662) (lf 98966247473176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 765699906710355976) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 91266847932454) (lf 1744981) (lf 1744981)) (lf 14020088513050675347548)) (node (node (lf 10671546515) (lf 109963242962996) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 666609717644263436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 104576584825608356753915930) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 1004403881369075724) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 738678309751390228) (lf 117111747322053) (lf 117111747322053)) (lf 7852564517)) (node (node (lf 13624254603) (lf 13691805772) (lf 13624254603) (lf 13624254603)) (node (lf 3020251149) (lf 950367284923760682) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 10738270288) (lf 44535388872717) (lf 44535388872717)) (lf 139104664330421)) (node (node (lf 9731940489) (lf 6641584558137745408030) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 738665113061720072) (lf 3557072917) (lf 3557072917)) (node (lf 680007) (lf 882806687403638840) (lf 680007) (lf 680007)) (lf 2072801)) (node (node (lf 84122774184073) (lf 139650191573046) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717040857256) (lf 6789140486433576091660) (lf 101717040857256) (lf 101717040857256)) (lf 1810525) (lf 3309881))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 1004392886386851854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528711) (lf 801722102901522452) (lf 4899528711) (lf 4899528711)) (lf 7047274537)) (node (node (lf 95117487743109) (lf 17046986878) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600043) (lf 122607895429176) (lf 7449600043) (lf 7449600043)) (node (lf 120960037978252) (lf 6789203550022498926628) (lf 120960037978252) (lf 120960037978252)) (lf 17114783927)) (node (node (lf 3556974613) (lf 98967321215016) (lf 3556974613) (lf 3556974613)) (node (lf 1098979476296319124) (lf 765686710825992200) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826967) (lf 7248609360) (lf 1826967) (lf 1826967)) (lf 3408145)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855786745484361882) (lf 828739302619283468) (lf 855786745484361882) (lf 855786745484361882)) (lf 16980353229) (lf 3424585))) (node (node (node (lf 40133315338245) (lf 10201096216) (lf 40133315338245) (lf 40133315338245)) (node (lf 31338833174537) (lf 116009483894820) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 1098968479770247204) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13429788191944845393964)) (node (node (lf 5301739535) (lf 7527109330774125920272) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 6051162634893771505672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 1098968476817162276) (lf 53331750412365) (lf 53331750412365)) (lf 8523833403)) (node (node (lf 7822230218758660702340) (lf 9371873823335123632168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669491) (lf 882780301003620360) (lf 135802102669491) (lf 135802102669491)) (lf 15101272277) (lf 3522845)) (node (node (lf 10551960982613777399830) (lf 138553498501216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 1098955282677874700) (lf 34638576148511) (lf 34638576148511)) (lf 15101304993) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 88521290481808) (lf 1004384090159480844) (lf 88521290481808) (lf 88521290481808)) (node (lf 1614019) (lf 828740404009959438) (lf 1614019) (lf 1614019)) (lf 1990851)) (node (node (lf 6198790635083801870468) (lf 1135014320695902262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431499) (lf 122606553251876) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893214411) (lf 855785095008075832) (lf 13893214411) (lf 13893214411)) (lf 8389566549)) (node (node (lf 44531361882121) (lf 102264782405656) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 87970057879560) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 93465468338218) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089087)) (node (node (lf 12282159239) (lf 123157382692916) (lf 12282159239) (lf 12282159239)) (node (lf 3825655861) (lf 765699906978791436) (lf 3825655861) (lf 3825655861)) (lf 2056413) (lf 3359023))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 1004410478438940684) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111478853765) (lf 828750302298963988) (lf 117111478853765) (lf 117111478853765)) (lf 15369543845)) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 7315234853) (lf 122606955888682) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 134151156957292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135041812513849524)) (node (node (lf 1204243) (lf 98966650126366) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 6789149491433807593480) (lf 101716973740197) (lf 101716973740197)) (node (lf 974871) (lf 101162452385848) (lf 974871) (lf 974871)) (lf 3195139)) (node (node (lf 88520954912905) (lf 112162668904506) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 738667311950757900) (lf 1531963) (lf 1531963)) (lf 794717) (lf 3277117))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 78070896263182) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 9002839851673342902292) (lf 15503843527) (lf 15503843527)) (lf 1925227)) (node (node (lf 774698310208405636) (lf 7822104113566684741648) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600015) (lf 116011228315710) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929465414) (lf 7010591500505180471332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852597305)) (node (node (lf 5704687637) (lf 102265856147496) (lf 5704687637) (lf 5704687637)) (node (lf 34638441930803) (lf 7010591485112017682440) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002143725928598) (lf 7382859880) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178773)) (node (node (lf 3959676955) (lf 113263388508236) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 9002839847275296391180) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1040479) (lf 3375437))) (node (node (node (lf 40134926082057) (lf 10603749406) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 116011228725310) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 882796797167697958) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8523735143)) (node (node (lf 87420906365067) (lf 116557896908816) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602945179827) (lf 630578721601978376) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412305) (lf 1098968476817391652) (lf 53331750412305) (lf 53331750412305)) (lf 16980598971)) (node (node (lf 2080579607) (lf 102266124582956) (lf 2080579607) (lf 2080579607)) (node (lf 101717107859607) (lf 1098953083654373384) (lf 101717107859607) (lf 101717107859607)) (lf 15101272217) (lf 3473695)) (node (node (lf 88521357615255) (lf 9298077857433082495048) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 765699907113009166) (lf 69823216705567) (lf 69823216705567)) (lf 942183) (lf 3424599))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 1004393985495842824) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911309471) (lf 87970460581902) (lf 105015911309471) (lf 105015911309471)) (lf 1925349)) (node (node (lf 92919001325703) (lf 11543085091) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940896786378424328) (lf 14966587502) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 110514207752328) (lf 828755800662409258) (lf 110514207752328) (lf 110514207752328)) (lf 111830139851395719213236274)) (node (node (lf 113810124955787) (lf 7822320286348798918672) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213631667) (lf 6272532570977943535624) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396576851988690042896) (lf 828753597881057318) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16846250171)) (node (node (lf 3691241495) (lf 116559775957036) (lf 3691241495) (lf 3691241495)) (node (lf 100617327796375) (lf 1098953083654619144) (lf 100617327796375) (lf 100617327796375)) (lf 761883) (lf 3227941))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 123156108083344) (lf 950350790235832332) (lf 123156108083344) (lf 123156108083344)) (node (lf 55530505183301) (lf 78072305549326) (lf 55530505183301) (lf 55530505183301)) (lf 7852597349)) (node (node (lf 7379454317793767399556) (lf 13422362659) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053936882281627786) (lf 122606687420454) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 101165808074808) (lf 15772246155) (lf 15772246155)) (lf 64328208916533)) (node (node (lf 1225023080250834952) (lf 112160387203096) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987412517) (lf 6567779555349635563528) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 828760193340211250) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457101795695841518534718)) (node (node (lf 10330428896601853558792) (lf 9297996782744185028662) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 87970326118412) (lf 3825639449) (lf 3825639449)) (lf 1728715) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 116007872856076) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 6567779561946705330196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927751)) (node (node (lf 3020038157) (lf 15033172003) (lf 3020038157) (lf 3020038157)) (node (lf 95119232770189) (lf 116010422992946) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 747687705076613156) (lf 112713566560397) (lf 112713566560397)) (lf 974903)) (node (node (lf 10403094675) (lf 113260301500446) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 747672312316477448) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 1098979471933669432) (lf 2023641) (lf 2023641)) (lf 3293443)) (node (node (lf 101715631349897) (lf 139650460008506) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 6789167508031340363788) (lf 105015911276715) (lf 105015911276715)) (lf 761933) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999074) (lf 950350790772703252) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259987013) (lf 828752502127525924) (lf 57729259987013) (lf 57729259987013)) (lf 16846250155)) (node (node (lf 918828891648401540) (lf 7822176171160722800656) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417361) (lf 14160855120) (lf 1417361) (lf 1417361)) (node (lf 113813078204559) (lf 9002839860469435924516) (lf 113813078204559) (lf 113813078204559)) (lf 1693418338057388088)) (node (node (lf 99516071190661) (lf 113260972589096) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 9002839845076273135624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973385241) (lf 3408153)) (node (node (lf 12550627467) (lf 116562057658446) (lf 12550627467) (lf 12550627467)) (node (lf 1024059) (lf 76972793921548) (lf 1024059) (lf 1024059)) (lf 1826975) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104910) (lf 74772361379848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015844192414) (lf 738668411193950222) (lf 105015844192414) (lf 105015844192414)) (lf 1925351)) (node (node (lf 110510650499205) (lf 12080021539) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342766217) (lf 1004400584444756004) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 93469226663978) (lf 1663051) (lf 1663051)) (lf 16577880243)) (node (node (lf 927820697673220230) (lf 7822176175558769311768) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929043885775664726162) (lf 639585921259388936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728707) (lf 91266713518118) (lf 1728707) (lf 1728707)) (lf 8389615733)) (node (node (lf 10671562903) (lf 7822320301741961707564) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 639588119879991308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1007691) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 950357387305697292) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 78072708399118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693637)) (node (node (lf 9597722763) (lf 13690830883) (lf 9597722763) (lf 9597722763)) (node (lf 3020251173) (lf 950360687853895722) (lf 3020251173) (lf 3020251173)) (node (lf 59928551710789) (lf 107762877595716) (lf 59928551710789) (lf 59928551710789)) (lf 134706483601589)) (node (node (lf 88520417992841) (lf 138548666662936) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852204085) (lf 738665111048454152) (lf 7852204085) (lf 7852204085)) (node (lf 729159) (lf 7231979461982978293816) (lf 729159) (lf 729159)) (lf 2089213)) (node (node (lf 10330573028832560988168) (lf 116560447045686) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 1098966279404814348) (lf 101717107974297) (lf 101717107974297)) (lf 1663131) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 1099000914021089292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 9002749779680795328532) (lf 1630279) (lf 1630279)) (lf 15503777959)) (node (node (lf 95117487743115) (lf 16912769148) (lf 95117487743115) (lf 95117487743115)) (node (lf 2886000655) (lf 122607895380024) (lf 2886000655) (lf 2886000655)) (node (lf 112713499443340) (lf 765702103586127908) (lf 112713499443340) (lf 112713499443340)) (lf 17114783987)) (node (node (lf 1220629) (lf 139648580960286) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 765686708812726280) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 107759119499332) (lf 1728663) (lf 1728663)) (lf 3293449)) (node (node (lf 7969822190145161576596) (lf 9298113878533520130106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001528610987) (lf 801717706465624076) (lf 138001528610987) (lf 138001528610987)) (lf 16980386013) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 950367283447365652) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 90170691747876) (lf 44535120437257) (lf 44535120437257)) (lf 68726792233005)) (node (node (lf 1140973575) (lf 98965710602256) (lf 1140973575) (lf 1140973575)) (node (lf 32439284441139) (lf 14160871532) (lf 32439284441139) (lf 32439284441139)) (node (lf 122059683840142) (lf 882795693897973796) (lf 122059683840142) (lf 122059683840142)) (lf 8389615675)) (node (node (lf 810731505810817156) (lf 139649252048936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 855758703373565960) (lf 105015777091763) (lf 105015777091763)) (lf 729161) (lf 3375389)) (node (node (lf 1279072873453092876) (lf 123159530176596) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1423205655862738988) (lf 76973196771340) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 1585320401457348696) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 116007604420616) (lf 123705863954585) (lf 123705863954585)) (node (lf 139650796011678) (lf 765690008958222350) (lf 139650796011678) (lf 139650796011678)) (lf 1990891)) (node (node (lf 110511187435657) (lf 12214255651) (lf 110511187435657) (lf 110511187435657)) (node (lf 828755251310133384) (lf 122606553202724) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7181295691) (lf 97867272945714) (lf 7181295691) (lf 7181295691)) (lf 8389566579)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (node (lf 3825639475) (lf 801728703729385480) (lf 3825639475) (lf 3825639475)) (node (lf 64327135043605) (lf 828755796904312874) (lf 64327135043605) (lf 64327135043605)) (lf 16980599029)) (node (node (lf 12282159251) (lf 112162266251316) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 666609718046916620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827037) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 950363984375562252) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 747685509006147604) (lf 125907840344261) (lf 125907840344261)) (lf 6778560549)) (node (node (lf 10403045515) (lf 13825064995) (lf 10403045515) (lf 10403045515)) (node (lf 7315234859) (lf 116009885892650) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 10738303056) (lf 59928820162573) (lf 59928820162573)) (lf 134705544077493)) (node (node (lf 10805715085) (lf 92369580261406) (lf 10805715085) (lf 10805715085)) (node (lf 7852171301) (lf 9002749773083725561864) (lf 7852171301) (lf 7852171301)) (node (lf 679959) (lf 882806689014251576) (lf 679959) (lf 679959)) (lf 17047716064)) (node (node (lf 88520954929289) (lf 9298059833138968330294) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717040857240) (lf 7010501415318493364236) (lf 101717040857240) (lf 101717040857240)) (lf 6510321749) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1004393985898496014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 9002812830075578630164) (lf 13893181639) (lf 13893181639)) (lf 7047258153)) (node (node (lf 112709673787525) (lf 17046683715) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449436175) (lf 1098994319904112696) (lf 7449436175) (lf 7449436175)) (node (lf 1695823) (lf 801730898994544676) (lf 1695823) (lf 1695823)) (lf 16577781943)) (node (node (lf 5704458261) (lf 6863008542915004121128) (lf 5704458261) (lf 5704458261)) (node (lf 1098977826827436180) (lf 801715505831755784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 7382827088) (lf 2023623) (lf 2023623)) (lf 3440913)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 828739304229896204) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1135030266232471756) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 122606553661476) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 765703206855852070) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 110016824868412175078228012)) (node (node (lf 2080497675) (lf 109960827043856) (lf 2080497675) (lf 2080497675)) (node (lf 92487031319405306755432466) (lf 6789032397843495747592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523155985) (lf 90167202086948) (lf 44535523155985) (lf 44535523155985)) (lf 17114833147)) (node (node (lf 954862087049461892) (lf 98967589650476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 74773770665992) (lf 105015777091751) (lf 105015777091751)) (lf 14564368585) (lf 3359007)) (node (node (lf 10551960982613777399822) (lf 139653010145376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 666610817558544398) (lf 69823216705591) (lf 69823216705591)) (lf 15101272225) (lf 3539285)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 1008894837821472912) (lf 116009215295500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630403) (lf 828740404144177166) (lf 1630403) (lf 1630403)) (lf 1990819)) (node (node (lf 7379382255801213173892) (lf 12482723875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 950352991003951142) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 882806692772347960) (lf 15772262603) (lf 15772262603)) (lf 8389566517)) (node (node (lf 1224988445433233416) (lf 7379535382582227583000) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3557187621) (lf 87970057912328) (lf 3557187621) (lf 3557187621)) (node (lf 134704738771141) (lf 93465736773674) (lf 134704738771141) (lf 134704738771141)) (lf 14093884496544902529118)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 801728703997820940) (lf 31339772715033) (lf 31339772715033)) (lf 1810587) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 76971384635404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 855771900063236116) (lf 125907571875973) (lf 125907571875973)) (lf 134155788124324)) (node (node (lf 13624500363) (lf 14227767331) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 116009886138410) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 6272640672762163413028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1103514964915290292)) (node (node (lf 1543675923) (lf 100066161770526) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 7010510420318724866056) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038938879508502) (lf 1098979471933440056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3219847)) (node (node (lf 101715631349909) (lf 113262180548666) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228341811) (lf 9002749775282748817420) (lf 4228341811) (lf 4228341811)) (lf 6241820749) (lf 3326269))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 116008007073806) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 81371108868116) (lf 13893165191) (lf 13893165191)) (lf 7449976939)) (node (node (lf 918813498284261508) (lf 86871082516496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1360121175145234446) (lf 122608298082366) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 100948774286038799349235726) (lf 828752496758816804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1693418338862825560)) (node (node (lf 83418980840614172431630340) (lf 9297996775047603634216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 828737103596027912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 134148204101736) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 10671579283) (lf 116561923440716) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 855760901994168332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 778271) (lf 3391821))) (node (node (node (lf 79791760605864921497911300) (lf 13087522846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 122608298491966) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 91270203179046) (lf 110514274869385) (lf 110514274869385)) (lf 8523735119)) (node (node (lf 113809185431691) (lf 123154966773776) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816485367955) (lf 9002641686692668473352) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395977) (lf 765703203097755686) (lf 53331750395977) (lf 53331750395977)) (lf 17114816755)) (node (node (lf 3691192343) (lf 7527109346167288709164) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 74774039298056) (lf 135802102669479) (lf 135802102669479)) (lf 14564270233) (lf 3490079)) (node (node (lf 88521357615247) (lf 950336496316022792) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309023) (lf 828750301896310798) (lf 4228309023) (lf 4228309023)) (lf 942187) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 950352988990685192) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866551) (lf 6125057700878335901710) (lf 140200551866551) (lf 140200551866551)) (lf 1990885)) (node (node (lf 110511187370119) (lf 11544059948) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 1004393987374891044) (lf 11342766245) (lf 11342766245)) (node (lf 972888033719779464) (lf 855777398426681386) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577896691)) (node (node (lf 113810124955783) (lf 86871619387416) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213598867) (lf 7010402333927667777544) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 828753598149492774) (lf 696403) (lf 696403)) (lf 9372081034555501134010)) (node (node (lf 3691175943) (lf 123156845821996) (lf 3691175943) (lf 3691175943)) (node (lf 105015642742935) (lf 720654015100207116) (lf 105015642742935) (lf 105015642742935)) (lf 680011) (lf 3260709))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 1004393985764278284) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 78072573984782) (lf 55531042054213) (lf 55531042054213)) (lf 7047258181)) (node (node (lf 1138699) (lf 13423108168) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 116009617686566) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 1098979474886524984) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 112434676543674628493180980)) (node (node (lf 79724190736521) (lf 113259898847256) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 6789140484234552836104) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 828760195353477170) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816703)) (node (node (lf 10330573011789929414664) (lf 109963377180726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825541145) (lf 87970326315020) (lf 3825541145) (lf 3825541145)) (lf 2056403) (lf 3326259))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 122604942622732) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 6789140490831622602772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719)) (node (node (lf 5167521805) (lf 15033720928) (lf 5167521805) (lf 5167521805)) (node (lf 11611185293) (lf 1004407182856798264) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 747687705345048612) (lf 121509793800333) (lf 121509793800333)) (lf 8523800691)) (node (node (lf 12013707411) (lf 116558836432926) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 6789167505832317108232) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777815) (lf 882809985938522174) (lf 1777815) (lf 1777815)) (lf 3318163)) (node (node (lf 119309428072601) (lf 7527172404258653405242) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276699) (lf 765688907835981836) (lf 105015911276699) (lf 105015911276699)) (lf 1024093) (lf 3227973))) (node (node (node (lf 13355835527) (lf 9663963152) (lf 13355835527) (lf 13355835527)) (node (lf 1035920284480454790) (lf 950352989795991572) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 855774099891798052) (lf 40136939708425) (lf 40136939708425)) (lf 15772246187)) (node (node (lf 1171471) (lf 6862963493724590800912) (lf 1171471) (lf 1171471)) (node (lf 1384593) (lf 14160855144) (lf 1384593) (lf 1384593)) (node (lf 122059683872966) (lf 855774096133701668) (lf 122059683872966) (lf 122059683872966)) (lf 1693417238545760312)) (node (node (lf 117108257235077) (lf 116559507521576) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 7231979435594699227144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288969) (lf 3424537)) (node (node (lf 1812111373) (lf 123159127523406) (lf 1812111373) (lf 1812111373)) (node (lf 434221) (lf 76973062357004) (lf 434221) (lf 434221)) (lf 1843297) (lf 3440975)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843072142) (lf 116007604191240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139650796044470) (lf 738668411462385678) (lf 139650796044470) (lf 139650796044470)) (lf 1990887)) (node (node (lf 92919001325701) (lf 12080930868) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524453) (lf 1004403882979688484) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1098971778305130538) (lf 5302231115) (lf 5302231115)) (lf 16846315699)) (node (node (lf 927828394321764490) (lf 9297915701458217795608) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8929061900174174208146) (lf 666607517010395144) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990867) (lf 1098969576328790054) (lf 1990867) (lf 1990867)) (lf 8389615725)) (node (node (lf 10268893319) (lf 100067638165556) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 720657313635139596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 614427) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 1004400582834143244) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 78072708431886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693605)) (node (node (lf 10403029131) (lf 13691543628) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 950363986388828202) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 107762877792324) (lf 42336231399437) (lf 42336231399437)) (lf 139104664461525)) (node (node (lf 9731956873) (lf 139648178307096) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 738665112659066888) (lf 31339638464533) (lf 31339638464533)) (node (lf 974937) (lf 855785089639366712) (lf 974937) (lf 974937)) (lf 17114833121)) (node (node (lf 10330573028832560971784) (lf 123157516910646) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107875993) (lf 6125057699778824273932) (lf 101717107875993) (lf 101717107875993)) (lf 2056347) (lf 3211577))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 87970460360718) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302198343) (lf 6789149498030877360148) (lf 5302198343) (lf 5302198343)) (lf 135255433986214)) (node (node (lf 112709673787531) (lf 16913031292) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449436199) (lf 116010825646136) (lf 7449436199) (lf 7449436199)) (node (lf 120960038027404) (lf 765702103854563364) (lf 120960038027404) (lf 120960038027404)) (lf 16577880247)) (node (node (lf 1677893651) (lf 9298086841542593069086) (lf 1677893651) (lf 1677893651)) (node (lf 828761849185206420) (lf 765686710423339016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827015) (lf 107759387934788) (lf 1827015) (lf 1827015)) (lf 3326217)) (node (node (lf 7969822186296669536392) (lf 112163608428616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 7010591487311040937996) (lf 102816351084699) (lf 102816351084699)) (lf 14832804045) (lf 3375433))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 116008409726996) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 90170691780644) (lf 57729259970569) (lf 57729259970569)) (lf 13429788191944845590572)) (node (node (lf 2080514063) (lf 100065222246416) (lf 2080514063) (lf 2080514063)) (node (lf 92484965266054652776169490) (lf 134154579509356) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999912930287337614) (lf 90166933454884) (lf 999912930287337614) (lf 999912930287337614)) (lf 8523833459)) (node (node (lf 954846693886673028) (lf 7822320299542938452008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957927) (lf 882780299124572168) (lf 101717107957927) (lf 101717107957927)) (lf 5973286937) (lf 3391773)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1098955282677825548) (lf 1564735) (lf 1564735)) (lf 1585320401457348688) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 1004380791624548364) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 765690009226657806) (lf 565315) (lf 565315)) (lf 1925315)) (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 116009483468836) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 97867273175090) (lf 5302214667) (lf 5302214667)) (lf 7852679253)) (node (node (lf 9346855575561) (lf 7379517368183718068248) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579237) (lf 828750301493657608) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 828755797172748330) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549853)) (node (node (lf 10671546503) (lf 113261777895476) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 738678309214519308) (lf 1515577) (lf 1515577)) (lf 1810643) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1004407179904008204) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 765699907515662356) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845)) (node (node (lf 11476787339) (lf 13825761358) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 116009886089258) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 10738303080) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513980628)) (node (node (lf 10805715081) (lf 9371702681051725103134) (lf 10805715081) (lf 10805715081)) (node (lf 7852171285) (lf 6272640657369000624136) (lf 7852171285) (lf 7852171285)) (node (lf 974919) (lf 101162049732664) (lf 974919) (lf 974919)) (lf 3162371)) (node (node (lf 101715631349911) (lf 9298077847537477845046) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717040758936) (lf 738667310071709708) (lf 101717040758936) (lf 101717040758936)) (lf 6510321741) (lf 3178813))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 3691323431) (lf 950352989393338382) (lf 3691323431) (lf 3691323431)) (node (lf 15503794375) (lf 828743700665794580) (lf 15503794375) (lf 15503794375)) (lf 7047028777)) (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600039) (lf 122608298033214) (lf 7449600039) (lf 7449600039)) (node (lf 61028331806735) (lf 801730901007810596) (lf 61028331806735) (lf 61028331806735)) (lf 1144050111280365750)) (node (node (lf 46732801155093) (lf 100066832859176) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296204436) (lf 801715507442368520) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1630359) (lf 134148204101712) (lf 1630359) (lf 1630359)) (lf 3457297)) (node (node (lf 253979) (lf 138551887888456) (lf 253979) (lf 253979)) (node (lf 1126004372998078618) (lf 828739304498331660) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 794719) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 122606687879206) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527523827993837576) (lf 801732003874881574) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13429788191944442740780)) (node (node (lf 2080497671) (lf 112159850332176) (lf 2080497671) (lf 2080497671)) (node (lf 102816619602099) (lf 7231754255613330292744) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412361) (lf 90167336304676) (lf 53331750412361) (lf 53331750412361)) (lf 16980599027)) (node (node (lf 954862087250813060) (lf 9297969755648862617644) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015777091735) (lf 74774039101448) (lf 105015777091735) (lf 105015777091735)) (lf 14564368537) (lf 3408159)) (node (node (lf 10551960982613777367054) (lf 139654889193596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 738678309348737038) (lf 4228341791) (lf 4228341791)) (lf 1013431976714764448) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 123156108132504) (lf 122606285062156) (lf 123156108132504) (lf 123156108132504)) (node (lf 1663171) (lf 9002839848374808018958) (lf 1663171) (lf 1663171)) (lf 8929278100447367282850)) (node (node (lf 7379454313395251101828) (lf 12483584058) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022219) (lf 1004403883113906214) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758980235) (lf 101165807829048) (lf 13758980235) (lf 13758980235)) (lf 7852564565)) (node (node (lf 10035389073414974177288) (lf 7527109335172172431384) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3557187605) (lf 1098966279136378888) (lf 3557187605) (lf 3557187605)) (node (lf 119311307415701) (lf 1098971775352045610) (lf 119311307415701) (lf 119311307415701)) (lf 14093884496544902398014)) (node (node (lf 31337759301653) (lf 139650057355316) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 828750301762093068) (lf 3825655849) (lf 3825655849)) (lf 1827019) (lf 3162419))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 116007872626700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 87970862989332) (lf 125908377247941) (lf 125908377247941)) (lf 1892455)) (node (node (lf 7453250302387237781643) (lf 14228414548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 1098994318964588586) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 6789149506826970382372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135041811574325428)) (node (node (lf 3422724115) (lf 102265185058846) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 747672310303211528) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777875) (lf 101162318364728) (lf 1777875) (lf 1777875)) (lf 3227907)) (node (node (lf 119307817394325) (lf 116560715481146) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341803) (lf 6789149493632830849036) (lf 4228341803) (lf 4228341803)) (lf 8389369941) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 122605076840462) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777927) (lf 747687708834709540) (lf 15503777927) (lf 15503777927)) (lf 7315742795)) (node (node (lf 7527046280383705464964) (lf 6641584550441164013584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1360147564766478350) (lf 116011630723140) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 100949364644900102929465358) (lf 828752498369429540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1693418338862825528)) (node (node (lf 99516071190675) (lf 9371783751342576058408) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796951) (lf 828737105206640648) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288981) (lf 134148204118124) (lf 6510288981) (lf 6510288981)) (lf 3293461)) (node (node (lf 10671579275) (lf 123158993305676) (lf 10671579275) (lf 10671579275)) (node (lf 483381) (lf 855760902262603788) (lf 483381) (lf 483381)) (lf 1843423) (lf 3457357))) (node (node (node (lf 79791760605869319544422404) (lf 11274616867) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 14966587472) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 91270203375654) (lf 119310502109321) (lf 119310502109321)) (lf 1990771)) (node (node (lf 87420906365063) (lf 138548129792016) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213615283) (lf 720654014831771656) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535388905489) (lf 801732000116785190) (lf 44535388905489) (lf 44535388905489)) (lf 17114816747)) (node (node (lf 2080563219) (lf 109962706092076) (lf 2080563219) (lf 2080563219)) (node (lf 105015642841255) (lf 74774173515784) (lf 105015642841255) (lf 105015642841255)) (lf 1008925627771322520) (lf 3522847)) (node (node (lf 105014166282395) (lf 1004379691844468744) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341879) (lf 855771899660582926) (lf 8523341879) (lf 8523341879)) (lf 942147) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p35900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc325a4c78d0f010c1e6e4830716ed0ce622b8488860f051c0178b49161e002c00c8b2d044e18bc6e58785107e20a41838b7b0e2207ac58c833915f10c1e0a3802f16922c3c010830705fa04ec00580191bbe06741da405996d2016459f4ddf805e2cb41138dcb0f0e20c43ae8785107e20a4317803502ba144c0f586bb16322be43848339826a36b406e8b4d0952387a184c271167d05261658b3f0516098a010c02f165a377c11a820706161a2c5bd8309028e2c3c19c8dc9044e18cc01a82410f0e20c43ae814902760ed40f5819d15f200840ae420786de2cfc1b682069c37010c0b64dc9805e37245964ddf805e2cb470d8dc985762dda507c0b105410086010800b003200bc59682270c6600d41208785107e20a45078a110a2614545b78dc9169a2ddc58c87110cc204d46ef86749b930b0c70e8dc90c0a199422584c70b61387e33086749c3b0b0c1534e15805e2cb43198e149c370c4c19e8b0f067e2dec0178b2d044e18cc01a8e1984821e1441f88291c29385e22c80229c2b2de45bb8e138e22382a217c4170a2a10ba708c2350c1a185413480130621383e5bc82d316d1383611a8011003209a430783109c1719743374e098aea156a703c04b0a4205d26d1c04b1b4538160f281e30045380e03282688e6f1cdc0024e0183c60f5a2fec5fd0cdd37fe114835d05e137f63458b7a9bf7080c58c4df98cca16c26fbc5750a4d1e7e426879e907b16ac26747478e8e20f26fac65d0c8219bc3008825109a20526f9c657132537c620d844a9bdf01ac2ad4ded882e10c435387c91bd720c441d4ddf89520372417c06504cd1d263a4882e8f1b21343c64ddd845e013431d82529baf18043a4881c9bab187c01182610c3e008c36a883983360e4a3d2c45f00451e8600c829b061d1d0e11786390d160954005830c8e831a2c35c402f8e8220e45ae8dd5161e0cac01744d3850e08bc39e82510c061814269473d800e0024133860d054900be3a0802f1bba2dea017c02f050e37545878741045e18e46eb82508e770afc5bb4617827e0bba017cb3f005e081a245c7430f49081e5b4805985ae2de2017c02f1ba22d32017cddf16f618e459f82291baa2c3c3a0883916ba08bc6f5825104aa09ac1a18b7516aa04fc1ae8207014e02dc0588b0915f20164017848b0f1e1cf439d87a1000a17fc1794207961e2d5409f8229141e284415282a10c2e199c1dd83cb16f20bbc3d0873d0f1e122c16c80511612008c0a58557040e139c0894deb96ee01140268af916de133425b82bf130137a620d804d0c76111a3afc41b009a18ec22447478e8e1d7a6f3c84d0f2d37560248741107208bc6f382550c7237545bd4de7869a2dec6efc7411bbb20e46eacb5d0db62dd2269c26700220a92266c4d30b3213323a0c22f05560b1c1608b7715f22d3433080a91bba1d045b7863b1bbe094c143828f167e2d745ba8dd5161e379c0ba85210db62dea6f3c22b0276051c5aa83c106ba0a643cc883f062a1e8c1774de5893e133a6f1c57d09113786101821a9bbf2ddc1638af905822d3405482ab1bb60c4c330822b06820d345aa8b7b07821c4414c87398f2e1ce46e3c7b707d91d061638af905822d340548b770cc208ac155862d096e1d046e38b5507820a643cb8739104a19d40f58711161e0d345bd4dc78682376a3e3c83f0f8d1d061638af900662ddc25b862d082e0b045a68ddd0152198411582ab045e377c12986070c722dec3888675104a20a439c87410f2e1f1c14c843107760f0428a8b551b8e2c3a6efc2c1169a0a1c6e8cdd1167d37760248dda9bb31a2c18748399bb220e26edc1eb161d37660248b0f1baf01146eac1eb15f120e61478dd316de08bc126825106260d1c19d83490c0a18845878b5516f62ddc09f8515045a1a0c38886a710721ce43cf82f507760f041518b4c9ba708bc026863b04a137461678b789b9f20a46e6c83f0f09372e31780350481372633380bd054d371e0a3830e9b8b0b3458448178e82205c3004dc38f2e21344124dc18b9215cc2fb4dbf8ea236f642d8774822314f43bc88470ff5043e0878011022136ee3458b6d86861af25a9c33f06da0ed25a4cb2d06662c3a4fdc39f074e24524d0c9fb0d3a2682583c0bd0b612c165838b05161a0b445a94b0585b60b4c5824b0796922c1c16a8b6c9b7321246dbc8330fa936d62ef85790bed36ce00b80070c6e11226d8c5df0a1615cc2ad4daf8bc2361a6d6c0b10586036a51aca35146e156a6d5c665054936a638287030c3d369e6ba82111b4b077c011448b8c86096a242c48b0a8612126d1c41b0a4218dc2254da18afa073a6cfc57d03a136764048d9b90aa1fba6ccc5c10a32365e0f68d958fe2211c3b84d938b7607b42f58d918ede21544044d8f891e12ea6c6c3b102d2073a6c5c5e108aa126c2744d898bbe361e22a84ec9b0b11542ef84e89b071bec38c4d81893613226bfc77510b61d8a6bec5dd03b61bcc0fa8d7b8e3e35e63be881110c50f5636a861e83a7199c2d841c983a6151c0e443d387aa16bc1e94d778cc219ba6bac19303ba08426b9c1e104150bb617683669ae315c41d086e09adf175c2af85b50bd935b610581dd02d935ae0c281f29ad316dc28084ba8bd315ac2f44d67815e02cc2d84d658c32181402482549ac7051c186423d844e08f26b0c04301b9) (ReplayFast.packedGroup 6 0x210a750c08b0102008a74fc6a10dc11ed642a87b49d3b216c3d44e9b90861b8274cce2b10813a5e2278e9590b61fdc29e4e938d9a1b4430f4e918b223892747c5770a4d3a3642285b71d17211c40585ec9d130c746324e8790c21fa641987e89d0b055434d8dda9d071c442614e81818e01dc57a4e7983ae177473c4e7f82aa06a2726c5dd0802393273ec1d71cf717742b48e798b7617b4403885b0eea39de1fe8d6a9ceb126c27342ed8d8a0e6c1764e738ad216ec2f64e718bae1b1437983f51cdf1c7c71685ec82830d941b5814105e939b62f284091ae539ae0b485269cd30bdc1a94e678a1e16c2732cd670045398e29b84789cc314e40d34e578bb61b2c72b4e4d8dd639346b54e5f8ace140c2f54e5d8b76384a319c50b0c65396e709817b102607cc3bfc7c10efd39662e585f69caf0ffc38f4e55908e1eaa729c5bb0ad6384c0d48e519016393e42387669c9b35e47124e4b8a7a1d8c42d87f69c6738cc3ba46fd8dfe1bf430f4e498bc61c04204872a9c8f040c2744e458a16173c2934e438a16149a720c4330a4538fe28585229c7b20444074e3b9afe06a2052c19708b2156a051c0a3000e029271cc5dd01de07da71bc2f707a538d617b83d69c63176c7184e3390b6201a6e2c5db1b8938c62f6880710b637163ba88591b8938be0ef80fb0411376e2b285071bb5377e6ef87ee9c5b201c715c85b10b138a608b81ec9c4f056c6f04e258bb61b2c200871e9c33100c0f94e15880a06646b94e138ad617b2707c4550911380e42a88529bfb11ec6fdc7ef0fa321543e847f1908e1fc26f0c5c10a0e157c28d8d9d1add377e42a885c9bb7146c0d48dc98fde21543b24dc583e614ec38f4dc1832207323bec8110ef936161f781f296f321543b74b698dc22cfe407881110952c3e0c886d3071d28460c68d72941f12942d8483b8bbe37023d7c1df04151e5e2e784330a4919362518d848c971934325855a8bfb08c41d9837d0ab619342fe473b909620443b543618f3e1e020a4c6370a421afa072c12b01b500860108b5d005e2cb4194802f165a052457c803110760394113836107760f1439d8b4d047202a43c0884d0f2e0a643308b768cff2c245bc82d9167d0d8641d8dc90cfe1e1441f882902922be470a87af16f5081e05d85b08293372411a814906c2283c5a68b77040e02b46ef42078292081c0728dc51421081e330802f165a18bc41d8361040e19fc3c2883f10522c3a1b0c83b01ca05240108b5d005e2cb411383bb078a2d3419482ad0cfe1e043c2884d107e1e5c4148b770c5e198414c80a701562c241b08b0f895219c2508c361161120ee0108b5d005e37845964361825637ec06f40e59b920d82070c0e1001203921b0c3611c1e2d321b0c83b16d205240108b5d046a00bc5968a1107a20ca44ba82f712f20d8459f83ff13162de439582db0c96380c584483b9b922da40a4897b077e2d345b48149046a0a8405b8b0905b62de2103c02116ba00bc596832f06622c3c3c18b7a829300bc5968207169a2ddc3178b79044e0aac0108b5d06520b0c57c803104821e1441f88290292384c5bd47af9bb61e0e11a883a82931a2c0108b5d040e2d340178b2d044e0aac1948b770c5e0b0c57c803104821e0c42787af0292067411a81eb161e051c1a2830d06b237841d44dd18c6e1ae2103cdd105c6081a6f0c27b16e9081e6fe80651bbd05261038b3f1bc201940a48b4d05c637f611a826306fe383a6f0c149169a377e5848dc585aa2de233fc02f165a089c6ef420782922d34103867f1b89377e11d862f16ed19fe33f8b1892ef02e4272810900c6156a3ddc8310f7520ee0a383451bb11f2e11a837f04c919fe0988de08c671724293414985862be40a48dda8bfb01ac133444b8f0a20fc414866e829300845ae802f165a089c1558b770c5e0b0c57c8031065209040a48785107e20a411a844b068a2dec38886330e22051c0178b2d044e18bc018802116ba0ca41208787106220ec3c2883f105205bc28985fd0d4d18ce0178b2d0c5e00240258b6f096e19d432d82a88897051c1558b7705862be40a4802f165a089c317803100422d7419482410f0e20c441d8235061e376430a867f16f61c44353851302e600241544149805e2cb4113862f006200845ae832904821e2440287cb0f0a20fc3dc83bb07da1c440f58b7b161e0d140a3816d02e2012c0a44307816e0a92103c2cb16d10086103802082932dbc2898417096e10c2010c02f165a2ddc15d802f165a008457c803116ee0c1c1688b7b0c6608d41138ddf0e2209043c38831107607ac6fe8b0f0a260cf46b1867f0d4d00865bb802f165a0c1c1688b7b0c6600841dd8235044e112c1618b4d1bbe1c44330897704821e043c2884d107e1e5c41482990cea052405380ab09522da4584812b01ba37ee0038dfb021125de5bb844b05862d34330830705a22dec6ef802f165a18cc01083bb044e000401a8299161e1e6419e883f0f0a08ec13583b288972ddc18382d116f608d40178b2d1c32009401c803516de2c3c20d833d1ac6181c3478ddf0e2225dc38c85d30ba2112a70cc3071bbe00bc596830705a22dec31982271c31388e003810885a308d419f868b0619052616882cb02922c240328b3e9c4320143e54dfd83d62c3c58c833d037a05c26efc235005e2cb418983351bfa)) (q (ReplayFast.packedGroup 6 0x20043f788530a36145c38981e90842164c24684ad13023cfe2e584c89e7b13a479dc5e70e693ce61d681691d653cde2ee817b03e53cd60a68e429e6705340e64f318df21bdc30f4f2f8d861b92796c59d0b5e1c623e9c8470fa51f0672881a48ee71f043b94f0b9e1606b2795c18d042602540e54f298dca2104793c85b0bb6216438f4f258cae3c8a3d1c83f0f453c8e59f86e49e431bcc2ed83f50d961c7a78fc5bb1e3b1bcc0ec83fb1c6338c4298852f1af53bfe77f88e89e3707746d24f0980f23c22274c4e91e331cb44c54e478bca11547234f17873e3c5636286e49e27195c03c842308f539ae2bb8e6a89d313a44bd87331e253afe37985db1d7d3c4e76389869e23035401145198a0e1462745ce8b10893b1e36186f31d8d3c3e0a985c11e1b1a846ed4f0b8a761b923d5c779108e1eac76a4f099dc2048c3e988470ea93c1e3f187509d73171475c44e98e6613a270cc5dd1c313bce2e08ef29e0b08bc1a84f03884611ca778c04902dd3b7e2e985d11302108c4c24745800a20143a24edb880e3b7a747c5bb03ae396e2ee8e5a9cd71acc7354d8582f606a26b5c50b0ba23a3a3d4c5dd0f511fde0f2849f0b611ea6360853b1b0a0e3a2f4c075035913a63d481ef130e17a410f82210f5215a42dd85dd0bda203c408884b101221543f7880710b61dd444381d712a21cb44c586c309d23bc432b897f012a15f424484850a92115422c84571ba6260c3c289790fee09ec13f827504ce2c823fbc5690dc21a4c3fb8975075a0bdc1a847f78d2615f42b485bb1de626147208527130206f4279833519b91e162ee84011ad513a6396898b0d861ea42b485bb0bba17b440488550fde201c42d87f703ae25442ca85990ba6174438b8981130a141c2748ef312fe25d404a857d0912121422684211ba614f428c8185029a25e41d683568bd3261c2f489510f5215a42dd85dd0bda202c42387671db6244440788111096202442a87ef0f0a1bec3968ef11316195c361897f0afa1c6434986e1072e0e8c1cf897512f21acc0c88985039a3c06283814d0a353bfe4c080e1018e14045d2478591d215a43d4888503ae17741dd87090ba617444c080e1130a031c2808d9302b60fb43dc883f0f0a1c5c5d68ba90a2a372c5d18dd3172d17a64c385690b761ea42ee89510bda203c4058811108e212c3b385e91db6244477f80950afa1bec396898b0d8612242ab8d9f072e3a9c3704eff92a21ea44c385690b7617742f685e9101e2044425897f0cae3bc2754c39707460e7c4ba8ea912f13bc637d872d13161b0c75386dc8bd31ea44a885950b32174c2e885e9130a3bc44884efd87de3bb276dc17b074e3b6a77dc6c10d8a156c77cc19112f13bde0e481cb03220eca77ac0c103d93bc64c085690b76075c2ee84e912fe3bc4403880910b621543ba87ef1dea3bcc4ba45e98ad20e9c2f44ef5812a39dc4bc8191075a367a73bc5dd1ced3bce283815b0d42146a778c5690bd93bbe22a84e68bd317444c285070ba626042dd81d70bba05ec0aa8edb0eca1d9c42a88470ede1fbc40581ed0a3212cc2f44b458aae072a274c5690bba195c27e84230bd6201c405885b108e1dd43e98473089a14e422781f11306039c27447a98e661ea23acc7c10eb12cce5bf8b3304e22d123f1c85b0fc53bb637d8e349dd700ec06d41af880a38d20d2c1af0a620692774c3ff1da93b9627d85bb0bae123c77287510eae216c41987e3101a137429685ea9dcf141c2b1815b0d42170428d4e418a163902772c0c709ea0482771c50b0f2d3b8632b856d00f2113c27c8478972b031c0ad8b948f531cb43d44edf85ee2c3a76ec4390a453b6e0d481ad029a054c0aa807b12ea26144bf8df78a1617443598df69db31b4c7244e7f8aca39fa735c50b0ba239aa76bc18d0bca084c10481d1039a03ec0af8ea08f53262c3d489509dab095c1b54d8790c21e76419879c8f531b0c2ed86fb1116261c44389390ad2078476a8911074e3974403880f1016361c42d8811108e0f5c3d4884b0ece0bac372865712fe0da44bc8e151d820c0c17b8225025a03ec4ba80ff090a2da4011843b13090da60be836904ee06b276ac1e10bca16ec2b4888711161b0c2ed86fb031a17b4403880f10b620443d4884b1b0e0f5c50883d904220bac05b8ed512f20c1418182f712ea0e8c5b486e50dc2261432b86930a1617442bb85270a4625fc2d881bd02ce10e43338dd49dab1b0c1cf825707fe0d92769c5d30e31361e40788111096201c42d88590f5207842f288870d86176c1f784050e4625e433e839f04ae260c37283650cae0bac4bf83db1b0e115405b84e709420a92587c3ad161d3b462858e6a871b0e344294ecf87f635ee2ed8d7a9d9b0e940a9869d1d6b15c475a4ecb8ae2171c28381550d36146c764cea30dc13b1e2b485d70b7617b4403885b10b23afa755c50702aa3aaa762cec306a61ab435a861e9d8705ac0b180229d8317940cc81e104213afe1fc871e9d7b155c2aa838e9d77174438c4eb9818e07b275bc49b0b612da62b48d6f0d422da2737c5d70b721bac7374eb583521cec370438d90aa210a1c5c38b0ab20e32731ce630db935ee6bd81f29d670644758c57703993abe2cd859d07ad3ab62838eab8d36146a70ac5e51c293aa617b8407161d3a9e34987189d4b02546cf4ea39b36) (ReplayFast.packedGroup 6 0x35c23cbc5d10f2d3cae2be8f2a8f5f17943d7430784660c1a417c231105d36ee31c8dba9bb308d46ec474386861d0a6d5c2331b550956117825484a708bc129444988361122348c50f0d21052e288814a849f08bc1274251845e0942126c22f049909a61188268854308cc15045f78bbe17da133c23104cd0996118826484c708c4131452b8a1614aa292c50b0a4914a62858528894f107c253444588361112223c41b088d118620e8460855308cc15442a384660a8a153c233054d0a9611982a489d7178427544e78bc2139a276c5e109d913be2f084ee8e57178c3954b2d805e2cb25aac02116a90c3e11a830e862308d4188430d846a0c32185c2350615358e11a8d62841f179410742098bca08226b9c5e51ae5082e2f2820a841b17941064f3d8af21daa760c4051d81134e16084d29aeb17946ba4f138316072a786c4ff1e253c2e201898a9de7010404d42118bca084276ec4570ab53a360f8858f09b939d624d84ce9cbb203c0114e599d321b82723c03b01351e5e28586af1db9149e361850b0bae1e5c293869313023a343704e2f82ae3c32255c6570955384e2f084550ab5327e1ff8e6e95271bac4c5481d839a07440b08ea0901f179471747ef8842120a3eac40503320e3a3e8c39d02fa376a3b5c5df1cb11d9e0eb8e4c8e17113c6c784750fa21f720f3c56108f211ec226844f0846260c73a8980819313a44c485c712a217b448880c903ce26142b98575130e25fc335c5d71c26203c4058811108e212c3b3885883cf3aac3f788551012079c4bf8579130e148e2eb8e5c83cf0e9c03d865703cd12ae285807b0ae20e9c7a8853b0a6e06b43b4876b106620443ea884b08ee1b9c21086930a45032679e80c883cf15c40aa8eab03ce1fbc29d88550eca06aa0f3c5710d363aac75186e2819313a44c485ed130e327c112821f1e9625442f6891109d226242eb8e5d101e2044425880b108e1d9c42c897f101221543f78eab130a142c3ee880710b620042b883a70956178c44288871112222c785840903c2194c32a8f590dc21a4c34e869512ea3d7429385290b3210846e98e4713063bcc2eb85c7091e13cc25d84b901921c2c3358601103a1efc3c58241152631240f385929ebb175c0a6816302d6394c0bc82111eb703ec07f80229eb312ac3608e48993f13a44c48c9f1e953bce3cb8980993f13a44c485ed1222175c72e880910aa1fbc755898512a2203c408884b1016211c3b383a709563d64729814d0a162544488885912fe1e5c4c08571074e3bcc37086930d3a25d464f85269eb305e40bd8e6d1271327e4a88911074e178c2cc8eef130613cc64f83b7080e0bdc7574ef38e02178c36086c51de53c2e38085d71cba203c408884b0ae20e9c2f186e51e2e1b04779c979080e1caa755c5710b8e3aaa42cc571074e01ec32b8f0a8bdb12ac274895110b215742bd85770afa261c4c2897f0cae26242eb85c707ca25ec2f68809101e215440887ef10963c5c4bc8ef31db625d23bac85b0eea39da42cc8591e7b1cc42554f25831a39b242cc859130d3aa62eb85ec90b32544274898909563d2c75488589d073b6c4bc4859931215a42e385d70bda202442a87dd100e216c3ba8859130a142c79e8f250d261a744ba81691db639142948979130210847ac88e90a02031c7414f5984263d5e49c8f5583ae39da792c9890ad2171c2eb85ed101e20444258f250dc13cf64c485690b8e175c2f6880f1022212c42c89851e7a1b8437286930d3a195c4ba897f02d2391477f8f53812a072c7a7c55709113cf64c48f258d8a25e476d8e8b87d225d242cc5690bae171c34d85ed1012203c42a88110fde212c779897507ca25ec76d89790edf0e7c36286e0895713a44c489511316176c3618e8b12220e9c2b88ecb130a12ac2b98575130e25fc7928e5c8957262c27489891d163cf47a586c309d226244888951074e3b2c4c285c90bbe142c2b885c710763d3c474821b00ea07847a8897f09561b8434985230a4e3904210814d13020694063876510aa1dbc3ee885383da163c38884c08957142c37585db0b8e210442188451096216c42a88471022200442c88530eaa1dac38f81ad034a0fbc0bc8535029a0844293879701ce1a4c4c08713018e07a408f84ab0b253d462858571074e195c7a286e50a722124425883310221f543b58477034a10840a685249e9f254427489890d860e9c765898510761bac10b893903ae05ec7a6c4031af53d162b883a700f6195c0d6873b0dc93cf627487349d17262c36184e91312176c2e389511e7a15742bd85770afa261c4c2897f0d36195c74586dc9e7b13a44c4898b1e7a261c7a28f4b87ca25ea7a3c21503993d164a88f47072e0e8c1cf897512f20bdc7a5850b0b9205a47a24f4b92a23d1c1cf89791e9224e40eb8191074625d417b839709d2262436186eb0b8e26142b1869b1e9617cc428c40310a1371631b86b690a3141c37585db0e3e371442e885b10aa1fb442888030a2e1c4c2c98421095a123426489809e97158c28381d70bbe07340a6851b0fda216c6e283ef1d5e17da7a4c2151c293d1e27489890bbe3d044c2850b0b9217dc10a893903ae39344bc83e912ea05a41d682f71e8b14946e9834e9e870eb417b834e9423177c10a8a109e831b0c37585db0b8e141c2b1869b0dc22104421885b10aa))) (q (q (ReplayFast.packedGroup 6 0x2f945e986db17d21ad435684d9033e2e446d1834509023f2c75e44d98a16176c74688e9122213642928481029a113472581a689b3221c445842108fa156c36a861f09b2260c29ec4a109cd13662ed8d8f0fb61f847158e950eb21c7426c811e83433a34474891100de122429e84550342260c27a8bd2903f24442b88e8d11d2031c2e3817d0a7a01bc39d8fab0d261d947218e3f16f21f740a6842110a514f62448485089a1154210898309ea28f46c787df0a791f5e064857912220fa44ba8f411f320e5c1d081d912f225ec20282f71d7a0e2c14684888ed3172c74688e91222207c4bf80770e62262c7e789850ae624441f4897512fe3a3447480771f9e2614375876909f2260c3eb89791d9a11040b585249d9b126c1f2897b1d82133c506c10501b51f5e36185711f7e3eaa3b4c91107d225d44bf8e8d11d201dc7e789850ae20324443888b0ed2283439d853912f21f5c23a84210a4a38fc7668fcb880a3d2a766c3ab068a0e2c12e8fca941b24442b88e8d11d225fc03b8fcf130a1da439d89790d861bac7668975141a149471f814d02d60d140d387631c561c7c1f284cd07de25ec06d80b107a528362ed897f084211047e889111d1a23a44bf807708ea1f3c74a8a0d07ca02744bd805b1d811da64888e8d11d201dc2b886931c8638fc0a684210ed23eac0d281a712f21b6c29c84790faf1f5c3ac83e512f63b0407381228ed31da46db8fd388ea3f46226844f0d7e260a7e7c6c30dd6055475583e91f821fb44ba89791c561c7c1f283ef12f63f360f082f71d820f5c1e98705060d207e48885cb0952032413588871116118c2bc87311316207c4c28ee30866120422c8e8b1f973b0c24f84c8903f1b0c37585710b8e1a6c75587ed1b361fc4715884310ae1c7436e87130c82200e32e86230cb219c4401881e9f931fa426f4fc78dd61b0c38e473f8a0e1224242844d08421cfc6cd85169f8b07841084fc3807a02727e0c56f02fa1b2c0d38fbf8ec638ac1ff871e9f3f00640b64f778c1e1ada42dc1951eed1f9e3bc87e710b51cee7d5873b1ae11fbe3f785169c4b10047cf8e249f7b3a341124fbb8a721b6c0d64fb98a2a1b727dbc6f31f6b1b0c38f4fb38cfa1c8a79ac6931e693c561d08f149f6311542774faf88463e427d6c49f09953eae0be83a103593ea63618e6e9f4f113c26e4fa5808211127d1c49d0b613e8605680e29adb066c6b64f9f90c63e763be81f69f371ccc4c44f0d83ae3c344884f998b8e05546cb8eaa9f2f100c7474f9582f6075c0f84f938dd61c4a7c8c5b50d3635bc7c7cd9d0a2d3e362dd8ea903ae201c6de81f09f1714647c4cd9b10123aa27c3c7df0fe53dae2da86a11ed53e162708e870e413d7628c8d9b101217aa785c9110ad6202c72781a9074225e41f2897b1c2a24e47ae8f0b1d1d3e0e0c980229f031b0c7bfc6eb0e3d3df61078f7b841207842074f798fb2119c28c4f7785f2052a7bac637088d2d565aa831716593dce06080e702713a6e75185168d7f126c27346bb8d7e181c35d4ddb8aca1a6c2df851b1bb6366c29d8e9a9ee3123c26e4f6f8b1e13727b6c5b50d363dae2f58d9d0a353da60c9814a9bf737ec23a4f678a5637a41ab4f65829a054c72186b312e91d163a287fa9ec715c40aa8eab1b9337240d3483984ba20e27aec6d303ae201c6de81f307ca0fbc4bd8f538e021caa786c17b0e62262c784c6c31dd31bac7a64e8d85ce0322739c9791d823d2a72fc04d0c760952729c48f09b538762dd8f5c9c170bdc1c54ded8f0a262a6e5c98b07de39ba6d3c49b09dd366624f80229b2711542404d8d807a0104292406180c2156a6bec693029a14a26b6c19500450da61ce836890b71764746481d8aee207242ac4f91e11213e2eb8e52909b18c46f648478bca369a422c5071b3120fe2eb8d92906f17946b648358afa3d4a419c5611e1920c63658ee8904f15a4738482387f635f240dc5d71cbd20662eb8e72814b179405248158c46382a408c2331c391e8600d87a08c2f08b430b473d84661cf2113c2271b9520162bb8d8c83eb17740fa45f18bae17c2179c22d05e50bc611682f085eb08b417a42ef845a0bba14cc22b053110b620b842c8863105c218423b844e08ea120c227048113762ec84dc8a37141c28d45178a0e145a2f7c5d70bdd1c7e2ed871e83f317740fc41f18bba07c20fbc5dd03ed1c862ed87208e3b176c38e47258bb61c92271c5d909c513862ec84e089b7176426d44df8bb2137a11fc227047d08e611382388ec320443b04005907e00123e2c84f0f89200e42788268fbf20cc3ef475790661d5a3cac8330f291f6642387d88f27211c3c94801908e21123ffc8550ffd1fe642a87f88fbb21543ee468590b61a122c9c85b0b251e6e42d879a8f7f1efc41147cd8f7e1f3224cc8050931062640281888e9b20143a647b190621ec23aec8310eb91ff642687fc8e6f213439b4685906a1a123ffc8370d09180640c86008ffb205430047fb903618022c9c8010b251fe640185928a7b1ff429e47d98ff614f23b0c7ff0a791cfe3fc853c89331f6424c41898ec20622002c73f00093d863618ecf8de6076c767425b8c8608a6114825a9ebf06140f9c5dd03e53d762b585eb8bae17aa7acc3c5054618541508019061d39062ba85cf1c813d460c6820a8e47176c3914d718d8a) (ReplayFast.packedGroup 6 0x403c0e486d911d2283449c818d1dce0f944ba897b1ae63c947418dca941b067c2af85b50bd6202c400869b201e072403788091b36146c409875903d63f8a36cd00d033d01c67c5897f130e26142af8d6f100e202440588130fc62de43ac8e8d11d2140c808807108463b7c4c0813d1002108476f8423130236044c1844f0cc613440608fd908de1b743618f188cc712340c4c0f309b904f621089870b6a1a4c28a8d8312f607640f680c100e73f7c38c4071930a261c2af85b51f1625fc6b788091b36202c3e98e8d11d2140c80887dd1112221428c85170d3e1a5c09e847b08e601cc038844d089e11444c18189130205440638d6908d3124c24887448313174c24d8d81044213bc2678047141904f64c289870abe16d47c5897f1ade20246cd8e8d11d2140c28b86a112ea067c32b86db12a20ec409e898101c2031c5e9413d930a261c2af85b51f1625fc6b788071012366c40587d31d1a23a428190110a2e1a844ba819f0cae25441d886d90db61a5c34f86930a32141c2e982211b0625ec09e8475089a113c4c1849b1b022d7427784cf0082283209ec1d903de194471585d7033e0674444888500e211a474a813d0e5a262c41386f30b26062438e86630ff540464c38f8b12fe3a344748503130a35bc409875910161f4c40088071c56157c0cf88871116262434d8f6d1cc62544809806f036a0214047901107ca25ec0f5811f01ce3fee7fd8846a027261c4c2855f1f1625fc6b7880b1002262434d900f033e40440c681cf0a8a0f944bd8e490e69404674682209cc701e432b8e62a01f067c1cb86e70dc2195c3628951075e25e26d3c0e71b4d3a0e0cf86c30d8a3a0c4c5500d81260322805ce330bd5402604981c8a00f0c143484ffd8a86155c0e74ffb87de3b04204897913163fce3658f7e9f7b1b144bc4eff85ce3bfa7c5c0c9033e02644c389851fae3ef40a68f8a9fdf10842424fe78c7637c27c5c19f013216d42af848508423e2a7dec19f01323ef46d04fd78afa3d3a7dec19f072e0ec41d7897512f21b145b44c7d996631f41388c6a9f7715640e84f9b8fd220327b2c18d03a13d8e29c84dc9eaf13cc7294f4b832206347ab89789e1b155c2434e1d833e06440c68979127224461f981db1ebd1f5e1048938833f38747cd8e1d033e1f5c41d89848faf244474688e9033e1f5c4bf80771ec605f40bd897912720f947f747d79c3a3a34474819f1e7a260406387311e1a262c3eb89389e1710843498e3e9cc32de40f64e1d9d1a23a44c38e61130a38742818ffb0aea25fa70ece61130a3c2c2e88987122215ac74688e9033e032470e8807101638ac3e98e4f1eca3eec4bf80771f56069c0d289790a7214ec0bd8397074a1cb423a8479127225d44c584210db638543598b1f12f6310c71f803d0de615147a5809c9f773d944888e8d11d2261c70e880b1c9e20044048e61130a3c2c2e8856b0aea2e444c08fbd1fd92e462ba85d11dc610cc5c84f6592223a3447489871c3a202c72787d3100e38ac6de8e61130a3c2c2e8856b033e03240a681531eca25d42a285750d6625fc295807708423eac7dd847512f22c7c29b872d07563f5c020898b12f602743798f4b9fce20e2785c9111312261c2b58e8d11d23fcc70e880b1c9e3c2c4bf80771f5625e44038dbd1e963f5e4888e8d11d2067c70a8fd69e17261c4c48e8d1fe6067c7858efe9fdb031c7254f0b9222261c70e880b100239844c2819f0aea39043498ee307ca05344bd8f0b1ae205ec7f689789cc3261c0cf8e8d11d23ff4730850309f63bfc4bf89830ba6362c24d84cf099202b421b80da9cc324440aa85bb0ad63a344748e1d1012202c6cd87d31c9e146c28c900712fe01dc73081a4a00f24442108e1d1016393c0cf9005034a1b6c659500580de1212801c06f02393f5e49c817b03ae3f5a800c17d074239fa7ffc40b04153ff64888155130e15ac4c48ff31ed93fee74688e90a06140427d897f1302260c2198d929cc31b6c7304ff9899216ac38c4ff7884212ea6fec4230b7a37f428c4ff59d92146a7e4cfc910c13fce74688e90a06140427d897f1302260c7f8c4550d7d3fbe70a897a9fdb385449c4feb815a037a7f4c559041537266e4851a9fcf0fbc38f4fe58fa611d2730c47b08f214547304fe381de047a7f0c6930a2d3eee2b786930a56108423d8fbb08e93f7e2d584d09fbb010404e4fdb8da6102c3954fd981e6047a7dec4211c7e1a4c3598fbc9faf03bc0f84fd58fda1fd471587730e3a16440f64fd18df625ea7e7c09d1f97004c0b64fc18fd21dea7dfcf310b613ef67a089749e031a4c7804f41874a06a4766c53b0dc1067e7de8733033d3a46020803b099939ce26480470891392e2e28b790fba07b42c784ba97231324266849f147b010c06d47e18fc638ac3f048539dce1a84764481f8d9e0bec34847e189b61da62c6871c89b336f47158e910f09067e7de85f313123ef4746821b0ed22604070873113161bac47480c71222067c4bf807709fe3f3c57c89850bea363404e805b1ce615c47e08f350e75067e4c0873113161b0c2ed8e8d11d2031c2ef8887111615e43eb89850a16207c4bc8199033e13d44c184551c26120436786d50872068629e861e833f171c4c08e8d11d2031c2ed89110ae21b0c06483e912ea207c4bc83ab034206643758af9147a)) (q (ReplayFast.packedGroup 6 0x3a8c36e4887930226140cf80c9076207240498099011e23a4070897f088a031c442c42317452146074819f00e215ec3b547d790021f4c3ec86e508f205e43d9c39720251a160cf80710af6221c445815f02ca008c06480850cc70ec40e8465f8ec2212a24ccf6303e103a6038873301d106c640b87b881d3067c03882151272075c2bd89890362172439885ed131639344bc8191075e198c34285251c86073c31b84751b1a111c25480e888eb3a2c4c440e9833e01c42f682151272075c4c48731131639344bc83af0af6064434281cf00de06c42e48e430d261494210866312fe15b4375826b0d86171c2ee821911d206744448313080635ec38f85350a72217442f88631c061fe440087d30efa1c4c32f86e108ea07d41d484f901d212643d94685931206c47fd819e8cc7067c038821911d215ec04c84891b42115424288051306148421989751302038434e80c709ea2fa20d8c0710be6067c03889851312171c10a893903ae158c34d873113161b0c4284071833e01c42bb8987110e222c0d886850ba203242b4888512fe16ec6c8814d02c2059c331897b03a201bc049808511d2008c2818ea910261d646f68efb107e047c0ea81d701ce1f5a77dc0c1018e3eb44c04ded930e16ec0cf80710d0a03242b481b10aee198c4bd81d1012623a4754880b0fa62024442897f0a0636440a684211fda260421f901a92f7261c2dd819f0d0a15a40c8818d12f224e40eb8ea9100e1cb46de8dec8cc7261c2dd80c90ad225ec349866292f7067c038868501920ebc4bc89870ad217442dd8ea9100e38ac7f1898b1e42360c4bd4ef587de35ca6c8c88512fe261c0cf80710d0a15a473589750ba206c42bb850b1c861a4c6c8900f039a3acc2a985571df536464c385278b7615a42934885930e01c40648569036216ec4428ea9101620046c886930a4240426c8c98700e203240d88e411dfd22164c380c9033e01c40d885771dc63bfa342c1b1033e01c42bb8987131216e4064888512fe159c3428ea9100e36f47a58ffb03992e466c88ea8910b03247eb89888d0b16e40cf83b112ea15a434e86639f7a149e4258e3d1d51109634486b88363261c7e984e9172225fc0d885031e3106c60cf80711fa639ac29381b10d2613a44c385bb172225fc2b38ea91016200440487dd100e38ac0a689750e122224442866313020b9c4748fed018e109441f858b0b1e164425f872d13161b0c38e86e10dba0c543428df48cc7067c0388fd30a4e059c0d88521130e16ec5c8897f0ace3aa440387e3029a13a42e8850b1b02260c22782e711d2088433185e509a2030406d883f1ace07647e841b1930e16ec5c8897f0ace3aa44048b79033e01c4293814d1fa617440d8850309ee13f447489831302084c24d8939099e075c77a41b1833e01c42bb8fd30ba238fc21089870b762e444bf85671d522024293814d09d206c44c08fed1e330b9c47441b19fa613a417382210bca067c0388fd31cd6149c0b385770ba238fc21f8255037a06c40dd84e90a16221c44582950c963cc438c4b91833e149c0dd8071029a3f4c27489870b7615a41738ea911d22e4440489810a023fbc7f64527930e16ec7e984e9033e01c473589750ba215dc28585251c8618dc34985691d52202c40087d31f7a149c80d81cf1ffa154c78c501b92fe108427480710ba2261c0cf806f0126023c47484470a0611d4226844f1306126c26784ef203302b406d45279fa601c42748527033d3c660c88efb9df625e477cc39b0dc1149e735897501323be44c38fd300e215a42e8819f0aee149c78c501790021b827e9c071130e067c4c485b9202e25fc2b38ea9100e36f47a58fd31ff705a47454f4b9e96067a7e9c9890192405c4bf89870ace16e4754880b1002406440987590fa6201c715819f00e215dc0e7806f0126023c04288e90442140c1f2897b1ff6039c08f80c71fa626027fdc88711163fea7e9c9870ace067c03885770b9e14942108fd2a033067c1d8900f0d3a25d280bc0c91faf067c03880991fae201474550158aaa1222809c06f03a140467de819f0aee02647868d9e9f7b067c1cb83af1f7a1b82806c19103a13f8e37a87189fb311542734f8b810a063c0e54ef9833e0e5c1cd8ef91b413e262c684be9dbf123c2c94e8d808e111270ec5590399372e2d684ce993b011c506c63708911b662da855f09fa108c7ae41e78202008a09ecf890a3501c6038814d1f1625fc4c389850b6a157c6b7880916f2366c28c851b084626040f389891dbe04f20f3c9850b6a05342af8eac80e33e2c4bf8987130a16d42af819f00e2079c4c084fd084617ac404880b1b3620043e985170d4225d474681c900de11ec32b86db12a2023c2228c9c83cf3e2c4bf89871b9628342e980711f1625fc4c389850b6a157c0cf85eb100e202440588130fc6366c400875903ce145c2108d811306113c80781c900de1b644748fd90182198c26841e7930e26142af85b50bd6202c3e98801100e38ac6de8a0d0ba61c240388f8b12fe067c44488850d261a7c350869712ea360c4bd8e8d039201bc70e81cd0a821cb44c586c30de61c740f38df51fbf1b6c6514e8d833e0ec41d6895112f23a0e32b8f16941b3e2c4bf8987141a372e2818e8d11d128364c480711f1625fc4c389850b6a157c0cf85eb1012202c6cd88010d36) (q (ReplayFast.packedGroup 6 0x438631790dd1b9e19c286fc6410c52419c86ec0310479314686e8c510666334a86ec31f063a311a86dc57b04321daa84dc67d0e41315e22784f709b90c8e345830c86330c6462b8cdd06463492197c03b024e426a18cc31918a60cbc66a4319862e0c6462450d988b6139a86bc5cf093610fc2644fbf8ba63efa23ac4f508e9365628d8d951d7143562b384f70bd5434e0a280b5004543462b385f09beb188c6fa47e18ace113c27b867d0be21f8440350cf9246390449250cd80ca423a865c52d0a7217ac71981f28dc71b1432b86e2a193218443187e91c7a136c29685eaa18f15dc0458167039537fe3418dfea18b0b1402280e2a187095c1ff8d00998b430c66f8cc504e62cba861d0c304da09e45a050c396be09bc682485581e22152860c5d10ba637c2711ce2301b933fe31c83490d792d5e58d8c7f04de31b259ccb5704fa09c459c4b5799fe09bc5ab50bf85660ab45db4ccf978e0ae46654bcb86ae051c1884bbb97760acc15c8cce97772f2c1568bbaa17b002400c816ea177001c009816ea17316c44bec1fd016a0422473c8e7018e25f285bc1bb013542d600a80171d2542ce3ac8812a163031c09250af8c72093a479c0cb018a23ca856c0450499402e80581f0a15702140114f239e463aa2854c25718f1429e148824ca14b359c83580daa14715a475450a18b6e17aa84fc107020a008a84ec047213702b406e50998d26390284bc56b0a0601dc2f88e511f554256024804d0a49424e79185eaa1231a4c59f508f84d21b44395508d8e9e422e3df8658a03f10cc82d5013830a1b142b48401203e136626c8ea89e6b20047278f349dc715d47208ee30d2605348095023a0462022844c5751c1d161e3bd87e90ef21774078844f0fb2161c26e4e619cc21dda843c57103513cd62b88d711e6a06a2841c5730b9242043458d632105404e3629012a10b15cc2e4907f9c7e41fc72150838d7218dc29250819c8638fc0a3907f809605b283ec59b0b3a0f6274cc6eb0dc23a6438e44259e62109283dc00701b941e63258268a0ef031c27f811ea0e735d48398211108e41d62d6845d09dd41ce2ab819709de41c62518022a0df13b427585570b5a0842836c5751dc541ae02180470a493d6e82c8f5b1b4b4164107820d032e3692834c0ad0219419e32c87bf0f151dd60eb87751add41963798f26a0c716ac264506183c2083282fcdbd1ea93c362a38f0c967f35c459f8522a0bb117408084eea0b7025c242502f8d8640ba81ed05b063e40f282dcc390666318a737c6cb1cdd41660ee819304151a8e3518de0a0af16d409e4f6983ba3da282ac17b2021208632c807d0e9a2082829c17d109d4146058904f80760372826c4f32097123c26f503f8d263ad2429c56310a50bb6176903f1221412637d83d69f07065c7c1465f8cbe1b92823c57909113a5e2ec8e969d931a6c764504583ae3cda821c57100ee3eaa820c6c31d953b26764851685db0614176503f8efa1eb281ec31d18650bb61f982eca077012481cc63904a938ee0bd8e3b1e6d40de0258df0a06b160c75450338e4638b42f550318b7a146a811c7dd097d408681090229e4f3c9c2f5502186424082817c5b51fe9408e8118c98a05b1a842de8ff4a057108c28c50298d3a39663758e590e3d409e3708b3f0bd5409600482a492eb108c4ba5023863a31ca810c33518c5407e2c285831af5407614e861ea037158c34d85bf1fe9404e0be8eb4907f15a441f4ef19de21202808c153109d3d2e0a98f4a930706144c14f279e4e201a6cecd9d1dcd05de2e984c882e305dc0058170a01f1404063883e9ff705544274e298d361b826e4c17b03ae3c223fac00901391dce0bd81d70aca05542e08dc90a361fb43fa8dbd0ee638a40f84fef82a60e944274fed808a036a7ebc0b700453f4e0aa8fac8eeb1dd44034fd18e023ef6369872a9f5b0e846ed4f87874a2da27a5c399035117a61d385e89e3302c415244d989b2201a77fce9d0ec53bee02f8e469de301046f84e8b883e16c271cc6390d6d37b607c81f09b2338f46b74c9f8842132a4c5c5b50bd5206e6de880710351cee34d873a93131b2c64f49878dd6395a4c2c5590421260e1fe8e389303199c05e82a492ff076c4bdc3f703e924e60f08eec91d30bdc776835306a205147784887808a0952428c6c30dc11fee3618ebe8f0b1fec710842c8e170bdc342c70107ad11d6078811e819303c40f8407180e21ccc064419f83be041410440e983ae1e12064c19f019203a40b4847481d301c439980e88bdb075c0f940e988ea214406480710b92067c2bd85251c8618dc07485ed076207246c68099088d1186230855a819301c43998851130203a40cf8989110e24e40c6897b1d1603240cf818d130a16f4038857b07621a140e8880f03be01bc04c88e9041225fc06384ff020a1584211870b130525ee0648989033e01c42bd81cd07623a2a443c9891d1626144288989110e03240a68071033e0ec44c389831b2225fc2b089810b7a108c28c87ed1c56067c1d881d7131201c44bd858d0e62262c36184030e3d36462bd8a938132383a4c3c1d71302123c2b1897b8bba16f4283807112f625fc21185190fda164c3988a9292f703a40cf80710af602644bccf4f1b3d221e4c488871d1525d62de8d8f1f0e145a443c85101d2221a445c5171113) (ReplayFast.packedGroup 6 0x8dc15d8bba87970f2c2d84abb8da62aea569c6fb0b612b4620d841f02ed2b362db84f3091e408c4c5480d8fbe2032563c41b083a02542be84829587107c20e84e6957706442ad4ab183320e4a554caa9062a0c746714aa999ae0ca4693481181622042552c24306a12a863618f86953f03f425184ee953717242924a958a421122542c5691ed92a0e2918e2d1e4129662f78e3303e928de3bf88651f6528be2c185911cb5288e1a7868b0d6d257647e89df09fe275240ac9f113da251c80989ac85b7259c34d896a827743e409d85e10bca0b6c52c810f026229f209dc13b22360b6e517813b9446205409d8a8314fa0b6c542413b9446168c2d0895d07ae04ec038844b068644024aec13b00e243d44ae8a36902b441c51188150bc2178c2f2813105ce259449a896d01f2100c52c4815827601c451185a30b4209ac1748135026e112c52383d706760d0440a4a4785420a8c0048a429447178c2ef85e51446104c20a90fb148e43b487f4a47944604ec03884d3220e04d42254a2382762a542698a7500e1253e07780f3129d112e2258a230576291a54ac13b0bc61794038841321f643fc880834914e92a0e2f085e521e129d654182bb14e92a4611a823307b52a3e15682bb15752a36334861e950f04cc77d4a7f80be026a53bc60d054929862d185a10bc6179450283d694ab29545308a9504da2a92530c27504f62a1a52aca9f159a09c45474a518c720942521c60504a128ce05882a0943701141284a138262043a502c3750829280e34182f492bb0afc56c482580220a9240ac5df0aa617942a08a1a8b2b00fc128444b8572112a2a8c2f70829112e15f8a9887e703440114365928e108c4a0436187e6253210ec3fb134504ee4ae82ab062616545018a2f02762b4c16082c3151e2b44519862f0cba00c422582408277280c51782c106c2280c51783650aa615442ca90fb072208cc2f285e308260a6c1dd835912ba08741558313069e2a3454d8a99140a18441308a13152a00f440a8023104a04ec3cf82ee940b09ac133805f14250d861b285530aa216545018a2f21f60e4411985e50bc6104c14d83bb06b2087413582ab062608dc13d834f0586284c02f803d04ce18440118ae914862b0c09d862f00620bbc1b0824094070d942ca821d1c6a294487a8ac7152209ec56b43658b2a257410e82ab0626168c2d085e30bca10545288a6121ea0eec1ec82c307da445c3dc8dcd06ca2a3c5688a330c5e00c41204365940a294c51a8365140609cc5434a0584d609b413d82792222295451a8a0494c309ac5638a9104da09ec13c8aa094a3168c2d082c107b243d453f45958bc21794172810f0b2a2984528911715b929462ca8aeb043a178c2f28415145e0dd41608aa904e22a6a500c9f70cfa27a22cac5e50bc20b94087821d04d616842a785510bc6177c2ca8ab104660b048838a51082a104c1ba83ad053a1cd432787190d621aac30f8017001e026c53b8a7504de2802528d1070bca178489042db85b62942558c5a30b4228bc1ec90f515620b5452c5121821e294416d8a7ca23f0194131511d8806271288dcab105aa2b7288cc65d0ce1445e2f2911707f2100c1ff893f1c6a24f288bc5e30bca25342f085e301f227aa550d111154138d62d185a11c69284e509827f04f22a52509ca1304f6280a88ac03d013d2576384895ca227017c133511184c6017c509510f80be098a886cd790e4943ee2f185e5078a104a53fc2e52215087610e82e5220d087687d821d055629d45428a830cba29fa885d10714f944262b389d2a20f177c2f2822094ff438425a8a7ea20b1c6439a50ff8b4616842a885e30aa617941eb8391082943ee2d0859521f643fa881c267002e187a880c5a10b2a43fe38c895ca1f743ec2d185a106860b041ed50fd84c20e4287dc24312b6177c4b485e312da179478f8934a1e710041fa893e9493104c1c743f387e62712520c605055128ee1fb83f9129928d62f085e5025e043a515c5e30bca104a513c0550451285e2388658843b28ac10e82ab0626153c2a885e30aa617942a090f921e61e2c3a490fb0586291c51a862f142e289c524865d082a0dfc1ba834f06a2291c2cf85950ce2290426784b11b4628ea50bc2c321fa285c16c8a48a1fb17842f282e5021d43ee87c85e10bca28bc51b8ab115ba0b548788a58945f178c2f28a2f082943e62d185a107de43d41eb82f70bc643e487d8403136543ee87c85e5127943e62f185e521ef0ffc1fe894ca1eb178c87a89c5080643d42f2893ea1eb0fe42f183f70bca2532879c2ab047618a43178ae8a1e304ac08750ed875a087a526c3ad03a128be87684129457087451185df0bca29d450fc13504410876160821c92bb178c2ef8734921f075c2dd81ec843b087450f85df0bca04dc110421d858e28ac50f82430b4616842ef85530bca1504523890f07b628bc1e090f112ba1c445268349069a0b940e7821ca1e316842ef85530bca16542a0871906920d3450dc1cf043d243e52389ff0b42154c2ca854106820d0c19d8a1b0e3229340e78a330e22068c48750ed8b46168487650ef8d86208a4c5c55f131543b617b83daa1d725ac1f2895aa1d325a44b284f312c5287e1638a1e86cb17842f280b700ca044a1b1c3650a760d8a873c3510a420d3a872c02b0479438e035806509dd))))) (q (q (q (ReplayFast.packedGroup 6 0x15b481452099086366c77352078a9216c2902c433090943862e590e10d7d480e2bd85f6a40338142d851ff887e33227f2cfe5101547f62c28ea8a3f710cc26445b98b723aa2813c569204d37462928dd11c853b362988ecca35f14e48d751f9880e1cd28fbc3b5194d47d61d98ea49ee313cc7b8519d8bba076c379871f10ba467488d848f13d10876200821ca3e7264c1d18960a22f04fc88b51f1884647aa8f7c9a7073e25828f6c8ed073623ba8e7c48f239d46561d89194a3d7158c2de85169dbb1b5476e40df858a037a8f4c0ef080644d2838c08720e1405e1cb9016a3cf36340e744078da6101c7a951e583220ebc0e751e388ee01bc0e451e1832202641d78da0a3bf0ebc80451dd8d621aac30f51db8ada16f421185170db611ca445c5631115476619686dca3af199c2534d8f89ea363a8eacda90b61474e17b8aa4a3a314d43fc4ecd90023b32693c69b1a4d473e27a84dc86e30dc42ad46338ae618ca729c5371ca547362bc84550905472e12183b6a393120470bc41d1c2d471e1d283a1131d471624789e4a38715cc83591889de311542bc8ef122753c2e037913a8dcf20043e986e71e1611ca8e0c423139936fe6df8120a37f039c09051bd93223d844cf51bb8dd61bb44e251b98d260e5c1a951b7891e446a2a8c3db0aa20f628dac4031f0146ce22f864ea26f36f47159136a3631abc38c51af8fc6138a8d6cf6113e90fee4e083fb13e91ae6305861d0d7146ae6ec8394a3530ccc67251a78b52156a069c6110c361b5c06951a58c22099a8d1cd3f17aa12dc69a4ff58ac63fd28d0c57d013d467e1488a1aa33b17740ed86ed0959243602d810891b7243403c88da96e301e45b84fe7809a3f9a490c4231241466e36186f307f63ca28ccc04904a5465e0738daea32b090c1ab4bcb97960d428c9c0ad02111c1e30286070e0d46460a3830ea31f3e1c6f48cc8a31b180c36b518b84c60994034864aa31315cc3198f751535461e05e82a88987116470444bd897a160426147138d661c4a8c2c5450a8e0e42756c5631d59460e361817b1e8946062a28547071d45fe22c8089090d45f60bd8eb4a2f7181430a86b8a2f303c426e517780b6026a693c6eb1a4d45c68b88ca2a2eb181430a86b6943718e41638a1aa2e734fc670827d16c145c662081a3163945be0bd80c887030e0c1c0855a9a4f349c7c045418a8216c28b6c68b1ecd45ae8948ea0a193123c279867d21921c8a8b4c67d01e6412a8b3c459091140c63499030a2cb1a748a550a189e6428206fc0b101bd079e07e81e6a27f1b0c201913ea2c70a6c1ec51618212016c707515f8c72094a8aec4ad10b940a636190288c930d9c1b582f50c9229328adc3a10d8a200472a8d7106ce1a4c8acc2eb06a53b3e3618ecea2af178422a8e089d37195c2de84231d3545563618f44a2a715a42db86a11f1d45461fc8f26a29f09fc091514d81de04827c9c69b0cda3e4a8a5c5691d52202c4008e4f1e81452622a8a9e9df31b1477c4e0380be027a256ce031b36170c2b1869b0a2e12b488d4f8f89fa108c7c785ea9ecf18e435c4e2f874a38ba389cf671c8512b625687129ecf15d47b351478cae11ea8a2ce2b1d7d450e117834e96d31b141cd8b68a2831a8428d513f945e1c7a832c3fb20c943b66c681ca9d9f05ec7674e2fa1da14ec717513d800e0024084513b8af2383a7c4c5831f1138be2de8e2ea2731b5422d8db0a26f3ed42c88f36a26b36f471581f50b223ed21c6c6dd071a1c4a899c6c50d8626ca60bcc170d3a1a6c4cc4c17933a1a844f74c0f981e0ab460b40d3883a14342ad40cd819a034c0114f138aee05847894e9b8ac63a6a898c2fd225f062c0a5512d8a7e15340e64e1d8a8a3872895c18f00d944a611a82310721449e2a5850f061e0e426e6c1911b9a07425a2c5431689449622c806ca247016c01d809ea24315f40e581cd01320eca74fc5631d3d446e28385bd0ff1445e34f869705ea293624586008fdf158c350902d0dc2053442181cb1b36155c3f746df83222932297c6df0a5e1b9a888c72322073a1c8254e9b9d361b9a880c19101260ebc0e850ff8762402287dc18f010e072a87cc6d30d9a0c32878c5c308463b22876c57102ae40b2870c5430bed43162ed8e2b1d2a42fe2c48fb4a16f17dc2a1854709de16b410450a78b7a40aa817c23122050af615e90e08dc70e7c37148f38b761362473c8f311cd3a663618e989ff315a48174f4b82fa3d2a2f4c5710bd13ebe2b38fae9c4b06147124fab8ba63fe27b5c5691ed537f62b08dfc9bff00f485b431b863637fa7c8c55f1f211c2e203870a9e2b15c478a47ff8ae23eaa284c5090ffd2a5631b8a94950f0a34543503b81624312811c03f214d3ffe05b82a09f6706647ff4939880a24e2777c5e31ddd3d762af85b51eb92a6e2b98a9a9f0f0d3481d47978aea1e5a742c5c71d093db627684eb08ba41c2704c50b1c11136e27b844f09b5288e5118356901b1404261880d13153cfe0f085e50df6174c2d84efb83c2082272dc213031a07444078ea09b9b15141c84d2790ba380c3894ccf8836107c79f4cc98ae6172471f4b33999e2ccc13b827d1991344e20d861b0c1215dc2928e3f02d21ae266bc29104a1333e5bf8d1304de33da575d0bf199d2ba61fd871f15bb14ec0f94ad9801e007456880e295af) (ReplayFast.packedGroup 6 0x202c40088091b361cfc485915512523b9c48982f71daa248c85386571f1e05348dc86e49dab15a42e28ea9125e201c2018ed501ce03e46d78926a2ab242c495892f1e3e246c36185690b8a3aa440588010ba2455449186570dba460e3498d82a2ab1744495892f1e3e246c36185690b8a3aa440588010aea40c41dc925f12261b843498321210232423b2c2e70ec940c62e886b31b0539fe6b380e28ecb05ec3ba876508c6460c2e28e7f12d245544fa4e7f9d1e19ac201896c91d346b44e0484fa44a19ac78f896c8ecb1cfc3ba91bd0ae2213c73f88e912d2277c4f683a702aa1d92474c3ef0ae21cfc29188091b363fec1cb89fb24ba0e9c4b1896711d205548184ffb82f63fec20189f0909f1cfc3ba91bd0ae2496442789df13aa1d940a6815324d337dc4cd47658eca361292cc5d10df649743598718909f148c40588011d1e1cfc2e8857102f64044427814d245e15d46fb8e43133e1a4c42851bd8ae205ec92c926924c646f471d814d02aa37dc9324e3b82f6075c42783fb1c75446e257911aa4d305ec1d290111e6f0f7c4e04e7f82f6075c79b8e8f0ef225a44f68e4f074e39fa933ce430a5615d46f4526593e23d844df526393b23d844dc52618b6a055c350914aa307278c4e789632306249292fd25d12160e8c489525d874a0e9c4a9525b9c5644fa92cc17b074e25b47b0895a93f727ec92bc90b0742255a92ac04902e942fe317823a952b012c54a50358d261eb62e98d828ec31b0c3d68e550ec2217c85f484b8e5a1052420c841206a212a913c6e10ba23a9a415c7bb1055486e2928f751c853ca63618f289243174c06b8e74923f248448f513182be44c27a7cf4f1d4946762be8167009d40d67158e3d2069451e34986329e8b1aa48034ed59b7a39360eb81f49b4f09748924835846a08cc1e947a98d663aea389c5d10e251dd6396873fa44e1ea44d8873f13ae1fbc7a2473fa44e1ea44d88e4d125a1dd44f9857b0e6227dc20085f724aa27bc86d89e10b7a1b140f780950e7e305c41a8e0f091246742ab89c31d4a0cf490d47ef8d8a3b547414775a44e1ea44d892550eea27ba3d4d22724aa393449681ef0f5215ec880896b13de436c4f085bd0322233446787310bee27dc2cc86c30fde275c21186571116305c1d686df1b8201bc0458081029a057c0118dfd248213c44f447ef8b7a064404a8ea50dbe0e5c3f7899c8f53489c726892d24aa27bc4f98d6f10161f4c4048d9b1dce26741d681911d4a275c8a389e110022de44038dbd03ae16d42b188cf1b4e146c0a690ff1b8207244b5854300de195c36e85370f5211e417c84f722d62a7c4f44da783223b9c4ce83ad1d4a275c0eb856324ae05346d390ff0cae25aa92bc5b50a32243c21080c10999369e1d6814d0a2a37040e4854300de11ec23b84f70a7227a46d381f0a28f158c36c84fd0846053487f81c912d601bc8a352559076489c4f985bb0ad23aa44038dbd03ae48c49138e4d125a3ce44ce925387ce4882928c3970dc9493e17383b2a3c71f4c400856d0a5e1b741cb853723c53b56420839f1da949362f0849b21ae43646d485b120ba3812925c40303e91cfe04a85630af6177439f52499e2e210476ace9d1da9491e1738966a48b0fa44cc52438d86222a920ca9f21b215541338391072648fe17b84128e7f0614362873ea47b3c4c0114ed5830a0ff476a523b9326254c741898ea4730fa44cd4fd187d226427bcc91511e624ba3d5c18507fa1eac73b4e4d9c9a3f444f987311c9a27dc3618e4d1fa227cc91c876b0ae627bc2838f3d13ae15c40bd85dd03ae17040aa8403226e3cdc3b187ed0ef23de40d34043808605ba91cce4d1fa227cc4f0817b107627bc0aa87651cfe0e9c7a2c2e712d51d962e281d70eca2de40f68f09819648821c6c6eb0d860e3232fc57107421b1432f4e4d83ae3c240bd8f4510761cc47268e8507d60e841d3807105c2255a726c9f11c9a26b27a2cfd11e1226bc0bd83a11d0a27b40eb8e4d13ea3d14854c2e712d13d1628585e31fa226bc36283a102f606741358f45076e27542ba826b135e462c85452378b9e16c291ac49f0936044a784c1d702f648d441d8731246e0e9c78482e712d948de0eb817b1d0a3c244f852359fa248cc0eb817b080e3c244fa4f4d8d863d32919c3e513813f4691381d70a46201c6de9231244e3a3c7e883f7138548c673b89b09fa3489c29188071c563a3c1f78fd1227e27da917c40313b148b67e88734a4570b9c4ad5229889a1222913c2e507d601c27fbc48f1fed48964ad866b1235466e8cd884aa447217c40086dca4430b94038520d874648328b5c3ad0322072470e916aa43f13f44e94ddf9f02377c756519b9c7a483a88bc441099540ae356881e9d3716f42b18507030a1b142ee86571d363a0c8cd865f1082210c2288e9d1c56366c1b38fb520561bc488b4e298ac638a2878c56d21e13a0e2b68e82a383158c4e5c69b0edd21160638423108927264e491c1139540d681a8fb4a263078c898521d811e05940e44a43808a02c41628a43054936fe6df81f4a437105475752198d5a1a426e0c3ad1b81485e14d83da8c6b18d41205215872a0eac417521380ca0422908d06b01b9013e21d8d8d20d6425402751fd900e47f46bd520f8ad216e2756c5bf1d59483632b852ea41710cc04a8484a053)) (q (ReplayFast.packedGroup 6 0x1d942f3813d0e7e17440c885772202040439687b30dce1b0c27e90650bd620245bc90c707f60e5c7b081cc87f715a42f5880b1002174423186e5204e195c349895b1c7e1bec1fd46e78ad216dc27e85eb101620044b686571c7614dc37347b38ad216dc27e85eb1016200439f85d10eca267c447889312a61b0c32b86e50dce0e5c226844f103a2a7c4cb46e78ad213f42db85eb10161f4c2bb86e70f6611e209ec13d0b7b0404929899a85030f9c038413d8eea040409e8281020216f23e7c99f11e6263a2dec2e70eca02542be83b312f10a06080828124a62652140c5b70eca02542be8191039605342b48ea910122de478441b18b6e432209ec56913b206c409e88f3134d06c636189cf132615a43b2873f0116024c8f981b10d86273c2db85690ba215dc14043fba362111a09ec9cf07f6274c4c986a10b6e15a43b285bd072e07240a6813c8b7b1a840ad8ff887f71d940c886c3139e16dc2b4873f0ba215dc863910123e60a0678f8ea91372202c37d88010dc21a4c8d884471c7d06c64e9815b205904063b2873f062639ac0d887750502231446489df13da27d4080809312d20fec4d78401073e3a6a1fdc765012625a432b808100de1cfc73589ed118e232c0f78191075a0fec0a6815f1bfa3a8427889e7094649021fdc765075a064439f8e6b13da16f421189f50d86024c4b4865711161a4c037856d03de073470e8543149211ec3e78e2b1cd20fea524c3ad0322231c46584f113ce2a7c750879385f244c452443fb93ea0fec7db89c082030a040eb877513ea1b0c3b2873f1cd627b44ef81b10ada04044d7818508021fbc4b490ff029a429c3f684299b7a43140fc844d089e039c27689e682030a040d889df0eca1cfc73589ed0846118c1d686df0392150c0af8165088a040485486571a99040646388cb09e2279c54f8023020213b2140c775036215b43b2873f1cd610a4037808b0102024c77e88b3115e27744f189630d863c7c4798d6f0cae26ec4d4880710160bdc70283ad1c5620043c98eed0dba0fbc34991350e460d4416c823705013bf63b2873f1cd6118c214808b088a024c040806f0ada13f42db81d7195a108c4f888f30ada17ac40587d3118627c445f89ad12ce1b0c8328657137e11e47028efd219510a62b687650e7e39ac7bc89e3085223cc4d444298d8627742da88ad116215b40c883ad03923c3c0a681d71ade3c7c4038809137636f47158d9b05ee146c28c838f0d3e1a5c21483ef03e644d47188723030605fc07a86f10cf61d127bcc56d0eca1cfc73584fd0b6e17ac40588011ef23a0c7dd90ff029a1b6447989f09f7723cc4b64f798ada16dc27e85eb101620044048b790eca1cfc7358f790db205340e48397075a44cc372865721fe255a7bcc9ad075a07247b0c14d1e133c244874f0f8a8a3eea474c06f0a6e49440e441b18eca1cfc73585dd0eea06c404a857d0dbe23a44fa89af080206144f68563012a15f436f89af0ec342a41cf883124521d82474c1d70ad216ec75488071b7a39dc3ba81b10eca02542be86df136616ec2b48ea9100e36f40eb81ef11d2100c20a913514f607cc07c81791c2626aa488c5690b763aa44038dbd1e1e23cc48889c49e1f26cc78f89a283631dd43b2873f1cd61c244e789d513a6276445588a70ad23c7c4798d6f1372269c40386fb22620bdc0d8808b01023a847028eed07b60fbc05b913501f23db44e841b19ade20246cd8b79100e38ac2b488f3134e0eb478f89b905ee064436185c51152229418986df039215140a6838f121e146c28c83ef01961a5c34f84b31e4e1c8c1f686f10cf606c275ac3e300e1369e0c5815f039523a62be9014909f10840a685188ecb1cfc399884f11d2244c49585690b763aa44048d9b1dce24a440588010e7e1d94396892f0d86369c71d865705ce242a71dd1d90dc9369e2548923219e407c349925f0dc123a639f8733109e1dd449788e9125217042b1873f0eca07bc4958ea91ef23c7c404880b1236366c40082f71b4e248c17b86fb125e1b0c2b185d31b061a4c28d85170dc21b740a68421072e195c1a784c91216090c2d6849f093a0a942a84da78ac617044958ea9101620044048d9b125e1b0c2b185d31b061a4c358851b0a2e1b840a68421072e0d3c82d84cd008a035c12848e9909e1d9439f883b12561cb449791b91e3e246a427c73f0e6605ec3ba884f1b4e455478788e91335369e6d3817b0eea27d47b089c10d86213c4f681550e7e1d942e98d830d263ad41d390a89b4f213c39f87650ba6148c71d8da72306148c4048d9b0b7615c459f89ad1ee7055428d4da78e7e3a3c1f782f707a608cc77681e50b5a075c0bd8523100e36f40f880e71012366c2dd884f0eea15c43b285d315a2133c6c184c901aa1a4c35884211c0a35b422485170106369c7fd83a712cd38ee4058e4f109e1dd42b8817b24ca05540d3806f1ee5213e3ba85710e7e1d942e9884f11d2266c4fa83a502a61b0c8be91831c7523a60bd85231fde201c92d899e909f1dd40bd87650e7e1acc72091b924c623a43ba85bb05ce213a8dcc6b30f593c3e0bd8f0ea35b0fdc4d14f0f874a3c3a8aac9ed1fde26627b9c1550b8205ec0eb8807101236f45bc81f11ee607b276ac3f71d1d1d9639f87330eca24943ba82e7125624bc78f891b0ad21b0c7bc85c51d52) (q (ReplayFast.packedGroup 6 0x112431b87188103060c2b680c10102053446440818202035c03880cf0eca06440f880810116070c39f8ad907ce0f8c44789911d423814181814a84bb1d940f880930386060c2b6873f0202174c12e83b30b7a0c640d9888886331d94080873f0ba6060c2b681c303e2097404983b30b7a15dc04581cd1c8a14940c5915f0646106c3f7849b093e0c622dec8c5029a16f2462c08b0126035c1268127019e15dc0e68e450a4a155c0c583230836131427783199d42223c45b84f7063109763b281f10126070c0c1856d0e7e04040c8825d029a07042de88898fde2b4424d849f103a223c44088b70cae0e8c27b8d368b7b0304464425d8e7e1d94080818303e2024c2bb806f0ba63acc7228525072e1a4c210825d0b7a1fbe2e984ce84bb10842b6849b04ba11dc32b89650b761e4e27b8fe521a911de2b6852f1b7211da12ec49d0936167c20d850b089a113c45b825c8b7b1d940f880930386060c2b6810101ae01c42dd8ea91016478c32b842987ce254a0f8c7650202436c0e181f11336060c21489ed0d4216f490690a88b7b1d9408090db13da070c904899a885310a417387650202436c0f889af03061fbc4b4442982021d9486d81f1118e232c39f81c30ba610a40c890c71e26142c09c84cf099a167c24f849d0046019c12e442993360a0606b828083e30b9c39f81010386060c2b685d303ae16ec7548807101636f43f18801085204e426780e7091a126c0f88c570a76265c23d8964885316ec0c1856d1d52202c40081c302021d9439f80c101ae2324038872d029a0f9c0e48953133e0e5c32b8f2e87ab2dd4677826f1a1509760c88577087e156c36783d48387060c2b687650202436c0e1825d012610a44d789690d8a195c1cf924888531d9412e81c30e7e04040c1808b1cd6118c2e98429099a1124358872d0b7910a656880930ada174c06785bb1d52202c400872d122244c46c18ea10d262204371889684bb1cfc3b2810121b609740eb8e6b13da17040e189af0d8a06140c1856d0ba61cb43f789f512d2100487f82e10852053403887ed1492146a12ec1c30e7e1d940808e6b0306118c2e981ef0e5a097409c84cd099e126c24f81131b6616f66c1891084bb070c39f876502021cb489981830ada174c06085bb122223247548d83029a202c34990170391070e39f87650202436c0f7825d0b7a232c46383ad0322174c0e188c5019e1514750872d0f2516f63b2825d0e7e060c2b684630b7a04020e1c4cf083e16b424f81c28b7b024c0458e6b0ba62b442de84cf099a16b424f84490c16070e4628ea10386216a2dec3ad0182035c06788c9029a45ac17c834f14a20d4a12ec765075a07240b2815f029a064478791290dbe150c39f8e6b030615b408085d321b607bc3968ad11112030406b80cf00e2008c2de912b04ba23244f689f512d2170436186570ec229263498d8312f30f8c4e048c98b762e4448748898272133c2de92348ec3222428d45bd875a3c3c0c88065072648fc6e641838eca23242be809503061cfc08085bd21b61774396897913ea26bc4f68401030a158c3b04979a2661d942be80950e7e04042e985690b7624447548d8310161a4c40086e1072e3d3a474c3b1243923260c187650202436c39f89d5134e15a486d89d511e6195639689d8830716f40c192530eca15f40c880950396053436f810121b61cfc4cd89990ad216d46b788091b36146c28c869308423eaa0c1c2e70b7a274c45387650202436c4ea873f15a2174c0c185450caa231636f8dc1011602040af80230f67127c06784ce830725843b2810121b627542de89d3030619563ba899283071cfc08085bd0eca436c4ea872d13b21b0c4e985b50ad222a445281910ba60eb40eb8d6f1e3e201c404880b137236f47158d9b10020bdc6c1838f0d260fbc36e851b0e4638c40fa81f30ca619540a881590cf21bbc0c180f50e8916f63b285770e7e39ac08085bd0f66025421984830aae407c8fa47b38e7e1d9408085bd0e5a436c4ea89d92026269a2dec7650aee1cfc7358191220216f41cb8ea523e516f63b281010e7e174c0c890c70e5a16f436190db241627542b485bb1e3e3aa44dc880b0df6200491345bd8aee234c4ec809508663c4c24184c9093e385a080c1010e7e1ccc2de44738a9a063c73244298ada10a21fdc45b0ab504f6399899a82030fec2398101027a26a45b489dc827b040423983fb0bce04f427e85b722a626b42b485eb0dcf417c403410188e6179c09e8463020215a44ca84fd0b6e17ac405880105ce48ea239c3fb0bce04f4080876508e61b9c4ee87759b3a35ba373c7650bce040409e83fb08e615a439f84fd0b6e454c2f5880b10021cb44f886c3248e11ee32b83a30dc911ce2b48995133213f42db86d9084617ac0a6880b23be20043e989530cae11cc474847a87f715a439f83fb0dce26a439688f313c51b9e1fd87650e7e17442f3813d020215a427e85b70bd6201c4058dbd10021b9c3d987750e7e244437d81d722661d9404985770ad23aec3498ef90dc226cc1cb81d102f238623d9c5e702020fec4038dbd1eaa263a373c80b100215dc231856924761b9c3498e3f1c86377402584470c0e358c81046e7a41a3be44ab43fb8eca15dc39f85e7027a04042b491010e5a0fec4f1899512c61b0c32b83a30b763c8a1fdc5b70ad2) (ReplayFast.packedGroup 6 0x1db2938c0c5024949be32b8b1aa4db1554241526b87f219f4379872480e7174c039493792b60fdc1fc8936a4cb18e41e983430e81401e0c69006a24718e48915263846a08c41c54d1983c21c0420483d899873464661827707a9346611b827d07a92d3668c846f169933ae2378ceaa3f7173c8fd4d9f876202646cf47c18f823aa292ec6a1074a3fd292dc0150036043292cc1cb05260732929c50f061d49460c68208a49302e408652418c2a0c4255dc5e3157548ee394855a88e7062c2394e9f8d863a7a91ac13502560822914c1df0411489e07085d31acd46a600583109daf3b5c19b91a899a70cd466952258642339290ec0870122458e0118e0522c548361098f249427080c5094b498056289c5a4823c8bfb17f48c5520b831a085477d4fc98cfa03cc7e4871c8f570e7c3d5520988063ea2903c3ef1f6947f60ba81cea3eb195c27b90929f5315a47d450d38eee1dec3fc87e90a66138a7d1cfa30c3d401e10a857b21a6401a8f9c4351b5101ae0358266a1a7434c10551eb831e021c6cf41a982fa0e840d44985930a1caa3c9c567089e1e4a8f1cd8d24352a362e48d8d2311241606880d900451e1620b878491cb143428785a50b4e2a3246dc8db11ca01ec03a890491b7236c4984a7d896211b4216450589ae141253dca7d14f6156a2fec37b0bf9089e15d8226a3bf06442be8edca3b30ef41e08c86a3ab198414c51c79b9e09027bdcf7b082946f616c8c02a373275427c89e699b30044004809e98ab33641998335063a315266cd1b9063e0cdc66c51b9988a0c846264bbb8022002404d4bb197760afc15a8bb08d1b1a1c3468354a33304fc0ae423f8c5208fa179c35d05e5461e84e832f090545f62be8e170046021c241517980b641a270fc1dd041107c63f18dbd03ae07c254fc18f042603fc10442b18562387a3a3c13f0a2a1a0c0ae87470d4d10c60ae8a9f0861015e02b807e9ac70d146b1516b802600640865155800e004c0ba8f78a12715a4849500b83ae15a42dd900aa28f15a47c64a5983ae29628a1c2171b69450682f85fba1660482179c78d0f3e289c2fd82f2a1a707440e6805b007a434a1b5c53906d50b761e082dca25f14442858174a1db15dc0b390eca2470d348cc4a178c46190c50b51018526071404d50fb816e0aa2868cec30c654336004810ca11f01e427f802e9da3423c8668197042134a62bb8ed0809f15d40274ce599ca33641948d2899cb0c5418e8ce4a19f1f8c71584dea19305348a342df84ae0b7a729ce2b0fc619f4729871ca16f139c275845d021142a61a4915ea14f192c23050a58d960daa832c6650545417e2db85010bdd40fe10a818d1ef6401a23bc50308ed40b621b84c889bf138426f85370ed13f960818fe5042e16642ce84ef203f155c10441f9a03e1c7c42f88630fb21df42c581f8a03f16442c4811103f1405e3918e8709c507de0fb81f50a7214ec2c7859109c63a1c3925007831a08541074ffb804e188c25b846f08593b5e62d8335188d396e76b81dd1cb53fe62dd88269c7338e41a94f0d8b763aa22c2c4fb1e1a201c2c24fe5842e42da371c56d0dc536e60f18db894a3157c5284fc18d9e401a7ddc561214d3e7609391229ef315f487d4e118cce461a706c37f078a383470882a88faf15b43eb4f3587423cd26cac5c11b293d3e28590a49cc715b47314f418ae23d02771c3a11dc5161e27c85868e77158c39d4f0f893a19a2574d1e9100d076e0ed8e2b1b7a1bcc57445f189361bec5488f0f1b021c6431b83188b0b03c427d8f4f0be216142c0852d03ea3f048bc4f6f816e484a7b0c50321a13d3e27d85ef1e1a201a712c0ef1c493cbe22b848095bb36f471587210e46164456e496f900e17ba472c8e500ee25ba71ec04904a914c620186eb21363cbc43185311c7a16e2797d09b10c603e47ce439d873a20c20d6c075073a06b2791c63709913c3e3828f089e1b1f8c6de80f103ee07d429c8f6e9e13178424d92070d7d2b662b48ad89ca713cc7294efda38e244c1cd8914908315a44204a2f945e05ec2b486c3226e47f2524c3b114913a9e75391ea9d6f0ec404c8ea281bf011406f4ea38afa3c340e74e9b8a8e0e52745c49f017d39a638c86ab0c3e1ac438c4e678a1a3a2a71cce39069d399647a8e3b89f6274270ec50309ee23e270cc08523c937f628786bc9b730c0c897447992d6195c03c8ee108f227a46d9c44d0d7d142628487449b3b08d48a14d4d91fe39ac47d4b91810e36825b4cd711df2244a56cc5b522812a7e3ae87c894a316d428b4a49813236824bdc281083a1afa488c49b09d50a0628585e10936436414048c58bc23ada444c4410a491f3e8368e410e7f053481f45bd8aaa01b20c1c1db0305126603c847888ef01dc09143198bc2436412e4281a1ae475212ec61f1b52399a0f8c48f038703c424c418381de25ea080c49b1ddd022e22d84ec81031cfc3b2810121b6060c0e181f100de024c04088cb118e266c4b4865707460a0404581b30382097440e849f0fdd022e86d89690746195c045825d93da1a847738ea30a5d022e86d89690cae174c2bb8e450a4a1a4c2108477089e279c24d87ee81031d940f8808104ba022a040c0810386060c080873f01ae01c41f3856d0e5a1f3a040c08104ba1d940f8808b8306118c39f81010116174c3f784cd0b56)))) (q (q (ReplayFast.packedGroup 6 0x230c46b90a10d8620246cd8ee7112624e481c88989afb4a8c830489b8e023f6c7c7889b0e024aec2d985691d52202c72788010836230c96b88991ae235f40d452d78a8a392244dc701257616cc2b48ea91016393c4048d9b0e5a3b647c790011d56226a7c7c40903c2007400b8f8f10e94b5620481e1003a005c7c7c18d241a3e3a886c67d1f8d2b4e2ef841f0a1a1734569440188021b2c88680e892df433c4b752d3900e3b0407390cea5a303e49254e6f87fe39ba6f6c17b03ae37b25fdc0c725112fe65fc8bfb059e3012752c213031a3a9232fc17d0cbd4b16359816c831313c4247844f03112aee286841d0aee2aea961c5770ba21492960d2c5119622ec96092c30b764b3a961c4f325854b3e46b91518d861bcc2b4915092ff03e44bf52c391662b4496152cd842e20ea965c73111ad4b2654d8f8719914b1e2f3821ea58b1ccc961c3e5119d4b061f2872d119d3e3e086821099cb157c7c74c93a3b2324a5d8c2cf17f12b5e56b8bb099a73394669832d19c92c3633e80f316194afe37d92baa57b15dc29252bb8bca078473352918ad24a42689c5c91a254a4e36192929d1315dc74451458d86451295ad2bb25794ace2d385a10ab542ce32e862f0cde373c8724477a16611da958c5d11c7d4abe1608cd6a0f702b483d906896272c4c1e08b14a31b1a1c8c686b6a19b05d4843c00721991f7e3ef84ba9cb30e8472c4e5182fa0e848438e5121453ac60b48eb0a4e716ec716c6f31f6a38b48514e6f8ad639ba853c03f01414236365903987fe06c26c8cd9110c53f7e2448485086e385a3b4c6ab0ed13f3e2d684c89e9b1b3c182838e9e1b039c2fd4e8982d214a26fdc57b042a1daa574c56915d23c326f7c57102f603bc7c64deb89f6433a23ac4f508e9358e3ed84be9a2b1a4c69447d9831a103c105458b8d961c8a2c3c1d702f63d322b7c5c10ade37ec94a40c98b0e1f642c580c89a0b075c9398eb8992f15542734c8fa12a40e260ccd0518320b3468a4c8b8406043a644cdef214d31fe2be8f3283a7074c1ee4c75815a42da5d1c0b912192e3e25184ea963b174c6c04af18d16358a56ccc7f04f6317a1cec17d0739289e7448c90940700f47e74837815a3582270c0930441048e03b844f01e613e40918f0709c11f3602584448f9315ac7a5475b8ad606b60be81ac8503173c140474782ae2b6239bc5751c7e390c21d8836816b081405a86a7a16e043a218c5150c5a04fc3a3866d086111262bb8e3e885f0ad495d82ab18c2112423186a719121cdc6428b9b008a0a3c217824d068e30da39bd2bb18c21cdc3e4875a885f322c01b842e8f930aac31c8251008a2e6a39bc6a71912112423192bb18c20aac1358291050e2c4c63a802d00aa1d6c39b8f8706860c4c513475ba55e323a353d2bb18c20aac31d86a719ae2c4a353c6a7190a4aec630804d055618ec12a83131ba609ac2248463255e323c7c38343186e320c01481a3027e0a1c63a805514051a9e95d8c6105560a3c6e942f3827e0bca224d2bb18c20aac3e68b130d4e09ac143828f191631d464287c9191218ec0268255256a0c4c026863b0892144c54a8343186e320c01481a3027e4664179875a8f934aec63086a719160a1c63a87cd162601541478c8504d60aac016846f0f920c4c36d8c8f1f0e0d0c513cc371906068c09f8a0380fe0bcc3a547c9a5763184353828f1916321439b92b48d4f322c95d8c6105561a9c0248f87049a323c1a38fde8d4f1f3458992bb18c20aac6e98c8908de00b461b8b9b085f374c644862d008a286c1268c8f0626145421787c91bd61c4435386db0d06321419d8c828f9b4aec63082ab007e0a445cd81330f99221e00880da8f9b336406d474f827e280a072c0ad01c91cde15590af1f0e18e481c888704d60094026803f15e22c74143828f0e9e32346208cb1256632dc8b88c81045602a420b864300aa01fc3a5878d0e6e289c09f83590e86325a3a7c2b7186e32246458c8518ea11bc7fd81a300aa1f343a7807e95e309ac5c78ba917462bc4143828f0c5a2e9c5cc8b9f08de190c02a81a3211a01fa5cdd2b117360ad45d452bd98c20ad463752bb85760ab46464b1d963a0adc5894cd7807e335a95cc4b3256f046c48152b58db6323a959ccb708de32c27efc6db190932ee65d8fdf196d4ac615f82b319194abe36d8c8aa55b0aac070484d8a2a00dc34183271099370e14c862f1b860ac26edc1551bb54aae10b8e14a55305a43194f3582fa3cd2953c57501454a967d985af1fb54a8e1128221031a3f12950c07709f2047a94fcf830ab54a7622784f909c13e1633e8f848e431bcc390529b8ad213dc2c08c570fc61fa440388610bd6160c7da45818ad21b0c2c685811e4d4a6636184daa52f158c72cc69b0d8639623b4c6f7103d136e86a867d100e1f8c715876909b54a560aa85188ecb087c3b25293a146451440352918d36415a8b2c5c702a645927b9c5c11ee511d606381f10ea211d2947c16b009d4a3601d809d2517004406e44bd8e2212f2944c5c102aa07b27e1d0bb1f854a1e27c8fa68e4b19f439252858b8a031c6c752838ba216c2940c1e1031a084c105527f8432020293ec18d04263bea93dc463084613fc5d28e8d195925d62b6869b12e949e604781cea4ef03bc925527587a60f640f183228bf717ec2f7527383e2) (ReplayFast.packedGroup 6 0x2d64b589e113ae267432b83a32345006e1d492c10bc242dc05a83cb00360c6431c82c900e10ea689e80ad216e126c06e43318262080c110873300c6105410d8191142622cc89c92950be606743198cc91a5206ec0de8331015a427424d90b6866339d420983bb082a44f42238de90c420cc415ec2bd17b22f4c57a8bb317aa1904015827d08e2419c11e42bd87520af466e8b2719be34fc23889a087532d946a08d3d19a611c495b42bd87522d8c5b08b5d16be12d432e89a10cae0af21d4c3a91a7e046c47b43a99a7234ec69b864104fa2d2486e90b31a061e0434a869d06fe1e7c1788d248663104c1dd841512060f3436d8331100600c412087811bce0ea48148d551aa62dd43f591d51a163dbc68d43a9866200c4120878b0e921e1c3d886db15fa09e41d44afd96fa12d488c8b7e90070cc436d8afb17d62fb413c90e521661fac3c0869517861e7c178837f17990f361e6880316f62fcc57e8bef0c8209e4872847120cd2dee25a8d5f1706357413c8d44900740a46ac8b7b17d2355c86e87eb0f02343c6f3921323aa02dc68f43cd91ee200c8148d5917d20f346ab4803970a2fcc57e8bef17e2190413c847110052e1608d8b83170a2e0432e827b0579240e86f86db166a2ef46798cfb023611c425a8902a1bf2ee46778b2f19ea046c25a88f6a05309ac4178cc307aa09ec5964d3f896a45cc6a18b611a7e33846a2c47121bd334e5ed8d45096a34f2459c20300c6105420981311426086c11092950be615ec1f780e725761ccc3938379075a0ebc4bb90b7015a133c95c902913291c9e0c892d505d222cc4bb90d90e4e20bc1e48390916722cc0c892c119a644f42aa86d5070614f427384a3121a04240e7801502ea187c96cc24906a14b560c89295227a0b8c07292d50aaa0e0c29e84e7060e16ac2d683daa5ab4b0489e89772252436426787271b5211141e4863d050e0e4295dc2030262088439982030262284c10d8221252a018c1f780e725aa4ae696c84a925764ae296cc9d9129a24040eb80c709fe36fa96ac203026244f4509821b04424a5450685f307de039c96a40638262080c11085f3043615ec509872912ee018a96ac7311b024b544f152d785c601c296ad2bb12854a562be929492ef17842d2897695bf12dc56f472789ce02d48eb4063826202d4509872723ae04c410184e70b4a018a965c4b515c14b1e0988065242625f405c91d709cd4b0600b801d02114ace1bb837925654aee95d88ff13c2075c06392771b7e1dec27f87571e17275c785811ca5773e04431877d1c994ae64a6894b128e250c2ed8f810dd6377c951c85d03d212b2719ce3303054a567ec8e0f0946243291dc59909cd489623692b8a3af17842a484e50b61470e2f083810b4a139a8d8c0b7021145be4008e4f10b12dbe27f8b6e9daf2f4c76b8bd6a2b7275c21189eea053278c4b189e1139e0e8c8144ed789622f42669c01300320422031c0630946042253ed22519a5018e03180670bea29f2626ced706560ca41968c4c94fb178491d47eb8c8e2d221e6c65d05790f2e1e683ca8a0b29f423687c70fd614128a0c14702dd1a160f08684a24f1a6c8f84b7788de2dda2f8c5d30be13a662df8e98835315c40d451018aca4a52546c573151929f63168a7c9c4304dc88042b18c5e0ac2672c5b719c91d3e2888e20864f0c9c3a74f738aca3dca113c333044d43162508fd89a271c0c6894fc1817a475a561cac301a53e4e417860d060d192629c86489cd3174c7344f6382fa456a6ead2631ba917c656885f092f7173c4bd47618ac61d827a2c5c31f253b2636190c4901b16dc4064e998ac63b2223dc56d08f538862a69126812f025c2444d138d9e3d12667c5c9238532b62e891b094b31c74467ce872539232e2809140917706348638f5a91671c0c7e0482d834601fa3e1c66101521f0c7108de7105a0a641f28674913701241a3824c913313fc338488999be09dc65f487d8b9e2222415ccb5096e32b230dc62b0c1319bc2aec82b07d914c64a5869b128d042e2dd8a5881e339b42ac8e4881871704061815903d9034e44d88cf01a615740c288991176034c0eb80f11032201c6de810b1012366c951887d0a62235a2aec8bb01a61574078410b83de4b1c040887522de21b2078c89b119e03c446588751176034c6f6877f10ca46d496540f1919622ec069889b03de186c00e8609002e344c35b927f0216233c461886d0d3603c461484f5199e22ca72cc2f7154a0a92569c6b706a1226e39980d311762b4446588b30ad2123c27990a1100e1f8c07c8f632015224e27d8c0090fb3b6c55d88931dce230a2aec0f9228d034e96088a31136232c43e801d002e034c70a855d1d811cfe34d8e9881a721f495d80d302f20784569841b10ea233c44c86c507423a144618a9b0e7e3322069c87d003a005c06984091cda3f142aec2170219034e43e81e115a64aec2f280d30aba15e42b992d51ae621d446788991186235c1f78e58a5ab085c4368875119e226446188ab00ee1cea95dc87d0bca063495192bb25aa15ec7a480d2a5ab226c46552bb90fa4b54951d2c111453cce1cb8f32a19f1b140be8e94a0c338fc1a68524a0af19f48674f8f8ad2055482b489b90fa4b0445185e711363e3c39a90398ba24afa7c7c89b0bce1cd444d85691176107c2868f3f1166)) (q (ReplayFast.packedGroup 6 0x22667278f63029a06a2416c2a513020a8c0f285b0905720ac1f883fd127d20ae8d6893c90070ec493c47eb8d821caa3e2c6a11bc11a1620486848f7f0d0c8af47b18c5a00cc216479f816e043211ec62904fa08f23c8c12b20d10c061808690855f10bc5d48c8d055e31ba3c7c5cf11891e364158ba48f131ad47214781a032001c834474f800e3f2a3a6c25f07251d0e0ad815312511c9e0048f9e8dbf064464483948cb32a7c72e45418a820f9432c46958c960e52319c63314f919c6117863b0ebe3b7430f46598a821c047e8464181e6315a31fc5690d3a466c77c4633837a3152317c013001607348d081c88a83150437a87010c430f7c4e1447788ee3d822a0c6f5133914167198f608863002c04f43a99d42072a1adc5731ba10cc60c6821504150bce288925285df126c7398e74817302e456f8ae484b718bc8e38670847f0eb40e7422984522b9a11dca6f15de1454570422995de1b6c56740b989664b2a03ec12d22ed009e28585110a9a14fc8fe400381722a2428785110476281c00182c7145208a4143828f05c2090c54e8aad004e0c3c3a78aab06b60c541ae850511d5009e11d8a0701722a241148287153a015455b8003048609ac1638a29004e2ae42d485a70a1e142c28883d907b61414186835904b61e3c3c887c50e9a3fec03e8ab308c61d7a114c0b9151216a42d3850f0a2208fc114833b061e0c3415ec36d07b108a611f80b91512000c1638a29057a0d1c11442bd81722a240018aab057a2ae41638a290b4a165c6ee8ab309a212dc4ca42bd81722a2418f832114ce448c55f423f81722a240018ab9058e28a42d385a50b2e08fc55f87190e220af455a84cf096a25c215ecaad04760af4503423f81722a2400182c71452448c114c1eb14cd000e05c8a8905de3e1c5338003143608fa001c23b140e02e454482ef1f0e299c014826b050e0a3c54e8aad156e01543218003156611bc416874b0f1a08a41ac835d0e862aaa001c05501722a247c38a670052142c3af8e5f08c60c4c1a1882d00062aaa177c0b915122afc1778331051e0bca198c0b915122afc44d82f385e62ab2177cab714ce02e454482f3155a0a3c6e98ab30a2a08ec50380290a16152429f846f090e2634177819d066228a4022824d15720c4c19d843115550cc6285898d0b4a165c06080cb099627e2177c5490a7e08ec2438a07156611bc2d2850b0b2e236c53c813514522ad426584b313f10af613f8ab6847708ec55680b915120a4415e912307510af605c8a8914ce0af411d8aad01722a2466b8639075108ee05c8a89007e0a442d485a70a16165c8548abf0476299c17790231ba60cec5598ab90e320f6c28a87111d6a2732177c0b9151208ec53382bd858e08fa11dc03f0a1614441a381c102e502e605c82ef14cd02e653c8035156e18a4198823b155a071414981370146118c15e8a9d04e2190c83380b8857b0cc409b823b155a071414980a30a9214fc15e804109010bbe198803d05dd0ef636f91548663281c55b83bd156e2ad42a08a07005609f405c878b0f7e18a411d8aad0232295c55c8a170661150611d8aad140e00ac314827d01721e243a6878b0f7e2ad4238807d00a6015452b8331953a0a2c417863f0cb102e605c82ab066208f2286c5a70b2e1c6215ec50d0a2208c402f80230b521694543809b025e02fa05cc0b900e108fe0f58a2884772af415e8a9d0b4a15242a081ef0e4e08ec4178ab70c7e09ec273810f025e08fa11dcab70a9216942778a570e4e190455a84d70476197455c45418d2a2adc3108a0704f21502310c6210e4e0ca415e8a9d072e08dc2d3854b00be443c55b827b0f021cac7ed837f0c6624ca3c0c23712e62ad405c84d712a2295c172906905911c9e15e8a9d156e09ac14685418c8208fe1948a07005608fc3c587bf0c521502310c6210d2b16942a484e68c670d3c53c81371bfd188655b864104f618a419482bd153a19f433c823b051a281c015823f0f161efc2a0c659077b11c455a423b84f618a41948ab501722ae44a8823b05ca1e2c47187490f7e226432c435b955e0e5c2a5854d15560e3c1de835b13450ea655f82f38db62ada15ec2f307520af2282c11714ae0ea60008a78866318bc55c42ef85de29e2179caaf05ae2af215ec2bd14ad0bbe2858511037605ba15ec2d91579090605c8a97056a2a2205cc2bb055a2ae205ac50b0a22010a031c53f0a81006e08c84b10a09000e179874a8003080c0988a13227a086c110857b0be64a540318413082a06441ac800105560ba40728733075e39d400187270d7645d417b83070036073c486828d0172325c1c8401b85563e1c56b4003855603940988221043646240dd8331231e484c05b8ad68003080c0318131043610540c88a1304424a542f9857b258244f445991390e66006c1d480a70002000c73a890d2426042485b9189002a019c2508977037a05a48e186cf0c3e188419883cd04823dd405a4241a27a462419884130776105415e8903065209043c0879f05de2ce44a943cd9bd2448c71f433185c6463c14a401b8406018c20a8131043606445098221082622cc89c850b252a17cc2bd913d0e660cc41d48e751eea46240de816922f6006c2d58977258e1a1c7b381bb016b0a5405a83e9132a264c4a988ed079a13fc81443cd9dae34fc69984b71a71) (q (ReplayFast.packedGroup 6 0xb7e07982de88c3004c0c584608e17238c5c842b19b9e0ac2351c64b105d19262d482088c4b1674104436782b61a8a193d1dd1b0509664948259064e1cc464489ec864f24a44a389f1080628bc82289ed0efe21947c0873313dd096612c872d04b20c9c4f6836708121c040f0892919221c2c3ad89ac86cf32644df43278e62096649488c1117a27c412c89ed1872148c6508807137e38ac418814f135a3854760893901ce0c9c8e28c8c829f148c4058e4f1002201c7158e9d0d8615c41ff817d07422cfc3e48f1503523ed41b38ec90d0618940a786f10c9120c64f689f1125215c44f78c93131226b470a8ec1064f040c11242599252351439981e1077627c42f289ef07d2266441888fb04b226b40cc84051d820bdc073832713a621644ee8bf313ca33747ec48598af227c44f783e913320eec12c89ad05ee230c45f85cb07ae33742d384c91dba47ca193c9f1077627bc41888fb04b226b476080e707d2266417b8405033201dc1938c931a82277483b87551002393c42c896719ba0eac75e84e69a830bdc24d86bf21b2155490a8ebc97e719f427a8d40864f21843ab885f1c9e200476080e705ee101403b907710b227744b385cb07561f543678327154a1a6666e8f230d6d0c9e5f9807084b31bac361857107fe05f41d08ff319a63ca442f88011c9e39543709043035242941b38699064e096484587a6906327c47f292ab192626b442f817d0742395441892469a8b1ccc64bcc97137d35068818fc69a7f03cc94e4d3d81fe01b269dc4091af919a625086689a731b3c1c74d33831e0742692c4f51841347e65b88fa9a37001c9454d0f818e171424781f11ac533ee75e8cdd09cd33ce16180e099bf38ac4c348cb818e232a66ec5ab0b5a0f5a669c1ad1dfe0e72467d26b0cfa03cc4674cb783ae329e93b8d792369186630c8022987330e464c8ca18b76328471689f099430fe44f84c998e5a325e1f289ee98c7084c70a4c39987226fa40dc81b24ed30e661c89dd192e328464c85bb128e10142b48ea9100e38ac6318edb075a0bdc6498ebd0d7d326639686fb0ba616ec4a389f103c2385476085690426039c75488fb100e32642f88deb13c9328665085bb135a251c0f08569194e27bc4c489f10e02483420488fb1da22064405880113de15a41f5807105c6259c74182570ede274c388810113ca13ec6864ca78d8a15a40f088c3117e174c39685f11b0627c44f2869307fe19f426d87232066274c42f84fb0afa200447d8851072e396a650cca1128e329c39689f0994f26b4362856903c21bec2e985bb07fe3aa44038e2b0e46326633e8f0913c9325e61c89dd1932329c76d8999192e1cb4653c819100e36f40eb89f1080644d496880e712222792650c9ad133218fc4f74c999cfa26b264bc3e913dd323e195833710a1320e06285fa987326fc4948c390bce320c64784052459324e4f789e5221a27c2648c9ef22ca2662647c5e71913087c6444c83925230e42f389dd190638547608939044a039c08181290e5a1fbc2468c8d8b7626644f289f1074a19f48519011235e201a641cc83125132262b5894702f63e3404080ef11f5320e3968523100e38ac4a3913f13e1318e92289ee987330e449489bf18c626b2067c0cf1e21318e63189ef0ad6262464181e113e21c043adced10e0207842f3875b05ce1cac1128fe88eb7148c4058e4f07422cfc16d83b70eb6095c47d8c7902622612641c40913e1318e29188071b7a3d544a34c3993ba24a44d689bf0ba642446c148eb812a23aa61bc4a109d530d633e8a5897e7031408e43cd97a60f325dccbf305760afc5dc4bf397d60ae467a4bf184e22cea5eccfc107950e1e1c3838919112f4e6f49060977b100c07c8f84879b42541e6915f24cd2e462bd8215031a072a5c2c0670a9216c48eb924897070f7c4ad4b49933e244c4cd899d1cde263a56fc2e7157e0b940818adf0e5a41bc2048b4896f72b5c0384b49969201c256fc13502063f9427585990b56260456f807096930f9c59cc99115fb0f944ce4adf95ae42bc8824ad9833208223e0c56b0f812afe08184eb09da16b480f4abd81a617847334ab98b3a0f6a1b1c25706c520862bb81c123c5190e34386d680ab01543218820956f150c2a2864e956b1bec1ed441d883e1072559c2fd1c012abe37d90648d234094128468d8df60bfc355868d0d21247e48f891c883b107427780d2955b17648db4aab8b5643647984a9d8a164a0a52bc57714ad2a2608184ea94f30a847ff80bb0411299e24d90d894af174472f8c8f256114ae2e8852a9453006400580da944f06ec01e816c942f15342a5838e942700fc1264a07996e32c42358cb493f3180c7bb49cd939a2b6463c49cd939a32841368c6c939b09c413a8c64934330dc1658c34887b10f4242498d8c96444a44cc89910bd25de4c6831512ee0ca41968c63224632624c6cc91144e0c7c1908c3b2246329a4bbcc91065630e24b9c97318ca0ccc61d497386520cac619497192e20cd41968c6492e3329c1948c7292bf324c8ec83bf190525662e88d8292ab25541fc83f112b125564aa83ff12bd25460c78b9092670bfc348490381e63e12475c57d1c1d238e8b590cc899716b42ce80d50206132c020813891b7202c40088091b36159c528846f0db922ce39684129137073c0e4818d0441) (ReplayFast.packedGroup 6 0x178c2be91e10dff01ac2d38fda8817097c2058b0f05f61bfc7ed52bb82d215dc7448e4508424a144dd52b98a0614044e752b7820226e23b2c1ef0ec94a860b58e3f8aea38fa700c5751c0144063629100a53f265447689131d02264a8f1c0f901911fce1d6819102ca02440e746ed8dda478a3efc7f30b1e1f7a8f1c1d90b251d0e28981550e851f9e0dd91e28193113c2b685dd030a1b1406487e68adf113c03b84f90add233e36188ce9f6f278c7db89ba8b8716fc2e1467793c63c844d44289851219da94ac3a5132d0e664ca839913514a2e06784cca507020449a4c9f993e3fa28a4c91b1e422452879c995073626a21b0c1d7127d087610e836113651a8647d86a111d9087610e90f2a1bf452486f50f3a1e624f293dc439034149e624f80d11bd549b651b89268b87170c4ee526b895623d292ec5730b923cd28efca3713d145e68bc84ec96032c2c5818271160145e627585430b3217da854c9450cfa25327c6c17b0ad63e327f6c9df09e313c427e84f313a13d9e27a850113cd049e09391789c3f064c70f47f580221fd2278c9d509e2279a67fc54d039d19de33b911294ff1a1c7b3488787f227d2412c6030c0a20941334677807e017c53f91df013d19ce854804d0692448c67f45f9800e221a152c2ab054916f633985f90ced15662ac85bc858b02c41628feca4a70b1c7f6406180ba018206dc2ab01b5409647f807913ad3f3e2ce8fce849f37743598fe6849b093c1268605204920f62cd883c8e871d0c4894dcb8b3a372a924c2571351491e0c68210a48b088495a523d826600ec701522f88b241a2185cbcb061548b609a92b484ab18ec026825305c609523c8c0650f21487630186bca42f15149364a7784c609940088a76879b15cc1e651b7802200240504bd99f822f648db42a385560a8a111c1bd044548562f2929ea3ff3e0c1084a7f807e29fa67fccff25860ee28fec04701c93c661618f18a3e7071411251e580ca1e7a8ecd22f1281474e4d7825712d1471e33290faa38b236449180791215470e8e180ef01f223e28e1c8dd01e625128dbc207055146be24781c29bf338446fc51ad810224fa8d1c42f197146862e285c713c1466e040894a86cb0d944a14f478af63d1a8c7c9bf0d36270a0e1c5dd0ff21ddc3f281c29e8f06347a3517b91ba031c4a15175905a2b5a51bc403146e4b428b9c9950846264a8b6c0c5019623da781c87d1e0545363618d7a9eef142c7bb5135838a383a03dca8d11c201ec47a4a8d80ee01d44b047d59b522a32182c6cf060a1f5288cc6eb07fe3ed479a885e834306848ab51118cfa13d40799110a20b0e8c429510387fe268a880c39b10a543f606389948e9b1b543a650e58f2e15d476e8f6ca1bf35b48ab50dd8a823f6a867c2f7154913861d7857709c23aca866c69312b142be04a8488a14b174c58e8ff11cea327438c509d884635a2848c0d302061072845c15f05f23da283bc1df0421419e863923c9e9f03842e78f4ea0c33cac0b08e16a09b195c03c82829e2306ec4e64abb8d0a397487c46ff8dfe166c55d857702d23c4248bc91708462462817c69f0e8940a62e085c513b910f6046843ca03f3e943e68b9098eb126c4888c751bd53fde7fb8a9a9edb3cc43d44a8da03a0f62501ca03151922ee10988ba9a0b13d46824dcf95863db21eec2131b9d006e016801a83e313d40f8423d8e020f72015c02b04791ec625b87b092671c0c4994ffb868645b27f4c5c1220121f62bb887c9f9720d490e4fa78a2649ea0fcc5db03f111ce2a984729f4715c48674cc380de330a4bac4f112e9055e0ab925c9f3f02c49084f9b8daa06827c2ce1709113dde6b392108d2b07842e485730bbe142c17b8199080a20d434a8ec98e0640aa0d0c5550d9e068234acec90daa1a5211fc191047d3dbe35a843919913d8e35a91fe9e530bf47b44f079e0e4a82791c1611b7134fe33e8d3e9e231e2430f4f039dca47ea694c213031a203c40e857702d234a41d4833f1ed119a614e866887f7178436a83fa9e0313ec33e896e9dff19f47194ee5893e41b4219816122f9399e2478e6687530634109880f07513b7e35a84431d113b4621984cc9d9336a40e9861e9ce7086441d4e6f82ce073a733c4f11f4d21f60b3887c9cbb45ac6ba4e5b8842363a16fc67d05bd39666d48fa29c8703cc7724e3389e638cc8264e3f887614a230cc18d0426203c2f281e10df6326454f85b10c32129a719cf9b0bdd38b602684849c0310e429446258c4a17da6f5c5cb099d37461d58e589b9f0ec40498f649afb0eac8e94d638bb23b7a6afc48d09912ac65588350942f0bdc71b838b2302285c14e864b205d357614e829b0c3e008c36a90fc9ab31ac496c4a938afa2a4a270c4e123c9355e0b28247069d351627e8f029a8301ac1c94d0f89fe01e48584ca180de383a64cc10324f905fe0bf8744992701ac1c84c9182ca091c1ab41a7834e046c9444c8d8332082a644c4ff22990bbe2e582ee94cf126c8718a6704cd2a961218aa515633c041a7406b8ab6192c0354111833635b4702921681d31b2c2ed80e9030a0442517c2132549211601c825a8ac3158442248e3842a3c92401c1651005230e3fe874a906303c4418813104492166369840b156120c672484090ab23f121eec40903c20f723e4c4f51a1d1d6e01d8cd901b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244c497891507be246c1ff856922022104494871da19a3be22dbc0fb0b6e1c742b585231016393c7a583e913611c762db83e9125916de04580fb0bce2d2226fc9d113ca1b644ed40fb811617942dd80fb0a46201c40487e31b361c740f08ec11c2a039c081812909be054c2db86fb0e4a27ac7f78747229614e44f886931ee22a744f1848d1c82315c4ec47258df6148c4058801100e1f8c2b587251542096454e848d0cfa138c29c8fee8e4b4a544288e9f0d2625644f245b78b6e45944fb45b782a616ec39285b70cfa25bc27b916513c2275c550914b21320962392d16513d1137e29188091b36201c71587e3133e265c33e84df0b6e13dc4ca8993099a10842198fe904b11c7607d8523100e1f8c04585bb0b1e1c741ef815315421b0c7f7914b137e14e43498adf137a19f43f08f57137239044dd471d811603ec2c78523100e38ac3fd899081f7022c2dd887110ea24bc38e8ec11c2a039c07d80ff020604a4493867d0b6e25bc49284f71246133421b8433004605c41818f688e3b24bc763891a8e27267c7a589b28b1f267c1ef89c489971b2c1ff8724897f26e4257c3e513ad11de4f0836987ca26ea106c4cb1345022e23b872d041a022c23b89390df60da4291880b1c9e0eec189903104b23e3c34987ad247a394c8008f8f0a4620246cd8fe90c62105c38487dd100e38ac15585bb112a26cc47786c30d2e12bc06385010b1e16441f684bf0e3a1ee432e867b102d11de2f38f3b106208321b4c3690e5a083404583690e12179c72988191016200440487dd100e38ac1128e15122a1b1446c856910e621bc0f082ab206224bc12c83ff0e3e1c8c2c8858d0dde19f449385f1124a031c280900f1f1235a46fa8fb886d3179c7298225041a03c44968e15122a15a44c4892e841b022c23b820d1236268c2b585230d8a0e8459f88071016414c3498e9d1002393c0a68f150e260bac1b4882785c6256a389c35523960d4a257c5231016393c4048b791f1e05543498eb91da648f2106c20d0e5a12bc291880b100211dc04584cb0d8a0e8459f8f150d260b8c1db8fa707ca25aa265c3e5136112be257872d041912be1f2892c841b3cec23b85e7081e132c7298225095e416412c86b30f523cb437b86f9041a0c4487d895e899711dc2dd8915104e24ba23bc7130e5a1c4c23b891b1072148c4048b79100e38ac2f3819901160b9411284cb11e120e634986b31f1e26fa265c9c51e5a082c1f78fb50b221ba476987a913762fec4df447788ee1cb438944778e2606642f285e71512394c11284af04b21acc796820b04120fbc073927311a6235c48084cb08ee2762257c5231012366c5bc880703b216ec2eb85071f1e05549448fe90d2603042108073095e20e44f14e5385ca022a257ce2b0de6164c2578b9f87f23eda544c5bb252624ba473d151120120e675c89008e27022c2f38f3b05ca089495244c18ff627da045c08b0bce20c4045872d08d34564038445387d624b2228d09110d906962dd86d9084613f4672845108a6054425d86970d3e11a2045c1a503c219ac0458f3b0df613043d4825889831bec291880b1c9e20245bc880700e23e3c0aa86930f5a48f406586d9251216442609001136513067158e531cae269c4d58fb507de0f644c08fd88117069449787130df6022c3d4892881171bec335891507fe1b0c43a887103c201c42dd8819100e202474e8e2b0fba3ed4391858d0cfa249c2f88925019620e42cc84a113022ad41ec82eb06c6242c260842f1b06080c04591dc90732a247ec88d9213a248a260c58d1f12130428084fd0842236482d89228e2724bc0d2866b122a15a44c4892c8cd710147e641a59e764afc2f28523100e202471581a51d6a227445088a3113e27140a789a303320eac47382590a1619ac87289b88cd71acc1d581990d86227c4518b7900e216ec2f384db137a19ac4dd8713019613f40a6816b02c607b4725859108423ed495883ef0a8a20e496148e78d86148c4048d9b0b76179c7c781551fd21a4c21090051372416c7d5822511ce03845cf86db174d401626d86d9137a2c744dd466b8ba22c7421f8aab0e31069695f85231e7601c42f285bb07c6227445088a3113e27144ad814f0cd6268c4dc8199034a132c12c41a5874e202c72788091b3605547f481a50842401295fc07107c6246a91ed001135145661f590af87c6270a69cc2fb1a713e9e291880b1c9e201c74e856b20a63e9c1b44245848a0d5a839c50121613e9e0a691589e071a4c77fc14d06ad1bb62e386ec8fcf15dc3f34ee58b9639d220fc41f1dc935765688f02883b107483943cd8b920f32334c7050cd12a0e2be90ae88871abc221428d851a48f252bce6b14ad19c61198d5c8c334afc30c414f9506053a20dc41b0ce13b9643e8ee48b6f16dc77f44618a22118202ac27700a9074e38281d28f870adc3e14e3389523e9a16fc3ff05bd2fce2db8e32970b03cc5f947f38a9e2e121adc5c906b50d8e1cf83628997142c87241df8936417446281df03ba132c011452b8afa1fca221c4430a554b66480850113c54b563968900824719f409152cb89f6276a83bcfff20ee0a82884c55f221108f611a8233047a227a963c2331fae211a90fd21f18714b0e423802301f608943d752c18aea01aa8f0c39f1d06195c03c88490f2a0a0a587c6d3031a) (ReplayFast.packedGroup 6 0x1fea0f6c1ed083a08342f2808b05ba0f843ec87970ba2206440487dd16f2142c2be81d9031a16ec76e872d07e6031c2808eb9259e0f7c0a681a10a4a396c4cb43f387be26521f0c1b1041a0f8216ec41f23f508360f6841d011605a4836818d149239ac2b483bb05ba2064404880b0fba20041f9887307ca0834875876f11961a4c0738e891b5e108494289e887e7022c0c6841d03da05a4524850b0afa17941d683f30da601ac42c43f39032201c71581ed011639ac23c42dd91ce07b62b4808b0b7607b411a822f117e0f9440c83df119a20244478d9b15620eb444b8ff90e5a234a0f6c1ed0fb21cb440c83df100e45144cf41ed85ba0fcc26081ed0e5a17ea33bc9a90ede258a2fdc819100e38ac045841d0afa19dc06391331032204c3ac88071c5616ec39b8ff90bf641cc65089ea83db13042dd881910122de46cd83f305ba15a420e81d9011606342548c390dfe03040f6814d14921cb489985bb1032202c40088071c561cdc7fc896d0e5a2b442b4876f0d2617ec7d58ed313d610d455547379d7e26ca37fc4cd107a10847f08ed289830fcc16e8569036216ec4778e7125a90fce16e8569011610742be81b103b216ec1d6908b0a561cb42608819100e20244098e2b16f2366c3ac83e300e20fcc37f85011d72053411f806f21611bfe1dd8b9f13c50fce2dd84a915a230e41f9801112a2213c8be43f395a20fcc5688d990fdd1306396929312010b762b4841d03b20eec045818d158e2064403880910161e6c74e8b790fba20041f1807109820f9464b820d1bea0b744398eb9029a29244b5876f1196145407392851b5e27a216ec737020227a41f8825701e60b741b145fb89f603cc2fd44c190320f8c03888071c56022c20e857d031a17941d683e509821b4c42c82e30dfd2b1e0d8883987ca23fa3fdc3df10710f86476881907c2201c47f8e2b0e5a1fec480441d883a0f7c3a3841d0b7606c45638afd0a0645444cf4afd87be264a563c3df11d910760d8808b0b76107411a822f10d2229c2b38f611012202c6cd8801158e36745588169117d2b1e1d683b1112e3a0c44048e78362144c563441d81161074473840b1cd620641f2880b13ae26c44008afc958f022c1f28d4c881715dc285818d0bca0eb43698859081601aa473c08b1cd620644038e2b08f30f94260441d88f2107488481b10b761cb43928ea910161f4c1f1807110e60f944f789d710661cda439c3e513c11c9647a88fb11ee3ebc47f44798e4a11e42dd91091d520f8c038880b0fa6022c0ec88e7201e05342808ac719ca20cc349919510e5239e23c85bb083a273c4f1850322a111e62dd841d036223d447b84fd11cd1076884847908392bf61f18e8300e21cde171896a88f31cb42dd8ea910161f4c0d883e513ae23fc28183e300e20b8c23c441da21216ec75488071c5606c41dd8d3d0e6e0f9457e85031bea174c5fd8b1d1cea0304023840f1e1a10725fdc1b10b763aa44038e2b0e6e0f8c038880b0fa62fea6fac9b11ff227da5fdcafd0a0616ec5fd4d3da21216ec75488091b36201c71584a91872022c1d683e51a7a126c2608b1d0fde10843af8c9d1dfe146269ec1b1154216ec754880b0fa6239c1f1807117f745444ec89eb1dc22d26171896c95fb27647fc89a695a70e5c1d890930cae25b2563d15113b12a8670e8e6495130f7c44740979e56058404a8ea5158e063410990c70aee203c04b496f958e21ba45dc9a912c60e7c4e789a912c6276c448c6c523e91c962dd921f22a227c20d8c2e51d69025e45d90610e4a025c1ba81b090df02547528f2b0afa0634109880f1b3e05940af83ad10dd22364cb9101135521d64c7839f12a521ce8a8896c90df06c43924839933e39c44c747d987760f7c59c47c18b5202923c7c2351e091cde4808f2111dd1c960118e171a79192610987d88c3b400c0e445b782b63daa0d8c5e5223e19248c540fb846a182c117861d15a5022e2db873702a6022c3928efd0362179c07d822520a60f7c80889a302f239b239bc725036220e42db4725811606c42a085b70bce03ec1128e151f660754392856b02a6148c1ef880b11e2200472791651e82403c4e186931da626ea392c91b07c21cb449641b1811606c477e85b70e4a054c2f380fb044a0ed461d87270e9e05c42dd83df20a640443e088ef134605e403780771df6269c844810c8363022c2f380fb044a16dc3928e151e7606640a985bb0a460f7c2c7880b11e2200472783a524c23d0436187c104b21a4c03780770ba226e439b8e4121120fbc4dd81b113791c962db808b125e15a41f488190d8624b44038809101638ac6cd88011dce24a42e887251dfa45248c186e08e4b24bc2f380fb1032201c71586c3044a385475f891a8b6f03ec2f382250e4a03c404585b70e491d1e3968afc8e4b022c489888d1122267c3a3808b01f6179c11285bb1c2a4a4c4c847138a161e3a07dc713011603ec3928efd10de054c1ef901120a605e44d18e6d081204c47e2486f81f61c4c3928839922a1cb431f892c8fc31cb44e1471381f6179c41887128e4b03ec04590dc8e27022c07d85b78e5a2ce207dc5b701f6022c392856b0a46202c4008e4f0e261f841ef8f4b13463bf48998aa10dc243344d647e181161c942b580fb0a46202c7278713112222343a3c14f131d1c962db80fb0116)) (q (ReplayFast.packedGroup 6 0x3cec06381dd0df639ac34986af0d522a744c984a10ad2187c77c83fb134d01fe285871b09363cfc79d405381c2022c0d2819d031a16ec2eb91091d52201c40488130fba1d64081870907c24ae42288ec11f8a0fbc03f80c5018e014c46088bd135a1b2c79390330b2216242c686f10dde3e2433d900f097618b401b88170c0220a43ae866f24e20f9c233815d03023a52029c0c70b763aa4409875910121f740f68ce50db2108c260815902a235a440682ab24e2163420c8491092618ac1b580531e4e1b2436386cb112a1d12062c1a501c2022c88483e125721144760818d1f8a0fbc03f85bb1d52204c3ac880b100220245bc89dd115a22c44d486cb1e4e40cc2c886f10dde19ec0618e8312c60b8c038836b018a49c407580ed107e236c0a8902e80ff0384045818d08a23f141f78ec1034a0f8495c81030e1216ec8848ea910261d6440487dd16f2201c74e819d03da274c45288a9139e269c06386cb1e4e40cc2c8858d0de21bbc7c4867b0186403c25d862d02b6054440b86010ffa20a4245874b0cde0bd4155927106c60dac029807e88a306941f092b901c2040c2dd91091d52202c40088091b36039c228836b119612e2260c0c722a633942118d69101a124430d44b993ba3b9c4ca893913523a0c171896288a3039c46589ce87c30384140810303c217c2140c1a50b760f841f985e50502069408a80e11542040c37d85d1011615dc7bb81e1153a123473585bb0bde202c40088090fba27444ed89970ace031c4ac84bb174a1a4c36187e710a21b742378b5487c306942dd83f3034a04545508103050203840458e6b0b7617bc405880113a2265c2b383e11d8226ac81a8ef887c3022c7358997116e078437d85e5153a127c24e887d0ba215dc28585bb0bde202c40080d3022a1fcc90a87ad0d261abc3548ef90c3e1b544d5436b8b76320c0384281834a0a042dd83f2850344242dd81a5083e0a0408a8aa1020617bc40487dd100e38ac07089d109be276c0ad80c70846265c6b489390b1a395c4d54281834a16ec1f985bb034a045455085ef1012366c07081031dce1b0c38488130eb2202c40081ed117222d44e8899712721eb44d5869307fe145c46d86dd20663c9c21392710ca219e437787fd1b8d069607081e10e36022c2dd81a51932114443488f51e76033c14085671cd623dc47684fd0d8617ac405880106d63b0438e88ee86d716ec0458c9911ea0784434828111ee13f437d85e50ba239ac2bb850b031a475c2ad89590d261abc8138f9b23d90696070808b0b76069445b88a710d213dc86a927d100e039c82b41a581c2034c38d808b0b76033c37f88f5253223e2081c71b1e75038607081ed020606944de8ff1137607568cb88ca834b16ec1f9810281c307b42dd81032146202c4008809022a1b0c2b4889f0e363cec451808b031a17944dc850301c2142c7358577132211ec4ad836b034a26ec06381dd0d261abc3548ef913460fec212861f09422a740ea8c8f201d07762bb8d6b256205342108e4a834b15dc2e8850b031a179443e849b21ae43642678aab1f7e3d3c06881dd0046427c042845d21c601b2070c10303da26e428185bb2146202c3e988091b361f744038e2b022a15a438d8f3b1142227404589bf1dce26441b583e1137620cc0638ce50db2108c4ad8693029a05641d89195034a0d5c07091db1fce2f421f0c9bf0ba62c74210875f1cea146464e814d0e320d5c37483ad22063ed21b5c1ed0b761302081c1ed113e1c6c79d808b0b7623c406780971cd62b7c26040cf8116033c08183a919320daa1d4c8fb11da1a84713436b81160dac7528c63249d0dae1b588fb11da2a842db436b811649f49408c6301ce0fbc1f0888d2536264c88089a6820707b447889bf13221b0c42983a32455033e79d87090116040c49c80cf193211446a688ef06d623d422a857d22620ea484f848920e23ec21d4c57d0122383a1b5c6c30ad2022c64c83ff10ce21ac0f087090b7617c447b8ce509fa108c34b869f131640cc2c088090cf619e43ee8817097212ec414916d0cdd033e04581031e7624e406980cf10de23bc47c86c30e1235341ff867d1b221c8a067c0d3011644c40f085bb019e1b0c0b281df11f2136c47a41df831a084c32c40cf811644c449c85bb0d86033c0ef84db01a606342f388f913b6084c4078ea109e243fc0e48965072e195c84941df93a2273c84689a6819f16ec49c86c30df6022c2e981df09b6174c06991310df607840c688f90426203c54f8ea10752033c87f81c900c60b943d6807113021aac3398ad683bf1b0c069913103c223d44e889a7042649f41d483ff0cfa43fc07380630e4647bc4b0848d10be095c80b8e5506d5040e0f6808b031a16ec45188f1137e084c407886f1372130408182090b3a16a42d685af03ba077c75089bb0db205345a284ee909f0eb417b87fb9a7238e23eccfdf13c11e6e2dd8ea910261d6494881eb02411cde48086ff83c20634109880f18c6431c40e8a9f20ce008c0499131076517ee27b816515a607221f0c08b11f6318c1f044c193724a644de4479938a3264480441f87e6279220ec99706ce27a21f0c9ad187242344f241258a0625b403c8d0f13c60f8409243f381e63c021f0c0c103d613342108f5c841b0b7c6c384ca83db0834544820d0ad21f640f6872d0b76) (q (ReplayFast.packedGroup 6 0x292403789b90f26108429285cf031226ea03fc23d0815015e451823d0aee063403f88f11372102c109880f157e20741ee89a3137a0e5c448895a806f00dc396805700a627c43ba899e80af00dc39681ed00a600dc076881910261d6440487dd022a022c4e289f103c2015c4f585f113c64b64063810301ce04841d88a9305c6276403884230db249c46b4814d00de12347fe84ee824307b402989c500ae27ac0f085f113c620644098759024a07544ec410380a6045496c812116920daa02bc0f309f607b402989c5127244cc4d988d511a22064409875910121f7440387e301160674090896d02061a4c34b869f0f5a278c063928517e63dc4733811f159a10ac32e86451186015a081c50700a623544688819101620044048d9b100e1f8c2b4808b031a378437086dd14a205340ac81510c4e29244ec8e970ca2061c1af81028243014c0f689c5127226cc40c880b100215a43b788cb0d261eb44f140ed806e16ec04581ed00a61cb40c688d711a62714480847903c244c449c8213101e21bc4f581df1d4244cc2fd89d8806f022c2f380ed1e76483469d80e7028200dc60b85691032202c4008121080e39242aa86c10d7e1b8446590f2824303b40458f3b006e05042f3920d1a76039c090899913de18fc20389ac824320644048d9b0ad23b9c20e899d09f61e6a01bc14101da179c0458f3b241a34ec0738037119630e201bc15d01da022c0c68f3b0bce483469d80e7028200dc72485550d7e15140f6823d22621c040f085d5157a427c4018edb1032204c3ac880b100215a409081a591962782090c69b0cee031c090415d81da022c0c68f3b0bce483469d8141006e39242aa86bf0a8a07b411e91310e0207842ea8abd213e200c40c880b10021b0476d85010a064ae461c89e10122077201bc141006e30e472189e4806f03b42f3808b1e76483469d8d190f3e05740a080e7006e0b8c1b5403781da179c0458f3b241a34ec02d8051031a20644058801100e1f8c40485691a3202dc34282eb1db644c40a080e70e0210240d287eb048a25ac16d888310fe3e4494881dd0dba00dc21381510ca2040a122c81910161f4c40081ed1e7608f4045818d1dc207744eb88cb0afa1f620eed2911c5205341cb8da123dd06964d589e9139625920aec0ed01163cec40c880b100215a476d8141241a140427d8aa1187226ac4f4869b1f224a443b78421029a3adc4b2414181da179c0458f3b241a34ec07385d710ce21ac47d83a911fe15a440c85071db61a6c7c89291100e2024405868511de108401b814d02a21f8c40082eb0d8a1dbc36e88e10c4e3adc47a872508ca194474a8187020623e435f85551c91040e62b858d092a125c28440ed80a607b404589c5137e270c2b480ed11e2483c1b39291101626440a688010fa6040c0c08469231e05741d6885905c62c3c0a041818a02140c95b89ba820707b44de81ed01da23c427d89c3241e202c3e98801137e4a440a68367132215a48c78053138a022c079836b020605764d1876f104d05064dc8e6312b5040e1d6885905c62c3c4ad8ee1137103b60f6918f138626fc02989c5011616ec1098abf137a3f4410988a3113e21bc51789b9134613dc3629027150a0e5c1cf814d2012256a070c345067e2542067c63f11dd03162858c571cce123491b88f68187059412240978e26117478d407f913e025c4784053811617942dd80e103c2014c2be807f0186040c37d85d1153a123406280cf20be1404063880710122de43ee84bb084214940a68eb90b22364c7158fc1240e0f62067c08b01c20784029807f0186040c06287970ba240e40c685bb115e15a4851880b10020fcc4ed915715263e6c8c18676818b1bec06240c380fe142c04580530afa03840c685e502061bec81c8e6b0ba21e5c06784a901863ddc434856901da23e48ab8a931f3623848c583b311de47b412b8bbf1a0612d468340eda11a4284279867d25a623ba067c0cf018623da067c6fb03c203165488d5c818717448ce850b04260254789861880ff022c029857d00fe03140618c3920be14044098759194242c2061c05300fe03140ea8d6f101620044048d9b100e38ac74e855f00a60314070808b0206030c0f688ad11622a4c4b186c31dce265449c89a90cee0ffc12b839f1e2e1a5c34f8fb50282194c3788a4c818b01fc2dd841f0206030c03f805301c2022c0c685bb0abe35bc4038809101638ac3ee8d9b10020fcc4ed8501018e3b9c4cb893913560ffc7da85810b2212ec807814d0a2a292406240c381c2078408185f1095230e403f8d6f100e38ac4048d9b0206202c4008b790abe014c23180e10b760fcc45a86c31dce265c49c89ab07fe3ed439185910de21bbc33d87ad01861a4c28b86dd0c4e1e12062c76f12c901fe07081e10e36179c067823504662ad439a405381c20784045818d0bca16ec0d2828100a6142c2bb807f257217bc40487dd02061bec81c85d1153a123425084a3018a031c0ee84bb0d5e1aa4210852502c2059c548861f0046427c22d864b1df61f9c03640c580a6040c2e8808b1cd6038481c871b034a0a0403f92b9018a159c2dd85ef1016200445789950d8611ec4b180ed1352460c77c40ed8aee063470a8ec11e460ebc3f38e6f213d03162dd92b90bde202c4008809011615dc28581e1031a179445588a7139e) (ReplayFast.packedGroup 6 0x109c835909502ce110c1d78d6b0d5210a42fe800910fa11e42e8850b05921c5415485b117b21142012c50b0aee0644004800d001e21f42e8906b212a059c2218d6b0d5210a423c847b21da001c79885b1004a13ac098897c804b142c2bb80070ba2002c0b38d6b1cd610a400684430d52003c30f909520d60b2414e8dd90cb60f540c88427075e11ec2fe800910fa0aac6c68025033a144c38482e50e660434874802b16ea354c67790b31aa900ae33f802b176e312466a8c0b022e0c7c46f402b8c5200ac3c3878b0eba1d243378d2b18ba0c748cc43d58a1639ac2bb81910ba2109c84a83af08f617f46c684930613330c1ea83091659124e285857703220024006800f10fa1744835909502ce110c6b586a9085211e48ce8427075e11ec876800b1cd6124c10a82130bfa12542e8850b15563e6c2d881e103fe46aa24acaa11fd9124e2e8819121da1244172842888f311e430f8667059112463998220885317448ce81910aee109c1d7909520d639ac2748bb908520f9c6f9448b84ee2eba23dc5d10322109c1d790ed0bbe17942e88577212a41ac11082e5089613a223cc60d07f6129a234c2b51811119e23382bb05722ea2233cb97057e31ba232c42f140d11461e78394884f15dc2134431816e26046d585b08857142c2e780d52401096e32e825a884f059c8f341e583ca0a6c55a441f8b9e112220ecd9b16f24a2488d8fe88833075c730904488173144194832b062a31121f9c14d03d618721f0c5771bba42548af844887bb1704773815b1b2d0ea60c88f4d05ee38dc8988d591aae19c21c5cd1b23250dae1ff911086cf47c478186d886c7095c0798c1086bf340c69b827716b905460a98571074a054217fcdf905510a06044916684cb05545fa4245810a34ca0a5c161029508f61ab814706a107b61ff88991f69013e051807d1bfe013a0eec6c50f550756326904e834f1b0c3758d7a834b150c2ab81d0830f1b0c34d92231f0101fe37188490f2a01fa0c0c85f099505761a3926682a336146bf8f948283158c39f411f84ca098c3078013061901d603a811e824b0e741ff8e5510be3e02090c57119a5007600e80110012006406240d3988607ac5d640cf861a29f2062c83522c5005e17b838b018a005c8d240c59c6e0a7414d82f71d9203141a7835102d6058c35a8dd4818b38dc14d8e35106a091c1248d6d142d022e009843080ff0e7c12b904c80af05543bb877916f2393c0d34053a2820d5a01bc053011607b42f3803700ae01fc0f080c51932033c06985410e5a34ec38980e7034a034c03f80c50116015c2a081e1080e179c64c8d3b01ce00dc38981ed00a6033c465814081a7022c029803700ae01fc06281e10aee142c0c685e511ae234c79d899f0ad2206437d8a9d101612844ac88010d261abc3548ef90c3e0fec4d940cf993211e4476872d080e033c47f40c58116063401b850b0bca15dc2dd80c5024213ec2f788070fc601fc2f3811501a634ec073812509ba11342ad805708122aea0a0c9950c7e26a2092c12100fe00dc069872d00ae15040f0850b0bca123424785b10b9e26541f489e08243034c3968057132e0fa44f440d3818a01fc0f08057011600dc02985e511a63cec4cf89eb0ad2206437d8a9d100e202c24687e3100219044ec82dd1f8225643498ef9136610141ec40c581a601fc02b808b006e014c062872d241a040e47f83e911d90316469873680ff07b402989c500ae1f840f68fd080af022c01b857703da179c73581691e7608f402b81e10812483469d87010d0a039c17f807f0e26392436880c502064ae41b58ac32262078484f8edf0fa9040e8628eef15863a4c2cc8788818b00dc02b808b1cd63cec380807f0bce483469d8d19016e06342048edb226207b411e857711fe21b4477881901da202c47083eb10023a0c03888f51f96383a03fc037011639ac79d85e700ae483469d8d19016e039c0c686850e023b6c89881e103da08f42f285bb01a601fc40c88070fc603b40628103024a0484070879e824b142c4b092871cce123491b88ba820700dc0458e6b1e76179c02b920d1a76039c0c688190e02102403f80c509f61fac0f6823d2262346405b80d301da204c3ac880b0fa620042b48edb02d215dc2dd8ee10206048434986dd229e409a090c5e5011600dc7358f3b00ae48340f6823d0bce34ec073818d081201fc06284fb2262346405b80d30d0a0bfc0f081691c7e380401184c30da21f541b541039032202c40085690b76269c3b788cb0d26391445d40c58116063401b81ed1cd63cec11e80572262179c9068d3b1a3202dc06980ed018a2592076c577100a200c85540c5806e022c7358f3b00ae3b6c4d588191016200403f85e7241a34ec07381ed047a3a0c46589d105ba276a03fc037011639ac79d85e700ae483469d80e7031a34643808edb03c205a42f288ff11de23e42b48819100e202c3f18801018a23d452488e10ede0fac34980711c021e7c14e90b51c91015e0f68037011639ac79d823d02d206342f285bb138615a402b920f1016204c400875900fe26f40c0840b134603b44ad880500de49c496b40ed91463a0c3b789b90d26115470490c51c023a4a03fc1ed006e022c73589c30b763cec02b920f1016200440487dd100e1f8c2b481690aee063495d869300fe268c3b7895b100a)))) (q (q (ReplayFast.packedGroup 6 0x3140384017802e01c2335c2ab0cd5205e1558fea90270aac775480da4f201c2126c2ab0499201615588248bf30aac2fc459585561652401c2ab14ed1ff615591fc8fd70aac71e47e1855628f2334c66900e11f666ab80708fab433c03847aba32a01c230fc61f00e11e966be80708223044403847a19ab201c23cdcc9100e11a4615586908f270aac73f478b85563e823c2c2ab14251e0615592c88ebb0aac4164759855629e23a6c92100e11d2e1558a288e8b0aac519473f85561e0239ec2ab1f25039615580e48e6f0aac66b47258556397a309c61300e11c7615590648e270aac4c040cd819a01c237fc2ab148d1bf615590188dc70aac81146df85563ffa368c2ab1f0d0c1e15583068d930aac6e946c78f4201c2360c2ab0e791ae61558daa8d430aac6b24247848e01c2163c2c700e1036606c807085830b0403842c3858601c214ec29d00e1034606880708487090c038425185560942174c2ab05d10a8615582a081c70aac07142a785560a9a125c24b00e10926124807085c30b84038429b853601c234fcaa500e11a5e0cc8edc81af035c038469589ea444429b89028cff48a4011467982663baa33bc5cd0e310d7e1af827304fe342a339c5430aae155464941df9586077a215cac30855045e561811687532b0c1d440979586025a338cac3120919be561909e81db2b0c07640c59586031232ccac3258d194e56190de8ca32b0c93d464d958647fa0d0cac30341192e56190668c8b2b0c72c464195863e6a31ecac31ed918ce56186948c532b0c694461f958619c2088cac302210c9e561832683cf2b0c0f3461d9586401a30dcac323b918665618f828c272b0c7e54473958611ca308cac322f9180656190d08bfb2b0c734425d9586097218ccac30631033656180cc8bf72b0c6b645f195863efa2f7cac31c09109656184248bd72b0c7ad45d5958636922dfcac31e6116de5618ea08b3f2b0c761458995863b122c0cac30df914965618dd48a132b0c6d444fb9586211a27bcac30c3d008e561802289e72b0c2e7850b249913a62df8d2689bf25dc4b88af112e5136e29f854d03a113062608cf5055a3482260c2bb056a333225cc2bf17c90e4e1c982bb057e2eda25acac32515129e15d82bf1765125e4a5866d12850e961638dd2872733c415c8be6862f0afc5d2401f892e223c00f8871074a00dc82a8878803f125c01b84970ad2223c11782351032202c400838f0d263be41c98879092e179c4699013112e20644058801100e36f44478775117e15a4117801f046208d442883970746498c44083ef09c20a547268add144e0b6418b43938726225a250c233046a078455a4497918e223c1f4873311990dae365836a892b166c8314493958608cc7eb44918f064644347871888f711ac5b5431798f231dc18b8c5e88f326fc4dc842313750b261648b7a88a312742644449a23a24fa221cfe706ad10a67488fde83ef35e40fb41df8426077c1028f5a87ab11f423f855a87271cb43698191046a08bc89483ad0d72223c1c7c63320410b965c1895285c71abc21f863c839f00dc463414b86f20dcc1e9411784664072015c00f032215dc28586110c261b540158edd0b42168c08b8f23039e0ebc0a5825f0536008c13082e484bf0f641b68ab48297115c0a541cf8056115c0e78a570296097c04c8294839f045c007802b0a1615dc0c88edd0b423c8c0e785a30daa1844307860307aa0dfc17241cf88ae1b5430881910e9a0e4c13080c502972a0c17441178056115c541850b0aee064476e85e30bca104c87a910a8057183c735802b05c6045c0a581cf061e022c2488f12839f0e3c08b8e6b0ba20b8c1f086d50c26184400781910aee142c37d8f23039e0dfc1e282e50592156c6b387a4839f1bec36a8611018a098422f82e50ab5052e1c786d50c22003c0c885770a1617942ad845f02961bec79184050189052e00781910a1615dc36a85e50ab6117c01582e3013e045c73583fb0c1e4644187814b039d0e3e171802b05d1052e1b68e5c822f00ac0c886d5022e0e54285857707f61b7c2a785e5071e298487a849114f5045e171802b05d210a41ba86d50c26184400781910aee142c39682e50ab6117c08b8e051e36104a08bc00f0322142c2bb86d508520dd4172855b08be1cb430986110296008c0f284130c26184400781910a1615dc36a855b08be008c1718e6b0ba20f8430184430592359c4828715022d110e306800f032215dc2e882c321f638443f78209037a486a214c2e300561b54308860f0c06003c0c885770a160e4432585a314560ba40a583d58ce22ad2171c2e300560ebc36a819104be0e443a68e6b1eb20f541728d6b14ae15dc38a8f4f16f50f5601586110c26097c52b83af052a021436a819107221d347358f590a16183c0078161232206ec01186fb05ca489c157807085cb153c327402b85ce39ac2e883e10aee142c36a860d001e00ac6b5921b07aa1c54214854f0ba2142c172882d15ae13a2214c1910ab6167c3f743d5826a04cc77b402b82c239ac2e883e10c1a180c007850b05ca00ac22384e908921c541ea844b1e322a3c54582b515310f5673f9174822f111c224402b8daa184c30887b3004609848d94025804a32f416a8c06804b0b641678c08801f00940c8850b0aee11ec36a83fb0c1a39ac006800f0ba2) (ReplayFast.packedGroup 6 0x10c2069c04f182e1aec00b876b0bee16642ce917909ce02dc2ab820b19e6034c3ac82a505d21014302826924b21fac23340d38ed6005c0278cf30bee16648bc81071fb24b5c06981710f9a44547b288bf07663d241f48b3881a7305c35d80d284d33bf48fb41218e86316a04bc99d0e86406c96b925e809f005c2ef82330a1617242b987331076085404b8f9f04d214f409083dd033244e42ad86410d9e0d6c393874f054a0aa4760843b02d64b5c4179081009e052489d925f06e6040c2208995018e3b5a220c441088510ee53f863b19910f763998017024209a429e883b042a420c27690fb02d7139c276820319b90486134853d0ae6172400b80971f3e20ec10a87330a161cc42ef823302d613b405b810712fa43ec21882010406167c3008319115a33747948a9b20f20d0c168866f0876010496b83dd08b6331432b892313b204844d3445b92c2258c48592571d0105ae2b985c904661e240b1816b0cde13b21eec90111fe23bc470812511b109a62b985c9002e025c7cf883b042a1ccc11985570aaa117422a845b07ba16ac389866709ca128c7088fc51d820f1413484bb0b3e48643c484f68977280c77e83b525ae4a7c22183cd088312ec213c3e912d50f7622d845508ba15542ab85730b92005c04b8f9f10760854399850b0e62177c11983dd084e07841e585b10422199435c870307a20b0496b882f0146220c1db85891dfa0d6c2208a7d0292228c22184bb12da0ffc4ab44bb8cae3312221c3e913ad11064cf89532186263a213c2a90cca42e427543dd8466002400c80b71b9d025e2e482330936132486b90d908821afc04b86650a120a8c40682a8802f005c24d83dd002242da1eec49b236213aa0d0c911101a1a9a00bc7310e660f7400b894713e2347c4f740eda27217242bd81690f120eb40d08426802f17243988733088623442bd91a1002e25344a588dd22f602440b492a90f122a6c356842107ca0fac49f829b11b6045c42e845b21b21f7424684ed0976243489d88ca81230fa449d401783ae1ccc8d085c90a161cc446885df0466024448088ff08061d9c1f283e90bba23bc47883eb11da12340c883ad1e460a6c07683cb002d024639991a111a215ec2e48f9f0e62110c06380ef109e27dc04888cb171644f41f4921b02d2267a048c73111a2024439989f711be142c2bd85df046644ec5498d930872384c8288087131a25b432091b11712095c4d9484f81de031c0eb91e924ee329c20187510eda1f6c3bf8eb910ca05347da8a9b0b1a108425d84ff1e15110e4a189e113c632dc47b43dd8a260244468857b0e661cc42b1884f129627dc4f088ff2342075c06383dd24ee26743bb877b16f2366c3ab8eb9029a230428b8693088632244eb44438af644ec6c981c5088523062108d9322b5213e2b18513012223442bd87330e62170c34d88d5129a278c48080ef07d2075c4cf8d9507ca05344e288df11821fb46de8f5503ea26cc1f7884e91831a6c2b18517224e10846c988c091bf253448080ef13c606440da818f082a26cc89d91b107fa232c61048d5904632dc4a183e907ca24ec49f88d511b621746cd81e983d23ab246dc6c3130e3dfc49e83ef075a235e17b8cfa91ab0fa449d86eb0d86176c1f584ad053621744c38f7f127a0fbc17b8cdd216d208e37585db11ee23748da81d722b90246468857b0e661cc441d85f70b32208c048890111fe237447d8403115d208e2ab818f236213ba048c83b0e661cc4048894713e232dc4f7409191a215ec2fb85990e661cc446a894b13ee27840eb80c70d8603bc1ee8e33104626744eb80911385235639888d5128632dc4f148d591a215ec2fb85990e6223548bd83e91c660f9449d8941127e0246898913b01223ec402d849291ab1a6c2b181d7018e3654719814d11823de48d88fb091a3234410d87330e624b5c8bc821b1076096446a80b7227a388c486913b088a22fc34d88d712861dcc49248d791961e3246ac90111fe237446c840302aa377a468c21b11a202dc8bc48d18e2642da465c4ff11872504460ccb713b122fe4eb89e122b623fc4b5902516dd22f61f588fe917736bc0458dce908b16647ec465d8cba12c442248b98e2613aa45ad1310ce1109e0b48427231122c68988022915f4a5c7998dde915b180435a86328bbb1b0c37585dd1f0235ec8e8885c91570ee417b83b69153258427f8962914b1ab495448a3979e2d6c69792251a59228605680650045227e2f783da913b27f44ff85b09133151474d48958a7e33fa448c3e707c62642447c037135d223601b88fc823f0dfc08f41bb83760892441c405072921fe51d844886df0dbc08f487d987227b2439c5d921a521c66388c6917ee2c4400d8c6a82c3058401143f187e22702437c9c107ca27ca436cab507b2101419148598c320822423cf2910b6103a25ac60d093a17c20c9d22105ce1b240c984b51f9e48d225ac2e70d9213320c9c2e70d9208bc0cb8193096920fe01b83eb13e520b601b89f286033c3c18084f68c4f057c87f44f3869a3fec7b440558c4e11bc02a442b8b9e435c24d905d21b2178428484f30856445a413cc4f188e09c462c467999be1d8a155c2ab0cf120961558aae83cb0aac856407183ca01c2218c2ab086120761559076822f045c03843a9875201c2338c67100e1007600e8070818b)) (q (ReplayFast.packedGroup 6 0x964ec89d71bbe274a006c0311222003406487330e6237ec052809d004a03ec58480591d8201f2012c09d0e661cc40648dfb001a00c448880a5004a03ee22d856e813b03246fd800d022a028c748809d05224b5c2fc835b0591009606480311222003439987311bf6029422d80c90062244400685f50e6237ec2e580250c8203ec27c84ab124d03ee4e88b0d13b102964f489f713ae048c496407d81e626ac4f589270cf21ffa02cc07d07ca016203ec0f31379016607989e8804b1624320400d819200c4012811505d215e414085cb00b200343998dcb099a20f41648e8b086a10dc117873704aa008c82384f30aaa115c180400d804a15e408a874b00fa127c00680da80fb00940188d8b01921ccc3988dfb0b9640b48fd816f04b20fac4f489f7125a03cc33e826480b31c4c267902d1b5900960648dfb25ae15e408a85df004a142c768843307b900960648059033200c47608579101a00343998dfb25ae048408a85df00fa0b1c6d680fb023a00942a4850f016a12041aa84350d6d00967608d8b022a1a5c1ee8435014a026c133825921d60c24599859f02c6135c1678025160209f460a416386122ccc2cf84d7004a2c0c13e8c12814b42ec05283550d9e1ada08ec199046a0db41b9864d0f8213ea07dc0fb023a288c1a7843505f2472208ec0b5217645046ff8673091101f62ef8deb099a20f42d2849d1c220b2420d881f05f61b3c1a48c9280b315e4406800d0e661cc40648dfb25ae04840188d8b022a0edc4fd80590026005422c8f850902443c21984352176288c9298deb0b4a02948c6825900fa04741b1859e823b00c46c5873312ca0b6c0798c1e80fb26cc48a904113610036006800b0851016696b80c90e661cc46fd89fb076e048440680310af204542e585df013612142449205086a155c2aa854908ae03ec27d802303fe103c4238645029a24cc3498259226617047fa403189ca4b5c272880d0192080c0fe82010e6237ec08a85df024201f401880d9058e36b42fa825b0ade047428586a300b20bbc44086410cde041c4bd81630c023da442d833f13f625545ad42ef96660bbc5948b6b0c1709c459e42ef85ae0b4c59b425b9fe248bc244411d819204543998dfb09ca01f401880d91b5a0b1c0608121040607f4073856f023a096c17787910b120c22177c7310b961ccc1778f090e0e182c1e982fd0cdd19964f484f913ad19064b284f912c1162606487331bf6162427c859f04b1162606487331bf6275c12c85891245167e4f489270b130e9c6ed425b8ea6366c12c896b1d56242a03ece9100f900c641e80c903fa04542e580310af21fcc244403189ca03246fd8203006213340fe82010ade1d7c6f58573019237ec0908249045e12742d2883d022a172c2ef82c10d461fcc6d8825b20561b5427b425b876e27ec5a38b3b05962d6a018cdeb093a172c73a80c91bf604844068115059208cc8b582a919ba0bdc45585890ade37ec0908313095227ec5b18af5164e2d84018825a8b1315e47ef44e58192080c0fe87330b96139408a86fd099e37942d5849d22b20a941ec456f822a01ea272c4e5022a421a272c1150b96139477280471b01139624d85cb0dfa133a064c0c9022a31d20d0c49b0341110e12c81f7843620ea064c0c903ee1106398873313ed07de39980c9129e110436181f688830324399894a83ef1ccc4f481c3880619f40fb87228193110c0648441038512ee361871f0cfa07da220c57b0e6232dc46983e9133e0fac40683e5138a44c47ef80871d22008a0e1c7310e6625340488945215221e42e3910d05ba21744a385311b36158c0a08ead0a2e0f941cb814d08420fac49f8951116a1332064c73111861cc408a91c30976171c221857b021e172c27c8a5b07d60f941f48c270e221c3c6148441129a234c4e2899f03ae032489881c3136612346f584c90ce22a5470c896d0cae3092220c731022a470c25d84f9021e309c387844f0d862ef422044bb93d632dc4a24443822a110c22dc3eb25ad110e10d8f3d0146043c8e1807b15fd110608a91c3215229644a2443b925e249c49186eb0d8630d21c3c3e51d5626f44dc87ed01e613e42b7844f0fc610846af84dc829301b4011412182421ccc1f583e71339048622085cb0e66488492f83b90e620e1c2668e750292040c0908913132e267c21981231325052621d81490c6e1d04628443b989a29f40b8814721090e1e3998443070e10cc090c6bb02e2096460b8120870f110491080a30e660ee492f807b087615cc1c3842712a50e1e50485df16be2c9c13882c31676299c3c8918b070e2c12221c73108b6172c26485ad1b02125406c83b90882488439982c308760ee454d816d028e0f6c2218b3888b7172c26485a52442177c2bc83dc88870fa45008aa888833774220880d2442494c26644419bba0794266443ba4be1aec0518c1700f62d9207dc0fb003d01ee03d91c487bb12142408e470aaa01821adc5cb0e2613241ad80b1008e036a1adc7131bd5034e39980d284d3277427f89d2833f278427f89d681a7013c35d8017182e034c2a185470af617d429e819f0552385413440d38206013c60b86bb06b6034a04bc6c3012d04861dc925f02410d6e0278017042a05c42f985df06b60b0496b83b924be31341618e7521fa2f6a1adc71309ce13ac2a4845d12fa) (q (ReplayFast.packedGroup 6 0xf0456043a58a7e13a42858fe70b4a165c1d284ce8b3f15242a5859e8a7f152429f8291091118d652582bf15dd18b600682248c032b0455183c106ba26922dcca310b722b222fac4b1147d172e15a82b3148916e631684b70f861ec22cfc64f11c9164e52281eb14dd162628a84b70a9f1c4457145158e22292a289c5a70b2e1c64196851304760afc50c85151471144e28583eb13dd13ce31c86bc865b29c40f58a4a86570cb4538832b15a90cb6196833714d513a62a4853f0901139601b923913e508f6253823d028e29f408244d7975a2e5c1928b9c897f408408244bb86aa315408244b5820a376420544a786ae1276626810488d3321c65582d517fd116654082bb14e511463b48524889f416433785d488871cac7a9871c857333a415c8bde8883139c3cf424b84962ee413d827f15e60afc598443788e211b45f1442b885e45c2030c061013510a667782bb1aa505262a685490a220522212c2bb180632e416c8c8087bb303c15d83dc8837106c15a82bb1995106e68e82ad19e1106659182b516610f762348c0e87532f9c1598d1c851b0a34701803f05910e1e1b18bc9057e34821b1c2b505662faa1afcd23055a33e21adca4505722a5a18cc7130796081a125c4a717ae0ae467042078e261c7410382a083cf21c4637413d97322e1c16c8baa820b079c4cd873303ce266c09e8105132e00344ca899d170a1cc44cf4105820a092c0f3899b0e62267c3998b391d820c644c7410583ce266c398899f04961ccc59c8319020a263a18cc99d130e217c40083190ae6172441d82151e6a244a18cc99d1332305c2b1805916d104160f3899b049604142028362849724ec0f3899b0e62267c125813c820b079c4cd8731133e04f4082893b04971ccc0eb8ca7133904160f3899b027a04540698105001a265400f835b03c23d2483e83d307b2244c18185ab0df61c143378fd9133a0c644c984ff00ee0fac010824b209e0b220f3c1e7131e0d7c01b893a86bf04f41af8ae9133d0d7e09e872d133a483c4038dbd0306101c4c841e78ad204f401b893b1306404c6de899f100e1cb42dc899c824317140eb87c90e1e048209ec13d133e1cc40f3893b027a267c1ad899b1032201c6de8f55080e263a0f3c13d133e00dc1af413d86b623b40f3899b027a26741c3893b259a3f949558999132e19f402c8efd02810e1e09e899d0dd6079c4cd840303ae0e1c489817b22990e1e93f88ec827b04f40f3c35b11da007c01b893b1f2e48240eb8913133a0e1c4cc86c3202628dc4c789971e46003c0f38dce870f00dc49d840306b648244ce86fb03ae35bc40388091b7a366c72692d101ce265c6d7891122e613ac4ca85991d4d0d6e1ad899b06c71ccc59c435f8e62266a1adc991006e24ec78f8747133d0c1600692ac8603483441842fb8a1615d41fd86511b250bbe2198e4102ee1e5c354849d09ed0b3e7b480228587159c6a2428180de0d7a132c6050969097e2a7867284b70eb41d442558df6097a02ac4f923c500b601680548403007c21241ab825220da01cc0390c69068611888a081870ec406141818f1e007a0b1cd9d003d048e2e48946824313d48d7411d87561f52081c7fd058503ee2028e36819303e425d40a582d222942e4857b17a61f9c8c4834f047e46a204bc509141e13da03ec59b157101662bd8215031a28441f788ae806322bc1f78f50801b016405286eb00fa00c40ce800d0b961ccc064809711f6110c0818f63023a126c47c80fb0ae618cc4778f3503010476006807d0e66172c0188059014a032404b88fb02063d8c2b9819d088604741f188f10c664464477411d801a01f439985cb0062016405280c9012e23ec2b991fb11ea12ac96b88e081f70f94478409787d20674289904102aa0f941cb83a707420fac6ef83ef012e238447788f111ba0bdc3d283050d31032605285c700b21bac03e85db006206740f781d70886141c7558f990fda03042c9848d1bd5029603e800d013b1ccc47f407d80b200c40ce85cb0e6601f404e80a504b205542e08403083203040eb86c3146e44dc4f487ed0936327a052c733013a00c402c807d03ae23343618ecf138610ac8ef409d80b201f46e4803080fb016436185cb0062067439985df00fa09642858573259a252c43c80911ec6027449a83a7095625043e78ee3086639040bc893d08a21ab476e84f6813b0fac170407d80b200c42b885cb0bb61ccc283807d129605548a18fe52442275c4f4844f013a26c41d0817d1f46197c3b187ed035611bc7f4409da55642ba03ec5cb00b200c42ef807d013a085c0f092210ed614fc2a38d731df60fbc218842f09d1027682083a707d60b8449a407d8e66456491040598882003439883eb24422402018c0310e66114c006873321b622f2018c00d0e6200c402c90db11ba24040eb86c3146e068447c40598062003439885cb120e236449780d70d8639d40eb926c806300346fd922111b100363988733019237ec006876b1e7a151c018892d07ca246c77d80e721c210ea018c00d21c20164006883b0e661cc40648dfb0ed6151c12c8f3d006201dc2e583e50e7601f44d98e15138901f612c81551bbe0fbc6b9838680b3003441d87330e6203246fd876b0a8e096479e803100ee04540aa90e10cca2c647e18c3e806320ec4eb89d913a6055425f8ef51bbd) (ReplayFast.packedGroup 6 0x20ec10a88d911fe15cc2e4911889a30e8482040ed81da23fc4808085001a13cc47784d1107623ea268c05909a113ce04288ff07d223b44808f391e92208c47d40ed91fe0fa447689010dd621a410a88dd0ece23bc0c8800d1046100c06488fb01da23e2274c8dd120223642748f9711f913a60eb89010d8605ec3998ee911fd136e47888fd11b2223476a88dc89a31d9c46e442b903223f220cc5c5018e34140f8814d0fb63fda20bc03f1c590f6e2bd823e873724fc4ad88f1137221544de4399808a205a1afc35f056a0aec668434d82320d34156439188160d3c082434d838a4ad2100c68904020d0e01586bc855b106415d82ad16a10d064e784f513a10cb67b389de86570fac4f4431b93d6240427a89e2862b0eb41a840cf876608f4067810485e70414191840a857b345c6a182d518350396072888c84df0af467e826f169d0af613e8271166d0ae615c8d0904de2daa15cc27d0c150ace13e8271168509de6738cc104ee2ca214cc2b9057e0aec5da427f8442119a13ac22508cd08ee45488e0845b0d44082422987460e6c4ab41e5962209fc63641a3844205ce01b896882934ae44ae40e5a372140c71d40df84ea09fc59040cb998e33d413b8b30817302e415f82b5178902e668b82b317ad02d605880e281531fa42714085907223c2036c05b0045009e042802280070e9405c8003052204cc66c9252800702e4163804503ca169c2cb8003112a009c36883410e3201b48ac40038a1602e40658135058e0e943af85a50b2e02a415a80030992037a054c0b9016a02a40f2850b074a1d7c5708acf15ce2854537846f034624c2065c0b9058e01140f2850b0a22136c06581730da20d040368229057a10ba065c1e509b602e416380a90a16032c1738a43085624a2065c1e501720b1c02280a909b6142c4948dad085502e6054850b074a1d7c28585a50b2e13444ee80b9147217d452240a98a16144406580e5045a032c28583a50ebe169c2d2859704760d0c38c814909a2144c160800301520cb4388865113ae108c23b40a986860c4c1dd832d0cc2142c1d2875f0e2218ac1f689d70f6e1ef46f3874923aa19d4054842314710526116822f008a0b1c15a800309a602c414c8737029204ac16242998162134c1638045045e181418382ab029108ee28581e5047618e46fe423b86560412116c0cb0a160e943af850f045a08ec31c8b6c845b142c28880e580920d040ba40cb81962b1407282990006164c2698aa7069a079456782c1045a142c1d2875f15c2105c36886350c621a0c17983bb06361e9c6eb83150cb60c1c52e434d8c8e2bb218acaa705b22bb2179c6df15da0b6452e4299958a291428583a50ebe2b842d2859709a216a42d3829707820f6c05c8ae5138e11ac57340cb8b4a165c28583a50ebe039426881e50b52169c065828709a6000c1ed85cb05e6448c38c834d01520e443308ac11592153c1e083150e720a621c8c5a70b52134c1ed84f2869b142c1d2875f09d10bce26980030b4e16a41ed85a50b2e142c1d2875f09a20bcc2dc8a3885e7142c1d2875f03d629b41cc8a688197032c2d285970a160e943af80e509a216a42d382f30582000c1ed834d0e320e44274ca39145a14541e089c8869b01242858511069a05d21c8c5a70b520b041ed80030a9615340f283910b4a165c28583a50ebe134438c84e909e6180456444f3896e11da274c50b074a1d7c2d2859709a216242d385970e3216a416083db08ed0bce065854b0a9a07941c885a50b2e142c1d2875f01ca13442d382f309e614fc368835d0e320afc28583a50ebe28e428a89b7084626d2065c5a50b2e142c1d2875f01ca13440f285a90b4e032c2748639255e000c1ed86410ca328e40f58a6c8c8316e425b854b0a9a0e4432081eb14d519060f589a914ca0d7453445b98a1628b41ccc3c108f1032e2d285970a160e943af80e509a207942d485a7112a032c160800307b60e6451c8a31143228b444e83c10346247a1ccc0e50b4a165c28583a50ebe134406584e90d2616a42d382c107b6000c0f2854b0a9a0e44320839914da282c0d18ac887330b0400181e50a160e943af84b70ca2090c1cc85b88ca3142c814815513521f444b146418b2e22542d2850b074a1d7c26886411226090c32884b7124919465608a0b15462b241e08273121116e65648a09159611bc2dc46418c72142c28783130d79032e0f288950a9615341c885a90b4e16942cb82f309e614fc1ae80cb057e28640d1889c8197142c1d2875f1232245c0658a388a7f0afc51844f3857e28b2179c2bf14490396279806d858e011411785a90b4e14442a4854d07b60bcc26980b10c0a008c39b80e500d913ce16382bd000613cc36882b50453079411444f3857a000c0f2850b074a1d7c27988950a7e2b845678a6f158a2b9c50a846f03460f0448e453f856a0b1a279c2c7233e0d4c37142bd858e011411784d30162204436f86050e6e05220f2c2bd051e0b1c0f2833b008a094430282f30b4e165c50d871922b10bce2d485a71e320f6a15ec53f0a161444179925505790bce287850b09e50af628583a50ebe14fc2d485a70a1e1444274851305e60c3416082bc8a7f0d1c19d834909d3165c2d4850b074a1d7c2d385a509a21c6428982c100060f6c27485930e220cb2274c50b074a1d7c4f089c322b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3440098147028a2ad4084851125ae022c4628715045a3fc40de82a702be12fa153c07b16260a8a045c0130376022c70f8ff120d10a8e01b89c082130884084841312be11246438c6719522ffc33080ab1b850a86962816e853f44c42db42998e6200ca14ac5bf0b021cd2145c03707e2223a13bc577254d09162d58fda804f44c40134205816e08141e582fe834b1cc405ec0bd0516088495685f9232624448e18c03085e0aec1628bf6817b0a2c1108245173609dc05e80b704fe0ba4148828f0392069436884ef238632ec15f8b8684ef0a2c1228295044209dc38982a504fe181495784d30d4e07240d2912b009222c4350429585d20a3c13f428b8e5a0914471883e84ef08bc11982ae848b1cc4396822501e2091413ac3eb12950916229822307d637bc4f94223880e03b2061c5f1167102b617381330d921212025c1e7256a012c956800d03ce4914112818d0bca0ba4120874b015a011c26380db0dfa02bc6b38211018612ec1e482448187012c0568047255a00340f392450dfa0f74111841a815b079c20d804b255a00341129245092a3f3c056800107ba030c253822383760ab408c888c8187106c11291f3069a0ab4242829f098102b602592ad1da6079c174800d248a1d2c92380ad0dfa1f8406184bb04461cd20f3c2e900964ab405886b91da61f8425d87450e96129c15380db008e204c00685f905161cd47a982230aaa0ec41928831043e079a122c4bb094e1a3c13b830e83cf10940f3404b8592012c399839302ff1cc4006871301763f64019814987d6067a05dc7310175046e389801709ce13ac0f085570a9210c42f9820a817700cc19583eb09d1012e16487130896180408d829900960a8436f871d0176052439a8a9d217a491c13f4149930a0912025c601023605fc025833d05920f3c0a3871305d209d413f818d0186491c249865923ca016c14a404b8592046c0bf83cf07a218040a387130896088c39a8ed3153a05d41c9804b007a12140a48032844743e4395417f9d5e360c39a868504fd046e17482c904460a841e2822d1772145415286050d721804225827504fe06f41d88409020a1cd40bf8ed30a9e40dc1c9848502360a7e23888f48447180417482c9017602dc111829f045a383413a827f24a206ec14a429f87560ebc39342238032002430082e908960b24305822d053e088c2a78275076205d2111c2c9054608b430087350d0a088c233429f85920064305822d016e02ec300829f081a09d40de92508c170f1492082a28c03129c174827507620f9c082435b86b60aec15f8a20845b29f411645d58d4e126c08744938466139c6e7845d09250a9e1b683c506221854153441f8aee41ac23941bd837a08921bbc5d504120ddc207426f84de318206fc0df083d09c666d8d0104e234c220fccc5083e2fc4593441f84fa22220f2c1e518c905b630c8efa80db05b420f8174807700ec056806c8bf704cc17445f5845221d22f8c3e90c4117b630786070b7e3b4a2e5c545202916e679f821a8b6b006438982070d72078c2d841d18af607421d4c3a9057e0ad45e3459396be11b469a4281850200ba2c4cceb1659087610e83f5806e223c4fa83f51381158623d802f1a8e11bc6a5447b88f62d9c2388d4888f711b423d455f8d521abc27b454f8a16174418c454d9fce3cf43af44d7934230f2220d2d707710ade5a582b715ed0c9638984408237135c08d8b1516220c9458f454ba3761bcc4e140df998a09ec06f453f910e270228ac29305d10bbe2ba82ef08663cba289c7311381143e01b892a86c300dc8e9416783b20d820b0c16702c10c7618e8c530666335218ec31f063a3122279d24912c513a627a800d13c1106627a841889b3190c343921c89a3008c05d8b06894b1abc354802b09ed0e562fd839488570ccc1388c4e87031a4c3d542b9818e17142b08fbb08461f7a144c45f070109de1d58310848b0fbc7de882a82ff05fc59a8321164905fe18e833516b103de6c1849081eb0ae413b40ed91de027446e86e7085500ce01988fb01da23f44808869013a08842dd88dd1e3a23c426890a30ad2404c2bb8809101623bc5bc88011e723c8c47683e911fe174437d800f0056344c38c86930d5e214427b83970746403475988e1029a091448780230bde0f9c060829b094a2a7451a80be806703dc47680ed11fa35bc4048d9b0abe16d4480886710d602740ad88dd1192378428c80330d4a03d207bc0ed11fa157c2da890101ee23bc26c84e881ef134407688fd0b6a240407b88f11e3a13a207bc0ed11fa35bc4048d9b0b6a157c1d682f7156204ec480886710d600dc11088dd051205344648de10a3200cc31880f583ae35bc4038dbd0b6a100c9258e3115ba17b407b80f50de21bbc33d817e85130bdc1d68dc1225a0724144918489d3027446e40ed8e6603b426840c988060322268c09d09d1074e285849b21ae43642f8409d813a144c478409d813a1ccc446409d8a1e240404e88fb111a23fc1f488ed00b223640aa84d12082377c477839707de3b0417b8e371c163af466e84e723c9027604e850f1201027644684f30a2623c404e8f4911b2101476081e10ae6172428585e51c6e0bdc31980b703a61ad46e88cc911c210e493544f391de223439984f2813b23b41f4809c8a27223439988388a1f1cc444644f3911a) (ReplayFast.packedGroup 6 0x11cc034862f067e04141b780e1147611a2070c44909ae0ccc63340698d1601a2062c2210212257c7bc839a8117003416480d101ae089406285d50116244454381be818b003416480d7044a1c547878039006a03640689059018a257c15140c58d1603141888dd90d621142045c00d0592035c11287151e1e00e401a804301b2034425485d5122208c4045868b018a051492f89fb0d620be429240c5867e0ee2045c2250e120e44084895f07720edc00a84490d621aac27b826101e901fe301860f068501a61888dd90d620cfc2284039806a00344598039020a00dc79b40398e5a00d42078a2b1166003402182c900d20d3c25d8f6906f20dd438a86b10072073c33840399e1e005401c40698e5a00d42078a2b00860b2411a82f906da0dfc1c18671094e1c543588f0f007317f42cf8ab700d100d602182c901ae12a438483bb0f5a1a4c0458313006a00e4000800d0e5a4b5c110822503c212844238939156a19c416880e1044203148f7888d034601fc44740c5857a15742de40398f5a1acc37d80d901ae2acc1e980c507b216a42d685b901c206f201ac08b0f5a010c01a833f156a0f4c0f080391e86212a01cc6fb01161eb401a833f07a600347878ab503c20b2406b85ad0b521ac435980430d1a04ec01c85450a8e15fc7f8872d25ae05dc502810f156e0f5427b888123862ccc5d8826e80731eb404586b3006a0cfc55a81e10592035c2d685a907a604ec37d80d901a23c3c96b83b702960dd4852803900c21a9c8e1888116ae2c0413e8bf680732ad42d486fb113e01a430d40358f5a022c35983bb00860b2406c84a90e12058c1a782fd05ee19c40a1834f02be00d46308c7105a6319a01ac313028e00e401a826b04da27ec0e480e100be283463d4035847242fc01a8c4082bf30ec6518c65190a0ac411341438086022c18983bb0e12050c5318a731502051c11341438ba60b2406b80430f5a022c09d868d0d620d3c0b182fd0ce2050c1e382f70df616c432284c502be117c24092d7014601ec4fd8b1680d3117c2ad80690c9d057e164808b02761bec2e98043069e0f1c2d884c50d1a1eb435881630c8a0bf4338814305ee1acc06c8ab70a8e2a1c0d084851ef61cbc2bf4143878e058c0c7912d039a0724322805f156d022e37d80430592036400f815f0026227c181814301164b5c1d9414384aa057c37d801f05920364009889f06061eb434585d30a22078c46283d90086035c88385b1098a4af40a181c71c421af4242860308c21ca426c41438592057c0f186fb07b2007c06c8013113e0c0c10082550ba6010c164815f03c61bec28880d7220e16c426292bd07b2000400f80d90026227c18187ad1e8e050c34586bd0c064b5c3e58229006e25a44d78c1904ae10ac65f42558df6057c0f183d9003e0b2406c8013113e1eb402180d716a618b4045415f8f5a1a4c02182c901ae01b40af8255043611044b9891311da09643b9893a84ab057c3d6806d0592007c338804301b2034406b827904f62834144857b04423f3c12a808a8513063c7e78255039a003450f427b831e25447bc857d1c2e09540a59107234d09e60af87ad00da0b2400f86710df6010c1919275156a09ec4a8857d04f20eca13dc7ad01b206f65068fce82bf1eb403682c9003e19c437d804301ae057c1919275037a15dc13c83b3072109e67c58201882a1cbc50f41bd843640f4082415f8592007c3d6804300da1bec0af8f0f0949057e06b821b020a11044b9408b92e60412036c6fb03c221b2021c2c901b2022c03685e50086007c0ba8e1b225e057c3d681e104ca2ad42528af082bf01b402182c9011600340a180d902ea386c2bb82e3003e44bc39692d702be05cc1d182010bca0a2c8c583b3081e09c20afc2e3003e3b4c2f680cf00560a52021c00d00da022c164815f039e3b4c24a8f2d0f5a1cb406c80d101ae18643388043037a0ddc19e820b00ce103c18a92b30a3e05ba021c67103ca034406c86191da6125437b86f90b4e3cb43d692d70bca035c1168bcb008610fc28f863d05121492021c04302e609e4928821103760dfc06f415f868a0d2c35982c901161cb4036814d0182073c33881e5006e057a13cc791024e037a0f2c49b08ba041c277415f93ea27b44f386c30b82158c33e8fd51561051e3c387bb07d901b6164808b028e19c406b800d044203642e9806d02be0794150834b23d62a520f2c5d301160b2406b800d044201b40af84c525ae1cb40a380d11da61eb42f686f908261a9c275823103ca257c224846883cb0b2406b84c501a21a9c27580d9067a0c2c0a28525086a06fc14681e504f209ec58d4231882624dc8e18bfe837f470c5fc415f820a381c07b902080db4b5c0a382c901ae0034110808b01b203440af81751c36041403682e3037e080625282011e1d06fe1d984de82bf2c7496b872d044212547e78ed30aa222cc150878312be18441cd4147828e08c400a82c901ae003411092d71102391c0e089cc828f007c1188235002a0b2406b800d0442022c06c80d109521c2439681090f5a20d4150834b1b9a1052045c00d0e5a022a0a2cca5190a0b545fe4143806e266a045c145028e2ad40a1851100260b2406880d709521c2408485e525ae022c153810d1cba387c20781bd044a06fc649815f0712037c17242a78ba60b2406b87090952)) (q (ReplayFast.packedGroup 6 0x94010807b24dd05fe17482c08193090c01040a98192164407c80c925a228dc2c6877b0a6e02a20b9cd9b155a1c347b9416b81e63c1c0c4416383c206ba0afc7310139052e27880d6813b1cb40a5809c82af195c01c414b8776052601b886e81f7223c1d0850e81eb1cb4416409d81ea03ec01b8731004a027405e8e490da626bc0a2d2d700420d848f0412780f2008207dc0f50e620c0207ac0370a2500e696b8020804b03d44eb814513b2049c0a480fb1246063401288f5007208642bd88a707d222bc4c989d30b9218a2093c941004a23d401c80fb24fe248a07dc02511ea00e4093894101f64b344e940fb82aa141c07d89cf0072009447a812712823f944e8848f0bb203d44eb8eab0fda1bb44dc92ab1f5a269a0a4c02511ea00e41fc83ff13724aac4d3412781ea275c0bd803903ae07bc39889d923b2069a07dc00d0071009607d89d30b8205144ec8127128200e4012899307be26e4361910102ae269c7a48922804b00e4006814513b200944e8867d01e6049c4a089cf06820dac82589a70fd2218488686c313ae3afc49c89b8804b03ec4e9814513b2176c09389410072003439989cf13ae1bac3618025134e051c421885d1c523afc38f839713720fbc70a82f71d7a05aa0a3cd9b03d212b2012c0fb13a6275c0a289d90dd6176c1ff89872546009207dc0391076051c07a89d7007205141f4899313b21bac0938941022a013c36180fb130e3afc38f89a713720fbc71b40fb8072085449185730b92217c79a83e5134e03ec4dc414781ea275c01c814513b227440068b85139d049e01c81270e6227620a2c7310071049e0eb8ca713ae03d6399803993aa00e44a080f5134e404c4ec8f551b7a201c907872d13ad03d607a89b9095e27542dd8039128203d44dc8f1d0ca903d64ea8039128216ec07a89d92146201c7158127227e248a093c9d50072250407a89d9024e48244eb412793aa00e44a085bb01ea2764851880703ae05140938dbd25a2492c3898146824f049c4c982f713aa00e44a085bb01ea276485188071b7a075c71b8ab507de16b472692d1028f039c27589d0828b049c4c9876922620eb40c882f713aa00e44a085bb01ea276485188071b7a075c45380710fb21e84011861f25a2492c55a89d101ce41d2093c9d50b7603d44ec90a3101620042b483e90eea275c4e986fb0ba21c643498851074625841f392d681eb00e44a089d50e5a275c90788071b7a3d5420389a680b303e40e14031a3ca382a010c0310042256c1f2872d12d5008602c890b0042255c0188edb12a61cb42134021804205cc49a81d71cf625a2018c02102e624d44b4896d00620164485802102e624d44b4896d2026255c40c88091b36201c2dd8f1d12b6075c07a89671dce254c1d682f71b7a4b44925896501ce13b42a4825e81eb00840b9893512d216ec4b68f1d12b61bec40c88071b7a404c4ab80591216075c44085d100561c642af92d1249625940738c3680b300840b9893512d206743b28f8d01de2382018d20912d50086018802112ce05540a2896501ea1ccc4b583e912a606741f290411bbe256c1cb89fb07de235a010c14512ca03d4399896b07d2254c375805900620674440883b0436052409380590062067444080f511c21ccc4b586eb07d2254c0a289651076086c0a480a3151a013c01090eb07a610140a34149828e066417d4147833a255c1db81ec828b00344b1805911c203d43998b8512d5050e0aa82b8824f003411d4119831a08542bd86c3115e43c41f783970c3900c6485857b01ea1ccc4b58119240620ec2ce8967024e24d40c68030824f03d402c8cb711c1046607a873312d6016448588e1042a32dc49a40598e66003407a8963024e04644b3896b0dd6176c16d92830d863f944b2814303b2256c02c92ab121627ec82041438ac6141c2e384ad1ac6210c3f686e123e23dcc1cb89611d4a242a093c83b023303d44b586eb042e086449a8587121503d6398896c81cb172490140e1865a140496540d7806e277a05dc0bb05321ccc00680d705920ba4148913b0291035e399817e81ab067c34d826881771ccc05d40d18da6110a062c13514e9022e25981eb0a3101b65e082bf1a1901a60c687588087066440e4039806e275201ac03713cd002e01c803500160d7c20d824105921cb409d85d30df61ea46b390a505560ab4021873f006604641ee404381aa04ac09a8081215212840b64039806a00344bc83e3059200dc9228a1f2359002e0058035245a0b22005c035001a491401a804b0072002c036889080730b242e980350482012c38a85e51ace036a01ac72d25ae01a476985a10b4e3cb401c803500860b2406c80d101ae003425d84a7046a022c50f8225036e071c8f9864d0d4605cc07a80370a7d022e04586190415022e43f85d508d101a696b8715007200d402182c901b2034406b800d1e1e022c062818d01c2049c6ba8211122201a42d48fcf072247cc0e38143003e3f7c07241438bca1acc1d68c9d07ea462c7ef80f51101049e00685d303fa1fcc78481271cba1e446f18069072203941d683f501ea05ca072c10501ca0c72084ce6b094a0eca070c18d1ea2083c7e780e11f3a28342bb81ca81c315f47f881270395031604587151e1e003401c803500860b2406c80d101ae174c25487090442175448880c5046a) (q (ReplayFast.packedGroup 6 0x5c10a81430b320224273803d089a37047a39133072e1b9442487951b6e0a0c24c84ff09e5027e022830501760e4a048c463022a4a34051892509fe02ba035c06b22760092035c06b01aa1ccc048809f002e050c12c82990e6200342ef80b10d8603342e180c90d360fbc050906f0cae008496b811b0dbd0356035809f002e034c14c809104661cc400685990b3a173427384eb1fb2150c2ab845d016e00942f9820b07de034412c80c9019b2784066892c81a32e446d38165004503262b682590162061c1f58156816324bc06689e2815f0e4c96b40a191161d8421181551249027e04f85f3013e16647ec80250b9a3f94398800d0102466c4a1894d0246449c3f888571e8a488204fc06b013e1c4c910409f89ce13ac2a181310bed024641d806b009e01ee9108131117101ae022800d059201ac41d81352276333c0d58b8f1ac101ae02282c9001a01ac89d8e8c80d701148e680250e6601ac35d89f901620c4c8e68025008a0b24006922125ae0a6403d8d1b0042099c32b80af06122ccc597865d16f901ae39991cd004a0034035922125ae0a6403d80210cae2e0406a8b7480f70a64093802480d70114164804b025604d48bc404580f6009403585cd0b661cc400685f30ada01147f2808105ce48844a6894b0246008424b869b0cae0e32022c29900d617cc048807b004a011400685cd0b3a166411b84e70aae027c10583ef0142008414792d703a202ec596916d00ee2f9c496866d1249028603d802500d615b404885c90b9a1cc4006908f0cae278c4ee818713c1027e14c807b004a01ac2b68091008a00342e48fe70b9a1cc400b80db25ae0084847865713c627744f089430806061a048c06b0b3213ac02d829100d600fc03d80250b9217342d98731001a0084050809f0cae49fc7f2853106ca2534921812280f721140354045801a01ac2e48fe70b3201147d8832f23990116012806b001a01142e685b30e6201ec7f280d10f1604a40408943129a252c09184230d861a6c44580910cae0322068c06b0b3213aa03dc00d255a0b1a035c73301fa01ac071807b22762e8c7ec407b80d603f414c80d125ae038c03d9203000244f4010822f0e6200340128de90112423c2b089e30806250a03dc21b00f5038e06892d700420b0407e829900d600342ef81070286040c0f0807b000249941ec85ab21b23f6401283cd0ade028c32b866901c6305c5c0407b9b6a01ea0a1c2152405040e07e806b020644ec20b91768207008407e8299001a0094051908f08ed03f6068922081c708bc12482470bde0972068c06b001a038c07e80d101c601ac173812f02621b2489d85f7004a150c06d853d060d038e1748291227601ac006839905d20a4400185df004a37a406d86df0e260f2c08d40db87520e1c2358471056e2dca03cc657004101ae03582370e6200346c4802501b61ccc071922105824b5c14c83cd0042195c03c8103028615442d684ea8287482c76080a3076e27ec5af4103804a0a6401080790cae04141d182850f2a212460b852e81c7040c07184eb01761c4c1d4410381c6362401282e70042195c45c838681c7036c001800d0bbe01143c982c681b716ac275406b80d60b1c399915880d700346c48de9000601ac2ef820707523624012873122f202ec7f28137082621fc23d406b9b120094001822f0bbe488496b82990042195c03c84ed0a86155c2aa806b01b600fc45d40db96fe2c2c16c8b4081a3011407140cd89fe050a057c65716e1022604f805b1175018e03180d1008e02bc04480cd0d91022603180d1015e011c06d806301a2011c04485af0b4616a42ce800d084204cc09a82e70e6a3b4c0058693040e0c642da83cf010207844a689490d8615a408183970dc2210c6cd8a51128e1ea428e85211dee0ee2081c02101be0e4440182a123024032068cdcb00c50226044822f04660b2406881028113018c0448dca820748b417440d180c602bc02380cc8113018c05780470112033617380da81130ba409a86c9256a011c03185af0b4616a42ce8dad040e0c64068810302660b9c2f7872b10061562031c08905ce018c41e800d0112033414387250c761cdc0d08735034a45620d0c13b034608bc76982650c361ea455b83390ebd03360448063001a0b2417380cd0e2618dc26787ef0b9e09fc8ac87350d6e1b3472440898d92018c044800d05922ee438987ef00421cd432b80250342092c2e5809d0e560dd440141a1818a0ba2065c6c10139031609b8466813b2ee404e82bb056502765dc80cb057e122c5794089907a018e263806301121ecc04e86c9026a1ae495a40b1855a106c23884c0813b0b9c044c063001a0224117863b052a0224364800d0c760b1404e8725008e0a3c143873706721d7c37e80b102d2226a058c225085e468c8de8c80813b0224364863b045e018c0068287156e0a52044c0471b5a0224219800b001a491404e87348113011c0318dad0016012c3448dc480c7131402384c700c603142a485110a16068c12081a1046602c402582e9004632740448488834303140d081a38a160e943af41a1826a1162062c4c5098e23142d8813b0e4a031409d87250bca043c8e18a5f0576294a0cfc19f18e60cdc619419f866a0ccc62140cd85ce079a05fc0230bde033414d80be831f00dc4fa418984860eac1ab407b8146) (ReplayFast.packedGroup 6 0x252c0eb89f310321dd440389ef1b7a39dc0f981f5136205e407c86d322ae27a201fc02d0a821cc4416894b03ae27cc40c88071b7a39dc7de89b0805b1cc4416894b13e600b410f892d1f1a03bc8cd8032805b01244d8803f0e6220b44a589f31db620644038dbd005a027c01988eb13d10126398882d1296075c73d89f2807f1cc4416894b03ae27cc2dd80250ace3aa44038dbd24621cc44f985bb004a159c75488071b7a20b44a580a1006600b60c180ef13863e3476d892c80531cc4416894b03ae0fbc0fa80ef014200ca00dc16909c100260af82451ddd000e79281488003488400d802d0002032409b8b9a800300a4269922105ce00b400d8115000201b40018137062e32d2001c485004a002415f80431aa5000601484d3244200b400d8001004a121409b812f000600fc5d484b3196100fe15f813c800700b42428137003600b42668003014d000601484d3244200b4173804900020afc6ad803f1a2204bc16c8c2a80930b9c03c4029a442006c01680c517720e4c242802508e211ac014402da4420b9c364801b06b6112c1648063004200b4024809d0496200c05d80b08093006c91082e70d920312016c6c905920104065401ba4420b9c095801b00c600b402380b4805b4884173812b00361b24916401b8bf6030424280250092006c521802d000101262fd8485004a03040248a4300022d3415a804280931214012842900860aec2c4404396ee353a00dc01b08e211ac59582bb16e5006e01f82bb19da33dc597801b181900fe5be846d1aa100b6238846b16e60ad45a5402995ee0afc5b940098002002457c802d17c1002621b846b15ed000e004819324420b9c36480030042085c09a8137090a0324269807b0052052c140402980120b9c91086c9000604d409b80c90dfe04c47608213076d00261738003004204d409b813124420b2404e824b10060dd476080428007000c910846705ce4884004803f000600842fd812b0e8a037c0148ec1076d00fe39e88031d8206643ac4029a4fa01a2004c003256a4882001c2e724421b240c98003207602b423280248007488417386c900061e1412680c88007488417386c9045e0084004812f005200fc36f8e15076e25bc01286570006000415f8d5308da2df201fd221025e0322014c009025e01240e480ff24420b9c3648021019a1214306802504ce036c14086df1c2a27ec32b8592801308bc91082e700120d2409c803f01a600a4032808f214d00261739221001218142ca81388013488417380090c721a445cd4009809208bc91082e706a6002406980b88013488400482a5173502e670f85eb005201940cc860b13f602e2069d221045e001c06a4049a4420b9c364822f00921b441288605019a034c06ac011032e05b41048f2d22b1034e70f86d100921b24117802900ca151c0cc816f01121e049588734819b04bc18380c9890a036c012408f8aae151c3648480804f023c01340bb900a0df41bd92c1088d02c636088051be102be1da82f28157143c48340a986920572028c05106ad029e040894280cb0634014405186e60d52014ce1f0cfd001641d854c8007000436482bf1aa1000600082e90d92000c0998135090a0094002802908da32ba014c00105d2000c09a8cb2800b00041748003026604d458d400380020ba40018afb026e2e9a001c0051792000412680051792134c5e180af17d601bc0028bc909a62f0c00086c917c6000c5e6802917aa09cc1ae8957230a097c2438025086e2f92014c34706922e4c5f78711109a12c45f2400586c600061638001178600140148b8d02622e9a014c2c705822f2416a8bec80030b041638000800b0ba4163817f1792001405d8bdc800b0ba4163817f17922fac330822f006600a45e683c1015200145f78799224647545c980a701d60c7c5c6810500ca484c12382ce80530ba408f8313048e02c2002c7a3045619840548bef22462e4c18f813f0c2e0bd41ac85ff221e447c1318afb171a014401480ab000902ee1698bec81630ba4163817f17922fac3df8bef0e2218ac0588bdd077e0fb43de87491aed02c61bf911f17da0b545c6400197920b345c682cb000102be19d8bd504e60082000cbdd00022e9a048c5a705fd0216237802480670a6401980850446136a042c0ed0e5a23fc048808481530c8431587110c110286203872d0362270a04fc97f1385024676d808d87d20412044c15f0e6200dc04484090e5a21ba044c0370e621cb4416808901e248ca044c0370e62231c04489af042624ac10987310e5a20b436280fb1d96096409b85750b960ce42c0872a811300dc39888c7135e022421e89ed0bd6084c49580fb02fa3a1407a40898aea10e42428481010602342ab85eb025a13ea035d0a90095013e00b800d13b6278c0548942809720ec399800d0e6202044a1894d128e252c2ed86eb1f8e01160a3885c802f005c14c9221002e0a64022806b007a1c4c09784ea807b04cc1644017807a009422a811500d60114006804f0592005c025923b0285013e2bc8455230e0752025c11500d6013c0258233007a00942bc8455090201048bb88ba809700f4012857908aa0454022800d09023bc431b804b25ad00f62318115007a067403580a3013e4b5a01ec56d08c60454035806f008a1cc400680910af6027c96b875b00420b2432b823301a6)))) (q (q (ReplayFast.packedGroup 6 0x92036c05f00ba24f44a4887710f6241c0a780698e5a253202fc73300bb000410d8033005201740068017021e470c5278731082a2ffc87b893d135204844d5405d800200cc02e80ef00be018648a8f8d135d017e000805d03ae00a40ee845b0041017601980290b8e24f44a489070a462cfc728909710121a4c298814d004a1f74720857522f6250c2948501084212f202cc3e91329014e0ce900104b1010e34980431c8227b2028c033237e34ea026c571035240047a5814d24d227b2020c4a90132010443e85c10ac644044cd83b10086146c28b814d08423a8a021c6930d3600a42e98fe2808315f446385e30a16173c836843302d215044cd82ed13821fdc8bf8160807b00bc13a402d87de00bc2f3801304b60ff44d9401595d20122009c10500261cd400a802d226615a40f788190eea202c40a88010ba2360c34986e1008e17d2016c1ef02ce087440c88071b7a3d7c4d981db134500560098735020a0054017877513e22ba400fd221006500560098735005e041400f856903de174401580150df6344c6c18cad022e13dc34986691032202c01684e100420e8c00091c31d9a451a016c02f029a232406082c925ae448a00cc6c300b100560098735005615dc2e88105003e149c00a8693256235ac38c84910b7e18ec1c7401580261cd401781050ad20f7c4e28851074600e2009c72d011a00b2002c041000a004c31d8fe71bd24304735809907c1004e00280410026368c31b8f75218237c423f847d0e2a0254735801f0132008401980870e66005400c81cd2242042403f853d2226038463e40198a16154c20f818b09a20b2200ac0951cd6007c04c80210a16021c0da81c5220e08847bb810500860b2420583a30b62263470883c504e2209c1998cbf05ae338a009c50d000a004c00a81b903660d5a00ac0050082004c7358445013200846f886070c0604ec1ea872d0dae444c1d68f1100a1004e00f80050082004c00a8095010e413c01182c90a22006438c90c10132181c52080cf047a07046dc40199e5a166c2d086fb05fd00560028fa50ba2208400a8d6a80270004017801325ae3362009c0410032001400981750382174400ac0f70459004e0178041003200146b58df10c0e04146268c55061e0c341b686fb0c250016020802f000a00540098df10c0e18dc0b8804d007a2eec149849c807b05c401e86c709750136000904f05920134112819f0209013679685df0b9a19dc6c180908027000402380210ba2142c00a8005005e2eec05182771de648443cb801300ba017c3a782c920fe1aa41dc8a55096a045c76e80ae808f00bc96b4015800a0104017813b002a111c7ba8fa5195a3cb428585d10df6011c170928d0fea0bfc16440478082111c30291b701460aa401e401582760014020847f08fa00542cb85d121821ac40238293076e014c1aa90bb0002026a00ac005008200546f8804d00c20a4c1db40618082001423f847d002a37c402686b10e32169c09d83ab00a60d5400090bb1de5014e1b98370809b1ac4023c05306a1005623e847f0276001428587970f521acc37d86f7002a06048738bcb0b7e3b7436a83850c9d00563d487970a1611fc09d82930002010400a8061076e1b542df4015802a0a4c77940059bd23f9c2ba80410c7643040d1822f0522093c12987191e5a360c933813b01521bd42df8001177645dc03086d513f6001439981ba800b08bc0028859043a104464d404383f601ea017c02f0002011c02192ad24a6018c05984c8808701b41d488250e26011c000806d005e1c643f7863900861c9402686b31be1010e174806f052201e40348025057e010a023c00100da02141c98713000200bc6d692ad008e1322042c00b255a2baa03dc1fd03fe13ea037c4b91aa501b6037800d00de01b40128001006613e4281802f00c636044f3406f80da0094000803300de01b40128001006613e427f801713b501b6000806d00c605dc2668485093e204a036c73300020ba49568033005e45b407085e1152643141128a1d173620943ae402f800217442e9806d1fce00bc2e6803300de009403cc2e905221212037c50309fe277a036c5d300024ab4164871703cd00be03680c1072600bc148800105d100be2e885d300da03041c98fe7005e0afc6a78485010a354a036c5d300024ab41c9800105d2174c95685d11fce0a44034cbe115f22f94242808480cb48fc20a401b8a9215542a18191075a006c12f923f1a810126000803280530004019802d13e600a400689e1002e27a427a80c7234227dc024842100ca363a024c02913ee00b44f9801713d200344f0803300d201b427a8a9b029a3ae4024876c80db00b44f98029001a278400b89e9091e00cc27a89f70d8601e2034c03300d200b44f98029001a278400b89e909ea123c8d089f70d8627bc283806d125a38bc0aa810500de01e62c88fc880df3ae43b687711ac6393c374854b0352058c4d8406d8286167419883ef222101a601689f3005200344f080c7002e27a44fb894b03ae07c4682847508321db43ed87ed029a01bc4f79289250a3b9c2838563125a10848ad81050af60f6c24189b1089a03a2032c7db00931f8c8b4403f804205341c0402d9e7600a639889f3105a16ec4a581d7005a00942b38ea9100e36f473b89b1005200fa016c03f07de00b44ce8731105a) (ReplayFast.packedGroup 6 0x134886885d07d617640a383e9020a00342bc800301ce03e401a8199042e189201ac5790bbe048c4a38879251e3dbc1f2893f004f0bdc013819b032a04442d580be804f3b2417b850b1dba142408b889f1c6e020c26183892249006600192ab07ca2712006c0050e661cc42bc802909aa000c01980f309ea2e140068a5b07ca27147608121129900364698003021e45ac1f283eb138a101471b879f0536001c02d8f84800b003400280330e6600a439889e30cfa443442e8d9b00322774966804e8033003439887330052000c7558925009e318c23b400580a6003439889e3000a009469f87e910c24432002c005001a000c00c8e1506d10066002800d0e62278c0018215124a443402c885d1b363aac12c83e51ede18cc4dd4005801a1cc44f1867d009d000e0028731008a000c26a8005003200cc00687330052009c4d48b851365009e0228005004e40fc10a818d0006135400c8033001a00d44f1804d0996083443080210fd234fc01280991b3e20ec3854035800a0034022857b004e085439991a10006135400c903f20f6063401980c7006a03944f88041007a1f92020c4f50e6600a407985df239e113451f855b0d3646345f4403d89ea031c3ee8d8f08421e3201ac04d008e3a1c2654027808a000c26a8005003200cc006810f004e011400184d5000a006408784150066003401a83fd007a278c33e804d080100f60798d24806b011400184d5000a006401981d701e600344d489b30b8a123c33e804d10e6492a013c41501e624f44a190f71a4900662bd82190e621ccc2fb927f0052166c2ce83e9020a01ac10c857b031a2a7c324880f15220a7c0684005800a00dc00184d5000200cc8e18221021e224a002c00500f6000c02288c71292009c4fa83ff0032217c43088010f3a00d401082df00663a0c012896f07663a9201ac027008a00144a4818d118e01ec01a80330426024c7be880f01fe192c4f69101020a189c47481de806b000c002807b004e27d41ff801910c21fa44a4804506d634fc06b80250132121403192d6804f00f4396800512920224019802123a6011403d802701ae031c00184d501c2057c2be85e5005200d44f6850b231621bc69d907b178100d68e083e5109227043ab8050804f231c362815f0e5a0b74021802913da171c880810508b600841cf8e991fea0f94210814d13823ca438080bd081239243099216800b001402440198cfa162a002c00301f207bc26a81150442043c0028893135d001600180f903de045411084d5021e293c00c81d7008a0ff44c185850eee27d46cd872d0052077402a81210042009402089de8007009c012805f000600144f38035135627ac8098944800b3fc4022857d0e6a364c0028e0e8007017c0228027004a15f42f1806108aa04046d78eef152616642d28021231601b403d8257073e01d404480d70066461c39680c7177e44d4001407580f625242b488190e5a01d44058029020a20048e0876f1a2a251a03dc88f127901b60228eef094636bc2be81ef11d64582030c05f13ce00d44d58e7d1289017e3988027004a1ccc0148017135601142be89eb07fe017c4a2818d042a20ec45789e480bf01340228e2524fe00ca013c05f004e018400b89ea80c31cc4013c56d00be01b42318061004e25244d781d703ba008401ec72d08b600a2013c05f00da118c03080450bae16ec754803d1016225c49e80010066088428180ef0a0a402c08589a302f214d429c853b07de1c0405e8f53003a004c2a287d70cae00840138662807b16ec02f846300c23aa4403880b1b7a20047aa8e83004200f496b407987ca24fa03ac63f0e5a00a2036c46300c227d44d9894d0ace39e2030c15f031d017e02f806100da223c0008075028a00ca03ac02f107d01be1ef810480db01b449e894907fe159c037802f10823a0c01c406f927a25244c4802880db1c6c20a806d135e15b403789df00920614365840301de36cc0fc406f880612a400080330442031c0778bff07162e82036c1d70b76206c024406193ce00d44d5856711e6251202fc045001a005c4ed88b700be00cc739873313ca49fc01481191289017e38d800d002e276c27f80c7022a0114231805f042a40fc83d80e513ca407c442405f801a005c4ed80c7022a26ac1ff91c3128a075c6df405d818e05aa026c6eb00a5011e27a9168808b0174398805d002e00340268045008e00cc02f89b3125e278c18d89eb018e03cc247803900ea1d443aa87e31c9e137429681ac808f022439989b3125e011c014405f805e0fac014405d808a01340c78089006e1cb411280f110dd011602e8033008a00a40179220808b0134022805d0066223c287812500420b84384883e80bb011402f8045009a143c4478029005e15c46698038808b0114029c73300510116022801713560ffc4938ff310be200472780531ae243240d44047a59a3f4c12c40458bb6013433e8045122a143c36583ff001a1c8c492885d06d600cc39992cd005209643758146808b176c0268037008e26bc00689a90e6600a43758b8500664b3412c80452219011e33e86cb07fe1c8c42f8e55073a008402e8047005101761ff867d0d961c8c42f805d24ba017e38d87090e69017633e825907420502026c05d00be01b43b2803301de01843b2803301de06147aa91470ef224ac727804d2086)) (q (ReplayFast.packedGroup 6 0xcc00988191bde2ba4403892f1b7a060c203891a80270024001801313ea1cb401484072465004e004892b02f61d9401980ef1f2a1de472785e900421dfc43287771b3605444cd85710006100c76791b51f6a27040148583005e40c408e825880230044002800913ce249c3b28def0065004600180050012279c0088029241227ac00b83f70025005e004800513ce0044014920913d6000c747892707ca004e0098edb13790046002800913ce1cb400a89ea801300d439980170011002e6a08065192500260058009000e00140018945137a0044493819104323b6c41d89eb13ca100c0184011800a00a4008873113d5004600380051b922512005c029000a005c0084009802e00cc0148007000a25144de91c3021e075c00489e507d2265c005892704363e540bd856500ae3002005c007000a25140eb800b000500260198007000a25140eb802900060024493800b00230fa44cb400b9db6329c4f54009800e06740fb4007800a000c0048011001622dc01b89bd25563b047a484050cd60bdc71b816312721c0c4938eaf0f3e02dc8f2829d0052001c705839511320e5c1d586d51bb6008427b89e509563dbc0124037801200d61f28052806315ec39988af005100760ec83e5251200a406080728023002400b8005132e00241f48052801f0fa4014400b802e002601b8003000a279c0048011005e073c002803713ce000c0cc818f0bb6000401986c3001e24e44e081d90de63afc42e885f1b361f4c005801d211639ac4f685070b821fe42468fb1004a00c44ef8fbb23e220cc01f4031805e079433887ee803b089401a820901ae16742d78f2d1b162c7473a87a91939002e0c780110d8600dc001800513ce0004007893913823afc42e8d9b0f6a2de442f86f303b214fc01985db005e073c005892b044a00744ef8eb9083a05344f686b31bee0624012916f00410076083802f0066179424d85d31fe22c743f780251fba03643388077089e144417c82051625002e01b89391382076401781cf075a422c73580310cde27b401282470fb21e6c1758693078647c414b800b01ad003e0c786c3005e073c01b810500de270470a8ec1080a078437d801d2092089408383030046003c4f69105007100d601b892b044a107410489ed0d663cb2018d08b0a5619ba008c005006e279c00180090e69001600184d5000a000401980f3006a00c400883ef0076043c92d8203033200dc0c784050cfa270437987210d2a217442f886101ae366c40087e9253a009439a85d30e320bbc34989ed0ac63dcc42885c10a3624ac1cb8c7e807700441f78031006a000401980f3000a000c01d8037039e063c202867d13821bcc390869510ba217c43080d71b3620043f483e3253a0094617886f07ca174c38c82ef0b7a1a4c4f688290d86158c36e85c10f8e146c28b862302b210b201dc01107de000400282210085004601a800100660014008803b044200f201dc011006a000401980f3000a000c01b818f1d8219f429f8c22802300c400084d5021e00ec0fe80110f3e0f6402040118076000426a810f03fa00141128035031e19f401b925b22d600c40198003000e0044361804102c60f5c1ec810507ce0fa414e8029008a3aec3d689ed02ea277c06e8b94808b0fa4014807f0abe27b40ba8dbb10a6056c1948c4a8083001401a800109aa043c0c7803b03fa089433e8037000606642f2925b006200cc4e0853f0de6233c56d8695004a21bc1ef80d70afa3b4c08282651dba186a01dc005006a000426a810f031e19f401b8003033200cc0798c8d1c2a1ebc2d689c10a7e043437987210d2a217443080d71b361fa494e802523f63f3c4f684211fd224ac8f583ad22a900c62d780350002001426a80030076089411080370082491c022853f0df600c427240458b5e0014000803b044208940209247006a063c33e81cf006e000c0c885ab0dd216842d3859b006603cc84d869510c2035c3f4929d004a15f476e80450a1210d426440458b56166c8e3897910de002c16384ce8083001401a8001007608840c7867d006e089401980f309aa000c6458405138221bc1ef8715020a30c41d68c1d0db630b201dc5af0b561ba42cd8035000200cc079800509aa000c02083ef008a043c8b5925b006e063c33e909b0d2a217443080d71b361fa494e8025099e47ec24a9069007627b42108fe9125615f41de404580062b64021c035000200cc079800509aa301433e90a90b0a27d2020c035000200cc00284d500063234087803d81e6301433e889313e900d6000803301e6001426a8003006a0884087872d00520f942038893138100d600180050e5a00dc76c886e80630eb40188e36805b0f9401440279c9a00b44e2401993da27c401b9209128d003606b8942800b00143998731005212a426a800307d204140068025000200cc07980c700ba2e144ba843b13e215ec79c83ad02d217245e98f430149003600287330e6200a41f481050bbe13540018579001a00d44698019129a075c93f8081125e17cc6f6877702e60fac4f8850b251e3dbc1f289c51d92009c096848900ce115c08985ef012d00d6002873300520fa4082800d0af2123c2e285d9000619f4026910d10ba21840a387e907d600f4271844d0a661fe40eb81d90082012c01a812d0911010695592cd137d00f600287330052) (q (ReplayFast.packedGroup 5 0x3ae43298032802f0024000800d0022001c009893f129216ec01284fd22a201a2009c01500222564004800100221bec00b800d0026164400182f7077600bc38480071292002c05585231012366c5bc856b043e0c4c2dd8359128e3e3c944868107da022c3dc87a305e2325200ac0110012001c0008949001602ac29188091b361a4c3598014802f004400480070002252400580ab0a4620246cd8ed30f521a4c00acf73128d004e00180070002004401784070012252400580ab0a46202c40088091b36201c715856b0b7640c40098947074e04740104013929a3ed442883ef0d263cb477640118012000c8fc8029000e000403c400b800e000c0058edb000224fc016872d00170004003800b128e000c1d68191001225242dd8879000a25144a68013252624fc89882f7230a0044014802f0ed201c43d087d90cd2008c13084f68027002400080070016251c4a4894d00060eb40c885bb10f200144a29293127e44c417b8011005200bc3b486fb0f421f6430f855100fa16a433483fb064d004638492911f5205341f787fa8017000c1d68191000e001400089450bc200242bb8eb102d2088411f812d0016006c276400b800639ac014800700023b6c03c40018012005400089f50e5a00a491c8009002a00044fa801300063b6c91940018012100c38d80150006004c0c880110bc2075c003801f000200a41f485c71f0217744cd885d10c612341d683e51b361df44e0924b05ee039c27785430aaa152400d800b00320fac34f4001800600240088013002a231c0eb8007002e1d443b687ed000200cc11080ef21de270437d802713da3b9c852899b13be0eb41f98eb8803f231c2b68563004a0bec4f64017805e47a400f4015802a000c0098017005200ac01c8edb006e00c40a683e5252226fa018c0370056004c00180391db6064401a8031004a005c01480110012001c0008033044214140e689bf0a863e4435f8478806f00e401a80090006004c0c88007006e3ac201cc02b002e000c20380c2806f000411040358b7600c401285671d52202c40080170052004c0018397075a0ebc01086570a5e1a740824031805600440018013032215f43698e130b4a3bba015c0090e6a005e009801100061cb44698017075a267c3ba802a802f1cb401785bb002600440eb800700062064404880b1b361f4c00b80330e9a278c018899f1cd623ac4f880250db2339427e8367029a1a4c121835300420bdc32b887f21960b0a018c8191012366c39688d30026004400183131dce00ae4f8858f004f00ac01786fb1a2632b433484f6802f20644038dbd0e5a004c0778183004d004e00480030eca) (ReplayFast.packedGroup 3 0x1000e002c49d800f0002001c0018009129224fc3968ec71299000e00685d10002001c005893b10f200244a48005128a000c01380ab0a46054c40588011c9e460c7a0400d8002001c4a38001000e002c49d815b00121f144a4400b8012001c00089490b76002c10f80ab0a4615ac4048b791b360054009893f02ce00444a38fe92512108400e800d096e022c65a40118002001c00a8011000a25142f08879002e3cb40e94017800e004c0b380150006004400480011292002c055852310122de443c8005128a003400b87971bee4a8431e814d0daa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35900 : (runProg 6 (evenMask 217) (s35900,get4 s35900 0) p35900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h32 h60 h64 h78 h87 h88 h96 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have good : Claims4 f s35900 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z755,(R Z5968 u16 16),Z755,Z755⟩,⟨Z1591,(R (R Z7062 u16 16) u104 104),Z1591,Z1591⟩,(R u49 Z2505 49)⟩,⟨⟨Z172,(R (R Z4274 u32 32) u96 96),Z172,Z172⟩,⟨(R Z1012 u24 24),(R (R Z6278 u16 16) u118 118),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R Z1884 u104 104) u116 116),(R (R Z7316 u16 16) u118 118),(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,(R u49 Z2898 49)⟩,⟨⟨Z333,(R (R Z4867 u32 32) u96 96),Z333,Z333⟩,⟨Z1290,Z6733,Z1290,Z1290⟩,⟨Z2064,Z7523,Z2064,Z2064⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z528 43),(R (R Z5465 u32 32) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1398,(R Z6876 u116 116),Z1398,Z1398⟩,(R u45 Z2299 45),Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z6042,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1731,(R Z7146 u104 104),Z1731,Z1731⟩,Z2522⟩,⟨⟨Z191,(R (R Z4515 u32 32) u96 96),Z191,Z191⟩,⟨(R Z1089 u87 87),Z6372,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z7357 u16 16) u116 116),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5006,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u30 Z1314 30),Z6779,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2201,(R (R Z7623 u116 116) u118 118),Z2201,Z2201⟩,(R Z3235 u64 64)⟩,⟨⟨Z573,Z5617,Z573,Z573⟩,⟨(R u60 Z1423 60),(R Z6924 u16 16),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2320 109),Z3555⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R Z6080 u104 104),Z908,Z908⟩,⟨Z1775,(R (R Z7184 u16 16) u118 118),Z1775,Z1775⟩,(R u49 Z2576 49)⟩,⟨⟨Z247,(R (R Z4567 u32 32) u96 96),Z247,Z247⟩,⟨(R u88 Z1122 88),Z6506,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1968,Z7403,Z1968,Z1968⟩,Z2999⟩,⟨⟨(R u1 Z420 1),(R (R Z5268 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,(R Z6801 u116 116),Z1341,Z1341⟩,⟨(R u107 Z2227 107),(R Z7761 u116 116),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3322⟩,⟨⟨Z605,(R (R Z5712 u32 32) u96 96),Z605,Z605⟩,⟨(R u30 Z1471 30),(R Z6953 u104 104),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 (R u14 Z2336 14) 45),Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,(R Z6160 u119 119),Z982,Z982⟩,⟨Z1833,(R Z7294 u16 16),Z1833,Z1833⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z297 u78 78),(R (R Z4789 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1239 88),(R Z6638 u118 118),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2021,(R Z7449 u118 118),Z2021,Z2021⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z489,(R (R Z5373 u32 32) u96 96),Z489,Z489⟩,⟨Z1365,(R Z6844 u118 118),Z1365,Z1365⟩,(R u43 Z2244 43),Z3428⟩,⟨⟨(R u109 Z660 109),(R (R Z5766 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1526 30),(R Z7016 u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z772,Z5990,Z772,Z772⟩,⟨Z1614,Z7069,Z1614,Z1614⟩,(R u113 Z2509 113)⟩,⟨⟨Z177,(R (R Z4331 u32 32) u96 96),Z177,Z177⟩,⟨Z1018,Z6298,Z1018,Z1018⟩,⟨(R (R Z1888 u104 104) u116 116),(R Z7325 u16 16),(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z347 u87 87),Z4941,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1301,(R Z6742 u104 104),Z1301,Z1301⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7541 u116 116),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3158⟩,⟨⟨Z533,(R (R Z5471 u32 32) u96 96),Z533,Z533⟩,⟨Z1404,Z6887,Z1404,Z1404⟩,(R u45 Z2307 45),Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6050,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1746,(R Z7161 u104 104),Z1746,Z1746⟩,(R u49 Z2526 49)⟩,⟨⟨(R u1 Z200 1),(R (R Z4555 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1094 u87 87),(R Z6392 u119 119),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1943,(R (R Z7373 u16 16) u118 118),Z1943,Z1943⟩,Z2978⟩,⟨⟨Z381,(R (R Z5015 u32 32) u96 96),Z381,Z381⟩,⟨(R u30 Z1318 30),Z6785,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2205,Z7695,Z2205,Z2205⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5664 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1434 u32 32),(R (R Z6928 u16 16) u118 118),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u109 Z2324 109),Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,(R Z6092 u119 119),Z927,Z927⟩,⟨Z1781,(R Z7196 u104 104),Z1781,Z1781⟩,(R u49 Z2591 49)⟩,⟨⟨(R u14 Z265 14),(R (R Z4571 u32 32) u96 96),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R Z1146 u94 94) u118 118),Z6542,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R (R Z1990 u104 104) u118 118),(R Z7408 u119 119),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u65 Z449 65),(R (R Z5272 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1348,Z6810,Z1348,Z1348⟩,⟨(R u107 Z2232 107),(R Z7798 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3328⟩,⟨⟨Z612,Z5723,Z612,Z612⟩,⟨Z1505,(R Z6966 u116 116),Z1505,Z1505⟩,(R u109 Z2356 109),Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4010 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u87 87),Z6190,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1847,(R Z7300 u16 16),Z1847,Z1847⟩,(R (R Z2731 u118 118) u119 119)⟩,⟨⟨Z302,(R (R Z4803 u32 32) u96 96),Z302,Z302⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R Z6676 u116 116) u118 118),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨(R Z2044 u104 104),(R Z7464 u118 118),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z3105⟩,⟨⟨Z501,(R (R Z5377 u32 32) u96 96),Z501,Z501⟩,⟨Z1384,(R Z6857 u104 104),Z1384,Z1384⟩,(R u60 (R u43 Z2248 43) 60),Z3436⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R (R Z5772 u32 32) u96 96),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u30 (R u14 Z1538 14) 30),(R Z7025 u104 104),(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,(R Z2456 u64 64),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,(R Z6008 u104 104),Z776,Z776⟩,⟨(R Z1621 u96 96),Z7085,(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u113 Z2513 113)⟩,⟨⟨Z182,(R (R Z4431 u32 32) u96 96),Z182,Z182⟩,⟨(R u88 Z1027 88),Z6320,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u45 Z1898 45),(R Z7343 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2942⟩,⟨⟨(R Z351 u87 87),(R (R Z4956 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1306,(R Z6764 u16 16),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7557 u116 116) u118 118),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u107 Z548 107),(R (R Z5598 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R Z6911 u104 104),Z1410,Z1410⟩,(R u45 Z2311 45),Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6062,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z7170 u119 119),Z1756,Z1756⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z4559 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,Z6420,Z1102,Z1102⟩,⟨Z1955,(R (R Z7379 u16 16) u118 118),Z1955,Z1955⟩,Z2990⟩,⟨⟨(R u88 Z387 88),Z5023,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1322,(R Z6789 u118 118),Z1322,Z1322⟩,⟨(R u43 Z2214 43),(R Z7743 u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z592,(R (R Z5670 u32 32) u96 96),Z592,Z592⟩,⟨Z1453,Z6933,Z1453,Z1453⟩,(R u109 Z2328 109),Z3585⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z932,(R Z6108 u16 16),Z932,Z932⟩,⟨(R u43 Z1792 43),Z7238,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u60 Z2636 60)⟩,⟨⟨Z283,(R (R Z4585 u32 32) u96 96),Z283,Z283⟩,⟨(R u23 Z1162 23),(R Z6556 u118 118),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z1994 u118 118),(R Z7420 u119 119),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u14 Z466 14),(R (R Z5317 u32 32) u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1355 u94 94),(R Z6814 u118 118),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z7823 u116 116) u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3392⟩,⟨⟨Z616,(R (R Z5754 u32 32) u96 96),Z616,Z616⟩,⟨Z1510,Z6994,Z1510,Z1510⟩,(R u109 Z2361 109),Z3653⟩⟩,⟨⟨⟨Z148,(R (R Z4082 u32 32) u96 96),Z148,Z148⟩,⟨Z993,Z6226,Z993,Z993⟩,⟨Z1856,(R (R Z7304 u16 16) u119 119),Z1856,Z1856⟩,(R Z2757 u56 56)⟩,⟨⟨Z309,(R (R Z4849 u32 32) u96 96),Z309,Z309⟩,⟨Z1276,(R Z6715 u16 16),Z1276,Z1276⟩,⟨Z2050,(R (R Z7475 u104 104) u118 118),Z2050,Z2050⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z508 u78 78),Z5395,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1389,(R Z6864 u116 116),Z1389,Z1389⟩,(R u60 (R u43 Z2252 43) 60),Z3454⟩,⟨⟨(R Z746 u16 16),(R (R Z5778 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1583 23),(R Z7032 u118 118),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R (R Z2460 u16 16) u64 64),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z821,Z6034,Z821,Z821⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7132 u116 116),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2517 113)⟩,⟨⟨Z187,(R (R Z4476 u32 32) u96 96),Z187,Z187⟩,⟨Z1067,(R Z6336 u118 118),Z1067,Z1067⟩,⟨Z1913,(R Z7351 u16 16),Z1913,Z1913⟩,(R u60 Z2957 60)⟩,⟨⟨Z360,Z4994,Z360,Z360⟩,⟨Z1310,(R (R Z6773 u16 16) u104 104),Z1310,Z1310⟩,⟨Z2177,(R Z7612 u104 104),Z2177,Z2177⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R u107 Z557 107),(R (R Z5611 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1416,(R Z6918 u16 16),Z1416,Z1416⟩,(R u109 Z2315 109),Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z6074,Z904,Z904⟩,⟨Z1771,(R Z7177 u16 16),Z1771,Z1771⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4563 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1112 30),(R Z6434 u118 118),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1964,(R (R (R Z7392 u16 16) u118 118) u119 119),Z1964,Z1964⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z401 u104 104),(R (R Z5212 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1327,Z6795,Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R (R Z7755 u104 104) u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3318⟩,⟨⟨Z599,(R (R Z5708 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z6941 u116 116),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u45 Z2332 45),Z3601⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z954 23),Z6140,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1819 107),(R Z7252 u116 116),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2651 u56 56)⟩,⟨⟨Z292,(R (R Z4741 u32 32) u96 96),Z292,Z292⟩,⟨(R u23 Z1167 23),(R Z6616 u118 118),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2015,Z7442,Z2015,Z2015⟩,(R u60 Z3054 60)⟩,⟨⟨(R u14 Z477 14),Z5362,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1360,Z6837,Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R (R Z7840 u104 104) u119 119),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3399⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5760 u32 32) u96 96),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1516 u94 94),(R Z6998 u119 119),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3668⟩⟩,⟨⟨⟨Z160,(R (R Z4214 u32 32) u96 96),Z160,Z160⟩,⟨Z1003,(R Z6242 u16 16),Z1003,Z1003⟩,⟨Z1862,(R Z7310 u16 16),Z1862,Z1862⟩,(R u23 Z2802 23)⟩,⟨⟨(R u23 Z320 23),(R (R Z4861 u32 32) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1283,(R Z6725 u104 104),Z1283,Z1283⟩,⟨Z2056,(R (R Z7483 u118 118) u119 119),Z2056,Z2056⟩,(R u109 Z3139 109)⟩,⟨⟨Z512,(R (R Z5444 u32 32) u96 96),Z512,Z512⟩,⟨Z1393,(R (R Z6871 u104 104) u119 119),Z1393,Z1393⟩,(R u107 Z2273 107),Z3463⟩,⟨⟨Z750,Z5790,Z750,Z750⟩,⟨(R u23 Z1587 23),(R Z7054 u16 16),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u49 Z2491 49),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z5972,Z758,Z758⟩,⟨(R u23 Z1592 23),(R (R Z7064 u16 16) u118 118),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2506 113)⟩,⟨⟨Z174,(R (R Z4275 u32 32) u96 96),Z174,Z174⟩,⟨(R Z1014 u24 24),(R (R Z6280 u16 16) u118 118),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1885 u104 104),(R Z7321 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u49 Z2902 49)⟩,⟨⟨Z335,Z4868,Z335,Z335⟩,⟨Z1292,Z6734,Z1292,Z1292⟩,⟨Z2067,(R Z7525 u104 104),Z2067,Z2067⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z530 43),(R (R Z5466 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1399,(R Z6879 u118 118),Z1399,Z1399⟩,(R u45 Z2300 45),Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z828 u96 96),Z6044,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1742,(R Z7149 u119 119),Z1742,Z1742⟩,(R u49 Z2523 49)⟩,⟨⟨Z192,(R (R Z4516 u32 32) u96 96),Z192,Z192⟩,⟨(R Z1090 u87 87),Z6374,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z7358 u16 16) u118 118),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2965⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5012 u32 32) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1315,Z6780,Z1315,Z1315⟩,⟨Z2202,(R (R Z7627 u118 118) u119 119),Z2202,Z2202⟩,(R Z3236 u64 64)⟩,⟨⟨Z579,(R (R Z5653 u32 32) u96 96),Z579,Z579⟩,⟨(R u60 Z1428 60),(R Z6925 u16 16),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2321 109),Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R Z6084 u116 116),Z920,Z920⟩,⟨Z1777,(R Z7186 u16 16),Z1777,Z1777⟩,(R u49 Z2579 49)⟩,⟨⟨(R u14 Z258 14),(R (R Z4568 u32 32) u96 96),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u88 Z1124 88),(R Z6516 u116 116),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1969,(R Z7405 u104 104),Z1969,Z1969⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5269 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R Z6802 u118 118),Z1342,Z1342⟩,⟨(R u107 Z2228 107),(R (R Z7763 u118 118) u119 119),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3324⟩,⟨⟨Z606,(R (R Z5715 u32 32) u96 96),Z606,Z606⟩,⟨Z1492,(R Z6954 u116 116),Z1492,Z1492⟩,(R u45 Z2337 45),Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z983 u87 87),(R Z6170 u16 16),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,(R Z7296 u16 16),Z1837,Z1837⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z298 u78 78),Z4792,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6646,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2022,(R Z7450 u119 119),Z2022,Z2022⟩,(R u60 Z3076 60)⟩,⟨⟨Z495,(R (R Z5374 u32 32) u96 96),Z495,Z495⟩,⟨Z1381,(R Z6845 u119 119),Z1381,Z1381⟩,(R u60 (R u43 Z2245 43) 60),Z3432⟩,⟨⟨(R u109 Z663 109),(R (R Z5767 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 (R u14 Z1527 14) 30),(R Z7017 u116 116),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,Z6002,Z773,Z773⟩,⟨Z1617,(R Z7076 u104 104),Z1617,Z1617⟩,(R u113 Z2510 113)⟩,⟨⟨Z178,(R (R Z4332 u32 32) u96 96),Z178,Z178⟩,⟨(R u88 Z1020 88),Z6300,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1889 u104 104) u116 116),(R (R Z7327 u16 16) u116 116),(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,(R u113 Z2928 113)⟩,⟨⟨Z348,(R (R Z4942 u32 32) u96 96),Z348,Z348⟩,⟨Z1302,(R Z6743 u116 116),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7552 u104 104) u116 116),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3163⟩,⟨⟨(R u107 Z542 107),(R (R Z5472 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,(R Z6895 u104 104),Z1407,Z1407⟩,(R u45 Z2308 45),Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6052,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R (R Z7163 u116 116) u118 118),Z1749,Z1749⟩,(R u49 Z2527 49)⟩,⟨⟨(R u1 Z206 1),(R (R Z4556 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1095,Z6406,Z1095,Z1095⟩,⟨Z1946,(R (R Z7374 u16 16) u119 119),Z1946,Z1946⟩,Z2979⟩,⟨⟨(R u88 Z382 88),(R (R Z5016 u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 Z1319 30),Z6786,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2206,(R (R Z7719 u104 104) u118 118),Z2206,Z2206⟩,(R Z3263 u119 119)⟩,⟨⟨Z589,(R (R Z5665 u32 32) u96 96),Z589,Z589⟩,⟨Z1441,(R (R Z6929 u16 16) u119 119),Z1441,Z1441⟩,(R u109 Z2325 109),Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z928,Z6094,Z928,Z928⟩,⟨Z1782,(R Z7199 u119 119),Z1782,Z1782⟩,(R u113 Z2616 113)⟩,⟨⟨(R u14 Z267 14),(R (R Z4572 u32 32) u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u23 Z1159 23),(R Z6550 u116 116),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z1991 u104 104),(R Z7417 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u43 Z3018 43)⟩,⟨⟨Z455,(R (R Z5275 u32 32) u96 96),Z455,Z455⟩,⟨Z1349,Z6811,Z1349,Z1349⟩,⟨(R u107 Z2233 107),(R (R Z7803 u104 104) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3351⟩,⟨⟨Z613,Z5730,Z613,Z613⟩,⟨Z1506,(R Z6967 u118 118),Z1506,Z1506⟩,(R u109 Z2357 109),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4011 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z6194,Z989,Z989⟩,⟨Z1849,(R (R Z7301 u16 16) u104 104),Z1849,Z1849⟩,Z2742⟩,⟨⟨(R u23 Z303 23),Z4826,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1254,(R (R Z6680 u116 116) u119 119),Z1254,Z1254⟩,⟨(R (R Z2046 u104 104) u119 119),(R Z7468 u104 104),(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,(R u45 Z3108 45)⟩,⟨⟨Z505,(R (R Z5380 u32 32) u96 96),Z505,Z505⟩,⟨Z1385,(R Z6858 u116 116),Z1385,Z1385⟩,(R u43 Z2249 43),Z3437⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z5773 u32 32) u96 96),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u30 (R u14 Z1539 14) 30),(R (R Z7027 u116 116) u118 118),(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,(R Z2457 u16 16),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z6012 u116 116),Z808,Z808⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z7090 u116 116),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u113 Z2514 113)⟩,⟨⟨Z184,(R (R Z4432 u32 32) u96 96),Z184,Z184⟩,⟨(R u88 Z1032 88),(R Z6325 u104 104),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u45 Z1899 45),(R Z7345 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2946⟩,⟨⟨(R Z352 u87 87),(R (R Z4981 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1307,(R Z6766 u16 16),Z1307,Z1307⟩,⟨Z2155,(R (R Z7558 u116 116) u119 119),Z2155,Z2155⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5608 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,(R Z6912 u116 116),Z1411,Z1411⟩,(R u45 Z2312 45),Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6064,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,(R Z7173 u16 16),Z1768,Z1768⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4560 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1103 30),Z6422,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1956,(R (R (R Z7383 u16 16) u104 104) u116 116),Z1956,Z1956⟩,Z2991⟩,⟨⟨(R u88 Z391 88),Z5195,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u30 Z1324 30),(R Z6790 u119 119),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2216 43),(R Z7748 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z593,(R (R Z5671 u32 32) u96 96),Z593,Z593⟩,⟨(R (R Z1461 u96 96) u124 124),Z6936,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,Z2329,Z3586⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,Z6112,Z933,Z933⟩,⟨(R u43 Z1793 43),(R Z7242 u104 104),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u60 Z2637 60)⟩,⟨⟨Z285,(R (R Z4586 u32 32) u96 96),Z285,Z285⟩,⟨(R u23 Z1163 23),(R Z6560 u119 119),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R (R Z1995 u104 104) u118 118),Z7434,(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u14 Z471 14),(R (R Z5342 u32 32) u96 96),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1356 u94 94),(R Z6815 u119 119),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2237 107),(R (R (R Z7833 u104 104) u116 116) u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3393⟩,⟨⟨Z617,(R (R Z5755 u32 32) u96 96),Z617,Z617⟩,⟨(R Z1513 u94 94),(R Z6995 u104 104),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2363 109),Z3654⟩⟩,⟨⟨⟨Z154,(R (R Z4083 u32 32) u96 96),Z154,Z154⟩,⟨Z997,(R Z6234 u16 16),Z997,Z997⟩,⟨Z1858,(R Z7305 u16 16),Z1858,Z1858⟩,(R Z2758 u56 56)⟩,⟨⟨(R u23 Z310 23),Z4851,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1278,Z6716,Z1278,Z1278⟩,⟨Z2051,(R Z7477 u104 104),Z2051,Z2051⟩,(R u45 Z3121 45)⟩,⟨⟨Z509,Z5402,Z509,Z509⟩,⟨Z1390,(R Z6865 u118 118),Z1390,Z1390⟩,(R u107 Z2269 107),Z3458⟩,⟨⟨(R Z747 u16 16),(R (R Z5781 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,(R Z7034 u119 119),Z1584,Z1584⟩,(R u128 Z2477 128),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z6036,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7133 u118 118),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨Z188,Z4508,Z188,Z188⟩,⟨Z1076,(R Z6340 u119 119),Z1076,Z1076⟩,⟨(R u109 Z1918 109),(R Z7354 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 Z2958 60)⟩,⟨⟨Z366,(R (R Z5002 u32 32) u96 96),Z366,Z366⟩,⟨Z1311,(R (R Z6774 u16 16) u116 116),Z1311,Z1311⟩,⟨Z2178,(R (R Z7618 u104 104) u116 116),Z2178,Z2178⟩,Z3211⟩,⟨⟨(R u107 Z558 107),(R (R Z5612 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1417 60),(R Z6919 u16 16),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2316 109),Z3536⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,Z6076,Z905,Z905⟩,⟨Z1772,(R Z7178 u16 16),Z1772,Z1772⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4564 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1113 30),(R Z6436 u118 118),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1965,(R (R Z7393 u16 16) u118 118),Z1965,Z1965⟩,(R Z2995 u124 124)⟩,⟨⟨Z406,(R (R Z5237 u32 32) u96 96),Z406,Z406⟩,⟨Z1335,Z6796,Z1335,Z1335⟩,⟨(R u43 Z2224 43),(R (R Z7756 u104 104) u119 119),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3319⟩,⟨⟨Z602,(R (R Z5709 u32 32) u96 96),Z602,Z602⟩,⟨Z1466,(R Z6942 u118 118),Z1466,Z1466⟩,(R u45 (R u14 Z2333 14) 45),Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R Z6145 u104 104),Z960,Z960⟩,⟨(R u107 Z1827 107),Z7255,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2681⟩,⟨⟨(R Z294 u78 78),Z4745,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1168 23),(R Z6618 u119 119),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2017,Z7445,Z2017,Z2017⟩,(R u60 Z3067 60)⟩,⟨⟨(R u14 Z478 14),(R (R Z5363 u32 32) u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1361,Z6840,Z1361,Z1361⟩,⟨(R u107 Z2241 107),(R (R (R Z7843 u116 116) u118 118) u119 119),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3412⟩,⟨⟨(R u45 Z634 45),(R (R Z5761 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z6999,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3671⟩⟩,⟨⟨⟨Z161,(R (R Z4215 u32 32) u96 96),Z161,Z161⟩,⟨Z1004,(R Z6262 u16 16),Z1004,Z1004⟩,⟨Z1863,(R Z7313 u16 16),Z1863,Z1863⟩,(R u23 Z2805 23)⟩,⟨⟨Z328,(R (R Z4862 u32 32) u96 96),Z328,Z328⟩,⟨Z1284,(R Z6726 u116 116),Z1284,Z1284⟩,⟨Z2058,(R Z7484 u118 118),Z2058,Z2058⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z519 43),(R (R Z5454 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1394,(R Z6872 u104 104),Z1394,Z1394⟩,(R u107 Z2275 107),Z3464⟩,⟨⟨Z751,Z5794,Z751,Z751⟩,⟨Z1588,(R Z7055 u16 16),Z1588,Z1588⟩,(R u49 Z2496 49),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z764,Z5976,Z764,Z764⟩,⟨Z1610,(R (R Z7065 u16 16) u119 119),Z1610,Z1610⟩,(R u113 Z2507 113)⟩,⟨⟨Z175,(R (R Z4329 u32 32) u96 96),Z175,Z175⟩,⟨(R Z1015 u24 24),(R (R Z6284 u16 16) u119 119),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1886 u104 104) u116 116),(R Z7322 u16 16),(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,Z2916⟩,⟨⟨Z341,Z4870,Z341,Z341⟩,⟨Z1293,Z6735,Z1293,Z1293⟩,⟨(R Z2072 u56 56),(R Z7526 u116 116),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z531 43),(R (R Z5467 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1400,(R Z6881 u119 119),Z1400,Z1400⟩,(R u45 Z2301 45),Z3491⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R (R Z829 u78 78) u96 96),Z6046,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1743,(R (R Z7158 u104 104) u116 116),Z1743,Z1743⟩,(R u49 Z2524 49)⟩,⟨⟨Z193,(R (R Z4553 u32 32) u96 96),Z193,Z193⟩,⟨(R Z1091 u87 87),(R Z6384 u116 116),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1936 109),(R (R Z7359 u16 16) u119 119),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2966⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5013 u32 32) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1316,Z6782,Z1316,Z1316⟩,⟨Z2203,(R Z7691 u104 104),Z2203,Z2203⟩,Z3237⟩,⟨⟨(R Z586 u16 16),Z5661,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1429 60),(R (R Z6926 u16 16) u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2322 109),Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,(R Z6086 u118 118),Z923,Z923⟩,⟨Z1779,Z7191,Z1779,Z1779⟩,(R u49 Z2587 49)⟩,⟨⟨(R u14 Z261 14),(R (R Z4569 u32 32) u96 96),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1127,(R Z6518 u118 118),Z1127,Z1127⟩,⟨Z1976,(R Z7406 u116 116),Z1976,Z1976⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u65 Z437 65),(R (R Z5270 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z6803 u119 119),Z1343,Z1343⟩,⟨(R u107 Z2229 107),(R Z7764 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3325⟩,⟨⟨Z608,(R (R Z5716 u32 32) u96 96),Z608,Z608⟩,⟨Z1503,Z6961,Z1503,Z1503⟩,(R u45 (R u14 Z2338 14) 45),Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z984 u87 87),Z6178,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1840,(R Z7297 u16 16),Z1840,Z1840⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z299 u78 78),Z4793,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z6658 u104 104) u118 118),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2035,Z7451,Z2035,Z2035⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z499,(R (R Z5375 u32 32) u96 96),Z499,Z499⟩,⟨Z1382,Z6846,Z1382,Z1382⟩,(R u43 Z2246 43),Z3433⟩,⟨⟨(R u109 Z664 109),(R (R Z5768 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 (R u14 Z1529 14) 30),(R (R Z7022 u104 104) u116 116),(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,(R Z6005 u104 104),Z774,Z774⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7077 u116 116),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2511 113)⟩,⟨⟨Z180,(R (R Z4429 u32 32) u96 96),Z180,Z180⟩,⟨(R u88 Z1021 88),Z6308,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1890,(R (R Z7328 u16 16) u118 118),Z1890,Z1890⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z349 u87 87),Z4946,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1304,(R Z6745 u119 119),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7553 u104 104) u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u30 Z3165 30)⟩,⟨⟨(R u107 Z545 107),Z5475,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,(R Z6896 u116 116),Z1408,Z1408⟩,(R u45 Z2309 45),Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z6058,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R (R Z7164 u116 116) u119 119),Z1754,Z1754⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z4557 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1100 30),Z6410,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1949,(R (R Z7377 u16 16) u104 104),Z1949,Z1949⟩,Z2982⟩,⟨⟨Z384,(R (R Z5019 u32 32) u96 96),Z384,Z384⟩,⟨(R u30 Z1320 30),(R Z6787 u104 104),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2212 43),Z7741,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z5666 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,(R Z6930 u16 16),Z1442,Z1442⟩,(R u109 Z2326 109),Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,Z6096,Z930,Z930⟩,⟨Z1784,Z7200,Z1784,Z1784⟩,(R u113 Z2617 113)⟩,⟨⟨Z276,(R (R Z4582 u32 32) u96 96),Z276,Z276⟩,⟨(R u23 Z1160 23),(R Z6552 u116 116),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z1992 u104 104) u118 118),(R Z7418 u116 116),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,(R u107 Z3037 107)⟩,⟨⟨Z459,(R (R Z5276 u32 32) u96 96),Z459,Z459⟩,⟨Z1353,(R Z6812 u104 104),Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R (R Z7818 u104 104) u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3357⟩,⟨⟨Z614,Z5741,Z614,Z614⟩,⟨Z1507,(R Z6987 u116 116),Z1507,Z1507⟩,(R u109 Z2358 109),Z3641⟩⟩,⟨⟨⟨Z139,(R (R Z4012 u32 32) u96 96),Z139,Z139⟩,⟨Z991,Z6206,Z991,Z991⟩,⟨Z1850,(R (R Z7302 u16 16) u116 116),Z1850,Z1850⟩,Z2754⟩,⟨⟨(R u23 Z306 23),(R (R Z4828 u32 32) u96 96),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1255,(R (R Z6690 u118 118) u119 119),Z1255,Z1255⟩,⟨(R (R Z2047 u104 104) u119 119),(R Z7469 u116 116),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z506 u78 78),(R (R Z5381 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1387,(R Z6860 u119 119),Z1387,Z1387⟩,(R u60 (R u43 Z2250 43) 60),Z3451⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5774 u32 32) u96 96),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R u30 Z1541 30) u32 32),(R (R Z7028 u116 116) u119 119),(R (R u30 Z1541 30) u32 32),(R (R u30 Z1541 30) u32 32)⟩,(R (R Z2458 u16 16) u64 64),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R Z6014 u118 118),Z810,Z810⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z7102 u116 116),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u113 Z2515 113)⟩,⟨⟨Z185,(R (R Z4473 u32 32) u96 96),Z185,Z185⟩,⟨(R Z1039 u116 116),(R Z6332 u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u45 Z1904 45),(R (R Z7347 u16 16) u104 104),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u60 Z2947 60)⟩,⟨⟨Z353,(R (R Z4992 u32 32) u96 96),Z353,Z353⟩,⟨(R u30 Z1308 30),(R Z6768 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2175,(R Z7592 u116 116),Z2175,Z2175⟩,(R u128 Z3185 128)⟩,⟨⟨(R u107 Z554 107),(R (R Z5609 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,(R Z6914 u119 119),Z1412,Z1412⟩,(R u109 Z2313 109),Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6070,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,(R Z7174 u16 16),Z1769,Z1769⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z231 65),(R (R Z4561 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1104 30),(R Z6426 u104 104),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1959,(R (R (R Z7384 u16 16) u104 104) u118 118),Z1959,Z1959⟩,Z2992⟩,⟨⟨(R u88 Z393 88),(R (R Z5198 u32 32) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u30 Z1325 30),Z6791,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2218 43),(R Z7749 u116 116),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,⟨⟨Z596,Z5678,Z596,Z596⟩,⟨(R (R Z1462 u96 96) u124 124),Z6938,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u45 Z2330 45),Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,Z6116,Z934,Z934⟩,⟨(R u107 Z1815 107),Z7246,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 Z2643 60)⟩,⟨⟨Z286,(R (R Z4587 u32 32) u96 96),Z286,Z286⟩,⟨(R u23 Z1164 23),Z6562,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1996,(R Z7438 u104 104),Z1996,Z1996⟩,(R u107 Z3045 107)⟩,⟨⟨(R u14 Z472 14),Z5352,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1358 u94 94),(R Z6833 u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2238 107),(R (R (R Z7834 u104 104) u116 116) u119 119),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3394⟩,⟨⟨Z618,(R (R Z5756 u32 32) u96 96),Z618,Z618⟩,⟨(R Z1514 u94 94),(R Z6996 u116 116),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R Z2381 u78 78),Z3656⟩⟩,⟨⟨⟨Z158,(R (R Z4084 u32 32) u96 96),Z158,Z158⟩,⟨Z998,(R Z6236 u16 16),Z998,Z998⟩,⟨Z1859,(R Z7307 u16 16),Z1859,Z1859⟩,Z2759⟩,⟨⟨(R u23 Z314 23),(R (R Z4859 u32 32) u96 96),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1279,Z6721,Z1279,Z1279⟩,⟨Z2053,(R (R Z7479 u116 116) u118 118),Z2053,Z2053⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z5433 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1391,(R (R Z6869 u104 104) u116 116),Z1391,Z1391⟩,(R u107 Z2270 107),Z3460⟩,⟨⟨(R Z748 u16 16),(R (R Z5782 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,(R Z7050 u119 119),Z1585,Z1585⟩,(R u128 Z2480 128),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z825 u78 78),(R Z6038 u16 16),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7134 u119 119),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2519 113)⟩,⟨⟨Z189,(R (R Z4513 u32 32) u96 96),Z189,Z189⟩,⟨Z1077,Z6350,Z1077,Z1077⟩,⟨(R u109 Z1924 109),(R Z7355 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5003,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u30 Z1312 30),(R (R Z6775 u16 16) u118 118),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2195,(R (R Z7619 u104 104) u118 118),Z2195,Z2195⟩,(R Z3232 u64 64)⟩,⟨⟨Z565,(R (R Z5615 u32 32) u96 96),Z565,Z565⟩,⟨Z1421,(R Z6921 u16 16),Z1421,Z1421⟩,(R u109 Z2317 109),Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R Z6077 u104 104),Z906,Z906⟩,⟨Z1773,(R Z7180 u16 16),Z1773,Z1773⟩,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨(R u65 Z239 65),(R (R Z4565 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,(R Z6438 u119 119),Z1114,Z1114⟩,⟨Z1966,Z7398,Z1966,Z1966⟩,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5248 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,Z6798,Z1336,Z1336⟩,⟨(R u43 Z2225 43),(R Z7757 u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3320⟩,⟨⟨Z603,(R (R Z5710 u32 32) u96 96),Z603,Z603⟩,⟨(R u30 Z1467 30),Z6944,(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u45 Z2334 45),Z3604⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R Z6154 u118 118),Z970,Z970⟩,⟨(R u107 Z1828 107),(R (R Z7279 u104 104) u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z295 u78 78),(R (R Z4774 u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u23 Z1169 23) u24 24),(R Z6620 u119 119),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z2018,(R Z7447 u104 104),Z2018,Z2018⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z483,Z5371,Z483,Z483⟩,⟨Z1362,(R Z6842 u104 104),Z1362,Z1362⟩,⟨Z2242,(R (R Z7844 u116 116) u118 118),Z2242,Z2242⟩,Z3417⟩,⟨⟨(R u109 Z657 109),(R (R Z5762 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R Z7011 u116 116),Z1518,Z1518⟩,(R u45 (R u43 Z2395 43) 45),Z3672⟩⟩,⟨⟨⟨Z164,(R (R Z4216 u32 32) u96 96),Z164,Z164⟩,⟨Z1005,(R Z6264 u16 16),Z1005,Z1005⟩,⟨Z1867,(R (R Z7314 u16 16) u104 104),Z1867,Z1867⟩,(R u23 Z2807 23)⟩,⟨⟨Z330,(R (R Z4863 u32 32) u96 96),Z330,Z330⟩,⟨Z1286,Z6729,Z1286,Z1286⟩,⟨Z2060,(R Z7496 u116 116),Z2060,Z2060⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z522 43),Z5456,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1395,(R (R Z6874 u116 116) u118 118),Z1395,Z1395⟩,(R u107 Z2277 107),Z3465⟩,⟨⟨Z752,Z5954,Z752,Z752⟩,⟨(R u23 Z1589 23),(R Z7058 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2499 49),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,Z5978,Z767,Z767⟩,⟨Z1611,Z7068,Z1611,Z1611⟩,(R u113 Z2508 113)⟩,⟨⟨Z176,(R (R Z4330 u32 32) u96 96),Z176,Z176⟩,⟨(R u88 Z1016 88),Z6296,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1887 u116 116),(R Z7324 u16 16),(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u113 Z2921 113)⟩,⟨⟨Z344,(R (R Z4927 u32 32) u96 96),Z344,Z344⟩,⟨Z1299,Z6740,Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7527 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3153⟩,⟨⟨(R u43 Z532 43),(R (R Z5468 u32 32) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1403,(R Z6885 u16 16),Z1403,Z1403⟩,(R u45 Z2306 45),Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6048,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,(R (R Z7159 u104 104) u118 118),Z1745,Z1745⟩,(R u49 Z2525 49)⟩,⟨⟨Z194,(R (R Z4554 u32 32) u96 96),Z194,Z194⟩,⟨Z1093,(R Z6386 u118 118),Z1093,Z1093⟩,⟨Z1939,(R Z7360 u16 16),Z1939,Z1939⟩,Z2971⟩,⟨⟨Z380,(R (R Z5014 u32 32) u96 96),Z380,Z380⟩,⟨Z1317,Z6783,Z1317,Z1317⟩,⟨Z2204,(R Z7694 u119 119),Z2204,Z2204⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z5663 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z6927 u16 16) u116 116),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2323 109),Z3561⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z6088 u118 118),Z926,Z926⟩,⟨Z1780,Z7192,Z1780,Z1780⟩,(R u49 Z2588 49)⟩,⟨⟨(R u14 Z262 14),(R (R Z4570 u32 32) u96 96),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u88 Z1133 88),Z6540,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1987,(R Z7407 u118 118),Z1987,Z1987⟩,(R u43 Z3011 43)⟩,⟨⟨(R u65 Z440 65),(R (R Z5271 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z6808,Z1347,Z1347⟩,⟨(R u107 Z2230 107),(R Z7797 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3326⟩,⟨⟨Z610,Z5717,Z610,Z610⟩,⟨Z1504,(R Z6965 u104 104),Z1504,Z1504⟩,(R u45 (R u14 Z2339 14) 45),Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4009 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u87 87),Z6182,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1841,(R Z7299 u16 16),Z1841,Z1841⟩,(R u113 Z2726 113)⟩,⟨⟨Z300,Z4802,Z300,Z300⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z6674 u116 116) u118 118),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R (R Z2043 u104 104) u119 119),(R Z7463 u116 116),(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z500,(R (R Z5376 u32 32) u96 96),Z500,Z500⟩,⟨Z1383,Z6856,Z1383,Z1383⟩,(R u43 Z2247 43),Z3434⟩,⟨⟨(R u14 Z676 14),(R (R Z5769 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u30 (R u14 Z1536 14) 30),(R (R Z7023 u104 104) u118 118),(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,Z2435,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z6006 u104 104),Z775,Z775⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z7078 u118 118),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(R u113 Z2512 113)⟩,⟨⟨Z181,(R (R Z4430 u32 32) u96 96),Z181,Z181⟩,⟨(R u88 Z1026 88),Z6312,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u45 Z1892 45),(R Z7330 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z350 u87 87),Z4950,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1305,(R Z6758 u104 104),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7555 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u30 Z3167 30)⟩,⟨⟨(R u107 Z547 107),(R (R Z5588 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,(R Z6901 u16 16),Z1409,Z1409⟩,(R u45 Z2310 45),Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6060,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R Z7167 u118 118) u119 119),Z1755,Z1755⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z225 65),(R (R Z4558 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1101,Z6418,Z1101,Z1101⟩,⟨Z1950,(R (R Z7378 u16 16) u116 116),Z1950,Z1950⟩,Z2989⟩,⟨⟨(R u88 Z385 88),(R (R Z5020 u32 32) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1321,(R Z6788 u116 116),Z1321,Z1321⟩,⟨(R u43 Z2213 43),(R Z7742 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z5667 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1447,Z6932,Z1447,Z1447⟩,(R u109 Z2327 109),Z3582⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z931,(R Z6105 u16 16),Z931,Z931⟩,⟨(R u43 Z1789 43),Z7205,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2626 u116 116) u119 119)⟩,⟨⟨Z277,(R (R Z4584 u32 32) u96 96),Z277,Z277⟩,⟨(R u23 Z1161 23),(R Z6554 u118 118),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R Z1993 u104 104) u118 118),(R Z7419 u118 118),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u14 Z460 14),Z5296,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1354 u94 94),(R Z6813 u116 116),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2235 107),(R (R Z7819 u104 104) u118 118),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3359⟩,⟨⟨Z615,(R (R Z5753 u32 32) u96 96),Z615,Z615⟩,⟨Z1509,Z6993,Z1509,Z1509⟩,(R u109 Z2360 109),Z3652⟩⟩,⟨⟨⟨Z141,(R (R Z4081 u32 32) u96 96),Z141,Z141⟩,⟨Z992,(R Z6218 u118 118),Z992,Z992⟩,⟨Z1853,(R (R Z7303 u16 16) u118 118),Z1853,Z1853⟩,(R Z2756 u56 56)⟩,⟨⟨(R u23 Z308 23),(R (R Z4839 u32 32) u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1275,(R Z6694 u118 118),Z1275,Z1275⟩,⟨(R Z2048 u119 119),(R (R Z7474 u104 104) u116 116),(R Z2048 u119 119),(R Z2048 u119 119)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z507 u78 78),Z5384,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1388,(R Z6863 u104 104),Z1388,Z1388⟩,(R u43 Z2251 43),Z3452⟩,⟨⟨Z724,(R (R Z5777 u32 32) u96 96),Z724,Z724⟩,⟨Z1572,(R Z7029 u116 116),Z1572,Z1572⟩,(R (R Z2459 u16 16) u64 64),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,Z6032,Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7103 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2516 113)⟩,⟨⟨Z186,(R (R Z4474 u32 32) u96 96),Z186,Z186⟩,⟨Z1042,(R Z6334 u118 118),Z1042,Z1042⟩,⟨(R u45 Z1905 45),(R (R Z7349 u16 16) u118 118),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u60 Z2949 60)⟩,⟨⟨Z354,Z4993,Z354,Z354⟩,⟨Z1309,(R Z6769 u16 16),Z1309,Z1309⟩,⟨Z2176,(R Z7593 u118 118),Z2176,Z2176⟩,(R u128 Z3196 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5610 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,(R Z6917 u16 16),Z1413,Z1413⟩,(R u109 Z2314 109),Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z6072,Z883,Z883⟩,⟨Z1770,(R Z7175 u16 16),Z1770,Z1770⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4562 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1105,(R Z6430 u116 116),Z1105,Z1105⟩,⟨Z1962,(R (R (R Z7388 u16 16) u116 116) u118 118),Z1962,Z1962⟩,(R Z2993 u124 124)⟩,⟨⟨(R u88 Z396 88),Z5207,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u30 Z1326 30),Z6793,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2222 43),(R (R Z7754 u104 104) u116 116),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3317⟩,⟨⟨Z597,Z5685,Z597,Z597⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z6940 u104 104),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u45 Z2331 45),Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z941 23),Z6118,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1818 107),(R Z7251 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 Z2648 60)⟩,⟨⟨Z289,(R (R Z4588 u32 32) u96 96),Z289,Z289⟩,⟨(R u23 Z1166 23),(R Z6612 u116 116),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2006,(R Z7441 u119 119),Z2006,Z2006⟩,(R Z3047 u124 124)⟩,⟨⟨Z475,(R (R Z5353 u32 32) u96 96),Z475,Z475⟩,⟨(R Z1359 u94 94),(R Z6834 u116 116),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z7838 u104 104) u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3395⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5759 u32 32) u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1515 u94 94),(R Z6997 u118 118),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3660⟩⟩,⟨⟨⟨Z159,(R (R Z4213 u32 32) u96 96),Z159,Z159⟩,⟨Z999,(R Z6240 u16 16),Z999,Z999⟩,⟨Z1861,(R Z7309 u16 16),Z1861,Z1861⟩,(R Z2760 u56 56)⟩,⟨⟨(R u23 Z317 23),(R (R Z4860 u32 32) u96 96),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1281,Z6724,Z1281,Z1281⟩,⟨Z2054,(R (R Z7480 u116 116) u119 119),Z2054,Z2054⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z511 u78 78),Z5441,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1392,(R (R Z6870 u104 104) u118 118),Z1392,Z1392⟩,(R u107 Z2272 107),Z3462⟩,⟨⟨(R Z749 u16 16),(R (R Z5788 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1586 23),(R Z7053 u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R Z2483 u104 104),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z6040 u16 16),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7135,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2521 113)⟩,⟨⟨Z190,(R (R Z4514 u32 32) u96 96),Z190,Z190⟩,⟨Z1088,Z6364,Z1088,Z1088⟩,⟨(R u109 Z1925 109),(R (R Z7356 u16 16) u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z375 u16 16),Z5004,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1313 30),(R Z6777 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2196,(R Z7621 u104 104),Z2196,Z2196⟩,(R Z3234 u64 64)⟩,⟨⟨Z568,(R (R Z5616 u32 32) u96 96),Z568,Z568⟩,⟨(R u60 Z1422 60),(R Z6922 u16 16),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2319 109),Z3553⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z6078 u104 104),Z907,Z907⟩,⟨Z1774,(R (R Z7182 u16 16) u104 104),Z1774,Z1774⟩,Z2575⟩,⟨⟨Z244,(R (R Z4566 u32 32) u96 96),Z244,Z244⟩,⟨(R u30 Z1115 30),Z6442,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1967,Z7401,Z1967,Z1967⟩,(R Z2998 u124 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z5258 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1337,(R Z6800 u104 104),Z1337,Z1337⟩,⟨(R u107 Z2226 107),(R (R Z7759 u116 116) u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3321⟩,⟨⟨Z604,(R (R Z5711 u32 32) u96 96),Z604,Z604⟩,⟨(R u30 Z1468 30),Z6949,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u45 Z2335 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R Z6156 u118 118),Z971,Z971⟩,⟨(R u107 Z1830 107),(R Z7293 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2687 49)⟩,⟨⟨Z296,Z4786,Z296,Z296⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z6630 u104 104),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2020,(R Z7448 u116 116),Z2020,Z2020⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z488,Z5372,Z488,Z488⟩,⟨Z1363,(R Z6843 u116 116),Z1363,Z1363⟩,⟨(R u43 Z2243 43),(R (R Z7849 u118 118) u119 119),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3418⟩,⟨⟨(R u109 Z659 109),(R (R Z5763 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R Z7012 u118 118),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3675⟩⟩,⟨⟨⟨Z165,(R (R Z4273 u32 32) u96 96),Z165,Z165⟩,⟨Z1009,(R (R Z6272 u16 16) u104 104),Z1009,Z1009⟩,⟨Z1878,(R (R Z7315 u16 16) u116 116),Z1878,Z1878⟩,Z2893⟩,⟨⟨Z331,(R (R Z4866 u32 32) u96 96),Z331,Z331⟩,⟨Z1287,(R Z6732 u16 16),Z1287,Z1287⟩,⟨Z2062,(R Z7517 u116 116),Z2062,Z2062⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z525 43),(R (R Z5464 u32 32) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1397,(R (R Z6875 u116 116) u119 119),Z1397,Z1397⟩,(R Z2294 u124 124),Z3467⟩,⟨⟨Z753,Z5956,Z753,Z753⟩,⟨(R u23 Z1590 23),(R Z7060 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 Z2502 49),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35900 ok35900)
