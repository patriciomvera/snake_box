import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s26114 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 102265521160250) (lf 155659) (lf 155659)) (node (lf 417827) (lf 9298113881832055013440) (lf 417827) (lf 417827)) (node (lf 8523341883) (lf 101165807632432) (lf 8523341883) (lf 8523341883)) (lf 15503777959)) (node (node (lf 110510650499205) (lf 1134990677302902808) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 14966587502) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 855777391849898026) (lf 110514274869385) (lf 110514274869385)) (lf 8523849851)) (node (node (lf 44531361882121) (lf 105565330604086) (lf 44531361882121) (lf 44531361882121)) (node (lf 3557187621) (lf 738678308946083848) (lf 3557187621) (lf 3557187621)) (lf 9003002017000365523092) (lf 3162419)) (node (node (lf 88520954929289) (lf 1008893186406088734) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953542169) (lf 7231889365801174908940) (lf 35737953542169) (lf 35737953542169)) (lf 9224371956932425629850) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 102264245534736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1004410478170505224) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592313) (lf 104464342908990) (lf 4362592313) (lf 4362592313)) (lf 1876141)) (node (node (lf 10403045515) (lf 9298167903037351002136) (lf 10403045515) (lf 10403045515)) (node (lf 3288653839) (lf 122606686961702) (lf 3288653839) (lf 3288653839)) (node (lf 44535388872717) (lf 1098979471933243440) (lf 44535388872717) (lf 44535388872717)) (lf 2072821)) (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 6789149491433807593480) (lf 134702322573477) (lf 134702322573477)) (lf 1728663) (lf 3506497)) (node (node (lf 7969822190145161576584) (lf 102263037575208) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 864792845495992472) (lf 87970460073998) (lf 864792845495992472) (lf 864792845495992472)) (lf 1040479) (lf 10940039198))) (node (node (node (lf 11074117765) (lf 1134986279256391696) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 1004407179904008204) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 765702103586127908) (lf 117111747322053) (lf 117111747322053)) (lf 9224480056519836713138)) (node (node (lf 774698310208405636) (lf 12214255656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477613) (lf 122606955905066) (lf 4362477613) (lf 4362477613)) (lf 999912930287337614) (lf 3293443)) (node (node (lf 117110136316053) (lf 13691240524) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 855758702970912776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 729161) (lf 3375457)) (node (node (lf 10551960982613777399822) (lf 7084369478396991160372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998078634) (lf 9002749779680795328532) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1892581) (lf 13691805772))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (node (lf 89462576903014139050622984) (lf 116009215361044) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15503843527) (lf 90166933454884) (lf 15503843527) (lf 15503843527)) (lf 9298262528114529304756)) (node (node (lf 113810124955787) (lf 113261241024556) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945179827) (lf 122608298033214) (lf 133602945179827) (lf 133602945179827)) (lf 1728707) (lf 3522841)) (node (node (lf 12282175639) (lf 1008893184392364062) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 87970325856268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 614427) (lf 3252619)) (node (node (lf 123705863954585) (lf 9298086854736732602422) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658900736126495391788) (lf 90170691747876) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 7852597349) (lf 109962102112296)))) (node (node (node (node (lf 1204357) (lf 954875284275494988) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1135019264740130892) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 10738270256) (lf 69823216672799) (lf 69823216672799)) (lf 7047028777)) (node (node (lf 7379382255801213173892) (lf 7822230218754297856024) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288702989) (lf 1004396186398179364) (lf 3288702989) (lf 3288702989)) (node (lf 972888033719779464) (lf 1098971775351783466) (lf 972888033719779464) (lf 972888033719779464)) (lf 8523833403)) (node (node (lf 10035389090457605750792) (lf 116560447045686) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825639461) (lf 828750301493657608) (lf 3825639461) (lf 3825639461)) (lf 778263) (lf 3326259)) (node (node (lf 101715631349909) (lf 918833285130780712) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639449) (lf 828739301008605196) (lf 3825639449) (lf 3825639449)) (lf 8389402717) (lf 10939924496))) (node (node (node (lf 2483101701) (lf 113259361976336) (lf 2483101701) (lf 2483101701)) (node (lf 2751782919) (lf 116009215295500) (lf 2751782919) (lf 2751782919)) (node (lf 106115691389089) (lf 134151156957264) (lf 106115691389089) (lf 106115691389089)) (lf 15369609389)) (node (node (lf 13624500363) (lf 100066161770526) (lf 13624500363) (lf 13624500363)) (node (lf 7449485327) (lf 122606687420454) (lf 7449485327) (lf 7449485327)) (node (lf 13758931085) (lf 107757508788272) (lf 13758931085) (lf 13758931085)) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7231889363602151653384) (lf 134702591025301) (lf 134702591025301)) (lf 2023623) (lf 3424585)) (node (node (lf 2080595979) (lf 1008911876090232872) (lf 2080595979) (lf 2080595979)) (node (lf 1531963) (lf 828740400520232974) (lf 1531963) (lf 1531963)) (lf 1826975) (lf 1597480))) (node (node (node (lf 13221798021) (lf 7600923328666862616592) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 1099000914021089292) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 882795691481890852) (lf 117111747289221) (lf 117111747289221)) (lf 7852564565)) (node (node (lf 918828891447050372) (lf 13690830888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477585) (lf 116011227922480) (lf 4362477585) (lf 4362477585)) (lf 44535523156041) (lf 3178765)) (node (node (lf 954862087250813074) (lf 13825458254) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957911) (lf 74774173319176) (lf 101717107957911) (lf 101717107957911)) (lf 14564368585) (lf 3490145)) (node (node (lf 105014166282395) (lf 7600923348458071916596) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227823600260169882) (lf 1098959680723877908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876131) (lf 15033720928))) (node (node (node (lf 1122313) (lf 113259898847256) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 122606553661476) (lf 102815948431499) (lf 102815948431499)) (node (lf 1646665) (lf 801731996492890150) (lf 1646665) (lf 1646665)) (lf 974903)) (node (node (lf 927820697673220230) (lf 11543756844) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619585683) (lf 5239505895649074839560) (lf 102816619585683) (lf 102816619585683)) (lf 64327135043605) (lf 3490079)) (node (node (lf 12282224791) (lf 8264961087021922041886) (lf 12282224791) (lf 12282224791)) (node (lf 1515577) (lf 1098966279404814348) (lf 1515577) (lf 1515577)) (lf 1810643) (lf 3449251)) (node (node (lf 106113677861009) (lf 9298113878533520130106) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 801732003874881574) (lf 4362592315) (lf 4362592315)) (lf 6778560549) (lf 138551552344104)))) (node (node (node (node (lf 1204359) (lf 138551552360572) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 1004380791356112904) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691372703) (lf 855781796473192498) (lf 106115691372703) (lf 106115691372703)) (lf 1925291)) (node (node (lf 900803498022609028) (lf 7379562404179991855128) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11611234445) (lf 1004407181514620964) (lf 11611234445) (lf 11611234445)) (node (lf 5302231115) (lf 882798992432857130) (lf 5302231115) (lf 5302231115)) (lf 16846315707)) (node (node (lf 88520417976457) (lf 105565599039546) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864357) (lf 6125057697579801018376) (lf 64325255864357) (lf 64325255864357)) (lf 103367511432038938879508502) (lf 3522871)) (node (node (lf 101715631349897) (lf 837769590141796392) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825541145) (lf 76972793659404) (lf 3825541145) (lf 3825541145)) (lf 15101305045) (lf 918841536031588368))) (node (node (node (lf 2483200005) (lf 9664708624) (lf 2483200005) (lf 2483200005)) (node (lf 126456052375714) (lf 1004393985764278284) (lf 126456052375714) (lf 126456052375714)) (node (lf 106115624272032) (lf 6272640672762163413028) (lf 106115624272032) (lf 106115624272032)) (lf 8523735119)) (node (node (lf 9887652990688889487364) (lf 112160789856286) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600043) (lf 950357389318963242) (lf 7449600043) (lf 7449600043)) (node (lf 61028331806735) (lf 9002839868166017318962) (lf 61028331806735) (lf 61028331806735)) (lf 2072769)) (node (node (lf 46732801155093) (lf 113263120072776) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 882780298319101960) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1777753) (lf 3375445)) (node (node (lf 12550660251) (lf 927851479636181032) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 855762001908449294) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401457348696) (lf 13087703092))) (node (node (node (lf 4764803079) (lf 7527172381168909221904) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 950352989393338382) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 1098968476816900132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104664576213)) (node (node (lf 43432789811215) (lf 16912449576) (lf 43432789811215) (lf 43432789811215)) (node (lf 11215908654132547092496) (lf 14966177840) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 44535523123217) (lf 3522833)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 6789041407241773760524) (lf 101717107859607) (lf 101717107859607)) (lf 14564270233) (lf 3260771)) (node (node (lf 105014032031887) (lf 9298113875234985246772) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959857197) (lf 1098959680724140052) (lf 3959857197) (lf 3959857197)) (lf 1892515) (lf 16912449603))) (node (node (node (lf 40133852274697) (lf 10201579544) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 14161281072) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259986953) (lf 91266444820518) (lf 57729259986953) (lf 57729259986953)) (lf 135805928259766)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 7231754255613330292744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 134705007239381) (lf 3260709)) (node (node (lf 31337759285257) (lf 8264979101420431556638) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 7231862344203410636812) (lf 3825655861) (lf 3825655861)) (lf 2056415) (lf 3187075)) (node (node (lf 1008894837821472912) (lf 8265042170506912530496) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823350956087) (lf 1098969579281874982) (lf 69823350956087) (lf 69823350956087)) (lf 16443547845) (lf 954862082686615587)))) (node (node (node (node (lf 1335435) (lf 9664004112) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 1004396184519131144) (lf 125906229502117) (lf 125906229502117)) (node (lf 105565935583390) (lf 1098976176351641650) (lf 105565935583390) (lf 105565935583390)) (lf 1925325)) (node (node (lf 9597722763) (lf 9298059816646293913624) (lf 9597722763) (lf 9597722763)) (node (lf 4228259883) (lf 122606553251876) (lf 4228259883) (lf 4228259883)) (node (lf 15772278987) (lf 855781789896425520) (lf 15772278987) (lf 15772278987)) (lf 8389566557)) (node (node (lf 87970662170764) (lf 116560715481146) (lf 87970662170764) (lf 87970662170764)) (node (lf 101716973740197) (lf 7231862342004387381256) (lf 101716973740197) (lf 101716973740197)) (lf 2023641) (lf 3277117)) (node (node (lf 6789122479188201341064) (lf 864793387331960872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 882782498147827724) (lf 106115288719513) (lf 106115288719513)) (lf 16980353237) (lf 900827138058944536))) (node (node (node (lf 10000343173) (lf 900799095143464976) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 122604942131212) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 747687705076613156) (lf 1630403) (lf 1630403)) (lf 16846332147)) (node (node (lf 112709673787531) (lf 138549069316126) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449600015) (lf 950367284923760682) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929432590) (lf 882809987549134910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3187075)) (node (node (lf 117108257235091) (lf 13422805064) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 828737103596027912) (lf 31339772796967) (lf 31339772796967)) (lf 5973385241) (lf 3424599)) (node (node (lf 1302559) (lf 1008918473160097832) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 87970863185940) (lf 138001528610987) (lf 138001528610987)) (lf 15101272225) (lf 13087752250))) (node (node (node (lf 11208302727) (lf 10200875032) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 1004407180038225934) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 828752498369429540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 134705544077493)) (node (node (lf 113809185431691) (lf 102266124582956) (lf 113809185431691) (lf 113809185431691)) (node (lf 92487031319406406334308386) (lf 1004407182856798264) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 53331750395921) (lf 3375385)) (node (node (lf 3691241495) (lf 819741997224230942) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 9002677717688710758412) (lf 105015642742935) (lf 105015642742935)) (lf 761883) (lf 3285391)) (node (node (lf 8191210140627843072142) (lf 7527136373262611120182) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389140533) (lf 801730904363253796) (lf 8389140533) (lf 8389140533)) (lf 1990851) (lf 1032259))) (node (node (node (lf 79791760605864921497911300) (lf 837753097467265048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 122607895838776) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 882796791798988838) (lf 57729796874249) (lf 57729796874249)) (lf 1693418338862694456)) (node (node (lf 26939175854089) (lf 123157382692916) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 7010402333927667777544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 9003002018649834406084) (lf 3457321)) (node (node (lf 10330573028832560988168) (lf 7822284265248361283614) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772715033) (lf 6272640659568023879692) (lf 31339772715033) (lf 31339772715033)) (lf 1728667) (lf 3441021)) (node (node (lf 1008911880453030032) (lf 9298077853035035983936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4228341815) (lf 855777398426681386) (lf 4228341815) (lf 4228341815)) (lf 7449944167) (lf 107214598553654))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918844288233209928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 954868682575216704) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 104464342564912) (lf 69823216705567) (lf 69823216705567)) (lf 135255433986214)) (node (node (lf 110511187370117) (lf 83571339755544) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251149) (lf 134154579869812) (lf 3020251149) (lf 3020251149)) (node (lf 118760746303684) (lf 882798990016774186) (lf 118760746303684) (lf 118760746303684)) (lf 8389615675)) (node (node (lf 44533509398541) (lf 109963377180726) (lf 44533509398541) (lf 44533509398541)) (node (lf 3557187605) (lf 747685508200841224) (lf 3557187605) (lf 3557187605)) (lf 729159) (lf 3227955)) (node (node (lf 101715631349911) (lf 819754091852234792) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362543157) (lf 765688909446594572) (lf 4362543157) (lf 4362543157)) (lf 1810525) (lf 3473791))) (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 122604674154504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592305) (lf 1098982773421408318) (lf 4362592305) (lf 4362592305)) (lf 2072781)) (node (node (lf 11476787339) (lf 10603528222) (lf 11476787339) (lf 11476787339)) (node (lf 7449485351) (lf 1004400584578973734) (lf 7449485351) (lf 7449485351)) (node (lf 13758980293) (lf 104458973855792) (lf 13758980293) (lf 13758980293)) (lf 2072797)) (node (node (lf 10403094675) (lf 112163071557696) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 747672310303211528) (lf 134702322573461) (lf 134702322573461)) (lf 1827015) (lf 3522881)) (node (node (lf 7969822190145161560200) (lf 900825483422728232) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717040857240) (lf 87970460336142) (lf 101717040857240) (lf 101717040857240)) (lf 778271) (lf 13087522846))) (node (node (node (lf 13221601413) (lf 7084369458605781860368) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 1004410478438940684) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 801730896981262372) (lf 112713432342661) (lf 112713432342661)) (lf 2007157)) (node (node (lf 918813498284261508) (lf 12482723880) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288702993) (lf 1098994318964588586) (lf 3288702993) (lf 3288702993)) (lf 122059683872910) (lf 3318163)) (node (node (lf 117110136283269) (lf 116562057658446) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 882780299124572168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973286937) (lf 3408225)) (node (node (lf 10551960982613777367054) (lf 8264961099116549947444) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998078618) (lf 765693303735009300) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1925349) (lf 13826023502))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (node (lf 89464347826477860678582280) (lf 1004392886789505044) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893165191) (lf 765703199339659302) (lf 13893165191) (lf 13893165191)) (lf 1135041811574325428)) (node (node (lf 113810124955783) (lf 116559775957036) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816485367955) (lf 122608298082366) (lf 102816485367955) (lf 102816485367955)) (lf 1990867) (lf 3359007)) (node (node (lf 10671546515) (lf 1134993975837786142) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 828750301762093068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1007643) (lf 3375481)) (node (node (lf 106113677910161) (lf 1008906380545622070) (lf 106113677910161) (lf 106113677910161)) (node (lf 1423205656265441324) (lf 1098968479770247204) (lf 1423205656265441324) (lf 1423205656265441324)) (lf 7047258149) (lf 109964249595944)))) (node (node (node (node (lf 1335429) (lf 112163273293900) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 9298167936022699835476) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 10738319408) (lf 8523341855) (lf 8523341855)) (lf 13282128667113555558440)) (node (node (lf 900799099506311300) (lf 7084369463003828371480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020201997) (lf 116009482977316) (lf 3020201997) (lf 3020201997)) (node (lf 118760746303624) (lf 7010564482205951082538) (lf 118760746303624) (lf 118760746303624)) (lf 16980599027)) (node (node (lf 79724190736521) (lf 123157516910646) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639445) (lf 87970057682952) (lf 3825639445) (lf 3825639445)) (lf 974919) (lf 3359031)) (node (node (lf 119307817394325) (lf 1008905279020367912) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953443865) (lf 855760899175481356) (lf 35737953443865) (lf 35737953443865)) (lf 6241820749) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (node (lf 6912663591) (lf 122606285062156) (lf 6912663591) (lf 6912663591)) (node (lf 12953575609) (lf 10738319464) (lf 12953575609) (lf 12953575609)) (lf 16980222125)) (node (node (lf 7453250302387237781643) (lf 102265185058846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228210727) (lf 122606687469606) (lf 4228210727) (lf 4228210727)) (node (lf 14832738445) (lf 107759119401008) (lf 14832738445) (lf 14832738445)) (lf 14093884494345342271550)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 765686708812726280) (lf 134702322458773) (lf 134702322458773)) (lf 1630359) (lf 3359055)) (node (node (lf 3959676955) (lf 1135012667535654952) (lf 3959676955) (lf 3959676955)) (node (lf 4228341811) (lf 855761998687109134) (lf 4228341811) (lf 4228341811)) (lf 1843297) (lf 11544059948))) (node (node (node (lf 7231862348606289805445) (lf 8265006115321614434320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 122606285078542) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 90165322580004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852433461)) (node (node (lf 918828891648401540) (lf 13825065000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055115281) (lf 122608297689136) (lf 26941055115281) (lf 26941055115281)) (lf 53331750412365) (lf 3260685)) (node (node (lf 7822230218758660702340) (lf 123159530176596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669491) (lf 1098953083654373384) (lf 135802102669491) (lf 135802102669491)) (lf 14564368537) (lf 3514795)) (node (node (lf 88521357582479) (lf 7822284277342989189172) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362559541) (lf 6789203541226405904404) (lf 4362559541) (lf 4362559541)) (lf 1925351) (lf 15033983072))) (node (node (node (lf 13745036271623) (lf 116558433779736) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167038635) (lf 122606687879206) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259987013) (lf 828753594659766310) (lf 57729259987013) (lf 57729259987013)) (lf 8523800631)) (node (node (lf 927828394321764490) (lf 100067638165556) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213631667) (lf 720652915320127496) (lf 133603213631667) (lf 133603213631667)) (lf 102762974726248130400632900) (lf 3522847)) (node (node (lf 12282159239) (lf 9297978755151535980574) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 6272631652368769122316) (lf 35737953558581) (lf 35737953558581)) (lf 1810635) (lf 3473785)) (node (node (lf 123705863905425) (lf 1008908579568877626) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823350956091) (lf 828753601639153702) (lf 69823350956091) (lf 69823350956091)) (lf 2007269) (lf 819754099167117364)))) (node (node (node (node (lf 1335431) (lf 83572547584016) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1004392885984198664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 97867272945714) (lf 105015911309471) (lf 105015911309471)) (lf 16846250155)) (node (node (lf 1138699) (lf 7527136356769936703512) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 1004410480049553444) (lf 11611185293) (lf 11611185293)) (node (lf 13893214411) (lf 93465468338218) (lf 13893214411) (lf 13893214411)) (lf 16846250171)) (node (node (lf 720655664502898824) (lf 109963645616186) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3557072917) (lf 6272631650169745866760) (lf 3557072917) (lf 3557072917)) (lf 1777875) (lf 3277113)) (node (node (lf 119307817394313) (lf 864791188308672552) (lf 119307817394313) (lf 119307817394313)) (node (lf 94298575369917379513745432) (lf 76973196312588) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 15101305037) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 711647908646338576) (lf 4630683653) (lf 4630683653)) (node (lf 126455045701766) (lf 950352989259120652) (lf 126455045701766) (lf 126455045701766)) (node (lf 565315) (lf 747687701318516772) (lf 565315) (lf 565315)) (lf 1990771)) (node (node (lf 81000834017446539126980612) (lf 113260301500446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449436175) (lf 950360687853895722) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465414) (lf 101162452385848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1843393)) (node (node (lf 10182836929063844724740) (lf 116561655005256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098977826827436180) (lf 74772159791112) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510288981) (lf 3391829)) (node (node (lf 12550627475) (lf 954873077803057192) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 738678309751390228) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401457348688) (lf 12215148598))) (node (node (node (lf 4764852231) (lf 9298077826646756917264) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 1004396184921784334) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 6789203550022498926628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104664576181)) (node (node (lf 5301739535) (lf 1032232) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1004403883919212594) (lf 1466419) (lf 1466419)) (lf 53331750412305) (lf 3178773)) (node (node (lf 2080579607) (lf 15033417824) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669479) (lf 639588118269378572) (lf 135802102669479) (lf 135802102669479)) (lf 761939) (lf 3211625)) (node (node (lf 8191075032088930599054) (lf 1135006070600597556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389091381) (lf 747687708834709540) (lf 8389091381) (lf 8389091381)) (lf 1990891) (lf 16913031292))) (node (node (node (lf 40134926016521) (lf 711652306692849688) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 14966587440) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 7010564480006927826982) (lf 57729796874309) (lf 57729796874309)) (lf 7852597305)) (node (node (lf 9346855575561) (lf 112162266251316) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 630578719991365640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 134705007206597) (lf 3309861)) (node (node (lf 10330428896601853558792) (lf 837756400565698590) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 738667310071709708) (lf 35737953558569) (lf 35737953558569)) (lf 1826971) (lf 3219847)) (node (node (lf 1008911880453079192) (lf 9298059838636526469184) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 93469226172458) (lf 4362592287) (lf 4362592287)) (lf 16443547813) (lf 1008905283517022260)))) (node (node (node (node (lf 1597579) (lf 94567664025616) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 122604673695752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 105565935550622) (lf 101165808025656) (lf 105565935550622) (lf 105565935550622)) (lf 1925293)) (node (node (lf 10403029131) (lf 918817895323631640) (lf 10403029131) (lf 10403029131)) (node (lf 3288686607) (lf 1099000915631702052) (lf 3288686607) (lf 3288686607)) (node (lf 13893197963) (lf 855785088431358000) (lf 13893197963) (lf 13893197963)) (lf 1711436586065756252)) (node (node (lf 87970662170760) (lf 123157785346106) (lf 87970662170760) (lf 87970662170760)) (node (lf 101716973740181) (lf 738665111048454152) (lf 101716973740181) (lf 101716973740181)) (lf 1777815) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 954865381221548072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115288703129) (lf 76972793921548) (lf 106115288703129) (lf 106115288703129)) (lf 16980353229) (lf 1134990677302861848))) (node (node (node (lf 11074084997) (lf 918813493921382416) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 1004400582834143244) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 765702099828031524) (lf 1663171) (lf 1663171)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 10604232734) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142112670088564097038) (lf 116009885892650) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 100949364644899552838074382) (lf 104460584615998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3252619)) (node (node (lf 117110136283283) (lf 116561923440716) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 828737105206640648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510288969) (lf 3490135)) (node (node (lf 34636696870935) (lf 1008919572671741992) (lf 34636696870935) (lf 34636696870935)) (node (lf 102816351084699) (lf 87970863235092) (lf 102816351084699) (lf 102816351084699)) (lf 1013431976714764448) (lf 12886237248))) (node (node (node (lf 13355786375) (lf 94568200896536) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 122605076611086) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 9002839860469435924516) (lf 13893181639) (lf 13893181639)) (lf 1135041812513980628)) (node (node (lf 87420906365063) (lf 105564659515436) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031319405306755432466) (lf 122607895183416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 53331750363153) (lf 3408153)) (node (node (lf 10268893331) (lf 837756396002148382) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 738678309214519308) (lf 135802505322663) (lf 135802505322663)) (lf 1007699) (lf 3482023)) (node (node (lf 8191210140077751713934) (lf 7822284278442500816950) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140525) (lf 828752502127525924) (lf 8389140525) (lf 8389140525)) (lf 1990819) (lf 1597566))) (node (node (node (lf 84122371432583) (lf 864774695634141208) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288703019) (lf 122608298491966) (lf 3288703019) (lf 3288703019)) (node (lf 99135754527527676485877828) (lf 91266445082662) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1693418338057388088)) (node (node (lf 44531361898505) (lf 138550545711156) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 639585919246123016) (lf 1482805) (lf 1482805)) (lf 8117540287063797563540) (lf 3162411)) (node (node (lf 10330573028832560971784) (lf 9298023791147809767454) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655849) (lf 747674507178983436) (lf 3825655849) (lf 3825655849)) (lf 2056395) (lf 3359103)) (node (node (lf 303139) (lf 918839885556187200) (lf 303139) (lf 303139)) (node (lf 34638576148511) (lf 93469226434602) (lf 34638576148511) (lf 34638576148511)) (lf 7047274567) (lf 900822190994817082))))) (node (node (node (node (node (lf 1106053) (lf 927851487487967304) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 1135012667670364224) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 107762877497392) (lf 4228309023) (lf 4228309023)) (lf 7047274537)) (node (node (lf 110511187435657) (lf 6715425574329711493144) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703013) (lf 1004393987374891044) (lf 3288703013) (lf 3288703013)) (node (lf 972888033719779464) (lf 93463857463338) (lf 972888033719779464) (lf 972888033719779464)) (lf 8523833459)) (node (node (lf 44533509398537) (lf 112162400469046) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852171315) (lf 87970057420808) (lf 7852171315) (lf 7852171315)) (lf 974937) (lf 3277107)) (node (node (lf 101715094462601) (lf 864790088797028392) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638497305) (lf 765688909849247756) (lf 31339638497305) (lf 31339638497305)) (lf 6510321749) (lf 3506559))) (node (node (node (lf 872488965) (lf 109960827043856) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1004380791624548364) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 107762877595716) (lf 4362543153) (lf 4362543153)) (lf 2072749)) (node (node (lf 13624270987) (lf 94568603549726) (lf 13624270987) (lf 13624270987)) (node (lf 4228259855) (lf 1004403883113906214) (lf 4228259855) (lf 4228259855)) (node (lf 13758980237) (lf 104460987121712) (lf 13758980237) (lf 13758980237)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 113262583201856) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 747672311913824264) (lf 101716973625493) (lf 101716973625493)) (lf 2023647) (lf 3547567)) (node (node (lf 1269787) (lf 918839882200645672) (lf 1269787) (lf 1269787)) (node (lf 105565532897432) (lf 87970460581902) (lf 105565532897432) (lf 105565532897432)) (lf 1843423) (lf 327715))) (node (node (node (lf 11074183301) (lf 9297978747454954586128) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 122604942393356) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 828752495148138532) (lf 125908377215173) (lf 125908377215173)) (lf 8389566549)) (node (node (lf 7527046280383705464964) (lf 12885426216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477609) (lf 116010825220144) (lf 4362477609) (lf 4362477609)) (lf 122059683840142) (lf 3547567)) (node (node (lf 810731505810817156) (lf 123159127523406) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 882780300735184904) (lf 105015777091763) (lf 105015777091763)) (lf 729113) (lf 3440993)) (node (node (lf 86441664369572064459407374) (lf 7379535397975390371892) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998013082) (lf 801722100888240148) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1990885) (lf 14228414548))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 950352989795991572) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 6567806593440074252326) (lf 15503777927) (lf 15503777927)) (lf 2023543)) (node (node (lf 711647915559436422) (lf 123156845821996) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133603213615283) (lf 1099000917779185732) (lf 133603213615283) (lf 133603213615283)) (lf 1728659) (lf 3440927)) (node (node (lf 12282159251) (lf 86869874638878) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 87970326118412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 104576584825608356753915930) (lf 3408249)) (node (node (lf 123705863954577) (lf 1135007170112225334) (lf 123705863954577) (lf 123705863954577)) (node (lf 1423205655862738988) (lf 765703206855852070) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 7852564549) (lf 123156241842216)))) (node (node (node (node (lf 1597573) (lf 116561319805012) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 1135023662786642004) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691405495) (lf 134151156957232) (lf 106115691405495) (lf 106115691405495)) (lf 2056427)) (node (node (lf 900803497552822404) (lf 819738703521300504) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 122606552743972) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760746287240) (lf 9002866885365735079978) (lf 118760746287240) (lf 118760746287240)) (lf 16980599019)) (node (node (lf 88520417992845) (lf 138550679928886) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852204085) (lf 87970057879560) (lf 7852204085) (lf 7852204085)) (lf 581655) (lf 3424567)) (node (node (lf 101715094446217) (lf 1135006070465789992) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 882782497342357516) (lf 4362543145) (lf 4362543145)) (lf 8389369941) (lf 89619861667856))) (node (node (node (lf 1409392645) (lf 123154966773776) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 950349690724188172) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575585) (lf 134151156957288) (lf 12953575585) (lf 12953575585)) (lf 1135035764260307116)) (node (node (lf 1155085) (lf 105563719991326) (lf 1155085) (lf 1155085)) (node (lf 7449436199) (lf 116009885630506) (lf 7449436199) (lf 7449436199)) (node (lf 990904631520952460) (lf 6979977264) (lf 990904631520952460) (lf 990904631520952460)) (lf 115457101795695841518534718)) (node (node (lf 46730922074131) (lf 12885934144) (lf 46730922074131) (lf 46730922074131)) (node (lf 828761849185206420) (lf 765686710423339016) (lf 828761849185206420) (lf 828761849185206420)) (lf 2023575) (lf 3457359)) (node (node (lf 10671579283) (lf 105561572507688) (lf 10671579283) (lf 10671579283)) (node (lf 4228341803) (lf 78070694674446) (lf 4228341803) (lf 4228341803)) (lf 12986944728738600517712) (lf 13087637548))) (node (node (node (lf 1006706695) (lf 9298023783451228373008) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 1004392886386851854) (lf 31339370061861) (lf 31339370061861)) (node (lf 7822338331541218279556) (lf 90166933192740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727329169461)) (node (node (lf 1171471) (lf 14227767336) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 14965932080) (lf 35737416605713) (lf 35737416605713)) (lf 44535523155985) (lf 3293453)) (node (node (lf 954862087049461892) (lf 138552693194836) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 720654015100207116) (lf 105015777091751) (lf 105015777091751)) (lf 15101272265) (lf 3539297)) (node (node (lf 105014166282383) (lf 9298023803242437673012) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362559533) (lf 9002812830075578630164) (lf 4362559533) (lf 4362559533)) (lf 1990887) (lf 16912449571))) (node (node (node (lf 40133852209159) (lf 123155503644696) (lf 40133852209159) (lf 40133852209159)) (node (lf 837764100167843978) (lf 116009886548010) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 40136939708425) (lf 855775192826642470) (lf 40136939708425) (lf 40136939708425)) (lf 16577880247)) (node (node (lf 927828394321764486) (lf 102266661453876) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133602945163411) (lf 6272523563778688778248) (lf 133602945163411) (lf 133602945163411)) (lf 102762089264516544363790356) (lf 3195173)) (node (node (lf 6715326495144419672198) (lf 819742002056183838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 738667307924226060) (lf 31339772813353) (lf 31339772813353)) (lf 2056413) (lf 3506553)) (node (node (lf 123708011454617) (lf 7527172407557188288576) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592311) (lf 91270203375654) (lf 4362592311) (lf 4362592311)) (lf 1876165) (lf 864790095440904244)))) (node (node (node (node (lf 1597575) (lf 7084234350616960499728) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1004393985495842824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864796144299327646) (lf 97867273142322) (lf 864796144299327646) (lf 864796144299327646)) (lf 15772246187)) (node (node (lf 1006739467) (lf 9298023787849274884120) (lf 1006739467) (lf 1006739467)) (node (lf 95119165653132) (lf 122606553006116) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772262603) (lf 1098971775352291370) (lf 15772262603) (lf 15772262603)) (lf 1135045111048913082)) (node (node (lf 720655664502898824) (lf 112162668904506) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852171301) (lf 738665108900970504) (lf 7852171301) (lf 7852171301)) (lf 1827033) (lf 3178813)) (node (node (lf 119309428072601) (lf 1008906378532012072) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115288719541) (lf 1098955282677366796) (lf 106115288719541) (lf 106115288719541)) (lf 16980386013) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 7084261372214724771856) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1004396184787566604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 6789149506826970382372) (lf 581699) (lf 581699)) (lf 7852679219)) (node (node (lf 9887797121270128132100) (lf 116558836432926) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449600039) (lf 950363986388828202) (lf 7449600039) (lf 7449600039)) (node (lf 100948774286038799349235726) (lf 1098979471933636664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16913268928)) (node (node (lf 10182981059645083369476) (lf 123158724870216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098979476296204436) (lf 74773770403848) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 5973385289) (lf 3359063)) (node (node (lf 12550627467) (lf 1008916274136809512) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610995) (lf 747685509006147604) (lf 138001528610995) (lf 138001528610995)) (lf 1585320401457315920) (lf 13087719478))) (node (node (node (lf 9597689991) (lf 1134986279391297552) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 122605076348942) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 9002812838871671652388) (lf 1630279) (lf 1630279)) (lf 134706483601589)) (node (node (lf 5301854223) (lf 98967589650476) (lf 5301854223) (lf 5301854223)) (node (lf 32439284441139) (lf 122607492726834) (lf 32439284441139) (lf 32439284441139)) (lf 53331750395977) (lf 3277077)) (node (node (lf 3691192343) (lf 16912466044) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 6272559594774731063308) (lf 105015642841255) (lf 105015642841255)) (lf 761931) (lf 3309929)) (node (node (lf 8191210140627843104918) (lf 837769594705231926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389091373) (lf 765702107344224292) (lf 8389091373) (lf 8389091373)) (lf 1925315) (lf 1032227))) (node (node (node (lf 40134926082057) (lf 810731499300388888) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 116010423418930) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535120437257) (lf 828753596270444582) (lf 44535120437257) (lf 44535120437257)) (lf 1693418338862825560)) (node (node (lf 26939175854093) (lf 113261777895476) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 720654014831771656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134705007206549) (lf 3326245)) (node (node (lf 10330573028832560988180) (lf 7379562407478526738462) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 738667311682322444) (lf 35737953558553) (lf 35737953558553)) (lf 1728715) (lf 3391869)) (node (node (lf 1008911880453079184) (lf 900825487046672448) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8523358271) (lf 801734202898137130) (lf 8523358271) (lf 8523358271)) (lf 15369543845) (lf 1135006073083625524)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 1004403881100640264) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015844192414) (lf 101165808074808) (lf 105015844192414) (lf 105015844192414)) (lf 2072805)) (node (node (lf 11476770955) (lf 9298086838244058185752) (lf 11476770955) (lf 11476770955)) (node (lf 7449485355) (lf 950352991003951142) (lf 7449485355) (lf 7449485355)) (node (lf 8634004080183119200394) (lf 101160438923312) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2072827)) (node (node (lf 87970662154376) (lf 138550948364346) (lf 87970662154376) (lf 87970662154376)) (node (lf 134702591025331) (lf 738665112659066888) (lf 134702591025331) (lf 134702591025331)) (lf 1728711) (lf 3375425)) (node (node (lf 7969822190145161576596) (lf 1008908577555300392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 864792845495992472) (lf 747685508603494414) (lf 864792845495992472) (lf 864792845495992472)) (lf 794719) (lf 1134990677303123992))) (node (node (node (lf 13221568645) (lf 927820693310341136) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1004403881369075724) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 6789167521225479897124) (lf 1613893) (lf 1613893)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 11543085096) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567661928462) (lf 116009886089258) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 113813078204559) (lf 1098982770468569150) (lf 113813078204559) (lf 113813078204559)) (lf 3260675)) (node (node (lf 99516071190661) (lf 123158993305676) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 7231979435594699227144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 794713) (lf 3359067)) (node (node (lf 10551960965571011592206) (lf 1135030259721961512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001260109995) (lf 6567779561946705330196) (lf 138001260109995) (lf 138001260109995)) (lf 942187) (lf 13087801408))) (node (node (node (lf 10134610055) (lf 98966247473176) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 122605076807694) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 882795692287361060) (lf 15503794375) (lf 15503794375)) (lf 1135041812513980596)) (node (node (lf 113809185431687) (lf 109962706092076) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816619602099) (lf 122607895380024) (lf 102816619602099) (lf 102816619602099)) (lf 696403) (lf 3424537)) (node (node (lf 10671562903) (lf 864777994169024542) (lf 10671562903) (lf 10671562903)) (node (lf 7010591510958326464662) (lf 747685508469276684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 679963) (lf 3195253)) (node (node (lf 88521357598865) (lf 864791192469504054) (lf 88521357598865) (lf 88521357598865)) (node (lf 8389042221) (lf 855774099891798052) (lf 8389042221) (lf 8389042221)) (lf 8929278100447367282850) (lf 102265520603176))) (node (node (node (lf 110511187370119) (lf 927825091356852248) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131661) (lf 116011631378500) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 801734195516145706) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1693417238545760312)) (node (node (lf 44533509398543) (lf 12080627764) (lf 44533509398543) (lf 44533509398543)) (node (lf 3825639475) (lf 666607517010395144) (lf 3825639475) (lf 3825639475)) (lf 9003002018649834406036) (lf 3457327)) (node (node (lf 88520954929301) (lf 864777998329970718) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825655833) (lf 765688905688498188) (lf 3825655833) (lf 3825655833)) (lf 1663131) (lf 3383707)) (node (node (lf 319523) (lf 9298086860234290741312) (lf 319523) (lf 319523)) (node (lf 69823216705591) (lf 93469226631210) (lf 69823216705591) (lf 69823216705591)) (lf 7047274535) (lf 927843788759089210))))) (node (node (node (node (node (lf 1138821) (lf 927853686511222860) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 8265096218100487585864) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 10738073648) (lf 8523341879) (lf 8523341879)) (lf 7047258185)) (node (node (lf 684626317392527492) (lf 7084360455804573614104) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 950352990869733412) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 93465468076074) (lf 110514207752328) (lf 110514207752328)) (lf 8523833451)) (node (node (lf 10035389090457605750796) (lf 113261912113206) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412501) (lf 801728703729385480) (lf 64324987412501) (lf 64324987412501)) (lf 729111) (lf 3309875)) (node (node (lf 88520954912905) (lf 900818886352863272) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639465) (lf 9002776796880513089548) (lf 3825639465) (lf 3825639465)) (lf 6510321741) (lf 3539327))) (node (node (node (lf 1409359877) (lf 112159850332176) (lf 1409359877) (lf 1409359877)) (node (lf 3691323431) (lf 1004384090159480844) (lf 3691323431) (lf 3691323431)) (node (lf 1441187619047669808) (lf 107762877841476) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1679533)) (node (node (lf 11476885643) (lf 98966650126366) (lf 11476885643) (lf 11476885643)) (node (lf 7449600049) (lf 1004407181648838694) (lf 7449600049) (lf 7449600049)) (node (lf 14832738501) (lf 1098982770468175920) (lf 14832738501) (lf 14832738501)) (lf 14093884496544902398014)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 765686706665242632) (lf 134702591025317) (lf 134702591025317)) (lf 1826967) (lf 3293511)) (node (node (lf 2080595987) (lf 927847081589604392) (lf 2080595987) (lf 2080595987)) (node (lf 105565532881048) (lf 738668407435853838) (lf 105565532881048) (lf 105565532881048)) (lf 1827023) (lf 1335336))) (node (node (node (lf 13221666949) (lf 7379562399781945344016) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 122604942639116) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 855774093315014692) (lf 117111478853765) (lf 117111478853765)) (lf 8389566517)) (node (node (lf 918828891648401546) (lf 13422362664) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670225) (lf 122607894986800) (lf 3288670225) (lf 3288670225)) (lf 999912930287337614) (lf 3293449)) (node (node (lf 954846693886673028) (lf 138552290541646) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957927) (lf 74773770665992) (lf 101717107957927) (lf 101717107957927)) (lf 15101272277) (lf 3473761)) (node (node (lf 88521357615247) (lf 7527136372163099492404) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126002723126591642) (lf 828743699055116308) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1876163) (lf 14228676692))) (node (node (node (lf 7305658333200028598407) (lf 112160387203096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 1098994317488193556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8486430125394151096454) (lf 7010528451209908797478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1040503)) (node (node (lf 7600770206283894702214) (lf 138550008840236) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602810945683) (lf 14966177896) (lf 133602810945683) (lf 133602810945683)) (lf 1744981) (lf 3473695)) (node (node (lf 10671546503) (lf 6863008537417445982238) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 87970326315020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827037) (lf 3424633)) (node (node (lf 123708011454623) (lf 864793391492759610) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 91270202916902) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 138549404860456)))) (node (node (node (node (lf 1138823) (lf 123158389571680) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1004379691844468744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691405471) (lf 828760198708920370) (lf 106115691405471) (lf 106115691405471)) (lf 1925323)) (node (node (lf 900803498022609030) (lf 9297996766251510611992) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234469) (lf 1004403882979688484) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 882798990822244394) (lf 1663051) (lf 1663051)) (lf 16980598971)) (node (node (lf 88520417992841) (lf 12214845494) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638464533) (lf 1098966279136378888) (lf 31339638464533) (lf 31339638464533)) (lf 974871) (lf 3506487)) (node (node (lf 119307280490633) (lf 98964502642728) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 76971183046668) (lf 4362543129) (lf 4362543129)) (lf 8389369933) (lf 107212047712272))) (node (node (node (lf 2483134469) (lf 138548129792016) (lf 2483134469) (lf 2483134469)) (node (lf 100066766635142) (lf 1004392886252634124) (lf 100066766635142) (lf 100066766635142)) (node (lf 12953526433) (lf 134151156957294) (lf 12953526433) (lf 12953526433)) (lf 8523735143)) (node (node (lf 42334217707533) (lf 109961766567966) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228210703) (lf 122606955397162) (lf 4228210703) (lf 4228210703)) (node (lf 1695823) (lf 134148204118064) (lf 1695823) (lf 1695823)) (lf 2072801)) (node (node (lf 46730922074117) (lf 112163608428616) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098979476296319140) (lf 828737101985349640) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9076798002143725928598) (lf 3539279)) (node (node (lf 10671579275) (lf 918844280247222312) (lf 10671579275) (lf 10671579275)) (node (lf 3959840811) (lf 828740402130911246) (lf 3959840811) (lf 3959840811)) (lf 12986944728738600517712) (lf 12080930868))) (node (node (node (lf 2617319431) (lf 864770301748576272) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 1004393985898496014) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 90167335845924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 112434676543674628493180980)) (node (node (lf 2080514063) (lf 15033172008) (lf 2080514063) (lf 2080514063)) (node (lf 35737416572945) (lf 14966128688) (lf 35737416572945) (lf 35737416572945)) (lf 53331750412361) (lf 3375377)) (node (node (lf 954862087250813060) (lf 14228111444) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015777091735) (lf 639588116121894924) (lf 105015777091735) (lf 105015777091735)) (lf 15101272217) (lf 3228003)) (node (node (lf 87421577519247) (lf 864790092957876276) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140539) (lf 9002839851673342902292) (lf 8389140539) (lf 8389140539)) (lf 1892547) (lf 16912769148))) (node (node (node (lf 22541666230281) (lf 138548666662936) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 122606956314666) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874311) (lf 91264834207782) (lf 57729796874311) (lf 57729796874311)) (lf 16577781943)) (node (node (lf 927828394254614662) (lf 105565196386356) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213598867) (lf 630578717843881992) (lf 133603213598867) (lf 133603213598867)) (lf 102762974726248130400632852) (lf 3227941)) (node (node (lf 1253401) (lf 7084387480700872769566) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 6789140486433576091660) (lf 31339772813337) (lf 31339772813337)) (lf 1810587) (lf 3539321)) (node (node (lf 864779649745617040) (lf 7822320312737077985344) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356211743) (lf 91270203424806) (lf 35738356211743) (lf 35738356211743)) (lf 1876133) (lf 878307492533633076)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 950352988990685192) (lf 99517413499013) (lf 99517413499013)) (node (lf 105565935583414) (lf 97867273191474) (lf 105565935583414) (lf 105565935583414)) (lf 2072811)) (node (node (lf 2885787659) (lf 7822320290746845429784) (lf 2885787659) (lf 2885787659)) (node (lf 3288686631) (lf 122606553202724) (lf 3288686631) (lf 3288686631)) (node (lf 13758980235) (lf 828760191729549360) (lf 13758980235) (lf 13758980235)) (lf 2072701)) (node (node (lf 79724123619464) (lf 113262180548666) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852171285) (lf 6789140484234552836104) (lf 7852171285) (lf 7852171285)) (lf 1777863) (lf 3244349)) (node (node (lf 119309428007049) (lf 100064014286888) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 828739302619283468) (lf 101717107974297) (lf 101717107974297)) (lf 14832804045) (lf 107212584583192))) (node (node (node (lf 9463472261) (lf 864770297587630096) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 116007872364556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 747687703466000420) (lf 1614019) (lf 1614019)) (lf 16577896691)) (node (node (lf 95117487743115) (lf 123155906297886) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449403407) (lf 1004407181917274154) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929465358) (lf 882809985938522174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3162371)) (node (node (lf 99516071190675) (lf 138551887888456) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 801715505831755784) (lf 1499191) (lf 1499191)) (lf 729173) (lf 3408215)) (node (node (lf 837756402512576650) (lf 927853678659469352) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 87970862727188) (lf 105015911211163) (lf 105015911211163)) (lf 15101304993) (lf 12483584058))) (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1004403881503293454) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 828752496758816804) (lf 5302198343) (lf 5302198343)) (lf 139104664330421)) (node (node (lf 87420906365067) (lf 100067101294636) (lf 87420906365067) (lf 87420906365067)) (node (lf 92484965266054652776169490) (lf 122607492775986) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 44535388905489) (lf 3293461)) (node (node (lf 2080563219) (lf 810734797835272222) (lf 2080563219) (lf 2080563219)) (node (lf 100617327796375) (lf 666609713886167052) (lf 100617327796375) (lf 100617327796375)) (lf 1007709) (lf 3342697)) (node (node (lf 8191210140627843104910) (lf 7379562420672666271798) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362510381) (lf 90170691289124) (lf 4362510381) (lf 4362510381)) (lf 1925283) (lf 1335422))) (node (node (node (lf 79790579942186610048679940) (lf 819738698689347608) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 122607493185586) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 828753597881057318) (lf 57729259970569) (lf 57729259970569)) (lf 1693418338862825528)) (node (node (lf 44531361898509) (lf 116560312827956) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 639585917098639368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 134704470204565) (lf 3424553)) (node (node (lf 84628054252196339615170568) (lf 7600923336363444011038) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543159) (lf 9002749775282748817420) (lf 4362543159) (lf 4362543159)) (lf 2056403) (lf 3416479)) (node (node (lf 8265006124671624741008) (lf 8265060184905422045248) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823350956063) (lf 828755800662409258) (lf 69823350956063) (lf 69823350956063)) (lf 1892455) (lf 98966986276916)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 1004407179635572744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 1098979474886524984) (lf 1581121) (lf 1581121)) (lf 1876173)) (node (node (lf 13624254603) (lf 8265096191712208519192) (lf 13624254603) (lf 13624254603)) (node (lf 4228259879) (lf 1004396186532397094) (lf 4228259879) (lf 4228259879)) (node (lf 1679437) (lf 101162049536048) (lf 1679437) (lf 1679437)) (lf 16980599029)) (node (node (lf 1204243) (lf 12483280954) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 747672308155727880) (lf 99517816152213) (lf 99517816152213)) (lf 2023635) (lf 3440961)) (node (node (lf 7969822186296669536392) (lf 1135009369000722472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532897460) (lf 765699907113009166) (lf 105565532897460) (lf 105565532897460)) (lf 778319) (lf 107212585287704))) (node (node (node (lf 10000375941) (lf 1008885487810969616) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 950363984375562252) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 765702101975515172) (lf 46734412161093) (lf 46734412161093)) (lf 16846315699)) (node (node (lf 112711552868493) (lf 12080021544) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703017) (lf 116009886138410) (lf 3288703017) (lf 3288703017)) (lf 122059683872966) (lf 3285391)) (node (node (lf 117108257235077) (lf 138552156323916) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 855758701360300040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288921) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 123153758814248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855786745484361882) (lf 6789140490831622602772) (lf 855786745484361882) (lf 855786745484361882)) (lf 106994141370981130044981282) (lf 13423370312))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 122605076856846) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 882795693897973796) (lf 13490512007) (lf 13490512007)) (lf 1135041812513849524)) (node (node (lf 113810124972175) (lf 112161729380396) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617462112403) (lf 122607895429176) (lf 100617462112403) (lf 100617462112403)) (lf 1745107) (lf 3490073)) (node (node (lf 10268893319) (lf 927828389891735582) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 765699906978791436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1007691) (lf 3309941)) (node (node (lf 106113677910169) (lf 9298059833138968330294) (lf 106113677910169) (lf 106113677910169)) (node (lf 1423172670513905708) (lf 882795697656070180) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 1876069) (lf 105564055535656))) (node (node (node (lf 84122371432581) (lf 1008889885857480728) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251173) (lf 14966587496) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485861384) (lf 828755793683021866) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2056315)) (node (node (lf 26939175837705) (lf 102266795671606) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 9002677715489687502856) (lf 31339638579237) (lf 31339638579237)) (lf 9002984002601856041108) (lf 3211569)) (node (node (lf 84122774184073) (lf 9298086841542593069086) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 7010528436916257636364) (lf 35737953542185) (lf 35737953542185)) (lf 2056347) (lf 3408255)) (node (node (lf 352291) (lf 8265096213702441074752) (lf 352291) (lf 352291)) (node (lf 4228341791) (lf 97867272699952) (lf 4228341791) (lf 4228341791)) (lf 16577781927) (lf 1135009371618508858))))))
set_option maxRecDepth 524288 in
private def p26114 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36d433c4dd3828604ec0104dd18b5205a40d881da9b9f10043534dcd8a5614a41b04dcb892616026e4c53d1986192c6a54da18b3a16243408da09b8f1b8c3bd81bf0ac61a9a3bbc175169219e21afc7770ec90d761ae852d06bd334666881be9b8b05846e1c54b033937061ca84309b7f15b42b783c29b7b137432284ee9abb16a46ae4dbb837e36e66a384269adb15bc2b38d6c9b6f02146734db599c61d926d9c07f00f600826d8c64b0cf136be1cc81a1033a00e469f470b8efa1c2a6d6c7650cf11d763ae870a9b57359c3b147358efa1cd42884da98ac6357a27ec54b09f91c8e39287229b4f1e0c396c75b0e59362e2d184091b1536963238678999719a41b88cca9b471674334868907fa36863538d690b61367e0a084fc9b3b138c2c04d9b813e00826ccc6811abd365621f8c249adf16a46ca4d3f8b52104469f805503b134fe2d484111ade34fc0d680209b171a046c58cc09b2f14942968d95881e33326bcc71d0e421df43a586e30e9235e40df4d3789be34da6c9cd5b02a61d340df86eb8e4a1baa6c8c5930b751c363b4870c9b1f1d146c6c7690db9362e1e08d5e9b131c74390877d0e961b8c3a481bf0ab216c26a2cd450ef535c66b886e29b0f167426a85ae8983037c2604d8589be165c27e4d8389be13f227cc44109f1360626f84f89aff1d2c3a44cd5824a0bc2048ccd502e9023e0478005012135f61ba84269af7168c06781c29af3141c2d84d7785ba0efa6bac2dd078535ce1b7833e9a9f16846a74d718efa1d026b7c5a9082235b60b481d49a9f16c43a0877d0dc61dec6a74d53835e035c0e94d518a7213746a847118e4a1c42399cd530e6535ae3408cc31abe35a63a08d678efa1dea6b2c2dd06c1358e2d0866b07e21a9a6b0c7411985357e2d0866b08121a9a6aec41302d233326adc53f0b61356622d848a9aaf1ddc3ba4d5589ba14cc2778ce51985354e3bb877e9aa313bc0ba86db8e661ddc36d4d4f837e143c3534d4d82c20672374c74b0dd1352e33c8d498e921d2c3b64d478dc635163be871c9a8705746664d018b4a340269fc1af03a934d62cb844109f534661c7854502f1345e30085ff0a5d08d6102860104693456102839f06a614bc3008d348baf175c2e580590465343601f80c896931db436fc74b0dbd2bee6868d15041234fc59f83551a32345c6a1827515f62cac1598b489a87017c1174d418c22027414882729a3f347c3764d3f9a7e2cca68acb331a2a2cfc69fc2a71691345659983b11a2a2caa065c0a70b01031e0638007019534f6308826e9a7717c432e405d80ba14ba38cc7590e3134e60e684149a6f164427e4d3580ca08ca699c0a304e134c600280e49a5f082418e863b05e934b60648d2b894a12ac2c04b23847e2c8a694c1251a4f00fc0a24d1d88be008268cc2090b96174c11b801105f1345e104800f002e08dc2e682f89a1b2ccc68e8b22812b025407a80b099eb15242974b4b8c36177211ac06504692bf60da81b300411d763be87628d6f1adc001475383660f0a380c75d0ee61d4a229c4370952114a253c4a70946160235ccb3304061ae413b85ef043e01041448af28d7317bc6868b4b1a4e2ce410186b90c6a2cdc18c8d168d7334a40228afd1a1a2d2c0248b4309d2008c0038d27167233d4695821706322cdc1008121026a1b4c35c870105b60ebc68c8b2a9a57080c68bcd1704391b863b887008d8b05e436286e08ebf193c09a86c30ebd34a610185ef1a2e087a693cd0d169619cc5a34d25886e114a68bc28f1a2d348e032852e9a43017c1194d1f8ee61bfa68ec2a31691346e1178231001e172c13a4d0d9a2e0a3c68b85f319ea2ccc101821d043e0cac1938321000e2bf459c8b37084a080468c83df0e2a1ae4686870116460ce43824d1984060ea41364d1796562ccc68ac29d169133d617d82030bde0874110828f0012011457e831706062d2c59b863b19ea0bd2689c60d0c1e160267acb2b166633d414c8355167d34462ee8021045a1774010866f02d60d92687c63b0cb9343600280070466172c1384d0b8c2209c2382c12105ad1afe35f87049a1310dc02485f5089d1b5e21b80490bea1142361c6c30dad1bee3b886fa9a0f154424546cd8e7e1b32682c63b05ed340e10180490bea087a377c7610ddd1d3e30a80a904e51aee35d874f0b7d34062c885470b7503b63be86e281d703ac00780ec99ff0e341bb838f10ed33f61bd8391111533ee051861104e933e6333867b19ef109c3b387690e3d33d65918b33052e2caa679c5a50a9a16ea678c5a509be151c2974cdb848a08e458e4a418b4e336a51fca3f148214ba677c61304e133b61e38ceb8d261a442ee448d835e0082243c48d0a2e121a674c551033d339e2a881a099cb1d0c671c7770e6533860f688ac8a13143c28486a699bf169c22d8493098133762d28cdb88b6131266ccb1f165e092459a4cd78b4615140a9838f038605e466ac6e30efa1b62669c5a303561a240e08cd18d4e0f06374874b0f09068e30a85808333068c28d8198877f0f042bf83be999f058c0d681da999b06c40ea4ccb85aa0cfa664c54506fa19e2663c3ef198133161cf819c9987167429985850b6133060ac81be8b5b14fc2d6409f8136027c2c04b71824a0bd2109c1fb04250096012802f00522bc2012cb71004a2c6265fc03f0185) (q (ReplayFast.packedGroup 6 0xefc3498d209d0b1cb425b4e838cce1a0428887790d353a0634086670d4939fe067840b03860f0435346bd89ba122c2438455087a1af467184ea9cfb06c40ed4e7b8072022273cc017028939de2e6865a9ca305947284e759cda2d246644e638812398c6af4e738d1239c633386a69c37190c70d4e0b86fa382a72fc43f1cbd39be24b84ac9cdb05541be81789cd7199c6d04e6988ae12d2733c03d0899399628d81da8ee30264064416b82d61dc2731c7851cc31ba40e14e5f8b0a19146618ce599ca13aa72ecd690b61396e25c8da70d5139662768ce30e8616ba72bc163004139563338e538d021a9a728c2df0251393e2f8844e85ff2bec17f8b1a9b5b36d42754663892612fa32fc6630b8a197a6a8c5390c8a16342778d5119c6143c6d64e4d8d120fec668446d8cd214e426e86450b1a33243b187650e6a338c23684ea9a3f084c68f82d09c97124425a4e498ac212d2723c163025138a62808d090669380e2a48d829bd7027406446b78d6e1b4a6c4c645199135e602485f5044535560768d4f8e820b6269fc491096534f616e835c9a37011c2274cfd81be124c2634ce188b6120a2d6c3790b59336e01c803d09f5334e02d852e8efb190c09584fe8ee7011427f477182ca00823b4c54b1c051d9e0b48d3e8b3b16746c4475b8b3a35e23acc5511c511d5e0d58d4e8ea319ac6f5474b8b0a355239fc40319a51cf61038d1a8e77081c69e4739871a33f2382c24319b516d6100870485b7078467041c18b46070216cc59d0b690b5e10082d884cf080416d421184020b5a0ffc1ff04cd07ee0fd8210896b167c25a44ef89ba13ba275c4dd09d516ce2ce85b28d4f168435341c58b4607120dec5a30379070e2d181c28d53168435446a58b421a92356c5a10d5912ee2cf84ba8973167c25c44b38b3e12ca25bc59f096d08560fd8214841f07ec10747278e961c9a376c7730dd91be63ad86f88a231da428846f78ed21bda39bc7690ecd15963be85648e371c6c3ab44598e7e1162363c73f0d8d1c4e3ac87128dab1d6436a46b78ee21ada2dfc7510b7d159639e85648a231ce428847278e76144235ec7370a211166393845880071af40014e458cce375e34481ab1bad390e0ac81bf8b4606fa2d7c59d0b5d390600b82f689f315242cb84f89c2f05740ea46ab8b421aaa664c6691991331e2d18cc69a67154470b4cd584123352690c2071a6534161028d2099f7081c67d4cef8412341259bc20719dd088e10182228443080c110444b886e112a228c43708a11906271864082531394094421d8406087210fc203043d086e101821a846f081411b426d840e09b22ddc5a50b7508ce102823284630814118422f840a08ba280c4df0a0113ee26f84fa89ff137c27f449d88761272226c4370899113e21b844e88cf10e42334275840e09d2137c20704dd09ce103827284e3081c13844c38b4e130a25fc5a7097d13162d384c4898f169c2634b1b8d722c6a57dcafb166d0bde10482f685f3082417c42f584120bd2178c20905e10bce10482f296e308245b841d98b5207620e9c5a903a533362d48ccc83ab16a40ea41d78b52075a71fc54d0e9137462098dd09a83081c6a0474f840e1d3a667c5a9199d38f60ad819a83b716a40ed4e3b88ba14ba2d6c1550a7e16740bc8d8f0b591b16362874c9c73354c0104e379b5619e271ac037010d38ce0aa83429c0b04c47024e318b4e116c2974e2f880e3682701c19d034204e46d94d538b52354a6c8c069087a12126adc41302d20d823a4c5a51b211b762ce8d5b0e921d143a587690eda1b747014e2d81ae036c0104e2b85ba36fa701c545072201d43048e028b6316742d84e29810a066c713c52b091538962a2839100ea18240bc8b490cf5388e0f0819c9c4307846ae4d438b4a07846a14dc5872e05046e24e1f8b46054c0df4e1d9a8a109a70dc12b1b051a36095819c8d171a3434585dc9bcb379466147298ed21ca270cc61d1c31380e70181789c33185c2ee4e1782ba0774042819a9c2b0fb4213477b8cf61d8c3b0c77d0b421dec35347038ec21c0a709cd490cf5384634485a107fa19ac3534e0f835a12326a7c53d0d12100c6a744c18b52116c2604e0d86f6382e334867a9b3f152c6cf4dcf8d1216846e74e09817a0082276c4dd09d9381e16288bc9c0b192c6a84dbb8b4636ea371c5a3084e1c7438f877d0ed21b8c3b381bf1c07143c33d4e01871a109a6eec72b0d9d371e1fb8667071a168c0a985451bba371a360c0030e7e1b026c9c5a31b25367e32b8d9e9bff054c0ba44fd89be166427e4dfb8e921d2c3908dfa9bfb021408d4dfb871a378a6fcc06f02f133062d18409198137de26e812b09dd37d60cc819b02c20e7a6f9c551010a047408d80990192010c01f8df1890a1c96295819a8da31c94368472b8efa1caa6f7c68f1ae937b601b80c09a17081c685417b882635d20b9c17b0a0e05ca6f5c4071bb537a6385871c9bcf141c282834289f3137c27c4d3589be34d26f2c7490e961c846f1c2c507ea109a6f0c70b0e81367e26f85991b3d377e0ae85a903ba074c0d0819d01ae377a66ccc7104be33626efc1371b6537661c68dd89bbb1df438e87630db2109c33d825d02f1376e11383429bb30b1421346fd8eb61bf23bac4df1b3d0d7e1af87749baf100c668c5a119a11dde2a287769bab) (ReplayFast.packedGroup 6 0xcf46538c89056232ba19ec33d197a0a74646433d85320a9c64a433b867a143c19d4fcd84a2095c5974fcb865e13dc1964fc98d6218b25e5cfc917960c4c6294fc986060c045df4fc78a9e07ac3a44d5581a2134c6aa81c09f8b18c43544fc388ae133c25a4fc18c760bd27c5c03702163e2a7dfc461097d3a6e2cd8e9a9f7b14ec26785ae8143048c05080209f7714ec7c34fb98a760b62748c53b08ae133c31882d91d221d027dbc5030a1a16bc6b881be9f3705a420881e303b1322e3c187850e5a35fc25985030b5d31f62a5807f027e066a634c28d0082032258ecc6918b230e41238b1c98d331a411d8253164931a659d823d18ed31961038205041231a46458c65053e31f258fc00b00320302588cb1f04a2091412e8b10963f3e6c12b823f163d3e6e7cd8b149f6b31441458b949a6334c40614fb38012030a620cfb304f60a146204fb3989a09fc6434b759f662e441428b749f670a2c1448c4c9f630cd47d7c12505f13eb60038017028d3eae2c08fa9838e02840724fa7830e021a7d2c5ef043d311e11f8245188d3e8e368874c9f4317cc10e4f9f904202bc48a4f9d813e3a527cdc24b18653e661138bea9933005c0a64c73847222f2634cc7305320aac6344c7399320a5c6394f97813e3dac0604f958bde08727c9c03f02993e4629e85b09f1f12dc2aa85ae9f1b161c2d74d878b0e361a070c0e301c200827c5c09901853e2629f84db00e20b646c78e6c9e2710d42fd84590eab1d543054f0d808a140277cc045009213ea709ce130b5d386e38d860a9a6b0564334853d08123c4c35bcef90b6101360138e1f038615740d481a7009a144409a84350d6d0d0639b8d8d1c3508062a484f91a6a190c0958f0c83fb07f410083409f0f16242d74f7f8a8a05d270dc5451992386c0ba4b718a8e16447be863b16e23dfa786c6691e193e1631d8f838bd619727c0c5470b223dee6c08f7b1b053dfe32e85f109f53df66c18d81024a3dee02381449ef315b42b783c49b571a0433c8dab0d493dde68b82369eeb14ac0b384c71ee7126c0104f71898a130c295857d03b53dbe2a48d349edb15242454bef85422fba7b5c03f008613ea716cf591c5a12367ac81d903ae059c2464f2d80823cb27b4c53f0b613d9e305871b0de93d963448f2e9ec72ffc1d78bf29ec3103c0d883c29ebf06c40eb4f5d88c603742634f298cce3ca2665ce110e22332a7adc66b1b413d660d6816303a9391e0d68e469eaf058c6b74f558c1601e436387549ea702747a8c03701853d3e2658f4d892212da7a5c6430eed3d2623584ea9e8f06cc17a4f458c7e0bd272bc1671cad225e29b8541112d3d0e3348667121d3d065b9867a9e7f19146eacdd509d53cf6374870e812305640488e429e7719a47874f3999f60a525b6c6690cce27925b5cb6b050a09fc1458b7c96d72dac5b6828318752dae13d828916d53cde5ca828319113cd602282238be6088a4b3cf33081610044b34f33880a0fe42038972913f14f444f4f318aae16c244fc5370a8a227a78ccf171e313cbe78385ae9e2f0c1478b4f2d8bde0a4c1114f2b8b521072794c5851d513c9e0aa81749e333c6460c4f259b1e16c2791c6671e1d3c86325858b1d5113b621f84ec9e3f191c71bc6811c6e1a9a6a4c6791a9216ba446c6670cd222324f1c6670cd2278a78ec3c3166e0efa78dc00704e13c661808be29e2f0c545ec4f158522342a76ec09d1db93c4e2ac855719a13c4613585dc8e231c443c34f0f8a6e19142c68ea89e1b05543bb4ccb87fa332a785ccc91b563842784cb4d15ea03fc5d04ef59dea120a715c40d1c5535ee0ac8d7a9e0f1d843a041738722053e03781728293053c00481489e0b191433c473f819e1cfa781c04101813c0605180209dff10046d04efd88223a1a778c8db0d66236c3588ef09df70b942ee4df9872237e277ccda90e813bde38586d89deb00f46924ef388761602778c8e311ca239c2c288e90d02330c3a18d571ddf191434d4eab8c8e3aaa776c5f30cb536266c48eeb9a92330a774c5850b5d3b9e0a986810cce39fa717c66b1c5d35ee2028d7a9dcb16041e28ee38c2a02a41384d658a3614642068d649dc30ffc0e04cc18e1e1c343748781198137be0d88dee9dbf199c33c4edd8b8609c2757c0d11d5e12da2d6c06f0b593b6e2f6844e9db306bc07081d29daf119c2974e4d82b239326dac4eb1b6a19d2763c3691d8d2dce393876c86232e5c1888b729dab033c0e04ed38b9a1972768c76d1d9f35fc2d84ecd8c721972765c09901813b261b886789d8f01a40d04ec588b612fa761cd530ed13b06021844c9d7f17c42284e598b0a14cc26a843f1cb13af606e80209d7717b42284eb98c12383275bc0d309693ad617586409ca719ac72945f58bea34923a3c72d0e8d3ace0ae81a09d630fec0d58e429d5f15840de4ead887a190c6c04eab871219e2754cdd509dd3a9e021844e9d0b3a143c14ea58966369c3524ea399c613ba326c58d0262193427747198e32000a750c03d011139360d58e4c9d3f01540444e9d811200440a24e9b8d1616026fbc6431bed3a661c481751d2f143c33c4e95807e030236dc6db02e53a463958d671d213a4e33682e10c813a462598e8f8abe1a92746c5630d4d36a60768d67198336a46604e8b8bba3a2624c84be9d0f06c416e8dd10786))) (q (q (ReplayFast.packedGroup 6 0x29ea4fec5a7140a18c44fe42af8b521a644be82ae90e721cc2178a7290e721cc1078a5519122b44159828f155d268609b8e5090e7083c2d385a9019a03ac56389e71542091c508483b885a29ac1208a788573149429388728557017c117429b8536083c41d89e705560ae4527824114ae10ac14f8a5885730aac107829b1076279c15c89a1085626a414f8a1504ba2aa215cc20f0532086410b82030b52169c07585730ae2148c2928527141e043c02a801b0146186c3138a5d0862180c2ee82b914bf15c429285a91d261904172841c94bb148c2b3851507360c9c192808d1b06349424142b986420d8c15c42ab841e0a6c41d89e714aa2a84567824904962b1c50d8a0f014610ac55782ab1595279e2d385a913ce2954075805f045e0e545678ac704be284650d810f14e5279e4f38a5d04b6097452b8a11072a20ca4f3c5a70b5203ac02f822f072a26840878a7f04b629e24d0c9a114be288a4d4ca1f04ba2b824d0c25d04b22b72157c6990b5225bc152c40b13cd0a6e4d089a9055e0a9414d8ab6855f2b2c1578aae9353268406689a894bf096c12e8a1c94b72b2c56c824104b2096c4ad8aa694a716942d481f2934f15cc2b88d749343268441dc6971075268621589a1085a29e24d0c20f134e096c2168a7e92bf01641194429885229cc534823904a2093c535895b845e0164511483380b208ba15cc3c708390ac61958e5085330a641588a8504a22aa2158c24504722a5a14cca8d159e08fc550420f841e28d414c82b1057220cc21680ad023120ce10780ad053228d421682b1057220cc507811c906729cc0518ca714dd0ae62d385a901d620cc41e80d505710ac62d385a901e20ac407582b88ddf2a141518a98857310b452542998ae215cc14c83c305ba0ae41e283a9146a107c107827705f60f7c38b86ef005e0a3c54848839a6a228a15cc5a9057216a444149598572220e4b28405132d0ae6205840712b10a6614c888305722b8a441c88308160ffc4d048838b522594200895a8563169c2d480d3019e257a14cc2b10532220c55b429985320a9c5604a498cd63932523c5a7119529162118421158d290e2d483b1083126a652182b993520a9c15c49a993522b2a521ca5f15c60a945684a3b99161aa251ac5a50c4a1ad2513c5890ead28662d285a903e926ee539842514f126d611980150bb926be568842515bd26a615482a314b23234553497d87fe10044be4883853a2b8a37fc5a908311a662d483f507e60fa44b9420f93521a6410780f913751bb623c860a85a3199c748420f84ee26a44da869905f6220c014820f0dda1bfc16885a50b52107c211842515022b8c56f899b08351a664da89a90d32169c2d48a27052a28d404c89af01de286402f8297142928d6560829b14bd26be2d385a9135d28c607880ea944f26d41488a46941f169c2d489b780aa03ba4dac9b5052226da4ddc5a70b5203c40828a5a936f26a44db89b49373178c2fc8f6703f526de2d385a9053a0a8c1548a9f14a6017c04c80ee936b26a434c829505460aa45188c8d144926462d48991083526a62d385a9147226a45578ad10566295404c80ef00be0ab455049af821603aa4d4c2911471269e2168a7285730ad45508c8d057229524cdc39703e526661cb81a0932332f420c48838d32220c5448a2f0b4e16a44c889a7133203ac4cd49998736149c28a81e903422a340858998934f2a242d285a914d207d4086899b951a266614d8a4c92cf16a44b34991952e169c29185a50b52145453481f1017e044454a848b142611e44da89b1099626ba073c09901cd220e34c8a2f151a220c6468a4d05522a62441c5a70b52220c52680eb021a29a2441ca8505422a32439c39506c91a6614786989077169435a469985261a6451a8caf0b4a16a441d81f1021e28e414d8a24907732bc149869910e607a452285a71076189c44184d309b226da441c5a70b4a26ec26689b89077189c41d48738b4e16942d481f303ea06440428a3d148a28e421289a9134e133c4d14699852628e451a8caf04ee0bec2b985710b523f54524869910e628f42128883063e0f1c51d8fd1075e18d44ad89a107c21c5c3818d3505ad220e51e8a0f0a4e14545138879833e05c442c48738526292451a8219042e15cc2b885670a2a0c6419283c71476289c6c183af1336267c274862b1a4a290a34cc5a50d2e1a6421786b48d333f545248699141e28d42b985710a4a149c2d48515147a1094439819f063e05041e38a3b1fa223141d7842d12b626844cd83611ad62642439ca3d146a15cc2b885250a4e16a4439831f078e28ec7e883af12b6268443c89990a7e10b435b8361132121ce2b985710b4a16a451381f302e210b4439888310fe0f143ab88789fab283c51a85730ae2149c28a832706420cac0cf8a3d078e28ec5138171075e21e27e9c19f03e53f4651a85730ae216941e38a3b075e26727e7c5b305b215547e74cbd8ae615c465e4a5b81d6296a7e7c50309693c1e29e82d89dd314cc7744cbd85ba0f1a41fc5890d023c1c2d9483b8b4e169441f883d099620ea657ca2b051a29bc5398ca7853a2a02017c02f041d32362d385a9191932562d385a905320a945608a5f191b028c02f80ee9913322456e8ac704a22a3a644cc89159e09545464c89849a096c54b42b195962abc1588ad0867b) (ReplayFast.packedGroup 6 0x12124bacb11166a313411e8c7092cf0e3c7bf495d81b2126c263495b8b2213ea228c4f708a110a62ab85631b25047e08f8429107720ec45e484b866a17ac196863b0cb520ee38185f714351c0e381827b050a2a22381ca8d04fe2aba214c567191210bc2144453808617b42294567823e07dc46d856714361c0c546827f0bee2aba381c11f03ee236c2b38a1b0e0609ec2fb8a888e07047c0fb828511b51a6642589f709ae27c2329ca91050a2b2a2b3c11f1f4a145408f8d030ace194c19284fb03ee236c2d285a9008200ec2ef81f3072e1a642d285a903e60e5c1b481f710761c0c496483b8b4a07dc49447038a6e199c29185a90a2a330c3a287370cf612243818d35132618244eb470392ba18244ba46998b4a16a450189ff12f234d44ed4653823e07dc46d85ef043e0104022803b1422177e53982891455149e18f83c287c3033c069897e83ef0f844dd841f1432047c0fb83e10d32043429389af0962177c52346178412081c1e345f7813a3c52292ca73050a29a2211c059010d0f8629285f707c2108c20f861705ba0e9414f8191085310a4539429f8ca60a7a30bc5730ae216a451783c28bef108c0fb811f0ae615c40208319043e3b741e343e1823e22f4292842303ee107c17d85230b4a159c28a86b50e0600140118f6b006e010c01f86a109160ccc16e82370bee185c1f082150dea1c6c4ad883b050a2b3a41dc83b0c15256e1428acc907711e42398a208c2f2a6c54b8a6315262a5427484731365149621181f7083e148c29285a51076002c0068041007e1ad430b86a10c3a180c77d833290e7109c6a286aa907720ec381c1f7083e169435a870310e6188c0fb811f04f60a146f58a8890e71c0c08f8a8d04fe188c6f58aae9077047c45e841f0b4a1ad414c870386320c9419387028847107c2d4841908451c0e08f83330c3a087a37fc00b01911a66566842515b5177e3778c888847259c2ef81f7083e1a6453d8a530322287c37f842315211bfe08f86ef80823e922f3c5c3043d177e08f88bd079a230a1f0c5df0bd2179c572804308a50a9e04e826c841f010410f41f78dde07dc293870307c2083c0fb841f054e291450a42a78ae615c42d48a1b054e1bfc508470383ee279a1f0c1f71375083e0fb89bb041e07dc377841f0a4e0a9c50888730ae615c42d483e10dff0c7c37f83c7191a256c20d43e1854e047c1f0452794ae109452a420f948a07de3778703141e07dc52c8a4d144a292c1078527023e16a441d4527850e2952107c41f0b4a16a44cd41f7883e047c3818a0f041e07dc4d3869883ef148c29285270a2a07da211c24f1595083e50787030ae615c410783c5191a047c2d48a13084628e44fe883a9427148c29285270a2a28fc5488aa7159627f4639420f941e1c0c20f811f0a4614942938515041e07de53d8a3f152207dc1458a1f1596093c45e4a0f8e06107c08f85730ae20c641e18a13083e1c0c2b8857306320f0c2d285a9072e07cc5074703883e16a420d841f0b4a16a41cb81f3145629cc1448702945f0d3420d4a238c6a099a0fbc5a50b52064408781f6943b106c1e14a1b93fa28e41428a2e93fb0a2c1448a8c8ddf27f4377841f019a16942d481f503e6064408b4a138a4614942938515041e28fc5098a1585122b2a509c5a911b222944748a4911ad27f637780cd083e27f42f7811f1352045c50c4a118b4a149c2d485151fa527f64f3811f14222b1c14489fc9423279c08f8425151a0a2c4fecc891179279e51e84251471275608b89a98076087a1f0c3e11179264616e841a92cf2914439cacb084a2b6203bc6f30d8e01da41dc8a507de235a381c11f0b520e5c45e885b114a371c47446ef819a046451586ef051229ca377ca2b023e29cc07a881a8ca7194c511824f152d194e1288a148c67242448c83fd129d10a6534825114fd0f861f08429151a094c50d442984b2093450943e1958e2a3c1278a1c8573205c40f88311a6a20b2153c10f14310a7e5468a1b04ae2b3a107c5a9041d0a6e14d8ac7151a08ec550429b85362a141268aa48537090411c8a8e845b016411b420f9e66259c34c89dc823f083c2d48873023e08b414f822f0572016414d89a8853f10a41168319023e21cc10785a9053615cc2b883c3053e2a9c1228ae0853f16a414f8f3312ce2a8c1d589d4845b047c439820f045a296c153829f15560ae61538c94845b083c439811f0b52106c116811f0b52106c107883b10e50a6e215841a823f21cc107811f072a0a6c116c9e7055208b214dc20f10e6047c1ca883b057108b6573825b15bd047e439820f058a047c1cb8a10823f1bbc19b84290432085c10188730536083c13b82fb0b5228d420c899114860ea4134826b07c21c5c381811f045a26d43198a5f05ae194c4fe8ad6823f08cc2e78021023e0844569825b15a928d64d382af15b2096c5704a118dde10a42b9857106320d341e18a53141d1bbe377895b8a4a149c1b2836314862642377c4290a4a149c18c8367051e2642214c20f191210a41ca8a348853083c439895b0b521bbc11c8aab0852106c508442990e6083c4ad86ef04722aac2148a11854e2a9a377c20f10e6256c3774429885232224adca11045e01644ad8a97142b0974509495b84a2093c4ad4a1199120e541a689a7055e2a441288ae090e721cc51a4a0f855e)) (q (ReplayFast.packedGroup 6 0x1ad24c6c65f131a274e32588fa931b263447d841f07060e7c60f498d983226344e9838d07ee0b148054c1992aa0e0c60f85370cce0fdc7908c2306060d1460c50158742307a442c37707060e3c4425013871a0b3c2134fe787de05647f34e4b8996392a808c5ab0d69403621f900ca01f0fdc805500d8a6e162c2754efb82be3bea805c6670ec2141c67b4e3b8cde38ea804c38d06ee2652062c28d0189401e067840b154d401666d819e889717b422549c382c2270a801c5410b1610fc275867308f536d629b8db4a0030c3433a405380a62a9a7ffc3c11ce13ff61fb82c9019e109c553871c99ef33dc33c4ff181a212441fb8ff50f061e1439686e91fe214340e14ffb8c2a12727fccceb0b013fde164837702b22b4a7fac3f71ca92b661648ad89fe7191471e4ff1899a12d269bc5471a6d347621c8d1c9fdf0fcc16084269b2311c428849c187120df44e046cf8d9e04225b9c4dd0a8a364433c845516e536963338da49deb151c7b58f289d5b116c2a68ef515a936462a286790eca1db467186df09d636440bc467d8e6e1ca433e8ead08f53fb638f8426969319f45a48d189f4f0e3c2a2866707ee3e9a029c0cd19b9000e02981a70352000c36a81329fd719a41bb867893230f1c4c883c49fd3102c72a4fe783862b7e1a182a1084d1dbe1fb86670ec61dbc0768d670e461aac738842705522b7a026c38f02a615142d1866707ee1a043538aab0f021e143b186d90dd219e468c81750c8a0132555c0ed1ace2aaa033c46300cd3f962e485db0cb93b4e2e08ed29fc70c4c62d4fe18b8e176432e4aa38b9e17643388aa29fbf173c1194fdd8a6e3aa27edc0991fb301540724fd786ca0d7433682f69fab021408e45f5809217d27e9c6670d12100c3bd4fd1864a3f3602282209f633304204833e9f4f19e43b180ed1ace3a3470f4f73819a29027b3c04504353d367d8832e9e6b18dc32e85c10ce13cce117823100c6345a794c5471a6e393c4ad4f1f8466018c1b04f15815209d277dc45f14293b76101820705293b266b38e709d7b199c39f4c978606325a6dec5371b793a662f782209ceb184413a4e6d8a32146c1b0477786fa1dda731c6390d29397e2e185d30cb9393602a80869c7b1a044fb49978cd2199c4cb4e298b86174c32d4e1d8c6229524fbc9f71ca9382e28a8580992b18ec64a4e058bd617b42804df98922132c3188c8b0d5537be31880d31e9937a62658f8c9bab0dc46d8409188120242062c09d0189036606c8ebc9623199c2058b109b9f102c6d84db98be608824f5c40b07fe27aa6d8c6671e3d36b62f5865a9b570df433487370e1a332419f864305a60cc26c7c66715b529be2d3845b1429297e1c48a5e8eab18242c5843f14dd10d621a87549a97191c6a54d75870e19e26b5c53d0b0e192c6534d4b8cce352a6b2c4011e5d33e62018e7299eb1a2426c8f2e99cb14f42d887450e6e363474c4cc58d023cba65ec45b12b932be3348ec8994f135421f8ce50b5d32562f9865c959b0e245664c8d9b0615247144c739d9a197417583c298d3359c6e74b9589aa3cba5abc203065913be32584ee962310a43534ae78b0e3da2572c4031ec92b8e6ff8d8f1ed12b7e2b181c095bb336c0cd4adb82a6375a56cc3f51c3a3952566ca5f0a1e2b3256bc005000e039256ac54d1ab12b4e06783f31b72070a568c3f70ec2141c67c4acf884e37a419f4ab782a6199c55b8aaf81da359c557409182aa05d404886d90ac6359c6af4acd8b163812560c66f08c233c255bc38f0a8a1d8c36c8679062e259a3b0c66707ee109c6dd871d0ac61d82557c3f7155739c42b18e1e95530fac70e8a20954f03b46b381c10ac639c2552c545071e19ea1afc35f0d352776334866713b927364e686470c8a272a4e6c9cd0c962802551c43909c214ba54dca9b099624c2550c0b70176008254fc54b027238f254dc4c909aa2512537c53714dd2a661718a94952f2e542748b56952b056c0944a93841208141b147258a2e1c92547c45f00cd2a3602a803701152a262a88cc4950b14dc6d84a818f8a1f1c0104a7f8f6a1ecc010499982c2266233bc6770a0a19f253dc6ab14e7369c7a64a6f9b5a19f2535c335065a18ec17c4a698a82162c21f864b1ba9298e2c7843f1e7d297e2a281311e41297628b85ba94b716846b387350ab639c252cc5bb0a2e146c2638a578afa074a276c58b09d926d610289b4937309444dc4a558cce36aa529c53d1e51293e2a28df8949b151473a4a4b8a76397a523c1591cc5291601c8fa6948709547e64a3f8a8a382a22cc5451cd910d621a845888a317c42284a3d8d02358a51cc09d18d1225e2a28896946b028c1364a2b872a3592326c4131bdd14e629c864c9433057450c495b8a8e256a512c32b1e69288634483eb1ce1287e26284c308c63dca50cc1df1add285626f8cf48967133c22b84b29427016c2408466942306c42d4868f0b361602507c1b103a5280e0ee815d0342354c6d949ff84660d8a4fec39b086127de3bf89f19aae1a6a4f3c3e7086126ee2a385911b0126ce21b85d90b8e152c27d8d81028219720bfc17f0a5d25d634085890a7a199c7974705962225d43828c39049e2c924d7c40313371a9c403c50f037d0ede1db8580900b1a3c2c048039006132c26a88049007201c267880292ff10dc21c80850aa2) (ReplayFast.packedGroup 6 0x2b8c00187590c8a02142a888a1120205846db819b06d204ac529892c911f0da433d47598006298c49386bd111e3f1c0018ae3120214f43ac88ef0c8e32bc6ba87628eb324043348759118a27863b1837b13c1223e0b08c7d1b8a1af42cb89b309be3f1c0018ae30f7623bc46285890c8e223c49088890eda35fc1e98fbd122224946c9c5a70926187c7df8ceb0b02304e7ae8afc911f152c2cb84df1ede1104042901f027212142918d1d013e125c4474a098816070235ec0030d7a248a4f0c70b1a991af64f08a630b1e304c0018a09124e191429b86bd124210fc27587311aeb359c4808d9912591af62a7858f010a14dc32289dd0b4624040ac86bc94132784531854f0b1e304c00181611aea28246c98920941302146db819b06d204ac50489269b27249c462892d087e18243338db49aeb304c0018645124d304e68089e195c6304c0018a631aea248c49389e112020214450c66911420dec4624d7594c6304c00189230006058449389e1010a36dc2a8819b06d204ac504ca091e1d298e531800310c535360ac84051bb533762f685eb1b0130663238cae9827298c0018ae310c614f480d87450e6e14f43ac88ef0c8e23145048d748eb337140a088c512021c043ac89208dd700fc0a341bd8e5e1bac0de4a6394c6000c4954b739e663e6254ccf6f065213e2531d0110a8a054c00185a315c634045318e3f125a199c493892109ba16343228e8308162aac3b187311e9219d2531c003125a000c54c8a6296931cc42754a638006404457186671a02248c2a281530b46163c493864514c640d44904ae3800624a2568cd2102312a661c888c49413199c49649e1924e292c49049df84ae2f5a4cfc3fb0fe11ff630488c48ff71fec26787fc913322643b648a18aa2162429e8f0f1e7e04ac21e8df0913b1e0439b867491130e1c50447339caa1ccc44448999afe263244bc4490959223e22084ac80bb018402e48818caa3a4a3f8c5891b251fa62c48ae28fab0154010479d8a6e3c123cdc54114c51c062a08eb88963330c4a64053929a24dc21f893e8007000c25887010006234460c84b10faa0fdc3338003058a109c3b08ad10e3a05643048d6713be1aac029863113c11afe7988e708b7f06cc54c44b18006055e3ec87e90faa0fdc33380030fe2109c5548761201e2b4438e87210a0e054c0ab85e11ace2a9c6bf8e710d56155c34386850b6212c41cb8c00896317e4066833705f62284440888f0f361e7430482dd0b7e226435f8cdd0422304c258889c8fd310943f448419ace2a9c15486aa8fd330643ea80030fe2225c2a789990fd2391428388d11fa60b3c304882f010a24da3f4c7d50fe2225c60c854f0d8204dc4cc800305820b143f387e9133e22f416e8ffd108236cc0da826915bf16ec2b683c6912f1f5400188971b8e2342569cebb0959225e16288808e030ddc48645e78082027414685e704e1193e32787010c151f661c688d08fab000c4aa47a5858a23423b2c53d20361d3439185b58e821c2c0768fe683fb0e341bb88c080b70b14467404d8caa1902001cc190fe20bec026816f0a9e07f43338ff50efe1e0467187370e92016c29b858d0c8a36f4001867902560e3436088c080b7199c7fa87870e461e04386868107ee016c680890906ee056456f8a4680b7153c6e289990d8224ec09e813707b6238c2dd805b08670f3c48c405b8ade15b42b587c50f8e06e416e83c704d236cc540882b1fb2016c7f884c7128507f6026854f02de1fc417d85b50006243c3a486450b1a153c4cc86c1025636f4671876503fa02144698831071a0b3c74b8ad283fb25042739039071a234a001c6450b1a14dc26e85a30cd20ddc1f781591fd63cfc7878763086600cc076870b0e6a331c0e181fd00051b061cb8d4c8b6b34044a7412d879e2182026c12d0fe20bec2da804d1b8e1e922dac12d0b6a340443545b59fea1e0439b86670a6e191433c838d10b108a61e7891e825b04b471f8d01112e21c40a9894f0c8a24e4469838f00ea18245a4412d92821fc42d1858f1a0221c41c78153079e253c3228d51025e04b481c854d16e616ec334856d0ade247c48782dd0fb21f5417d83c307ce234c1628c011b762ffc1a681a90b6a2f9c38382290d8140e64a790378c8a24e43aa88d2a06b15345b9503380be0392818cf6b0185012e2238cdb1ed63be4025502f8a7a0fdc3338153155e10a4429c741204233423f8c85311f6107c3f886b4931b14f480d47f1a05e214c4c687f10a9e1d2447948898b1a36f23f8c8531a021fc43228fa710b91fc63f8804d111140be47e8853883e214c35a4a098c1219da429c8530b2640ac1ec903090a70f648178383131a214c7fe8a08a05f0f648178fc7206321bc55b8954a05f0f644c6893e817f02fc08e502d879e23b252ec59314ba198a815c54f0b7540a657e8580a04719a40ac833f0e1e35fc3749022a04f026408e50259fd61d8c3b680ed1afe408e66390218ab216c280fc4f9203b17ac766501b8b1216c280cc5891a9314f46a450178262354274bc5071d2d402e1ec900a9a7713ec69d8d82931b107c4c68d010d693f9e33483771fcd402e1e5891c9e430f6447b4c23858a2b4260fc3d9129926364c688f707b226344a64a8982562a224c6c98d183e0fcc32288bf11fa0b141c6900a983f0f644c64c19883e)))) (q (q (ReplayFast.packedGroup 6 0x13be2c284ee951f054c4b34a539afe0b624e7c49309851fb626f85a709263efc3f649cb8b4e372a4e4c44909f5271e2d384931f7e187c30c8728935b3dbc27c812b1e95125624a827093330344757850d097126161ff87f08c3b06ac30e488f89263b123fec07102111fbe2d38fbf0e511fb630f8ff88e5317746758d9c8cfb15642d746758dce03b439687411f1d18760678ee088ff1184262447b85d204a2227cb4718c208f463d405b80b6188c33a40a588c214ba02dc67500b602943578928814b016c491805b13c616ac3fe80a5089e11ec6b5892688fb18241c3867a88f714f44e389cb09aa161c72c843f0b5e04ac3a287370e522614304847b111e11fa227c05b1246113c02d85870a7a24b435b8900889f016c491858700b6278c2d580a50cea16640b0854b0ffa187423e866709aa31f422783871189113e2cc84691a92190c2278d8088fb14f42c384d50b5e1d1439b89ad0c1235d4285847c8c3b14f42c384d50b5e1d1439b86750b32278c02d89cf0fda1fbc4c286670c1219ec23e836908aa115c3b4895d139111f629e84d50b0e16bc3a287290a9619f4763847c814b016c494899913c61ff430e80a50ffa278c042855102c2066c0958db706d2016c493892d11de192c52940a5814a1ff44f1861d810a15441cf8e270341029602d89230ffa19d44f1859919be25fc0b08db7010a2a7c26f855100b624b43dd86670c3a2444347840b13b624942d380a51a2a037454749db8b0e37e230ec6670b0e14f46de8ae4889f1874227499980b624823fec05b1252266402d892313c619d44ed805b0a82161c26a85af0e8a1ca40348d9f124e10fc3fe847e93b7016c4ed892293bb1824344877a93b7150402d84d50b0e16bc3a287371bca15042c384d50b5e1d1439b89e30cea367c02d89db1cb204ac0cc8369072e277433d86091325276e4ed83971bb60662447c0690a16223c0cc4df1875e2ff26f2c7011189376e09589231cb2249a6ddc66906f635326c8c15b026e066a4ccc67500b6278c6c88537125a248c4948921010a15444cc890102b236ec3a08f8d1b7b132c6ac89249b77102c33380ed1ace1aac73886310ac624947b981c49b23367c4934d75a00219ea611c09f0191228632188a095cf360c28085491a112abe2248500950b17b469249e38cea016c431892d13c6188c49149e380b619d4357892915ce1d046b38b1090fb0df44c94841808a0532228c04708a11afe3b186bf0ed91dbe69a885e8dc713ec7278d8280b719d402d876f0dc60fcc35788d3119e21041c189e31f721d043a187451ace338c3948e710ac6155c7db88bf1b3e2334801887c9083234c1f986af119e270c33389e3084e3ee4420874093c7135443ec62311911b8e33a805b0d5e0e3430486e31846254a371c3f3071a18242a082c50dc621f421349e18cce1dec33d85571da11dee333877a8edf19d4357876e91370e3c0a985410b46199c55783f719a21d8c36c8e1f0ab619ec68c8d910dc91dbe0df876f10b221b443883f71386378a3b7c05b0cea1dbc467902f11a51dbe6e389530a82054c03a81791b1a1d146e38ae70c4625021bfc383071a0e3c43a41bf871a0e3c42c405b8cea1abc02d837f037e1dba052c02115fa027c2c080a502291dbe04285510ede37d4095889b0cea254c47c866707ee27844a585370c962a1475487630aae3b224f0c7c90aa202142cc8cdf153e3f546fe80991b751dbe2a880850cea367c4cc9009010a15444cc89e30b46254c467894b1216137429b81590ea21c3c3938455091516fe09b85be837f0dfc02d853d010a06fc3b789e11aea34d447583d711ae02fc48285870b621d0455380cd1bf935d647e8db5121d27861f783f7121d1dbe0df853d0aa202140b08db703360da40958d7513c2199c1fb876f138619e46f188cd0c9622fa4e1c53d1385278629e89e111fa253c3a185850c963a8a6bac1611b6e0da41f98d75084e058463e8085153e15447ea8dfd01320b143d38dbb9a3a122a6bac53d0e3a1c7c390859d1ace1cdc6bf850f0cf216c432185570b0e13e47388940837f154404286751b3e26646ba836906ee36dc487890902a20fdc661874101da359c0df4d75810a15444cc86751b3e35d448789091bca23026bac53d02b20fbc69a859d0b6a278266fc551027e012a1bfc93500b619d41bf89331272231c6fd8cc286ff367c29e8939118e23c41fb837f1bc6270e38e87210d7f359c6bf86be91370da41bb8383138636da43ec7210ab23b3a3acc2851371016e33a86af00b5195e3218d3680b7195c4368657071e054c02d876112a519463288eb48caf1d646ba865707e621f444d838310b921f638e887d1b7a033406a8cdf10d1226e21382c510b121f629e871d0e42359c6bf85b10aae161c738889a8caf35d43ac86750cae1d043a6872307e636f46dd838d019a290443e4dbb9b7619d26decaa710e136ee1f984270c4a3fbc7034db5870614f41f79025060a408a43ec0d510f9195e29e8cc30b6221ac2c3865709f2219a0dfce710ac606fa6bac53d02a60e3c81783f30b3a109c16288d295c723f4098894e94c7082410383be93c3330c4a748a18b32380a3acc93510ca40bc49c46bd8cd227843804675800624ac35e8a631f8e2b8c3ac80031142248429b86450ffa24b43338eeb0ce9228635e8a631f8e) (q (ReplayFast.packedGroup 6 0x3c3272bce570a5d3f0e22b84d10971396e3188e5a93a316142c489d08abf14f4267855f1f861cac39687410f0616bc2ab8e708abf14f4333855f0aaa3cba807c2c920130ddc801c9c3084d400629b8e378c8a199c71b4e8f9f7a18c43a0872b1ace3a3c25949e383e6278a634cf9118d21d027fcc1e308613fc60d885808097050c0254fef801e030a734c4d11cd13b060ae81dd141d3096234843f09ae2d947608c249fdb033c5044ed587e63b527f3c3f513b51d860a9838f0ec13f8e6c68fec8fe306ac3f84a3b8b0e132c51d4ed18be63b427eec209040a0d727eac8c311a6102c20388a31aba2302647cc8f186e092c2274c8f8416095c2274b2b991e11dc5954fd3871a18243338e12805700ac0124fcd8706199c3258fdc9f6f192c1c48fdc9f631034218474f8e9e184406582729f472d840798b0485032f5c5f9828116c13e6e06f8f9a98a7103c20882f8977f2efc18b8fe2862b0c546294ed7860a316a0cac07b010a061476b4183832a060c2974f9982ba07845074e858c62034c74286a49a7f1cac6b38d3f0a161a927cbc53f1b413bfe2058ce69d1b102c4294e6b83e210c21b6c36d1a99397629e86671dfd26160d58984947718c42488a3a99cf14f4735406580ca08ca3adc53d1cba2882284c71d0a121d6c6b385051d1901f60af807d19cd05d60aa837d02e93e3e30f85dc9c0b336c3714c558b22336c7944c1d9c0a14046c184a90a923a9a605c29d18392fe61d583af17f1018e11a823700c614ba5f7cc5518162fbc5d24c5598aa0aa415b8be698ab2e841518b9c979b003c003808a86033154189831506022f3262acf8f06060c5c62a4f8f977a0c145e04f7581ee2d827b9c00f000e021a7a5c6370c7a0cca10ac23b04293c9e1ba8f269e9307a405f8df29e2b154468e802100fa1212775c0df1dd506b60d681d29e0b0e5416e8d3d06c217fc68246db82621b6c29c4e6f82be077406d81d299bf02142a8859708823dbc66f84850272347405c8e6e9ceb19ac7d84133824204ca692c0071a4937f673a829481df048c0db40bf83d202fc4bf80ef02be056c5508fd49b9716142c3893a81df03bc05d8f049a4b028c6e540ef83d236dc1cd80850aa2066c78a814d002e00446ac8dfd08563d6407740bf9e2a07a404280bf0aa21724005801d1a4a3d2c1cd8f49029a066a7a4c0850aa23d227a5c0850aa2339c7a4c52b09093c560f480851e2a3d2c0cc81411e913d2e0f48f1507363d263d785db0406172410486250cba3c62709c53d1c253c7e38687811fd2254a78ac08503d22a7c78280bb016e34740428d069e1f0a7c7994f0583d23f52779c64720312f8e0f28cf2820f13640578e4f1f46041a5efcbdf17c502860d0819d00aa00e40504eed89ca137c0a64add8a9604fc56e4eeb82ba354c0e9811b035a36ca770c2c91c293b461958fcc9d9f028c13a4ec99ba634da658c00701d11dd62a58774809715240254c5b98b631541848cb098b70bf41808c5a9d8f3c1c75dcd69144112de3958d67096d3ae62a2838f0cf1195e0958656857b089c15e4eb58c2218341e24eb1897e130c23180e4816300b40584eaf864e36e2754cc4518b2091461a4be397ae2f6c12d8be097bf2f7c128824d18352f7e604825518012ece5f18bb309d22f7a751cd171dad3a0e33583429cc3184c1374e5982ba077c6734e4f8b0e13642d947fd89b61ff225bc4b9096e142c7474a5981be29640f2856b0ade131c724c52b03a539161cc8db689771aac6d384ba90e718c41fa82c910e526663a08d670e9a1c8c385838f0cce05541f883430d5606f6151842681a3134c4cc8741037a0342356c1c30382143428785610ac612ec6d386ac9bbf002400282f50b9a08da5e7c34d045d2efe5e78315177d280e6ef81ad1405389e3088d209c0f3ac46b8898c8b6b16d4198476783be05841cc8ce701061d9a701c35d0b9a19b478f4aa787ee2a9a33ec1c30382141c33e49998e5603b44cc46758dce19d43968503097103462d982d90aaa034252cc1e514b1168e0d985a28a6b19b475a44ed8a6a13b2546c10b151937ee30a8f149bf31684741434186fa0d026fac4df1f2d11b60aa846c84030df41004de582c63dd26edd0070e8126be0d58d6701da1a244d74c7d82b231f25a3c0a32065034628380d0837b15642d940d181a206f425b4b3989b63ee2403c4d30b662d1c3a042ff85fe2ce2330c0ed1ace1aa43558563100d16762f986608a130fdc38e87210b3a359c6bf8f310a11372e74c82949b7b1d042d94db5885e31125a9cb5301fe2eb26cec4e509c60bd26bac373084d2b9606a8ae49a2b3f143c280d51cc112d63a384b486f30de43a84c7b80de31ea674cd7f0dd23da42ac8e1e998f14fc0a984090cd61adc214855919a131f63358cd08fd314fc3f44c7b86f205e25abc40b1f892d1e39580ed01a2070c0e0850d1c9127060a981c2911714fc80d44ef8a7a13ba443c9c1110e0dc444546bf8a7a1afa429c42902a614f43338aab10a5031602080c495cb0fcc0e143ef9b6a0fba529c51b06cd1d961f98dd88c9f138477945fb94a61e122daceed0659168e1748a948aa708245ab446f80fa33a21f7c53d204a0ddc1f790230c6a05642ce84270eca19a42d185b50b62330c16c85590aa6331c37287370e1a144433d834308de17842fd82450c9d) (ReplayFast.packedGroup 6 0x57475b82d10a9e388455142d18f961e8c2ea82d10f81149e1b4868c85a30b4450c87b885a3175416887b889ff19a40aa873485a316bc3e184ff0a4e1efc16886b11015149e27f877d03c640643ca44ff8efa078c00d8015101a193c3be81e3081e06c42d787c3086e006c00a80e91cfa146c7f0852709fe360427d86430eee1e644468e910f3d13fe0068015011210dc00f85971b7e200c1698afb0f1e34bc18d84fe8f1f00542e78237186e1e3a293c8090ada36fc293832109fd20266c0832b09f51fe618f83210a011e461d184308efb16bc00a800d081e02342e385cf1ebe03343be86b11aba08dc3c88627043e1c143d447918a7a16ac3e188030ff220243a08631096d1df66b7851b1aba103c21b801f0c9e420c7f045af9d6e16bc0f18f068b5f1e5483c86431d6e14f43e18437001a007c00d801512fe203c2a484f91b02160c3c885af0e8a1cdc6c6877d14fd1e4626984cb0f21203e83c800d003e006c00a8a810c8a203a83cceb720f2193c2a48fe10f2a15242078437003e41ec6ae9083a106421427d8dbf1a5e10c2842c3290861420e21b84ff1b0236fc18d8430a0f7152429e8437001a007c00d801503c625fc3bb907b09f51dde09587b50eee1f6a83dc5830b621d1439b8cc914fd3f8621b800d003e05147f084fea0f33adc3ca8f0703c640663e38cc30e8a25fc39b8cc90f693c1e6b7851b21053ade2ea87b88f831e8c2ea87c10f713a963a08d670cce36f2327c5990c9d38de1fa8ce68f8316ac3e086b49b7b18c41fa86aa8f831ef421d84e114221f6c3e086671fce1f0a402c6671fcd1df6664877d02e91e5e16e83950b691e3e3cb878e8b2b169421d84e10b2a201269fc4b71b79322e12d8255162914162c38491191634fc35287410a0a16ba6bec3ed1af919d606a8631081619d43564d5581aa28225d8c40720c92e963188407176125fe00d8015101b03a46e847e38e823c1a2eac80d0f961f8c2ea8589101f1ac43e945d58f86175440786670fb5203e3ca8437174a1efc3d483910a7a10e43ed8d650802132c3e084830c4615243e98e370f8d17563e185d512fe203c3df8ba588ae133c3ed86670d12359431885551d492e761cc8811882210c2407c80d0f95175640687cb0f861e2c2ea880f07fe1e8a407d0790a7a35543d145d58f16203c3f181df07521f0c2ea801b0b9e005420880d3046e09d40748b9d173e0ab45d2480fa0f61f8a406c6b30fc5202e406864510211fe640887f9101e1e7c405880d0cd20df42658645203130fe6428285187d20267c68ee910111f8e3f187bd1d6e420c2a4800d003e006c00a8a810b0a1d6c3ed5083886e10e42414eb79d6e1f2a840c1dd1b6f05746db47e38f7a1f8c75bc3cf0d5e1f4a3f1ceb70f7d1e5e3f187969d6f1f0c3de87cb099e3b1c3ed44c98992124422b8eb6a0ff199c6b2c6890a7a359283ec1e51a011f8e038806f0fc5329e2998ca698b72fe4608431598b60c541868c5aa0f7006c00a81df02ba03a40ec507983561e8a327c68f0c9d41de340907587ea39c2839c3f11eb541c62a584fa8c9f16a40d8864e936716444d94c698cce31a2837c97f100541b605e808181020472835c5991b012d2e3108b4aa0d307347ec506782823dba575c0f515d532c60028cb09b8705046e14d698d1239c46b48f908eef05543358776a0cb14fc7ad50638c121dea830cf1d04e2174c17a505f8076023282ec8d71aba100446c4fe39fc6188c473505b81be238216ac3fd0cd60b547084fe39ae63f8c47288d711d2237c29e81691aba199c2c388d90d12100451d8f2f11c2135406f88dd20b3074c2be84c09fc735cc33488e511d2237c7f188d9080e276c47080df141e14ac2624fe391be161c29e86691c221a241fe87811e5e1c3426584d511c2237406f84c10afa22f40e9837b044e05441a1454382aa01c42a183751fc605e282bc23b193d37fe1e08fec9ae71abc47346578a8a37fc32b8678951f04ac54742d58e22055416a8d729ac319846b050558a9e07843a450538d66236a815c1550a7e0b643a087450e16363419f83031e4d348e3598d232056236c3578002a057236c829902b0b2a3a8c4735053914a350c71088e907ce235c35788e71a020ddc80088e29d470f3c46c4d6d82ba105c0ea4d2391ba153435988db0d5e34042dd885b11ce23a41c7854511c6000c71b88a507ce0fc46b688d698df0e547d8455d8aba1442111cef904450f266918ea28347068c1e44c5781323ac261bcc37193a31d411c8c56986f31bc6258241186d31be11d824d18dd0de60aa8378a0a3173433782f706c13a7601c8e9c9bbb026465f44b980e2115c06984d10212377425c504f98ee09446354bd397a609445f64c67844e0fe41d78c66a09b011c226504b8556046a824c53f18f7055463d47ed8b2e1fb279ecd4d1e7a35ea823c231055608bc2e780050919411626c85aca08719cc60450418a963602786c5971e1940fe044903d801e0302511c12114452146250810110a140e6819903d207109f640e8647105d09e613e8b5f04f22d6a13ec28704fa2f5281ec289207709ec5af5039a0662fcc1418b60a06b174c316503384ee031a019c4e900661d7e0908635060e1d7a6bac2cf1ae940960f5805aa047340c27f501f83ca3572808c1411a6d0d060aa83408cc30fdc3304f0d8092))) (q (q (ReplayFast.packedGroup 6 0x144c542844b007a122a011c023150e1bbc0188023150e15e42bb84df006600d4017802906320c9c5328ab1078e2b0c09984df09d224641d5842b156900be5568ab3157a096c019803100462a1c2bc857714da01dc1908ab1078e230c1d5802e80ef01dc5594035942e00c40118a87006a2acc03c832b00ed01e650b8aad15660964290851310f2299201acabd00462a1c01885770af20c641e38ab100662ab412e88c3075601e2019caad14660a240188023150e00cc10b803b117a00d450b403389be139404a81470065052e0878e4c806702545568023150e080c2bc857509c213945328033156610944318171118a285c5368241153a01640108087021e02aa019ca650af200c40118a870aee137c18c832715620f1c561803302672ae42fa86271a0500ce274803312320f3c4934095955a28cc144803105f6008c54385790aee1484289816f02962994016820b06320c9c1cb8ab1078e2b0c09081330c6a1b4c36a86e10d96099c04a83ab14a22ad40fd8d390335082e5568ab3084a231412d8abc82972a5c0118a8700622ab41928ab3084a285c12c88c48063008c54384df09ca210427284e30aee15e401883c705ea0f141a2840d155a2acc2128a65061623ba018c023150e00c450b809380763a62018c4e309ca0bdc5588031155a22fc01ac25d157900c60118a8706060c145328ed1158500a601d84df09ca0c940c6814a8047008c1098a64804729b40118ab3005206440188a510126082c5568295006e04441508423153900c60188abd0052024c0118ab304160ce45368191155a094401a86f50e360a5401b87d51d3e0814234823b15390ce60858294861f00f4542423b8bc608fc11d4213805200e45494029955a285c014824f006a1bd438d8abb157e2af42f185f90dd900d60498277006a084a143c34d106509367518d72847717f430541fb832229b2049c093155902ce12888bc81272af41288285117901e6536802f885a2ad2011c023005e2a7403c8a1700b22ab41268309050a2af42f181fb0de61b3410284e109be139411d803d150a114c0108abb093e28cc0498103016508ee55e8ab9047611cc55d423b955a0c243ac8abe80f32af4556824d050a082c26f88bd00f20a5423b8453157101e618489b9157d01de5618673157900be184802f006b178c55e402f847600bc37986c700ee2ae401a828714660c3c19c8ab104122a8c3ea8a17009e01e45568a17157214742898abb090a11d4082883880f303c403c847515750c3e1438a33005e1bc4389823b15360e4c0b7830f14ca154c0b88a170faa2a8e52882a115592a6e2128aac952f061c5364287847602b4105828b042b0a5445e4077842a28cc11d8abb050e00f40238a1714ca013c0808076850f1bd438d857509be15a455e85fd0c1611a4569844c842b1bd438d823b157a137c02185fd0c1611a43398ebf158500be10a823b09be17a455c8453146600bc1438aac842b0854011c023005200c450b8a6515272a4c53647d5806e138427280990fa92a4e26f84e5030e051a2a9c3690a3e148410482050aa62a4c5588a9d06721faa187c4df09ca1baa11ec5131c1501de11e8029061e05c403b821494b734247688d80946b0e0c2134a23871a22fa276c12b09d928066ed8cc28c3b35c430e485188ea21424f0c0a301c9272626b8b429367109c6a286a892ff0bec18083b9068a0e7a4bcc9f3087e280218aced706290ee65df830b06120c345e043b787720eda446c125028d0a0654b8b8c84f309e414046cf8592401c06786ce901f1914806450987ee1422406c0991a49202e29e89e08f1716343c541758a8a05d22f2c0a320d100ce2f28032900f161c82248038a8e31523e1c587194d0c1e1838a22805701a401547c182163f6a24cc4991d891946348865080071a5c00147bf80763aba377c2930ddd1ef60548ffa8f630b2416188da8f3f34142e58d208f3305546d547959fba34423c7c66714b51e2e29b8f3e88fb150423e477d8a8a3aaa3bbc1591ce9195e2d58a9a8ca319b4328464f8b223bd22eac6a51b4e3f0a29ac6910a69171e021845309523db476d45af8b2e2722123c2470b5e336412d8259164916be1238b2118d6097463b4247848e16bc1218245167516be1238b2f0496327a123c2410492091c59a459b8b5e166c7548241049231322d7c5af209e093412a8c708b5f30d4619825b1871166e11c823f20ad12362d485810a42075200dc207000e006c051848c8b2b28d42ca40838aa2020c0cd459583ae06bc136456382d23f5a21bc97b0c8a25e2168c40f01be3d7a0fbc12b1a65007e2058d14801b007c3e981f70f9600344c687411ace3fa43ed41f78d661ef40fb801f001a1f4c3e587db0cce3fd43c082d1071a1ea2168c7d30e6e36343ce87c71366195c3ca41f7803e003429e87bd0fa6406c3a08d671fea1f6a00fc01f0d621ef200fc6af1d6e1a3c00687c3087613843e5853d05a207dc3ed866707ee40bc00f81a50ab2158c2c088071e5e1e543c5859b20dd007e3e1800d0fb6199c00f42d18c4a1ec41eb87ac803f35541e08dbc801b17543dc82d10f861e8c2d7864f036216543e18437001a176400f85c71a02196c0a387db0c62309c6178bbb09d21f1a346c95b065226ea327c1e50c9e1e543ed8667071e21cc3c5464f83ce1ef22d7c7a30b52) (ReplayFast.packedGroup 6 0x253a3e3c86b07de24ec2c78985129e22d433387c7105613646b247c787de24ec7cd89430802276a3e2c12b02e51e367f683c11fd10fbe35983ee8ac710446e043ef893e252c49d856307dd1d9e3fb882a8ac7158c4938627079a238a2b1c94f10ea261c45a897f0f8e1f14358894d0ece24cc2c486670f1a158a4c3c94f0d62289c4a6487592fe1ac44a686830b120ea44848987116a14f433483d311ee0e6c0ef815d129e18cc79788751056134c26d894312663b642a88e5900fa067401c8137150121d60ef87c50f8e42047758874930f24243588e07129926060d58d8a92ff253c358894d10d6199c2008f968f1b10443e287c71f361e3443ac9431d1e24ca3f9c56d0af612b238dc0ff1801110e01b808887df24ec38d89190fe6249c1f7844310560b2443a88b5129e0fd44e18ce7084e25341c1864d11ed21d6493882b07e6253c4e187f7a0262332221c3ef088622d43fac1dd1ab9110e221894e8abf307c47b44438fe6249c1f989c31bb223321f7c7f3124e24244a783ed201e19ac1f687c50f8e20ac29e83ef116a06c40ae81dd1aa63b0473780cd01be250c6de86310abe1e0449987370aa20214243848b0886115428e8021097616fc24788f7142230644a647f394321ac445a894d1dfe253a3f5c6191f1d0dce1f6822706e635d438e87210e1635fc6f385b0862f0c2c18b8ede8e3724ec38d89190fd6249c4a783f519ce188c4a647eb90d614fc358894d0fd6406c3a28737129e37440b4840d0cce1df478288f68fd7253c3f0c98111691c6e38d87e08fcb02e470447e1921221ac4a6853f1c5e253a3c6c1e320da38b2168c1e305a11c6e311893a8ac720ac26d8d64874f021438d42b7856e0e76684880886df35742b142f18816035472d42b79df2296c6dc8ae6828b153c0f0815d0335007600e800b0312051211ac203040a121c382878d0fc2136c3f240678b520bd41788d9d0c7e3fc2009c013171a1fd41d380df0fe6078c1ce89eb14b2273c52084c5046a019c3f5836f1306261c43a8375175e31d415b8cb286df0e741dc836f1f822f2a3f9c14514ca00fc08b43a7971a004c0f183a6842b2dac10a406784063a647ca803b00cd0e9e06f816914b23dc426184c50ad6145c294846308c208cc1d387f30fd63dec45f81490d6a25fc3128f948feb2e3400981e301be13142318461046623141d387ea8fe7374467789fe8fd7166c04982468cbb082410183008b9323bc298d02d11f50ce619c8862898313547dc401381be264c00941d789aa2192009cb8d01be27ac52c8a57002614ac0b484c70ad615ec2be81d70c2e0f9c20b86b1028a17242ed865d0406082429883010fe61fac3fb8f5b0fe9004e06f89eb14ae2e340e9857d0982004c046811a971b07745c64993823600dc08c48779b9616c21b7c36f07020dac43b436f93260dbc43d406781be045c05d8aa11bca019a5c6c0df098613142be8e4894af037c0108de514ae3d725c3c6691c250cee113833a96ef2ddc1428fb496ef31441448b769313137c7b58c22930f262c4c384d513112b3e61f827f159d06560cb81948bfb001400780c8809f013c2fe8f5496f309fc5934b258a2e14643014b218d1e0f1a4f5c43b13d52bee5c6828319052b3e61f827b18952afe55f8ac384fe0a145f94abf97ae09ec5ea4439887210ec25f800c8ea70b8c3a94a9d813a2a7255ecf1b043d2aee55d8c7f050a30f255dc27f04f6311255ccc3104f630ca55ac28504fe318a4f5c439098e003235fc6bf1dbd2606746886a8dff006437f497192e227ac200898095673cdc144827b170d2ac65598ab1178d2ace64b8ab186160bf45e24aad85462de2551c0170012032254ec03701910bb62ed866d00420bb4320414d801600740a6417f831e3bb40bf497193d625c254dc54b0b3235e4111906a952f05840cf851906c1214e429885c952700240938d2c950f345c2cd4a85802e00240604a6d800e3262532c18700720512139ce4104e5147e290851f06c1294601d821a9467041407c8b52942f170473b49b99a2e257a4cfc0171f6521f6335868102b239fa43cc3bf1e8a0f12420cc5b17f20eb45fa45639eb205a40ec856320a23412237c39b011d01fe0f4807f033109660af846e84a7210412982591899210664f824f18b11f560698e5a8ebf101c67347599146230c4678e0711811c6e2a88d588e2710341cc81e9086104562be856f017a037c256803d02291bd616483ed159d1bce6c68799025605d2378c149111a0cba376c2711dc609bc0da8580813f027c68646d59376346c69b46d3864236e2365c0a301d11b1e36380fd020a2bd2363cb0501f62e8230ecc07161603fc5b2460b8c1633fc43d460b99fe21f22fcc2e70c81178e2cb89ca88f72bf40b5847a8aef19646c145318a6234ec44f4553800e39e21e4c16107920d9a289ce6f1c71138668b836687270e4c18a44858a7a191c44c8cae884718744c6439383120c0219cc131124d0cae0d5899e861b0024045430583d2058472243038c8a23da17bcdb303350a862a38d3a8477228c0f088ce8427152c69d41d582ba07840ea420b80be3dda0fdc0270ebd05c6167882e82670c34185874a812b0e5c0cf403189c6137c0184079866a1a8442540778206347a01ac191011d00ce2e58d0480631a8432d402f8b3622f2014c4df0a3a)) (q (ReplayFast.packedGroup 6 0x1c0430480730ed61be413141078596041a4f6c4db09b227b24f1c1b913c51dd632186450eea0fba120c25b04822fb2557c6430c8a2abc1f741d981be33f429581d89b831a04344891c9b73061c7024b4f94f6251a4e9c64513a52856437822b1219284e2c68b4e9007033c5d041939426064a240c5a512b6200c2408a149b6f410c6064d47803e249265ec54f1d650dc6453837111512c2647d83711219277e58289df18111c6e584871b16c530de65e8c369383351c4e04daf8cd238ca6ccc41f1b3136ae40e85391055369e22284e09b3b10246ea4d9589ae3652587cc29181a04145874b4f8b1e24ea574c3d911f91ce607e810315d104060808b4e8c171ce43054d9990de18cc42b4d8b89ae24e26bac4c50986145c2b585ba9ae335cc00188a49ab717046ad4d658bde0a4c3164d5b8b9618b255ec611051e17bc55e4d59950a06da0d6c163035935563088d550e7509be206826e9aab1a3c376428d851a0a9a69fc005207909c613b827099a702741468f0280af023402b8cd2818309dc06045c3909a01cc4f9421d843a086c2e18f1a85e73d3417942b78a8e0ada69dc8d1044e243269cc87100e224e20c9c193030214ba0b8c171125534ce69982c9058a2062699c8c5058e208a696c27704dd34962d48e568eb31d644684d1591be132c47046cb80be1b2a688c5ed1d4d32ce659886a992f034c4924977992e21ee1f483f5123d212640a889100e621ea41ac835019e03544244835906a034c4bb4cefa002234266cd001127d32ce438900110dd329e06780d51051327e4a0843f127132666c7886c819718446fd80cb04e9325e4888401125932563098694991f153c0ae8e2298fb00dc81f4c7b94a2086c02281988ee73e843b9821a98ef10447fc4c7599120192638c1e31ab9318e2e290349827056c3b442238a9635e411190409397124c60989ca8977102c06a84ba98b704947c94c5981721da40ad815f0fc931560ef815d1b5d028605081d88ebb1ac4473447d8eba11f2109c54b0426360a423c40918f901d662a883700ea211a62ac07100de268a628c42f1ab931363888378978b33ac5e24c4b8822078c1b74c3f881e10c261ec40f1ff119b633682eb1ab530e61a0878089c313845374a7b8c6213340698a7a897718c425d4c3782d629ba61ac6730e9530ce00680df13d530c67d0821b0a961dca617c0c70b2e37d23bac5970ee92f3e0038bce955f050c2cb8aae984f37fc7384c259cce41340a24c1f8cd20ddc67b4bf98f0236f25e7c49715a52f1678883c497833a7440145058996141250fc439143d14c6805853080ff0e6c03f40318bd600c25dfc3211929179608785e495d7017c5e7492787de249a573c54b15cd0e061c0902a9103139c612472787ea403a36fc40d1e0913fe2a284fe8c5f0814823455b80d2323a098c1311f6d11c67848fa301f22baa21ac09d20610a8e33784e0842718ec10940519ac6156c33383f10d560e3c21381550b4215146ec8dbd0c5e0a8c741870f0e161b7c393876308b201445528eb908e2178421a41a3836216442a385a509be0b740b4841314c6068c394c69111011386294866d1d15068e0d1866f09c106d60da84970e5102560b0809485c70b8c72345af828616ba2d1c1390b450bde72382f6814b169c33780a49777134c3188d3e8b6718c42d94b9d892e3dbc22081391e290bde0ae81dd1aa60bda0d1cceb034617725c6c1eb1a010aa61548aa695cf04fc2d7495d877e3d1c1e245b3899616cc7a7474792ba004a2d9c7470b652a0602484868ee735e43b94919923216ea532ce6f14c929ce1cb841694cb07ac0ae8d5314b200346d98021027a05124dac1ad0025252e4a5832e8a3f0b746bb835d1cda147c1358d171369198609e821706590aa6154866094b7037c7604a57958a3ccc635498180ca0d8a4a5cdf7065901962978d1700c9250e5f38c0904962c1248cc56f03a51c263ac89628deb3b6407180208a87037c6e8422b859215141c783ed02aa19a42a184270dea33dc38e871f0e161cdc6c68343154a3c9c63d822b0bc21c24183487d80e2134408447c78c6213343e347099c361c223e3ca731d0118ce0dc81ef00050fbe4a187c710fa22d450c891903be0fbc49d858f0d06260448486690d66252c29e83d311ee0e6c4a786331e5e136426a882b1b6e24ca4c0c7c710fa264c45a487d8d622604415894d14ae242443e894e94af295c3e38399081a10c44a7894d0816296a52bc919129a253c20186b314ad26063e386b3129625341f7893b1e922604499891909aa3eec3a08d6714ca24246cc894e94cb1c4c3e34981929a29944848981129d29964a686830f8e0fbc49d858f060a253c49984030cce15043598b951295296e3e381ed14af339c4a54a0d84ba3832505c40d05ba1e5c4ffc66d06c127a6813811a80ff04f403f499383be2e7243bcddb1c9d1f1e35987c68fc300147f747c78d622534435894b0a7e1f1c3f0894f10ee38bc48448778a7e0fbc4c388f7132621da3f0c94f0fc2252a4c9c7450e6e25343be8667129d053e1c2814e930f05a46e8840f1e0926162bd857d07851fde63d8ef706f11f1e3e387f70d6227a24bfc3691dbd250e358894c8fef1fdc3e386b107de24ec2c38c69141921d60f185628fef1f1c3588a0a8f8f24644a5889f0f8e242433486331b42) (ReplayFast.packedGroup 6 0x23fc72e890e9603283453fc42f180528361fc8407123d277e48583f9123520a64a8891b07a623e2406c95312a2242c3f4886c8f53277c7228b0104ba2f8238bc0471db51bde45f88cf119235ac46346bb976a09145dc40b78d6202da130c06f04c11a96469881911463b9c4684261858e033c582826117411a1e40b881f106220a46538ba48d0b20bc40f87e9106108c61188bee8caf23ec80088fc8c0b33bc46940b78d6602da1f1c80d01c909867b98fd882cf08c411785cd00220bd205bc0b702ce2864436895312a2233c3f48c511215053e29f901b0e8a363437b87411ace1a041b482c700de053c0bc83130a1e098435282b51b41059e05b8a1907520da413b841f141a30dc1ca81670f9a234443787d1121a2db429e840706f21c2c38683e30ec61e0438b8cc90cf639c42f086050d0e1a1435d4167885e283405b8c37072a195c29f901b0e8a36341d48d6f1cce054452781668caf2864290c75f10bd059e6b7851b081e3d7c1ca83691b3a0fbc6c18167003636e20b3c6670a7e35bc29585210a36365c3408589081e298c1d481670f523f5440c8d251e5e0b443138dcb0cad059e3338d6f02ce3d5c2c487e9103e29fc1688dcb120e3a3c4814d9d8b120d7a6a6c6670ef9352e2c4885d0a7a352c7c84a0d816e103c4698c37072a376c4878a1910e214fc4aa898d0e8a1cdc6c68a0c986f286462883a286bf199c340835e92b3255445c886f198e24321afc64506be1e7242ac90f090a23f223ec845119d09f613e89591b9d09f613e80bf0c4e11f2362c53d1b3902de6a680b7119e0da442283951cad02de21783a91cce353409880b7072a1b1445d885711521fa61bc84070e1a1e0472a46c58b123bfc36246db9fd21c446dd46c5921e21c47b48de11b7504c64aa8e39117102de42a86271a9a0e8c2158a63085e0da42c480b71176215c45387a31162199c0988ef307de135426588af11663b146e58c370696261205bc5891dfe21c436e89390b121f6c43887e90d8a1b6c09580690a92046c08e80b700c2122a6a6c855017e189c6a688cf073225641cd83691b9f234c46888bf1abf14f46d84d4d873221141cc839b06d211f623e88a7117222bc4588f431ce911f66a688fb121a2db449b847d06d9353673b86811a9a23ac29e8dce9a9b357c33587810e1a353273bc90f11fa24e44a086691ceb13547794e6f91a621644518cc71181215642a88cf10aa10bc1d48e6791a63f544e9cce711a1215642a8e23072a274c42247f78a8a1fda4e9c8551c460e541b4853d1cb226343a08d6713a622ec72dce2f11513966486882f12aa1fdc43749d38b12274a711c3691c46395e43688f9116e25444a985451b9d388e1b48e231176215c45388b91133199c44c4e239c46255471cce8d10dd388e2c4898d0e82359c4e9cfe910e2388c41846db931a1d1439b853d07de197c4e98645181a097476f88fd0db621c242ac36907360e6442a8883919e234c44188c09c6720cc787485584fa211645b89511e3e38e223dc47b10aa1adc422427d8a7a3d0c719827d1c9322ec4548e2f117109f67a1853d108e1d1439b867904fa191c79e890c908f14f42d8898d0ab2155c486884712a9360e1928327063236fc6c14b03848a2c0a722c9df04a2093c5864e41919e22fc460848511a138e64858dbb116d38ce47588a71e7a20724e9c3ef19861d1439b89d30ced388e03786c4913322643be4e0385d6380a70dc39b0282152c16e8e2b012a0cb42bb89a88e530cd439483308d8b14fc0a986c51ed11ca618f90228a3f0e443f44219881a0e5400ac2dd06ba086400a8fde843335dc135826905ba1ca40b5832d065e050c09d86590f2905ae6bb8269134e298c10b821902d6147a709c395081a0b744c28d771c56189c7078d031f95383e2fb84ac93cb0e54198430d80220c3223dc5b10e8203b46bd900713c902de05d80b708f62a82706c1f118dd382e01d8039066938262f184631c1d144e0ae81dd0a2510ee833843a9c0f13547dd4bbb81a62eea21dc5510c46165c22084f9087612b480e8627185d37fe6ff81989adb07746b64e0581be41623b4c2c706f63002233c9e719cd05fe03d854b0ed206742e885db08ce19c40bf4db79b6e30026ffc19d0aa2022c004803b14d526d60ef85628bc7137c2f147479efa0efa0b1c9b50a56058c3a349b581be354c4da4df7a0c221e26fac3a5066127fe2098e86857b0afc15e42e185c227fa6f2cd030ff1283622c8069141a091c2178942941b283422c4db981320a526d7c64302560cd26acc54b1b712ae61c49016892f026c6ac4495892e125221dc43b157127ae4f58de4910f0df46d74885910a221a15bc591056d379e13b87b09a231acc8124cbd83c232f254dcd9f15352e762548d10836b00640da4a93802e2a4a55ccae7173916ce2c385b2809f092c027417f807205fa511c383144522060ee8eea8f8f127c440463381a61f1a2ecc41f0c650bb62ec82ec956b2ad455c42a18b220a8219dc37b0675376e155822f02ce39f232bc657119137561bb88d6897318c425c450987ee14220fdcf7f08b2330c0fd40a182ba028470b4dcb817602024cdcde91f7a250483689388a131c7428480ed1ace15642ab899a99fb21bc602cd8f11711dae0f48dc48df305746e146f589d23012131c15d1c8e020c37a407386f6))))) (q (q (q (ReplayFast.packedGroup 6 0xd0e1c38da4856b2b2c5648064833b2b1c562806482d7205c4178eff105905664a9807303be22ec41880cf058e25542c487db01420034211898d0a7a247c3a1874519c61cdc00a88fd070e191c5638ba91112328433c83e31272197c3328efa802b00342068e03002a0b740b5894b07dd02863598073014207c4130819d02b2243c61b885f174a14fc80d87411ace00342078ddb19ce0e4474082b518d505660508261033a1d7c0ac419d90de14fc72c4159906225542c48828814301cc0ef88450a7a39240ac840b080a243a039c00d01420674039843108221a9442c419d8d6602840068811033a0d0c006836f072211ea1b7c821102e20bc4168a27106106760ce80a086870284039886f10e221b42c4819d10c21d5c42b8563038b21741c38d4a833b00347d840c399b63932050c6b30142233c050807310b223444608bb111a5028605080c3174a242a061c073001a1da434240a1801a01cc130843107ce103c0988ce7018501ce039800d08620f9c359807d919e234467388d280e71acc039800d00fa10444da836e80fb01cc1a1807d07ce0fe420e83e707f2058400680a1116e20b44a981ab1caa033c3c286e9038a141c21d88f91b8a0fbc3998683025618240ce8551126910ee1c38db0814300342c480a1084622ec83f84d90c4e22c2050c53d07ce058441880a11b8a0fbc3998683025618240ce855110490fe648f891b19ce247203ec07d07f2107645c882f1d7a25521fcc3f9116e397445d43f983560fe4416878d12a50fe62c489fd07a61d5c47e40a1903a0e1c5da407d8686246c455891d131a1d046b38fe9123d01ce359841d06860034039870902ba233c468881911860f4c2c488bf0df227f41f783e711a641fc39984db0256231c03e8dfe80e710741a1800d00e623fc48588a902ba16a448685890a7a1ecc40f87b507f202840ce83e702563d0c4878cf520fe1ccc48284db07de10ec48143f98b12154448184db20fe243a039c37b083a00341fc88b9105e34ec2d482c700e6203449b43f9801a0d0c20e884706f621a41fc83e71e560b1c1138a5700e6152c2a883ef200224e21fcc3f90e7921a640b8ccb103a0fe437c8ca507dd211e1bd882111560b1c11385a900e6244c406c55114ad10761a1800d0372107421846db870e0dec475447b858e30021a1c00d1f62286400686b308620f9c1a1847b12ca258c673896088f7003450c86b3068610c41f3847b12d625a4673896c88f7003423d854b09be0dec53c8b728687220c006843107ce056623e88470e821c2c6b38159121a3fa448741599e8605641bd8d35194e0d0a23dc00d1f6211ec1f78a19001a10c41f386b3117622e4441900106f622a223dca19001a1acc21883e711060fbc29b847d08f61b6c6738769121d1b6e41886db103d09261248be688f7161423d46838cce191444e8e548cbb161c6b4414f9fca1972006c6b30d62003205bc8591b1e228a006c0b714fe00341cd8395160209840a7886f11a224344aa8c4d1ce5098640688ce829f02dc53f800d072a053c1308b0103c616243418cef0f4e234c4cb85451eca349431388c913b6135446589dd118d1a0e53f8683016e00341ca814f04c22c040f1839b06d221a442f87b3121e15147a1877b0c12240c3138d25120a30164ed89dd120d21a6006839514fe053c13081e3016e30cc692842b10d127ae4a489dd81be25164f58e0490d318bc7168751840e319c632432b8a7a21c4739877b0c4e1e0430488670e1a21944ed875110d205447024261801a0e541cd8a7f016e1d64130886f12a224344aa8cc7117109861ca839b101a0e542c48261065622a43ab890e86570cac3f488ba84c30e6c4388eff10ad003653f814f06d209841d189dd03c610447cd800d12a223e44a9886d128a191c2a28e1c801b00344aa89470cce10044ed8bb98c4e24fa006c00d0b120f4c3d788fd11ea38b43338e8f1b9623c24eec26114fe27744a888f912a621b445b8d4d135e1d8a4eec9dd10de30144aa49dd8b120f4c47e8757114d098653f814f016e0e6405f826111d60f4c486426187322c04130836913ba254447c8bb912a5277629e8c5112aa277449b4c518a7a1a0c1e988fd20c623c253fc0b7118629fc1cd839518a134960038217017637f253fc0b7123602dc48e8a7f016e23b40a78369073202fc47f89130cd23bcc26a86271229053e3598d25029e02dc46088c3072a22fc1e986b111a134960a788cf1a4a053c35880b71186234446983fd20c93496358814f016e33be130839b10b1332e41783d31041098646188d107a622fa0a7c6b1029d030e418887104c222ea00cc01900163b7431380c2994f089c4874ca5a00220c20a7c6b3029d3146430891d123e1fa447f4bb987fa332c2838db096032834200890e94ff218448f889911d90b564aa890d11f60b54437482990e214fc7929048829f2c041ca80b710520e641ca814f0822388a0a7c39506d2053c5da82c7177225542008a7e977316241e98c6911f92ed641884011769053e1cc839510c2208448e891f029e23b239ec2c7044e1cf2580c0b7160220b448589df044e0b1c215873d98da1cf41558c81194a0acc5d54b01885602dc5808bb907360b1c342c68510252ee661b8a0d177130de163881e97730da41638bb5905e20c46af881c960302dc5808ba5921a) (q (ReplayFast.packedGroup 6 0x401200ac75711d1003606c86b10d66254406c86b3001a254c340807300fa21d445b80151236326406c86b3001a254c039807d10ea22dc34080151236100c739877f19c607a405f8dc5126a189c1f7880f1279005606c86b312a6199c03980b700fa21d445b87cb0e2621b420581531556334439885590029003606c86b30d62098406c81790f2a1acc039800d00fa277c485895303c6394c3c0873721021be435288ce82f3036435986b108f9036603e80730d6200340bf81e30ac61e540b980d912aa247429e8e730f021e143868d7f02f224dc3138d87127d05e6486908110de0de446840d982fe1e54039800d03c601f42b181730b12086406c862703ae14fc170868102f2394c33581550fd21e0479787371b1a0df43cc8a3f025605dc23c88c685c305fc039807d0f2a078c2b185890432036431381d7121e250449c837d09aa2e1c30488d283af21c443081d720fd03660bf879500e600340f1807d0ac605cc6928c330c4e0b84195835707de03643d989051e86301206cc6810a7e1624729866b0fd21e0479787a711921e64265813b119603644a243578b123fca195c53f02fe1e5403981e30c4e01f42b181731a4a243c4a087d711a6329c443870f1afe37a44f542e1843205fc3ca807303c601f42b1817310e2217c43088590d02199c1bd832a843305fc3ca8073001a078c03e856302e6420437c862706260fba0bfc21900e61ac40bf891d117206ac03e82e112aa199c67c84030f0a1df46bf886f03d202fc6e2893707de189c77484d5127d0b8610c86b102fe22e448e807d001a24341fd82e10dca21ba0bfc07304320d5c0f4817e86af003410c8fb102fe0b8603986b1043202fc46888b9121a1af449b421984320b841a1c34308ce339a1a1c3ff0de50b86170807300fa07a405f8dc513fa189c1f783e7062716243228e3d12721f0c4a042198b1201f4359807305c21c4c10c83ef113e330c3a18ce308720052170c2e106e20c4a0ebc1d710cd0c4e03e800d1176243c202887085c301f403981e913fa0f9c6738073017e09f646988bb121e1af449c419d9dfe229a0bfc7950d6204c20bcc903120a14f47a18b9482c70574761407d8d6601f43588951119e23e41c38953016e36c4200840b12361e5445b40b780e615142a0886d017e24d203ec073001a05fc625807d02fe1ac40b18131038a05e405b88c280fb05fc35881630f2a067403e88a30816234a0cec6b10f2a04c40bcc98d0e82359c0bc88fd114e2c4442e4179931a1d146c687370e86338c29e8589001a0d0c1c386470e7a21c474b8ce5111219e433b83ef02f204ac49c866500d209742a4824715620d5c0ce417f8d62058c0bf82d505c207120bfc6b102c61e54189813082e72c0450688fe82c71b6c13e807303d2003421883e7017e1ac436283ef0a9605cc2d4816302ba30cc7598d5302fd05ce45c88a702e622ea36dc07303d20034218840d07ce189c05f86b10db6370473887851afe1bdc47d88f11c0e23ca37bcdc10dee23441e988c28def14f41c3843b0ef6182449b46db838a2552362c07303d2003421883e70c4e02fc35886f70d8a23ec4788a4b11e51b1636285330876192c49b87c3127d1b1649c8d6b128109f60dc86b104fa2c2436d88bf11821b14469479d90fe26746c7896088cf102c20088aa87ff22ec1ff891e8617119c185479580e6003461e477d82a610a4668476f8ede215a3b4c59720811cfe719859a8a73229c29c88568e7b21c429c88fc8de7247c43887f11175101620286e58a7a1bcc37287452042390a185c8a711f2214c47e430997960c2418582fd17791c2606780d3116501ce3588072871315141c446df87223a5c5274389871236c2352c37b0e024004503468594020fba16ac2d51239143e18a8cd5077111ee42e837d11d5119e4758409114d108e6758afd00420f0c1778bc487f304e409443e383e2119a1b8c53d19ce102c72d431390aa0b8667382e1080e23aa170c98d090a1d1442f87371a99071648f83d311f905ce1b88d5e82d7108c48f840b07f102866d5881280e7028446886b3014205ac4698073119e05cc0ef88590a7e406c3a287370b1231a46a688c3130e22fa0b9c0a1119e234c77f88a282d71acc05088d31182101c03e415986de077c40940a18d660282084cdaf02e502860508073001a05640f8816b05c20714084886f058e0e4464e84d9177107160f8841110da01bc1638391165e326c200891b1ba2261c02a814b11f2291401d8bc706263112084c16b00e6056400680a103e210442c48fdd02120b840b48bbb0b12071429f901b0e8a1cdc3338c6907221b743ce87b9122e244c1f78621054629ba0e2cc6910c104260f882e11ba2261c06681c50a7e406c3a686d10e8a1cdc0378589058e2eec3fe810909b2353447a88f1111e23ca170c82f105a204c2c4898d18d21d144108737130e353440e416b814201cc0ac81f102d2104400688710fb620c44aa895300de14fc163901b0e8a1cdc6c68391149e05cc597850f1d2e04ac7b9877d0c8623f44f28e0b0c420b8416f861b0f290566050815900e6077c0b588b70f4622e42c4898d0a7a31a43a187451156338c39b80150686229a0b5c07303be05ac0b083e312a221dc5dc43e387c6102c333873f07f10f8e006840d1dfe102c16380cf19362eac1c386df11f1) (ReplayFast.packedGroup 6 0x144c0e88e2c8273239440d8139027e236c0fc8d9f11ce06241e789ff11b106264728139103604fc0fc8d9f11ce162446d88d706e622f209fc1df002a080442d88d711be201c45e413991ca14f440d88d5027e237c72787450e6e363409c81df002a216c46b8175090a3e24657812b11ce228446e413991ca206c09f88df1c9e1d3439188d511b6062409c88db04e60f644734273882606c42d484df0b3209ca0c4c8d511b60e0c46b87b11c2904fe46a881b11ca165c10088db03f2088c09c8ae71036080446d83830f561eb40c488d71ba2168c06680e111c21ec4269813f084e0a661fa88e8831306c42a5853d103616a426f848511ce1a3c50885e3185e123c47084d305b21d043a2872b0e6e32bc32184fd09f206240c388dd06220bfc0798e688403077c00a885b11ae3e2410088dc84e71a3c772420f91c6083c1398d0103ca206a139c2731ae2414a139c8a520a6238c107881b03d6216c4718d7311d208567fa8fa70f02190c6c68a8f1a6d083e10a88a504e6414c0f08d2308d216440ae8add1ae6151c82a86e30282083a139c8e910b635cc35988db04db0e3c56c4219987228f210ad05303af075c474420f87b223520ebcd731fea0fdc3c38723202622f209fc71d0e421cac6bf8fce82730f2c46c40b387a20f5c488402f8cde17342e5813f02c2152c6cf84df0c4a2a6c05981d706ca0d8c1078e3b0a5e00bc2328139076209ca09cc5d10b9e152c2cc84df16d62e7482084fb0d3e04e46cd420f8cde058426f854b03ae0d8c1b2829b117a083650d8703076235020ebc66f1a2e31d441d40b38c4a2a6c33781610a96137c1cc81d71a2e0d341a385710ae60f0c1578a91056a194c0598ae083af189454d81d70532189454d883b03af189426f854b02c238ec3508a9b0b82166426f84fd2082063468d87050952355410a419d833a03d407e8b96833b2ebc0818b5082ff156c2278b231635056646d88bd11ca237c474815911b905ae45f88f911fa23cc47788f102b3161c26a8fd2827f04fc35084fc8263172c052849c821324b420588ac820f09ec5aa84e9170101be1448283178613a46414015802a0034083806f072a1ac447388fb07a22472077c0ef1a5501be3588107002a01bc1f78585123a31a44aa406f820e005448e8109026201bc0838015123a255463b8cfc80df041c00a891d021204c443788d1105e01bc00688e705960e4420e8411165e326c7b983ad04da31fa098c0150fa61f3c2a5876b18aa1072084c91d001a239c1e888fa820f1ac400a810718e204c43898107801a16ac0838efd02123834206839505ba35dc6cf83ef0a661614661874319c62af44a54109820e003477e85ab1c1a00340838efd002a10346bb83951a7a2d1c16e8dcd130a131c70d83ef12aa20bc4a385851775041e358801511f620bc4aa800d11ce234410682cb020e21bc0378385021236d4528842f165d042600a8955020e35740984107801a0054473882f11a20b2c47d820d0732041c00683870cce37246da8c3107dd041e00688e711f623441068c7b070e2f6a05fc283190102865b0828516b501ce2a58072802b041c00a83ef014219142c48cc30e86355c1ea80bf123d0286084801507de0564322800d081a0e5469e8d77002a0fbc299858919861d0c671879f05ba252c05086970e9604ac3cb85c5041e27520acc3ef0c8a056434083ef0c8a162466189f10e8505664388ae30e950426050801507320c1408481e908620f9c1f780b70a660f5448988c30c121a0a084c71301430284083c015001a107c77840b787aa247a050c107002a0fbc66187451b1a1cdc05b80a113260f5443088c30c8a1b7a083c0b707aa208205bc0a1132600541f78589001a3bf4661874319c6355c39e86811ddd028600680a1114a206c47480150d0902862d580b703e202846378395033902de0b0801507de191400a83ef01421a5c2d5874b025602dc0b5836e816f0e5450540a1802a0fbc05b8cc30e821d0c67185390142401c39e40b7873200541f7869719861d0c6ab865f0c8a162405b80bf8d021a6a05bc83111a623f41c382cb1941005605f8395020e042463b80b7001a162400a40b7820e003445e80bf02120e5463b876b081a0b7471580b7065a04ac452851f10b5042608380bf0b1200340848efd11d231a446c4109820e02fc2c4800d0b5600541ca800d081a386c7354107817e0e540ac8c770212056405f800d1dfa05a42088395016e15bc2cb81db019a0f5441088c3020e245205bc0b71bca39b2084c159017e26d40068efd072a26343a287371b1a0f5441088c310c2042436f4159817e05640bf876b0685056605f817f072a05640cec5ab03e20f8c21883e70de5056605f817f072a1a5c2d5816f02c2370c0ac816b87aa05ac455417f881a38ac16e89a71aee0e5434b800d1456137c05b832f0cb2384c0bf86930c5905fe30886ec817f003405f817f11b20f4c46a417f817e05fc00688a51dfe23a20bfc00d14322354474889910b502fe05f80c787ba0f5447640bf817e357421780c681b30f7445f40c7817e19b450c8c71018e162434b8f8309f20f7442e80d9117d05e626f8597017a40a206cc6dd11e1031e00680c707ba22fc40e88f3059613640578b8e817f0f740ce88fc816f340c404407d96ea0a9c620401591b200544524073827e))) (q (q (ReplayFast.packedGroup 6 0x1dd471e407b80f60824101824d07360504196407b8872058c57386b30d62063c0f4800d00f6316405c839b073201fc54f811b0fca04fc0af80610eb206142158df6830b152c26f85730a5e3cd4254876880ff10e41cc839b02c6165c35986b1031e06340c28db304260fe472381b30eb101ee21c81630b2e2b9c2a584df0d661ac40c781e9001a007c08e807b07360e640c687731b0a084c79a901d1da60bdc3ac89cb1436065203dc1e902c6047403d811915ce003400f807f04f210e40518c13041d0ace358818f11a1058e0b1839907361acc358818f1c81058e0f4843102c61ac41f781e9001a37cc359818f07ce234418988ce80ff152c0f4800d18f601fc0a087290cb2087a0b1c6b1031e058c1cd800d003e0364468416388721acc358818f03d200343d38df311a2233c4648163118e005445184d50a76230446984090cd601aa153c5f71659095613d8b12831f0a9c1cc81e9001a0954218807f031d0a9e0f4800d054e27f403f839b031f3e940c742a783d20a9c16582b5001a007c5b58ab518821c14122823f010a2a3415942cb801a3e5215ac1e9001a17dc165429f8236356c1164063853e018a12ac1e9001a31ec12a42b398762e9c1598c4e854f0aac419811a84ab10c40c7c6b103d2003400f82e1056a10340b0830519120a9c55d8b9d1882166c567825f04aa096c1aa835b18922a2c61d8b1518862604239895f05fa0ebc2a5818f0b9a16d44e242b5856a07a4825859a85c3003400f8b6b0597184456842b580f608bc2cd42af87ba0f5c49542a5801a3f2214dc5971f0614020e7cf5f091a073c66642998f3a26fa0a7cc8705122e0a0a6c625003d007600e824d0f75007600e814f0f5d007600e829905360a940a6902f0f410a9615287b68537007414c816f0f5e16ac12682af03e60a6c3d042af854a20040a6c20704120532152c3cb0f5d0a6614c87af0f42081c10483cb029a1eda14cc7af003a080c104879307060a6c3eb82990c860e4a14dc383040608243eb8f17053314f41fb86be829f0f643e7414d83622c8200ec2990f921abc0a7801d1a0205320a7c14f0f5d0a663d782990412080c7f2831485331ebc10182090d420c52139c20704063b745b5801e849b003400f87af0d62081c104824d077e0f741e887fe849b1ac43d785db040608242158f830629083e21c82071e0107ee0aa837d03f507b62398b4083af0a446f541bd8d42197a0acc15907e60a920acc97307ea25ba09cc71f1af90346299877f0f02338c39b831709dd007e00f88db0532034200fc0d1003e04e445281e311d24174474840701a104e6474840b01a3034435988e50d6206f447340d191b603444728d73041e23a40f6900081230dd404840d1827216ac46d801f02b223640de88e701a222944f1801f0c46237c68a84d5074e2372068c8e7003e03440eb8dd101be188c68a41d791d2216c46b86231332237c2c38f90837b339c474415991b605644748d690b0e188c46f4139827223a20acc3cf11cd04e646d801f0272056445281bd10b625d406841bd8a7e0b643a0874d0e16359c39181d7037a235c4ff8e7311b1075e35486ab0d021a2433588e711b2193446b41bd82aa0dd40de8e8282b316ac46d81b902b2216c0f9853f19d210a416c87850e821aa455380cd0cea0acc47084c31dc62fea0acc13902b2339c473415991b616ac6cf88e31dd21d0455380cd0cea238452089cf02b104e646d88d50272235c0eb88a50a7a142416c8741055228d20ebc667107e007c068885b0a7e0b641e5874111b2359c6e88dbd20b504e646a801f0cd60e041b5885b0272229477980d0827323543358cc106da22f2068c1dd1fc501ae2c48cc4803f075c472801f00d6235c00a81f50272238c46d80d111ce0f3c46c827311d10346474881b03ae239403588d7002a236c164801f03ea04e44718cc30e9a1c8c2c28c6907ea236421381330c9a2352035c01f03ae239429e881b00d622940fa8d7b01da1d0480d875c80d7075c472801f0272238c661874d0e46206c06883771dc1007e0eb88e50a7a007c257881b049a237c2c384d91f1a1d043a28d670e6e363414d88db002a235c4748e111a6a23644528a191ade216c0a88f890b5a332451f84590bc201ac2038f130f1d0a6e0eb88e51036093446f84d90a7a3e343a088e91d8e236414d900711490a6e0eb88e51036357439388d6849b075c126841f0c461ad2126c01f049a223c46e424d83ae239446d881b09b61d7446d801511ae14f47c387450e6e1c0445e41d7a0a623a412681d7114a35cc107827387b223541fa89ff1baa40020ebc1d7103507b61c688bc803f007c47440d182723bc200fc8e11036034c318801f11ca134c25b87e2803f206c068885b0c62034c6b98681003e134469181e103da229446d83f716ae08061e086ac803f35cc340881b01a2216c1008d2303c22294178850d003d080640d863101a6199c2ea40d181a618c413988e501a22294100829b09a20aba14dc0d30c6209cc47280d1114a080414d85d5055f348c0f388db0f620fd41c789b28537034c318827311ca034445282010a1619ac3ea88d707ea10040b488db11b2079c6b7427389a614fc25b8d4e8403155c3408d7317762392068c63101a2054c472801f0d0235ca0c4c4d307ea2eec2ab85550faa142c742413f83ba) (ReplayFast.packedGroup 6 0x13e416e82e304d636fc4c2820f11a60afc7df821709fa341419989410a3217c43aa8ce1127109b64a7826d10d50ba652c8955105e199c16483f5082e21bc1c78545084e33dc554871d0c8624741158d670362243483a84130cfe0f0c16e82e911f63e04325894c882f255452c882f0bba038c2a781e120aa34042dd893f129a15ac2b78fbf1c2e105c71082371d8a014e0f08d01127e24dc612805309ae34ec63c441792aa107c48e8ecf082e28841e584990efe23ec49b8ce309da1b022eec56510de153c0f0815d12311596164838f155224741158dd1121906ee2a086670d0216842c784dd101e1cc46b385650e6a06ec72a45db8b6a215a080ccd9128103ce07981008b7b268c26b89a48a3f124c30f82be8143147c14480a08a3f02841458bd685af195480842118a3e249a0ffc2071bf609d426184bf1c52397c03081b312b5000637d86e104220b5c00085bd03fd175610983c68ba3174451986b88a33146452945d194661ce22e7c4ad0655172e1ec885c8b6b0e3c45c88bb1146378c6a29076816702cc47683cd11dd16b61e081168a0703b43a086e70e5a37a42818e4a8b4f18fc34a4599830e07e22b8c14d0ae116562438cad172232ac4288b348ab703f407b8aee81e703ec079410196a6041408043e986ae0bdc0c7864082b305641f4897c82cf0d1c0b3425784a6156c12b8c448ae318dc7c1455b84ba094a29ccc0716ca03d45d142ff82520082079ca3316a603cc5c740db81b6080c020803b022d036e06d8009040717bc10f836281b7080c06d82ff01ae008401d8623023a07940f186b48a43144c48883d51255147e49580d11259144e1ed83cd123905e666e835a82bf165c30f84931eba3efc2d3818f02be05e444b42778e823e420ccc27703310a7e13b829e865709dc631407d84ee01f200fc32b003d006600c801e8a173ce400f44fd8c52007a006c00d003d13e613b89fe89df09dc6ad44e184ee31f2268c2771bd9087613b821c898f09dc54e44af84ee2c7a24ec2771a7d125e13b8d5484df09dc137449584ee26a2247c277092d121613b8494844709dc111447d84ee2a6a233c2771d29119613b8988860b0c1400f444f8cc2007a21cc2771a1510a613b8c22884709dc3b8441d84ee2a8a204c2770dfd101613b85fc813f09dc04f440384ee3e721ffc2770dd90fee13b8a8487f309dc54943e384ee16521eec2770e9d0f4613b879e85ef0bdc00f43c184ee389a1d6c2771af10e9e13b8e60872709dc771438584ee3c7210dc27704350e0613b8f6686fb09dc39d42b38566007a1bdc2771d950de613b8f9486e709dc512437184ee34821b7c2771a190db613b8d0286d709dc59b42938526007a10bc217003d0a46148801e851f0a3c00f426b84d6007a10fc277043d0d9630d801e86c7189c00f435b84ee18b2064c27701910d5e310801e852b0a5400f40bb8176007a134c269003d0d0e315801e850310346bb4261893e01aa0ccc5790ae615fc04d8f9d1bda06620b1c38d1551008e011827b04fe2a2a083c3d107ba1ac448e40d990fe0df44ca40bd817a0a2413d8aec817b2bbc1418b2680df2acc03781070501020628b852b0a522602035c13f00d61acc03d886d010202f40b188b7119e0e440a986671c4a24d44d683ef0b1a03620b1c1630d6601ec0f1856304c105e621c8178865710e4211431788723822070c43901c1098e21c8262862710e46d3431188721382182c43917890a8e21c82a2836b10e40da41a38872068a17fc4390fc90bf621c87ea85ef10e45a542f188722202170c4391c310b5621c8ec885a310e44e342bf88721fba15ac4390fd90ace21c8aa0849b10e474d421388722bf20f4c4391c59076621c868a838b10e46d941b38872374a0cac4391405063e21c8cea831b10e4676417588721772010c4390041058e35988f9017a00341ee801e817b1acc4a8406b817a01ec006801f002a01ac0b1840f018e0b520b1c1e300f600543c8406b8872005405e81e30a7a04fc040816303b210c41b4806b121a1ecc4838e2d0c622abc52a406b887202f40f1813f0102058c2188369002a18bc0ec853d0cce05d40c6806b1caa40043c083ef0e6e2a6476f8aaf1c5a1e9c3a88a630ff5063609f84070101061672a8711110d05d6006801f11a234ec20382bf18d9058e0b180150cce0f9c2078dc10d4e1e043868175121a34ec4434175881e37040b18015001a007c0ba83d511fd05d61f386670d4e1e04386800d003e0de41ea88c282c701ec437807b002a14820afc4390b2e137c6c940bd80f604fc04080bd002a1dba05ec13f010202f40af875f002a22a20afc13f1d1a020205ec07b016f00544ac408192aa1acc4a9807b10e2057c0b18015001a007c45d890f06fa020420780b6810310e40f180151e861f5c2c48e2d03b22abc05e89491a92133c040893882c710e400a85890a7a007445d890f11fa07140f18c19081e0b443b68e2d129235fc4cd415f8b123da43a28d8d037201ec00a890f02ea362409583ef1ede24e436e8e6e827f250449f813f0d6624f209fc13f002a24143f488c8827f01ec43340d987220d7a068c58d1fe501fe1be900080f70acc0c7800d003e01ec1cd80d880f707a44f3807f0566063c359807b11a60fbc72a88cf01a222fa03fc18f00f6234c15983ef0b1a058c0f489fd07ce)) (q (ReplayFast.packedGroup 6 0x38c457f84630885040e03086b3104603744e6865f0e92040c04e8f51161d03de29480f70ad612fa081cb691852040c606413b910a405207bc0610d66208c06e89cd0cbe033c10385bb03c2052407b8cd3025b23bc19c8bd116b2040c5e440f781ee0a8c1d083b911dd03de2e085c50ce223bc1dc834b0601037606785a5040e137c2c88547025a03740b4852f19ba0a8a06ec0610d5e033c35985910276208c0968e890a8e037421a8d0103c222141d08b7101ee3b3c25f84c5039a261209dc12d1d12151c2c880cf1a02078435986af09be01842d282070276131405180e31f523b3c0e581cd03660b5415f826d130a0b8c4ad8f77064234bc0708447007a05444628b1d0c1222444fa87f713ad04ee2a38591040e15dc09d814301c213120a8c84f109a210c41b87e9102903de0ce8b89175203dc64e412d8a8e164406780dd1a0207843598061040e14ac294846308b61184096857b0c2a12f424d8dfb1cfa37441d8823702a206cc026857702e905465e083a112420adc0b688c4825b118423185470b22033c68084df0b4a081c09681510362160466e818e82db182458e415184ea184c7d584c2825b081c00380170146287a06ec591040e124c707861f1f7e112433183170c26063c6968362819f033c24980dd001e3ac206ec49313c2130a067c061025a249c03086b30d5e0374103892d125622b441181090cce1a040678e7f148e0544283890102b623bc21d88c482b72b042c8854f028215dc1cb83110a3104b635986af00c224ac06e854f0d6601844968823115a1a04333864509ce284c29b90070f1a39fc39885610a1a13ac49181bb087a338449040f980aa083a06ec0610d6607bc357882301f207bc68089271046028c56b8b471a623f6456a844d01ba191430e8b0f0b7a197c3828327048d03e607c8f5301fb14e407e8b4d02062e8207ec0fd1ee903e63638c07174603e458540dd93e627e44bc884d1356170c4e440c594820c3450f406d81e61ae42e8844e80c301b4051812d01ba031407280611d1209c45a386af1fb2098c147835715aa1c140ad88d311a2232436a858f0c8638f20adc70511a6234406888cc81bb01b4051843906c503160ad806d01ba028c103816d018a16442a386af1a0213ec5c689bb021e06cc0ff806d014616443578e5f04e23b4c096841f040e0a3c1ab819b1f0a15c40c7857d097a261450e8cf106b21c1446883d9117d031603680a308720a3c062812d04c601b405180cd040e053428581a5037e04742dd856b1f7e12fc17b8529034207142df82ef0cbe0fa20dfc1eb029a098c06681bf03fa0e340d441fd9966109c4e085b4837f053413182c5035321641c78228834b0314036814d025a098c066854f0b72068620f811d082e01a466b85b482db056c062806d1a120f04285816d0a8e112a0b6c15b1a1201b406e812d083e169410387171db605341358009007a0d5c22580290b222e3436a8643033612f40d0865505ee06944c282dd063a05b4543827d11463e9c42c41a588360ec4052834f1f9506862be857b083e16942b88f850a5e261450e8359069e1c141bf8bcb117d066e1ab8fbf057e0bdc0d286550336176c1ec8955126e226c437419b91fa2174453889b11e1056e0368ad5021e33cc2b58ec4818b01b409680a3018a124c758810d14b90316036812d014634c408686af0f82056c05d803f072612fc39280c482b701b409680a31a62043468086af01ba28e43e08263041e03142a7815b033636440d08c5b0cbe0da478c81a78cae23da062c41f06ed01b60368393098501b6357812d098a14ac294846308b601b445d895515d2273c49c841f040e25042768831204a21c41e7838f123e09a481b82e9129d01b64e786af025a098c262845b083e031445c87cd0fa224fc49b84ed105e409443786671556054c56d8ab7071e226c36c8f7f1a320f940d381a9004e01b438c40c58cce273c2d0812d04c6131422d846308aa14a429586af083e081c72a877f0f021e1467186e9018a06fc0f785db07b207f41e7886110ce219442e8269101e21ac174c1b30c9e120408b41fd82a615142ae8e1e837f107c17480030b6a105a062c12d04c613142958517018a34041e18003116903160b7812d04c639543c38723139e131422d84630a56081c2db81eb1bb20f6427e81bf06d2206416483cf0a3207f429380c501e6022c45186cf089f156c57b41fd86d2113c46182dd03f9149e03c8137143d14660a080731e5106fe72a87870e46107c0df44fd914e126447988f109db0b2406784d71759126642e81eb10390dde1bb841780b6215a1bbc41f00b616d2174cd990b6a0ba42ec882e85d30b24401426387e60fd445d42298c0a2332096c6af05d204b42a781e102ba415448c85bb1a0215bc70b83e704c610cc1e1822884c70f9c071815d03c2153c1038e210762098c4a7890920ee0f643c088f70e6e16fc107813d01062334380893284c73d0c0ae83c3121e0ddc79d878b0256098c64f43c3a002149c399412d85d2296420f812d102620c41c783f520ee1e1c39181bf9a66109a096c2e9037e08a456c838f025906fe17483a9037e08ae67f8ad910e208ac48741bf840e374405180e3037e09b41bf8ad915d109b616a8659034506fe13681bf15b206fc3228dd101c6104c0d8820710e22ae46a888fd0256) (ReplayFast.packedGroup 6 0xfd4048800f102639543c3872320262162007c091011e040483e800f071e0f3c56c8820801f023c080800f0a8e164466e81a28203023c04886af025d003e048808f0a8e1644357800f020204be10a85b48203023c83e80910a8e16441d482190456207a048c08f0d5e21bc35788d1083e1abc6e385b520fa20bc0b883f5071e15143338e0119ee1c7c3218d8d0f8a34da047c6af011e02444378667071e23446e385b50f4a058c48e82dd203e104c41783bf10e601844a3409187ea1abc0d483f50d5e02441c68cb281230fd4048838b200102461fa86af129a39543c387231bb206a2047c3f50d5e107c047894d10d624243338cff1caa1a042a28155030a1e043bd87371b1a1c3475c833f0c860b4c6fa812b02ee092c466408f87ea1abc20f808f10de2db44868cff02aa024448e8a211e161e043218d8d0e1a259c097833e81231abc437890d0a6e33fc04885b516da0ea40808a15105d04060808a59128d024620f8fa70eee0244321812f85a604ac6fa410181e216845fc81550a6e137439b8d8d0e1a144475c8aa512ce346444384570c9204bc027408f87ea33fc80040758d5e002c047893b00ea219c1c783f5020101d649f83d911e6153c03a81e111620fdc080838d119101d603a812b00061b04458890502ba0fc41e1408f9a021abc005893f011e219c0f581e1104e22c41fb8ff50f0e1c8c80988c8811f002c357893f028616441c7821511622f8c04741439a02002c49785410d5e24fc2a38591028635640f088b11fea0f643c088f30e6e050480880950c863fac48241438016219c1c7821511620794047cad9104d01d639984211e45002e03a808f00161acc4114075811e1abc359892b028601d40a886b3011e068449381530d020694490888f1a8d06960a986450b1a13740dc8545021237e43418aab08d62d220d0c14302a201d40a986670d66375c340808f0f7624440af8d4682a31acc0478151124e41f445641518d66023c357892b0d66050c0478151115a07943a4851b199a0f9c06841518d661abc29083628287023c359892c811f0544357836300ea023c2da82c10ec1023e03a86af011e0d8c2c98be320fa29640a18937129a251c22b84dd083e29644a386670a8a16846de87810a220554486901f0a41023e1b1800b0d5e023a03ac07506c501fe1fb8ff50f0e1c8c6ec885880eb1acc03a800b0d5e01fc7e3808f87b620ba03fc6b300ea1abc1ed886e80eb002c4318fc71045002e03a86b320aa023c431808f00161d2428d8d010d5e01d4359892703420d8c290892d199a104c1f3807f1201068635786b31256023e00587490a361abc03a9055011e0ea4666841304562852047c6af0a260d8a007c3cf11fe218410c891e80171abc03a86b320aa003c1b1800b0a423744047419d96f22c5207dc43916d5023e0788de7074a023c30580fa801f0d8c00580750d5e1acc82a80f10c3e06740d0800f12aa24ac2b2886e834303cc5b584950179067630c861f06c6153435786b301e2164c2d284a9090e120c268845d036a148207dcba9165e03ec64e400b80160d8a0cdc42503360e44431419b884a2312005c0f100160dec1018b6b0c220dec1b88b6a801701d40e3800b01d703c4658400b8d5e01d4359905501e2002c2f180eb06f609cc15a852081d7151c00485af203a3e02005c6b301e2164c35780eb00160b4429040eb8926164c1bd888f15a501d603a80f103360d8c067888f09263efc2c980eb095a2dac36b822305ae09cc17e40eb892603aa0cdc6b303de2972075cc57139d01d6075807503361abc3598a0483371abc03a83e1033a199c0cd419d81d601d435786b312f5066e357894702db102c31882010d5503ae357807507c225544a388b904c6199c31882011b7901d607880eb00ea05b4384819b15d222ec7fb890f072e0b24469838d1751066e0b682630e1201d42a787490b5639543c38723202608ec72a87870e46404c3c286e90cce232c0e1850d0382158425d416d81e21acc41a807502da249449681090d02199c3538631040105b62a782db0e9101d607886b303de38fc0a1808f01d620d403a8af482a31abc4aa814387b60d8a09dc3b912b6197a096c81d11de23ec56c88fc81832cec5218b1680eb01d442440a7877a3252007c5930726383c007809d00860302007c5930872003c2a68547179d003e1c985930872029c308837d040e187c15f85a5036a028c0078e0f0e921acc09d905502a2137c22083ff076e3a841de812d0285054682a85930b4a184430f81b5179e11747b9848a82770e4c2c984391c1e1a5c0f7813b179e285c22e848b0322061c1b6884b07720c0c5bb413b8726164c21c80a306fa184470785a509be11041ff83b7077a2f3409d4143827641546e88e7d0a5a180c112814307b62494496892110c60b0c25c414387b6213c4218815080e061209dc5a503de04ec343866f079104ee07983db106a042457c412d8872028c1be852b0a5218041b38e7d0d0e01b41ed8705118903de35780f6820b24ec26b89ee820727e426b89f281ef037432f80cf00c21acc4e680f70a2e146c2a785b91d123b6413a8d5d027503de03086b3104603744e6865f019e040c0f08149025a037432f80610d6627344118103019e07840a480f70b4a334c477833907720c045338bd117920e841a481050a5e)))) (q (q (ReplayFast.packedGroup 6 0x13a45414169919e00544414163815e20ba0adc65f18e61714150412f801a04bc063832b1e9905461958dac828709ec5c840c7827a1acc06340838c22020a063c13d02c605a40bb800f030a1ac47bc83bf02e2056c0a8800d018e03c40f883fb20663f042548142830b04f4216817082ef05c40b4816302a204f400683ad04363cb4004842d001a0efc7bc887905ea1ac42be85ce82e3058c09e800d02d705ac144828504f62f547968b5e82d72fcc141827f16c23cb45eb414391f241040a1416382b605440b5813d02c600341bc842f018e04f400680f102e21ea404e84d082e304f40b7c0a1001905ae4c58957130634d44c74163827a003410e816302b6054409e86b111f2050c26f854b0e7e220a0b4c15b02a223b445388eb149223f20a1c151027a0fbc4e885330285058e0ad80c701e207c42fb813d001a10e4003821b0141056e0a888f911d604f435888fd11f614f40ad858910ba368c50c88ec82b70544475853f027a1ac471788fa82a304f4359813d002a23e209bc40b026d031e063813d802623ba063c81d027a031a0a1c8a711fa1adc475413d83c61acc47c807b002a0c2c47e40c7903a1acc358807b018e23e447e8015074630fc18540c7801a031c47d4137a00e1d047c885590aae309a08ac155084e307c38e871f0e421c2c39b8d8d1afe0cfc33d901b0bc207ea06dc3f1084e1c743908d671afe3cc46b140d7801640ca059c49109960fcc06a8503038619f428684b481230f341a1401391fa035c47e8013114e024406a88f5019a107c2d589cf148205aa048c013114e0fdc55387411f2215642ab8fff1411004e00988eb028623e447e866b07e202cc42e853f1f2e23ec4cc85b10b0e0242059c0b3002623ac47e83f10cd6050c47c811514b63b0447a80cd0c623f9c6de88f30f060d8c37e82bd117d02ce05980db10b902ce47e801311d6107c4768e110f0a35fc0a188f90a7e16c4059858706c623ca06dc8fd002623ac4768e110f0a35fc08a80db11ea1e146bf814311f2107c29e86b51bd2024208ac81d002623ac0a188f90e4e23f207dc53d1bd1036e0ae81dd14b2381447c811511e1004e47e801301af000c47c4013802623d40c4881d026e23b46e88d5d019a043406b85b311e6036c07d8362826f004c47a8137099623cc1e68362826f1a241f5801311ea04f442e853f026d04f600988f502a216ac00988f5083e1fd4476887b0d6a1a2451d80918c4623ca009c8fd000623e41fa8169027a004c048881c8027037c0ed8ccf035e004a048c091027a0b2447884db194502460b4801d07ea058c47b8cc30e821d346b38723144223b46e880df0122207209ec169003a104c47e88ed027a23c40a188f902b623d451087851afe330c47b816389be1524052831319c1056e47e841311da1a240a188f90c62141447986230a6105460c4881c8287000c47e413d91fa000c47e841311da1a241f3816911f204f40a188f50c623f143c187850e5a35fc25985551f79050e47688fd1d76045676c801d1672130440e88f301be124c0e981ad1eba0454010413d91f214ec47e841311da1a241f385a9003a07240e6813d11ea050c80d8cc3098223ec47b88f308fe137c30f84930499050e47e84131d7623b209ec4cf026f17ec7e240818a460202098c575026104261318108825f0bec287412d9d32003a080c58d06bd038e242800c814f18fc05340d1821a3772047c26f0019020e138800c80ff082431d817480eb298c182405389ca0fe2007cb6b0529000e03a807f0b1e1a04007800300a6404432183f513ed01fe0078053000634040f08b8d00ea1abc00587cf105e22e433383f700fe24340b0815b169d01fe7fb882e80a7000c007854f0d5e107c03f87cf011e16fc029902503d616ec45c856f14c9014e0078003011e16fc357807f0cce1f3c03a800b105e034445c83f503c205747108a0f14f6251c07080e3027a08bc041805281a31abc03f882f0fb23ff2047c41f0d5e01fc3e78003001e247451087850dd2023c41780d1117206ac76a40d1801e05740f086af00fe107c00187cf011e20bc48e83eb0cce153c03a89190b7615bc70b80d1197a323c01c813701c22d3a068c41f14e5023e357854f204a07ac45c85bb032a15bc1cb8d6c80ff003c2a7807f03c205741fa8e5501a21e043c1870d0dfa023c7108a0f0362242406688cd044e0cec16282bb05a6099456f408f87ea0344219407f84c6003c20f8e550f0e1c8c06888b5204a1d9a001c00f0d5e01fc04780031e420f644768101114e0fdc51186568203153c0f0815d1a860f9c1e14003801e153c2c885bb00fe0f6400781e1000601fc45383f71fea1e1c3918091a02622fa047c3cf00fd000e03f800f0a9e05bc1ec8499103a000c5c688a70b7623dc0ae856f07860f9c70b407f801e01d4357841f11f6199c1c1807f105e2e34812894d1172162c5348fcd03ee24da03fc6af11f6107c1c1800f0a9e002c2d28ffd11720f2c0f0815d123a16ec48c8e211a0215a42c1894d04163f345448052801f1abc047800f11f601fc333807514be25341e5891d156e16d483e882f0a8e16441c78545142a0fd443982c90826251c67b80610c861d1a047c07f001e1abc20f838f07b20fd409681a7042a41f42da407f801e1abc2e5886e801f023c048800f020241f403f88568203) (q (ReplayFast.packedGroup 6 0x165c26f84a90946286c2c083bd027d019e025800d024e013c04685971b021454006804b0c22137c1ff401b811a013c2cb84df00ce003400d804b0c2204946c0811b0a2a10c403d83b10c7e0f72092c4a90141046e2cb8501024a0c6c69380a0803702342cb800d0236061400d411b8b5202342cb84df001a003c25284a9183a3604694851b0ac60c6c6b78faf0862173431f823d035a074408d822d17dd013e033800d009e05bc0b4843102ee17dc0258abb0822066423d82e70dd60cd20b4c08d02de12a425284ab009e0fbc033800d02d2012c6a083bd0392149402985810dd605c20b4c42b011a05bc25484a50956013c033800d1eb205a40e48d41077a12320b7c16f009f013c2fb819c839f0f040ed404f885e019c006804b001e078c0bb83fb0dd6013a0ccc40f08220bca03dc4310762023c1794067811a019c255819d02dd019e0068067001e01ec093c3bd074d01ee033800f0c22003450d81a307fd019e2fb808d00ce0034381804b0046344c50c8d2b0d3a169a033c07b001a15bc2be81270392012c00781df03320e641cd8066839315fc2b985790ade0eec1ee404f866a031a013c027009d071614b8bfc8387188c04641c18d66246c358891f002a23fc29e891d02e63d6a0dfc24f1a3d06ee0018830827b0abc09e41ab8c1a1a5205fc0bf035506de01d8a80812b153c04a41b386120cb406341af905e38dc41841ad807e100c2cb888c834f0cbc06341a593da1a620d1c1a305120a2c54541a187a624420b5c3f5201104561c7853d07da04520b1c00b0d69053e514828914e104fe1be800c815f0a0c0a7408d82d602340d081a50d620034195800f0bde0d6c30680af027e003c006828905063214250836d15f502be21680ae817f0a2457d40af801a058c00786b3015e005421781a707aa3e7a057c93d015e20b205bc0b7017d06ae57d827b1701050e0a18b82834f00341df8f7912ba2efc18f8c8d07de17d403741a5834e00340d286b1043e13bc0d0808d001a001411981ab035a0ab413d8b7a835b09ec5c941ab970a2ab45be41a9816e2e2a0d3c5ef034b0684046800e82c7058c49f41a3946e0a1451641a18c2205ac04682a50bde17ac0cec00d16ee2dd4339842f0317062c14582891889062e5c4828516dd05ae046800d02d61844358835b0bde05ba0c2c00d081e0df20b5c00d011a09e400685ef043e00ec046800d023a40e2097c21f0019032603783ee811b1bbc006903302d604442048037098e061421886b10656032403d841d080a012c208840f1aa6314c097851b0a5602346d68f831f96120a0c2c6ef085607a4025416b8dde003420481850d6213bc195818b206605ac63b804a831718440eb8175007e17ac077416b801a1ac48198185083a1c0c011804b03c627a4218811b06de103c0e880ef14d605aa0c2c5f7001a1bbc2178abe8173067414280b882fb26f41ea899c81cf0ccc18080c68173095458a40b7851209ec5bf404b801a003c05c86a1016e012c2778ed3093e12ac254814100d6039a0a0c14120e1039e05b804b001e02e4350800d09de12947df84a9159e1acc0f880e682a3097c64540e7801a127471a87a901ce233c71a84870d8e20f42678838816f02e42f586a1001a008c00787030cbe196c0a886390c7612ac69582610806212c21583bf091d012e00680b90d42008c0078703009605ac0be8261001a1c0c01180b90d421acc02585eb0c860d6c6898583016e06144a98e3d12a106161f38eb512e102de05c86a1001a1c0c0078023009605ac0be85eb06b604fc20e8d1309e613c427a858300f6190c00a853d030a02dc3408e3d0d360f9c3bc8eb50e6e25fc5354185801a2b3c26584d5127233844a4417d801a40cc32a800d095e0bf20b5c5eb1f063b34695832a8097003456786b30172008c00787030ade15fc025840302fa12a4838818503e205aa0c2c5eb0c3201fc7b78655065a0bf4237823482fb003c819800c8097003456780b90bd61a84007870302fa0d6c72f813f030a1354265809b0afe15f42b7800d019210142328015006e012c28b84bf046e1c144d8418581721a8400685eb06b6397c007809b0d660324202841d006e06dc14082370e0a233a0bec0b90d4209820b4c00f001a0fbc37581a0817300340be842f02d605f4217800f0172003424e86b3073638d43d4816882fb02e4007800d2066186430f84a9095612bc62086b10d66008c3818abb030a0cd4197812b0806169c0c783b5086207c40be818b0ed22a1c1f78c35119d061681980c702ee0ee43b48a6d08cd03be19a83b9018d02e60c280b9066a10bc007800d01de12ac2548c1d07de06865618bb281df003462086b1030a02e419a8395085e10ac19986b3001e13bc1958405083a0be411b8f79156a3074229888307de08fc5d940b9830a1acc03d800d0046003c381803f034210b4215832f0d6202e4277832b084603bc7a68355002a166c14c40ef881a08c205cc0b90c3203bc1da83b31a550686007803f030a0684218831b077e10c41ca86b3001a1ac43ac8c4104c20efc0078423053e2ad40b98c468343003c359800d02221ac40ca84ef080a08cc3828168832b1ac413040ef8b4e03ba0c2c0c700f6003c00682fb02ee10bc0b5417785f60c5469483b880370e4c1f1801b06d6073a091c4e50246129a0b8ca7d14c2) (ReplayFast.packedGroup 6 0x339c2138903126e0e0c3268012813f01f449a8939115e04dc412407d927224d403e809f016502e61c789c30192109a059c935115e0fdc050c5091bb2013a04fca5b01be374449c853d10ca240c04f8e2f0582053449b407d926a24c405081b900fa24e449b8623100a24ba050c9391262199c457808181aa05b203ec07d126222bc0408939126a2194752888a810324d42c4815d12720f64009808112060e5c3ad8ce712260f9c73e8d770fea1b2c69e4081927224d429e907280fb000c49c4073801a07e2027c07d119e234c05c88a3009e04dc40c404f801a01f405c88a3009e233403989e2809f028405c88a300fa234c46785850a66358466187570d6e18c43a088c31182232c55382a9019a013c26283690266147404082dd002501ce05080b9114601f446988cf0f4e0364464858701661d5c46588c304ee2a9c1548da9019a013c46084c306d205842d1856b00e6287a06cc0a10172228c46987a701b21d044d78aa7118603540af88ca81b301f446780a10f4e337c463853b203623446cf834307ae22fa05cc0a111a60fd403e88cf01722304673816b11a20326160814c8173003403e88cf014202e442c88d307ea199c1c789c3084e0b0469983631192161c4ed8d691196150c46140b9801a028446983f500fa233c06489c30172230c3fa864d1a6628d445f40b98142234c03e88cf18d20f2c2c280b88193028446983f500fa274c46740b9919a367c00940a1801a231203ec00d00fa2312047cc0d0dea2eda046c00d125501be5678c4108f202e2035c00d0d69018e03f818c80a7138c2e680630e09013e1fb8509084d01260068922808b00740018d8a8047003408186450209007600580031281006e0068108802b04f4006c08d0d62127c035800d002a032400d81b3003a036200ac6b3002a003435880a1004617cc5df821f000e01140d88384808b003401185f3043e0014359801501421ac45df8dbf092a0dcc16580c900920db40f88141152e285c4418237048d008e16580c9001a008c2f7821e804701140378330802b0054083800c802b070c046800d0192028403780e30c321bbc0ca80151a5a0d74029401583820034047895112aa20bc00a8023121a01b41fe83c1009d038e03780c9001a069c00e81b2814310b4024409f8cd20452042c34d06aa06ca03ec00311a5012e35981bb1045011e0d7882c80630c640b34023807608b42e0821e803b17ac1b9801d04e6003c50d81a30c221a841ad8023010a01f40718031076e197c1948431142e196c025818f036a18dc22880470246223c68e81470326341a018c01d004601f40188049085a36fa03ec373003a0df4007404b81c612b2011c373003a003c30885eb0d420d6c0d18a1b004611a422887f301420dcc00e86a100fa062c5ba804b02a223141ed87d880470dcc00e800f0c221a842f5835b0346286c01184510fe6027c050c4f507fd027e011801d06e62dd403e818b00960544463404b86e60074007804b078210e408c81871f59008e042802300fb0ca40de4023810a008c025801d06e62dd40c5815100f902161b9801d001e184435085eb06b6068c50d84f709ea1fcc1ff407d86e6007400786110d4217ac1ad800b0c8604ac467874b1199012e1b9801d001e18442f586a106b6002c2cc80a080470dcc00e800f0c22008c0428fad04e1008e1b9801d0b5a003a00ec6a106e617dc3818023013e00742f5835b00163b4c19180fd0d6a398c03e804a81fb1a842f5809f06b612ac1b98403023e002c35086b4813f1a842f585d30c1a186404f84f50cb500761b9811b003a0ca407e411b8d4217ac1ad84ab06e617dc011870302ea18e4201811b023f012c0f1804882371a842f5816306b503f6102859b0f4d02de2e48531016d036618a81a6819310bc02440c184ae030205bc1a11255029e4aa80031255026e04d80a7167d02be04d86b9014f32dc23b8cba8137026c59e84791971026e23a81ec811f00341ea81c0810702bc0a1407d881e0efa024c0490bee0034024807b8dde2afa024c00d0092019e033828905062fca033d03b16c10126006807b00de02842f7808d0c22038c09f86b3009215b46df8f610106023c0518066809312b4024812e80f70654046406f80621bbc00d406781fa0ae2018c00d00360db4018405382e6013e05b81a88063013c00d831f001a0234018805307de01bc21c808d000e080a029c5970ff1013e046801b001a00c410d8f0d07020eb4064821d001900c61b9863b06421a842ce83ad0535006e006801b0062003c0d18a1b0c221a8404685eb00fe285c053859707fd00c600d863b001a00c4350804f086208342fb804b081e314c0d58052809f1a8418e8f848063023400d863b001a1a8425580311a821c0c025802303c60fec17c804f1a56344c731404f802a350402581e3001a10bc55d86a1013613440f3800d00fa05440be4031801a00c40e481b1009500c625484ab003617ac350842f085a08240068eb500fe1acc28f8a171da600c40a0811f06460b740278f6f00962aec5678c4103c613840a8881901b2134c465404f9a820ef4695401b811a003402784df0b2e006c21680670b52078c03d800f0952307401f84031b020dec2bf8e6480f7006c033842d011a013c2cb800d039201ec6c0851b039d019e027804b00ce01ee00681c9011a))) (q (q (ReplayFast.packedGroup 6 0xd424d857d0af609cc17b801115aa01f40058d090d5e0adc0278609048e002401b8005042e00f401f4037801a08847578a1f01c23a4c4c8802b882a05640574009801a3f4400482211d5e0c647288a951be900460158217004a004411b82b11d2500ae00680b7031a0bac1778ddf004b008402f8a1e804700d424d800b000e2b5400c801f0d5e003c1388357006e008c07b811d022e07ac0128ed30055009600586d50896014a011c007006e00d42b585a50aea0064007857b0196008c23084c505561184262857b0aea032416e80cf130a04742dc800d08c2073420d866f014a0d643014023806a15ac2d285750032003c2bd80cb0936002c0038ad5003e09c435780450056045c02580dd01e6112c012856b0b7600ac006800f00c22b5403e800b022e131402580cf08c607846e88927004608dc21f817f134900d6006801904e61abc0038ad500fa002c2d28fbf097e130c28b852b0a52147401a835705ee00e42bf86390c7e063c36a844b016e142c0068217009e0104192812901c2056420c80ae80733efc00c8273098600d417b84bf08c61474294852b0a2e1abc0038ad500fa002c2d28039051e00f415b804f0c1200fc0208319064e1902020c065048d00fe006804f018e02dc32f89cd070e14d41cf8cb4807b1abc001895507b20f3c063891f042e0b942ea403989863efc003802b8072013a012c00f00c22b5403e802b004900e66828704804b00945a28af116622d0c58c86090c0e01da015c00f00c22b5403e802b007200f4304860708f232a45cc8c5d01fe347a01ecad500fa003c030802b0072317c655824f009d00e623a8477195a2e6c63080ff0bd206fa01ac00b000e2b5400c801f0d5e0d6c2f785ed078201ba00fc07d0c220d9400780831a1202f423b80be80331abc0038ad500162e7400c85f700de01046b2860f0846130a00cc035097e15ac00386af0526007c00c80990522002c01e82f7007216ec08680d1133e40c43f08dad01ce03942be857b0396073409883c505f100e600680070d5e0a4c00f803d05ee00d425f857b003202641488ad5173a02b403e800b0a8e153c5928dad00be00e401f8cbf111a1bc452c85d5145e056404d4039801a151c2a78b2500a616e43578ad5066a0da401c804b14b2016c51785db086e0cf201cc5b90a9e151c357807d001600e2029c6af018e052409d8301068e0e8a01ec035097e15f42ba856b000e0a4c00f801905220d5c01e80458b721ea4027403d801a0264357800b0b4a16ec08680d1133e40c401e852f039607bc0c18161036601e47e080ee807b00342e68f4b0c7a063405b4035800e0a4c28e85290a56145c01a40398072000c022894f193e34e45a14039924e1f1c05440358b4a013c0328704803f081401b4019801a0a4c0038ad50d5e13142618d7508c611842b5857b0afa126c00c82050c2e1c143ee87e7079e1f7a00cc00d05ee14a4295829305220d5c1b28b9d0d5e01f4005801901760acc0f5801f006a1b543468063016d00d601a85f905da0e8a01ac65f065201fc094401f801a013c30480c104a6066c59a4019801a0bdc295851705260a441ab86af0016012c8188cbf003207bc0ed801f036601e468780ee803f0f9c1b4801f01ce190c01a8085006f1c140274035801a1abc1088cb3000601c4526890e803f00341b483e70d5e002c1a282111e86000c4a089550f36253a00cc00d0a56145c357819f06d200640de80b70a6a0f141f3800d018e1abc00582111e86000c4a08a690abd006628b8529012a014c02740078016001c01b801f006a3e2c4cf8019143d00d606b801f821604446ba4007800e00d401d8357003e002c01c803d1d5a022474f8463098900f600585910a8e00f41ce8bc0807b151c2c880c3148100e601a803b04e6001c0a6800b007234042c881910302061c6ac8d3704b23b145df857d09360bfa01cc035007609cc0038357003e002c756808b00aa031201ac00d000e0d5c0a6801f0096002c0078061006a34046ba8ead00aa33ec4f081b101ee00e40ea83e7042100e603e830f1cf6249c03c83691b2a02a201ac00f04e6001c1ab8365003e16e42db8057007200f466d8ce101ee00d403c40a9801a27ec08089f88047003403e84d70046224c52689d880af015c02a85e51f5233ec10782bf0af61d4c07b40579482131426184631bf602247cc80ce800f09cc026800716d501362f78494803f007c0068a59009a000c45d8d1100b6043c52084c508c6417a026c00d007616940268d1100b6043c2dc8a41098a14a428e8056809b003452c88ac803f00341398a59001e0184308800706ae007c087805b1159007e006800f00c209cc3578a590232290423f84c5098616e40f585b700fa05d422a80a91bf6150400f8cdb009e257c493859b0c12137406683690b42199c08080d91e81007e00684c30af613142318529143e007c17783e7009a031c496808d001a0e24431404d801a013410840d99172054c44a40078c2209c41e08007002e287a023c00d008e208a06ac00d0c46058a066c00d125901be037848700f903260d8817a81730034492407d927202e4001807d01730034490407d80fa244c51087851afe24d429e85b1079a161c1b1892e81670fd405c409f87ea0b24801407d80fa06e404f407d915e24d403e8939104a0fd439382c91386) (ReplayFast.packedGroup 6 0xac5e9802100121ea4016802b17a600041438009005a00ac5e9802300c900ae122823917c1008600487a90002008c14380410056008405182ab1a0a26146ae8601097e26da015c023001201040108f5f0035008600883ab00650026000803100761bbc2f78009008e0f4424a802a80130a3c032834d15d60084004403b806200b400080430f7e011401d86ef0bde3a647e8849505f61aec1478053048a0712029cbe916ba2f9431a8121012e0ebc13387070dc21b3438a80b1059e0f7a018c02d00020c640188093008501165f882451859010e021825d1605010e5f68243161900b60008c090086250c5f3823f17ae1efc606803b157a011c5f986ef0bde3a645b08fd105f60c6404b8bb717fe3d8c090802d060e1c1c36686c3016a04d424f84e7061e023a021c00100462ffc021834d06a2300c1d58011199a006a021c83305561ea4377802a804700041a3803110661ea2000cbdf008601146048c0104be2c1401d80230dde17bc74c8b61092a0bec147883317e6025c01d83371b6e1b4c7688bff1ec62edc00086c9016101165ef86ef008a096c5b38289051e2ff414e8c2a808b2f7c3778b6305120a3c6058bf68087010c1208c1b048a2faa021cc0904923002011c2c717be00ec02c805300860114538883302c2008a010c205052600ac02c803b025a1754109857b015600842df805e80130aac030801100120ebc5cf400980c200447b180111be209440088009075e1bbc5ea400980ce2d7c07a800880cf0ebc00840659082018e1df801080c300cc5fa8bff053a305a019c06100663b3a030c01117fe018c60a8061009e304412d8287181d018e0278bff160e00ac127828d17b1018602783ab17fe096c60783a902e60eac5ff8a7714ea0f9c42083a906a60d44027806504ba09445838bd900b2175c0cb803b0bce3b3c02fc053001101066108bdd04a2300a012c03700810046008891b004a013a008c91f0006004202dcae501da013c38e876480af191426e8669199229343c5876300d211b421e84ff08aa00fa02ac3410271009600882c5123e00944e18e00808703c4021405381e2021a028c0f101d10136078807280130464004404b83ca0022023c07b00cd010e234808a8083122c03e403d888a01f201bc45f00f900be2bd857d0f7a0f12013c681004d00a62668dee804f1abc00a4013819a02e43338080801f01ac0a6800d801e17bc24a800d001f188c3518029001d0036311802700121abc017806d001a17d423e80730782019a006c009090e00f41668289001a004a017c623005340cc013c037004e04440208b9d0952114c02185ed0b8e00a4291845d08121524351802f0851010601b8027022200f413d848700fa0104023804b08ea17dc649404b8bee3242023c11104f60a9a020c11104f6121c03e804108e611e42fb8b28808304442fb8b2a807b121c03e803d008e0104599404788e611e4598403d890e012c03e4027804e1a8c0074027804e17bc02340278bde1254028804d00fa02f423c803d004d012e656804b16690146041804d809a16b2025c4751955011e0db821e806f011c01b807b008f1a8c2ef8067029e125a013c487004e01f201bc09d0871009e013801305062caa013cb9b0506324a00cc04909b2002a009cb9915e62e6c2438012802b255404680150006254200ac08d002a009c4a380370312006201bc027128e0054486866b011a1f3c0c488051b7a3a44004893f0f0a01f46bf8cdf0961009e0138037117200543e780f105e2006201bc015121a255401b8046802b0054046804b02ae22e2025c04b128e0014035404b802a3574046851312aa0d8c001893f100a2542023cd3512a1007e0f58008802b005400f800903d601aa00fc08d008e25540788003003d011e00a81e112a225540ee8027801202343ec809e802b005401b895100e603c400cc86f011a24344aa853f07da05541ba86bf1386202c02885e10f021e146c6870d1afe11644b3888705b211e40134015806e011c00c8073009613e400a404b9ba2037c4a3895112aa02344028363127d011e01b808d0a262544046891d12aa0fac1b1865d127d01162a8807c808332a423b8cac807f122403e403d81aa3422017c56d0c1a07640bc402b822611c4004401388ee01f2007c00f1436068c24b40098096011c0098009106220b4017881f005605aa017c009105a20c41fa803d0d1e0324050881680270024418882d002602cc40940138012004c1c188310cce20b401e8789007e37244158651005e0b8201fc009105a207c00983830a7a20c401580da807b2084004883107d620b401e865d104d00f604880088073153403e40238076257c4dc85c100460882006c00d034900de00680a6806b003464b402b801a34ca012c00d12ed008e0068566803f00340fa4019801a07ca008c00d1221002e0068928801300344114007801a22b2002c00b000e2b5400c801f0d5e00d42ba857b0afa126c01185ef06b60a3c0028011001a17fc23084c50d5e0aac00480b7078e0d541e24009801a2b5403e800b1a121314155804f0c12017c13985a5042e0094004816513420b7c1b0852f0baa10642dc8a59009616540cd871a802300342308ad500fa002c68486030cde013c1238fd1073e0e9418c8145078e00aa002c0230016001c56a8019003e1abc2f7835b051e)) (q (ReplayFast.packedGroup 4 0x64003400381aa00040668049000e000c00280b9006a18c425b8741001203ec005400981aa000402480cd000e00a43968783004e3f141f3840100350016002800e800703540008049000e00843578015000a00aa000c00f01aa001400382c90006008c4a480d3000228c45d64001800e0014001894901a60074164800909921cbc368887d10e207840004009800e001400186af002a0b2401c800103c216dc438801300aa243c00480eb029600340f08015039a071c1e780d509be00e42d280110b0200ec00f8051002e028c0168f7b0aa6013200fc4df00ba00dc337803f007a0112009c003000e00040f08871071e00e400289490b3e00743578015129e2b340098d51079e031c0188041025600cc03180eb008e03e4012820e8037010c00d40078002001c2d5800e800f001c0078003003e21c402588bb02a6001402d8948802703544a0890f1e861e6c01c8056800f00bc0038013001500be025800a802300bc008404d82b60042023c2e30021011603a80108087350c00840419ba2004201dc691002100ce16e80108063104c008402d9aee0042006c00d07b60052009c005002500ae06686330171008e0028023003a000c26689488047012426680b88033012400c84cd000a02e2010c04d000100266e883cf00210006027802d0012) (ReplayFast.packedGroup 0 0x180d50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26114 : (runProg 6 (evenMask 217) (s26114,get4 s26114 0) p26114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h84 h87 h88 h104 h118 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u118 Z2868 118) 120) 128)
  have u116 := (R u128 (R u120 (R u118 Z2877 118) 120) 128)
  have good : Claims4 f s26114 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4550 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5777,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1587 23),(R (R Z7333 u16 16) u88 88),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u113 Z2617 113)⟩,⟨⟨Z180,(R Z4950 u84 84),Z180,Z180⟩,⟨Z1101,(R (R Z6284 u16 16) u119 119),Z1101,Z1101⟩,⟨Z1867,(R Z7570 u88 88),Z1867,Z1867⟩,(R u45 Z3108 45)⟩,⟨⟨Z366,(R (R Z5128 u14 14) u78 78),Z366,Z366⟩,⟨(R u30 Z1312 30),(R Z6764 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,Z2206,Z3553⟩,⟨⟨Z596,(R Z5306 u127 127),Z596,Z596⟩,⟨Z1425,Z6964,Z1425,Z1425⟩,(R u109 Z2328 109),Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4757 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z933 u84 84),Z6004,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u30 Z1626 30),(R (R Z7372 u16 16) u116 116),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u120 (R u118 Z2773 118) 120)⟩,⟨⟨(R u65 Z231 65),Z5049,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1154 23),(R Z6356 u88 88),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1956,(R Z7650 u88 88),Z1956,Z1956⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z5148 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,Z6796,Z1342,Z1342⟩,(R u107 Z2234 107),Z3618⟩,⟨⟨Z616,(R (R Z5372 u84 84) u127 127),Z616,Z616⟩,⟨(R Z1462 u124 124),(R (R Z7056 u16 16) u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 (R u43 Z2394 43) 45),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4797 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z994,Z6072,Z994,Z994⟩,⟨Z1768,(R Z7418 u116 116),Z1768,Z1768⟩,Z2942⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1203 23),(R Z6440 u119 119),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R Z2044 u104 104),Z3325⟩,⟨⟨Z501,(R (R (R Z5171 u14 14) u78 78) u127 127),Z501,Z501⟩,⟨Z1384,(R Z6858 u116 116),Z1384,Z1384⟩,(R u60 (R u43 Z2250 43) 60),Z3758⟩,⟨⟨(R Z748 u16 16),Z5588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u94 94),Z7200,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2506 113),(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4910 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1010,(R Z6170 u16 16),Z1010,Z1010⟩,⟨(R u107 Z1827 107),(R (R Z7474 u104 104) u116 116),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2997⟩,⟨⟨Z341,(R (R Z5095 u14 14) u78 78),Z341,Z341⟩,⟨Z1284,(R Z6612 u116 116),Z1284,Z1284⟩,(R u109 (R u107 Z2139 107) 109),Z3439⟩,⟨⟨(R u107 Z548 107),(R Z5203 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1409,(R (R Z6920 u16 16) u88 88),Z1409,Z1409⟩,(R u45 Z2310 45),Z3854⟩,⟨⟨Z810,Z5691,Z810,Z810⟩,⟨(R u30 Z1541 30),(R (R Z7302 u16 16) u116 116),(R u30 Z1541 30),(R u30 Z1541 30)⟩,(R u49 Z2524 49),(R Z4278 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4628,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5837 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,(R (R (R Z7338 u16 16) u88 88) u116 116),Z1591,Z1591⟩,(R u60 Z2648 60)⟩,⟨⟨Z189,Z4985,Z189,Z189⟩,⟨(R u30 Z1109 30),Z6300,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z1887 u116 116),(R Z7576 u88 88),(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z378 u16 16),(R (R Z5132 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1318 30),(R Z6769 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u43 Z2221 43),Z3561⟩,⟨⟨Z603,(R Z5344 u84 84),Z603,Z603⟩,⟨(R u60 Z1429 60),(R Z6972 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2332 45),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4761 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z942 23),(R Z6038 u16 16),(R u23 Z942 23),(R u23 Z942 23)⟩,⟨Z1657,(R (R Z7386 u16 16) u104 104),Z1657,Z1657⟩,(R u118 Z2779 118)⟩,⟨⟨(R u65 Z239 65),(R (R Z5061 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1158 23),(R Z6384 u116 116),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u118 Z1988 118),(R (R Z7667 u88 88) u104 104),(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R Z3235 u64 64)⟩,⟨⟨Z455,(R (R Z5152 u14 14) u78 78),Z455,Z455⟩,⟨Z1349,Z6811,Z1349,Z1349⟩,(R u107 Z2238 107),Z3654⟩,⟨⟨(R u45 Z633 45),(R Z5377 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1466,(R Z7108 u88 88),Z1466,Z1466⟩,(R u109 (R u107 Z2421 107) 109),(R (R (R Z4128 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z6096,Z998,Z998⟩,⟨Z1775,(R Z7427 u88 88),Z1775,Z1775⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1209 23),(R Z6462 u88 88),(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2050,Z3372⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5177 u14 14) u78 78) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1389,(R (R Z6871 u104 104) u119 119),Z1389,Z1389⟩,(R u107 Z2270 107),Z3762⟩,⟨⟨Z753,Z5610,Z753,Z753⟩,⟨Z1518,(R Z7236 u88 88),Z1518,Z1518⟩,(R u113 Z2510 113),(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4914 u14 14) u78 78),Z141,Z141⟩,⟨Z1076,(R Z6236 u16 16),Z1076,Z1076⟩,⟨Z1837,(R Z7501 u88 88),Z1837,Z1837⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5101 u14 14) u78 78) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1292,Z6713,Z1292,Z1292⟩,Z2175,Z3465⟩,⟨⟨(R u107 Z557 107),Z5253,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1413,(R Z6930 u16 16),Z1413,Z1413⟩,(R u109 Z2314 109),Z3861⟩,⟨⟨Z820,Z5741,Z820,Z820⟩,⟨(R u23 Z1574 23),(R Z7309 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u49 Z2532 49),(R Z4308 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4732 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z5960,Z905,Z905⟩,⟨Z1604,(R Z7345 u16 16),Z1604,Z1604⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨(R Z193 u84 84),Z5012,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u118 Z1131 118),Z6320,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u45 Z1892 45),(R Z7613 u116 116),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z390,(R (R Z5138 u14 14) u78 78),Z390,Z390⟩,⟨Z1322,Z6779,Z1322,Z1322⟩,(R u43 Z2225 43),Z3579⟩,⟨⟨Z608,(R Z5352 u84 84),Z608,Z608⟩,⟨(R u60 Z1433 60),(R (R Z6977 u88 88) u116 116),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2356 109),Z4020⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z6048,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R Z1672 u88 88) u94 94),Z7398,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u23 Z2807 23)⟩,⟨⟨(R Z268 u14 14),(R (R Z5065 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1163 23),Z6406,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2006,Z7695,Z2006,Z2006⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z475,(R (R Z5158 u14 14) u78 78),Z475,Z475⟩,⟨(R Z1356 u94 94),(R Z6822 u88 88),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2242,Z3707⟩,⟨⟨(R u109 Z660 109),(R Z5383 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,(R Z7149 u119 119),Z1503,Z1503⟩,(R (R Z2458 u16 16) u64 64),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,Z6118,Z1002,Z1002⟩,⟨Z1781,(R Z7432 u88 88),Z1781,Z1781⟩,Z2978⟩,⟨⟨Z309,(R (R (R Z5086 u14 14) u78 78) u84 84),Z309,Z309⟩,⟨(R Z1227 u56 56),(R (R Z6484 u88 88) u119 119),(R Z1227 u56 56),(R Z1227 u56 56)⟩,Z2056,Z3399⟩,⟨⟨Z512,(R (R Z5185 u14 14) u78 78),Z512,Z512⟩,⟨Z1394,Z6891,Z1394,Z1394⟩,(R u107 Z2277 107),Z3771⟩,⟨⟨Z764,Z5641,Z764,Z764⟩,⟨(R u30 Z1524 30),(R Z7281 u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u113 Z2514 113),(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4920 u14 14) u78 78) u127 127),Z159,Z159⟩,⟨(R Z1091 u87 87),(R (R Z6246 u16 16) u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1847,(R (R Z7507 u88 88) u116 116),Z1847,Z1847⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z353,(R (R Z5118 u14 14) u78 78),Z353,Z353⟩,⟨Z1301,Z6724,Z1301,Z1301⟩,Z2193,Z3493⟩,⟨⟨Z579,Z5263,Z579,Z579⟩,⟨(R u60 Z1417 60),Z6939,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2320 109),Z3866⟩,⟨⟨(R Z825 u78 78),Z5756,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1579,(R Z7318 u16 16),Z1579,Z1579⟩,(R u113 Z2556 113),Z4445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,Z5980,Z927,Z927⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z7351 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u120 (R u118 Z2763 118) 120)⟩,⟨⟨(R u65 Z221 65),Z5027,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1150 23),(R Z6340 u119 119),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1930 109),(R Z7635 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u30 Z3177 30)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5142 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1335,Z6786,Z1335,Z1335⟩,(R u107 Z2229 107),Z3602⟩,⟨⟨Z612,(R Z5363 u84 84),Z612,Z612⟩,⟨Z1445,(R Z7016 u104 104),Z1445,Z1445⟩,(R u109 Z2361 109),Z4088⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4790 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R Z6056 u88 88),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7406 u116 116),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2924 113)⟩,⟨⟨Z277,(R (R Z5071 u14 14) u78 78),Z277,Z277⟩,⟨(R u23 Z1168 23),Z6422,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2021,(R Z7798 u116 116),Z2021,Z2021⟩,Z3318⟩,⟨⟨Z489,(R (R (R Z5164 u14 14) u78 78) u127 127),Z489,Z489⟩,⟨Z1362,(R Z6842 u104 104),Z1362,Z1362⟩,(R u43 Z2246 43),Z3719⟩,⟨⟨Z724,(R Z5392 u84 84),Z724,Z724⟩,⟨Z1507,(R (R Z7183 u16 16) u116 116),Z1507,Z1507⟩,(R u128 Z2480 128),(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,Z6140,Z1006,Z1006⟩,⟨Z1807,(R Z7448 u116 116),Z1807,Z1807⟩,Z2992⟩,⟨⟨Z330,(R (R Z5091 u14 14) u78 78),Z330,Z330⟩,⟨Z1276,Z6540,Z1276,Z1276⟩,Z2064,Z3432⟩,⟨⟨(R u43 Z531 43),(R Z5196 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,Z6915,Z1403,Z1403⟩,(R u45 Z2301 45),Z3823⟩,⟨⟨Z775,Z5664,Z775,Z775⟩,⟨(R u30 Z1532 30),(R Z7296 u16 16),(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2518 113),(R (R (R Z4187 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z4941 u84 84),Z164,Z164⟩,⟨Z1096,(R Z6256 u16 16),Z1096,Z1096⟩,⟨Z1856,(R Z7546 u104 104),Z1856,Z1856⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z359,(R (R Z5122 u14 14) u78 78),Z359,Z359⟩,⟨Z1306,Z6740,Z1306,Z1306⟩,Z2202,Z3512⟩,⟨⟨(R Z590 u16 16),Z5271,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1421,Z6946,Z1421,Z1421⟩,(R u109 Z2324 109),Z3876⟩,⟨⟨(R Z829 u78 78),Z5766,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u23 Z1583 23),(R Z7324 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2576 49),(R Z4512 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4592,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5778 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,(R (R Z7335 u16 16) u88 88),Z1588,Z1588⟩,(R (R Z2626 u116 116) u119 119)⟩,⟨⟨Z182,(R (R Z4951 u84 84) u127 127),Z182,Z182⟩,⟨(R u30 Z1103 30),(R Z6286 u16 16),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R (R Z1884 u104 104) u116 116),(R Z7571 u88 88),(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,(R u45 Z3115 45)⟩,⟨⟨Z369,(R (R Z5129 u14 14) u78 78),Z369,Z369⟩,⟨(R u30 Z1313 30),(R Z6765 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u43 Z2212 43),Z3557⟩,⟨⟨Z597,(R Z5340 u84 84),Z597,Z597⟩,⟨(R u60 Z1426 60),(R Z6966 u116 116),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2329,Z3884⟩⟩,⟨⟨⟨Z35,(R (R Z4758 u14 14) u78 78),Z35,Z35⟩,⟨Z934,(R Z6012 u116 116),Z934,Z934⟩,⟨(R u30 Z1627 30),(R Z7375 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u120 (R u118 Z2774 118) 120)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1155 23),Z6360,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u118 Z1975 118),(R (R Z7661 u88 88) u104 104),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u128 (R u118 Z3198 118) 128)⟩,⟨⟨(R u65 Z437 65),(R (R Z5149 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z6800 u104 104),Z1343,Z1343⟩,(R u107 Z2235 107),Z3619⟩,⟨⟨Z617,(R Z5373 u84 84),Z617,Z617⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z7062 u16 16) u104 104),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u45 (R u43 Z2395 43) 45),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,Z6076,Z995,Z995⟩,⟨Z1770,(R Z7423 u88 88),Z1770,Z1770⟩,Z2946⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1204 23),Z6442,(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R (R Z2046 u104 104) u119 119),Z3326⟩,⟨⟨Z505,(R (R Z5172 u14 14) u78 78),Z505,Z505⟩,⟨Z1385,(R Z6863 u104 104),Z1385,Z1385⟩,(R u43 Z2251 43),Z3759⟩,⟨⟨(R Z749 u16 16),Z5593,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u94 94),(R Z7215 u88 88),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2507 113),(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4911 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1014,Z6176,Z1014,Z1014⟩,⟨(R u107 Z1828 107),(R Z7489 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2998 u124 124)⟩,⟨⟨Z344,(R (R Z5096 u14 14) u78 78),Z344,Z344⟩,⟨Z1286,(R Z6620 u119 119),Z1286,Z1286⟩,(R u109 (R u107 Z2140 107) 109),Z3460⟩,⟨⟨(R u107 Z551 107),(R Z5206 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1410,(R Z6922 u16 16),Z1410,Z1410⟩,(R u45 Z2311 45),Z3858⟩,⟨⟨Z811,(R Z5701 u127 127),Z811,Z811⟩,⟨(R u30 (R Z1543 u14 14) 30),(R Z7305 u16 16),(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,(R u49 Z2526 49),(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4648 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z5855,Z883,Z883⟩,⟨(R u23 Z1592 23),(R (R (R Z7340 u16 16) u88 88) u119 119),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R Z2651 u56 56)⟩,⟨⟨(R Z190 u84 84),Z4992,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1112 30),(R Z6302 u88 88),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R (R Z1888 u104 104) u116 116),Z7580,(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,(R u109 Z3137 109)⟩,⟨⟨Z380,(R (R Z5133 u14 14) u78 78),Z380,Z380⟩,⟨(R u30 Z1319 30),(R (R Z6773 u16 16) u104 104),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u43 Z2222 43),Z3572⟩,⟨⟨Z604,(R Z5347 u84 84),Z604,Z604⟩,⟨Z1430,(R Z6974 u88 88),Z1430,Z1430⟩,(R u45 Z2334 45),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4762 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z954 23),(R Z6040 u16 16),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u128 Z1658 128),(R (R (R Z7389 u16 16) u116 116) u119 119),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u118 Z2780 118)⟩,⟨⟨Z244,(R (R Z5062 u14 14) u78 78),Z244,Z244⟩,⟨(R u23 Z1159 23),(R Z6392 u119 119),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u118 Z1989 118),(R (R Z7668 u88 88) u116 116),(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R Z3236 u64 64)⟩,⟨⟨Z459,(R (R Z5155 u14 14) u78 78),Z459,Z459⟩,⟨Z1353,(R Z6812 u104 104),Z1353,Z1353⟩,(R u107 Z2239 107),Z3680⟩,⟨⟨(R u45 Z634 45),(R Z5380 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1467 30),(R Z7110 u88 88),(R u30 Z1467 30),(R u30 Z1467 30)⟩,Z2435,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4863,Z87,Z87⟩,⟨Z999,(R Z6108 u16 16),Z999,Z999⟩,⟨Z1778,(R (R Z7428 u88 88) u104 104),Z1778,Z1778⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1213,(R Z6464 u88 88),Z1213,Z1213⟩,Z2051,Z3376⟩,⟨⟨Z509,(R (R Z5178 u14 14) u78 78),Z509,Z509⟩,⟨Z1390,(R Z6872 u104 104),Z1390,Z1390⟩,(R u107 Z2272 107),Z3763⟩,⟨⟨Z755,Z5611,Z755,Z755⟩,⟨(R u30 Z1520 30),Z7238,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u113 Z2511 113),(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z4915 u14 14) u78 78),Z146,Z146⟩,⟨Z1077,(R Z6240 u16 16),Z1077,Z1077⟩,⟨Z1840,(R Z7502 u88 88),Z1840,Z1840⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z350 u87 87),(R (R Z5115 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1293,(R Z6715 u16 16),Z1293,Z1293⟩,Z2176,Z3467⟩,⟨⟨(R u107 Z558 107),Z5256,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1414,Z6933,Z1414,Z1414⟩,(R u109 Z2315 109),Z3862⟩,⟨⟨Z821,(R Z5746 u127 127),Z821,Z821⟩,⟨Z1576,(R Z7310 u16 16),Z1576,Z1576⟩,(R u118 (R u113 Z2553 113) 118),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4733 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z5972,Z906,Z906⟩,⟨Z1610,(R (R Z7347 u16 16) u104 104),Z1610,Z1610⟩,(R u113 Z2725 113)⟩,⟨⟨Z194,Z5013,Z194,Z194⟩,⟨(R u118 Z1140 118),Z6324,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1918 109),(R (R Z7618 u104 104) u116 116),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z400 u88 88),(R (R Z5139 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u30 Z1324 30),Z6780,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2226 107),Z3585⟩,⟨⟨Z609,(R Z5353 u84 84),Z609,Z609⟩,⟨Z1434,(R (R Z6979 u88 88) u119 119),Z1434,Z1434⟩,(R u109 Z2357 109),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4768 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z6050,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7399 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2893⟩,⟨⟨Z270,(R (R Z5066 u14 14) u78 78),Z270,Z270⟩,⟨(R u23 Z1164 23),Z6410,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2017,(R (R Z7756 u104 104) u119 119),Z2017,Z2017⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z480 u14 14),(R (R Z5159 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1358 u94 94),(R (R Z6823 u88 88) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2243 43),Z3708⟩,⟨⟨(R u109 Z663 109),(R Z5384 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1504,(R Z7173 u16 16),Z1504,Z1504⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1003,Z6120,Z1003,Z1003⟩,⟨Z1782,Z7434,Z1782,Z1782⟩,Z2979⟩,⟨⟨(R u23 Z310 23),(R (R (R (R Z5087 u14 14) u78 78) u84 84) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1254,Z6496,Z1254,Z1254⟩,Z2058,Z3412⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5186 u14 14) u78 78) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1395,(R Z6895 u104 104),Z1395,Z1395⟩,(R u45 Z2298 45),Z3794⟩,⟨⟨Z772,(R Z5652 u127 127),Z772,Z772⟩,⟨(R u30 Z1526 30),(R Z7293 u16 16),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u113 Z2515 113),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R Z4921 u84 84),Z160,Z160⟩,⟨Z1093,(R (R Z6248 u16 16) u88 88),Z1093,Z1093⟩,⟨Z1849,Z7514,Z1849,Z1849⟩,(R u60 Z3067 60)⟩,⟨⟨Z354,(R (R Z5119 u14 14) u78 78),Z354,Z354⟩,⟨Z1302,(R Z6725 u104 104),Z1302,Z1302⟩,Z2198,Z3495⟩,⟨⟨(R Z586 u16 16),(R Z5267 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1418,(R Z6940 u104 104),Z1418,Z1418⟩,(R u109 Z2321 109),Z3868⟩,⟨⟨(R Z826 u78 78),Z5759,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u23 Z1580 23),(R (R Z7320 u16 16) u88 88),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2557 113),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4753 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R Z5984 u88 88),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z7357 u16 16) u116 116),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u120 (R u118 Z2764 118) 120)⟩,⟨⟨(R u65 Z225 65),(R Z5035 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1151 23),Z6344,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1931 109),(R Z7644 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5143 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1336,(R Z6787 u104 104),Z1336,Z1336⟩,(R u107 Z2230 107),Z3613⟩,⟨⟨Z613,(R Z5367 u84 84),Z613,Z613⟩,⟨Z1451,(R (R Z7022 u104 104) u116 116),Z1451,Z1451⟩,(R u109 Z2363 109),Z4113⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4791 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z6060,Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7411 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,(R (R (R Z5072 u14 14) u78 78) u127 127),Z285,Z285⟩,⟨(R u23 Z1169 23),(R Z6426 u104 104),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2022,(R (R Z7803 u104 104) u116 116),Z2022,Z2022⟩,Z3322⟩,⟨⟨Z495,(R (R Z5166 u14 14) u78 78),Z495,Z495⟩,⟨Z1381,(R Z6843 u116 116),Z1381,Z1381⟩,(R u43 Z2247 43),Z3722⟩,⟨⟨Z736,(R Z5398 u84 84),Z736,Z736⟩,⟨Z1509,(R (R Z7185 u16 16) u119 119),Z1509,Z1509⟩,(R Z2483 u104 104),(R (R Z4150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4906 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,(R Z6148 u104 104),Z1007,Z1007⟩,⟨(R u107 Z1815 107),Z7451,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2993 u124 124)⟩,⟨⟨Z331,(R (R Z5092 u14 14) u78 78),Z331,Z331⟩,⟨Z1279,(R Z6548 u104 104),Z1279,Z1279⟩,Z2067,Z3433⟩,⟨⟨(R u107 Z542 107),(R Z5197 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1404,(R Z6917 u16 16),Z1404,Z1404⟩,(R u45 Z2307 45),Z3830⟩,⟨⟨Z776,Z5666,Z776,Z776⟩,⟨(R u30 Z1534 30),(R Z7297 u16 16),(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u113 Z2519 113),(R (R (R Z4188 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨Z172,(R Z4942 u84 84),Z172,Z172⟩,⟨(R u30 Z1097 30),(R Z6264 u16 16),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1858,(R (R Z7552 u104 104) u116 116),Z1858,Z1858⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z360,(R (R Z5125 u14 14) u78 78),Z360,Z360⟩,⟨Z1307,(R Z6742 u104 104),Z1307,Z1307⟩,Z2203,Z3517⟩,⟨⟨(R Z591 u16 16),Z5275,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1422 60),(R Z6947 u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2325 109),Z3880⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5767 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,(R (R Z7326 u16 16) u104 104),Z1584,Z1584⟩,(R u49 Z2578 49),Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5788 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1589 23),(R (R Z7336 u16 16) u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u60 Z2637 60)⟩,⟨⟨Z185,Z4979,Z185,Z185⟩,⟨(R u30 Z1106 30),Z6296,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1885 u104 104),(R (R Z7572 u88 88) u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u45 Z3117 45)⟩,⟨⟨Z372,(R (R Z5130 u14 14) u78 78),Z372,Z372⟩,⟨(R u30 Z1314 30),(R (R Z6767 u16 16) u88 88),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u43 Z2213 43),Z3559⟩,⟨⟨Z599,(R Z5342 u84 84),Z599,Z599⟩,⟨Z1427,(R Z6968 u119 119),Z1427,Z1427⟩,(R u45 Z2330 45),Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4759 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z6032,Z936,Z936⟩,⟨(R u30 Z1636 30),(R (R Z7377 u16 16) u104 104),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u120 (R u118 Z2775 118) 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z5058 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1156 23),Z6364,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u118 Z1979 118),(R (R Z7664 u88 88) u119 119),(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5150 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R Z6801 u116 116),Z1347,Z1347⟩,(R u107 Z2236 107),Z3620⟩,⟨⟨Z618,(R Z5374 u84 84),Z618,Z618⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z7065 u16 16) u119 119),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u109 (R u107 Z2409 107) 109),(R (R (R Z4125 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,(R Z6080 u104 104),Z996,Z996⟩,⟨Z1771,(R Z7424 u88 88),Z1771,Z1771⟩,(R u60 Z2958 60)⟩,⟨⟨Z296,(R (R (R Z5078 u14 14) u78 78) u84 84),Z296,Z296⟩,⟨(R u23 Z1206 23),(R Z6454 u88 88),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R (R Z2047 u104 104) u119 119),Z3339⟩,⟨⟨(R Z506 u78 78),(R (R Z5173 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1387,(R Z6864 u116 116),Z1387,Z1387⟩,(R u60 (R u43 Z2252 43) 60),Z3760⟩,⟨⟨Z750,Z5599,Z750,Z750⟩,⟨(R Z1516 u94 94),(R Z7227 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2508 113),(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4912 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z6182,Z1042,Z1042⟩,⟨(R u107 Z1830 107),Z7490,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2999⟩,⟨⟨(R Z347 u87 87),(R (R Z5097 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1287,Z6648,Z1287,Z1287⟩,(R u109 (R u107 Z2141 107) 109),Z3463⟩,⟨⟨(R u107 Z554 107),(R (R Z5207 u84 84) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1411,(R (R Z6926 u16 16) u104 104),Z1411,Z1411⟩,(R u45 Z2312 45),Z3859⟩,⟨⟨Z812,(R Z5707 u127 127),Z812,Z812⟩,⟨(R u30 (R Z1544 u14 14) 30),(R Z7307 u16 16),(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,(R u49 Z2530 49),(R Z4294 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4692 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R Z5862 u127 127),Z894,Z894⟩,⟨Z1599,(R (R Z7341 u16 16) u88 88),Z1599,Z1599⟩,(R u118 (R u113 Z2712 113) 118)⟩,⟨⟨(R Z191 u84 84),(R Z5001 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,(R Z6304 u88 88),Z1127,Z1127⟩,⟨(R (R Z1889 u104 104) u116 116),Z7610,(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,(R u109 Z3139 109)⟩,⟨⟨Z381,(R (R Z5136 u14 14) u78 78),Z381,Z381⟩,⟨(R u30 Z1320 30),(R (R Z6774 u16 16) u116 116),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u43 Z2223 43),Z3575⟩,⟨⟨Z605,(R Z5350 u84 84),Z605,Z605⟩,⟨(R u60 Z1431 60),(R Z6975 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2335 45),(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4763 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z6042,Z982,Z982⟩,⟨(R u128 Z1661 128),(R (R Z7390 u16 16) u116 116),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u118 Z2785 118)⟩,⟨⟨Z247,(R (R Z5063 u14 14) u78 78),Z247,Z247⟩,⟨(R u23 Z1161 23),(R Z6402 u88 88),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z1991 u104 104),(R (R (R Z7673 u88 88) u104 104) u116 116),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z3237⟩,⟨⟨Z463,(R (R (R Z5156 u14 14) u78 78) u127 127),Z463,Z463⟩,⟨(R Z1354 u94 94),(R Z6813 u116 116),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u107 Z2240 107),Z3684⟩,⟨⟨(R u109 Z657 109),(R (R Z5381 u84 84) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1468 30),(R (R Z7112 u88 88) u104 104),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R Z2456 u64 64),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,Z6112,Z1000,Z1000⟩,⟨Z1779,(R (R Z7429 u88 88) u116 116),Z1779,Z1779⟩,Z2965⟩,⟨⟨Z300,(R (R (R Z5082 u14 14) u78 78) u84 84),Z300,Z300⟩,⟨Z1215,(R (R Z6472 u88 88) u104 104),Z1215,Z1215⟩,Z2053,Z3378⟩,⟨⟨(R Z510 u78 78),(R (R Z5181 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1391,(R Z6885 u16 16),Z1391,Z1391⟩,(R u107 Z2273 107),Z3764⟩,⟨⟨Z758,Z5615,Z758,Z758⟩,⟨(R u30 Z1521 30),Z7246,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u113 Z2512 113),(R (R Z4181 u14 14) u78 78)⟩⟩,⟨⟨⟨Z150,(R (R Z4916 u14 14) u78 78),Z150,Z150⟩,⟨(R Z1089 u87 87),(R Z6242 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1841,(R Z7504 u88 88),Z1841,Z1841⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z351 u87 87),(R (R Z5116 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1296,Z6718,Z1296,Z1296⟩,Z2177,Z3489⟩,⟨⟨Z559,(R Z5257 u127 127),Z559,Z559⟩,⟨Z1415,(R Z6934 u88 88),Z1415,Z1415⟩,(R u109 Z2316 109),Z3863⟩,⟨⟨Z822,Z5753,Z822,Z822⟩,⟨(R u23 Z1577 23),(R (R Z7315 u16 16) u116 116),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u118 (R u113 Z2554 113) 118),Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z5976,Z907,Z907⟩,⟨(R Z1619 u87 87),(R (R Z7348 u16 16) u116 116),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z195 1),Z5019,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6328 u104 104),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1924 109),(R Z7630 u119 119),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z3153 u127 127)⟩,⟨⟨(R Z401 u104 104),(R (R Z5140 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u30 Z1325 30),(R Z6781 u88 88),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2227 107),Z3598⟩,⟨⟨Z610,(R Z5358 u84 84),Z610,Z610⟩,⟨Z1440,(R Z6980 u88 88),Z1440,Z1440⟩,(R u109 Z2358 109),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),Z6052,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7401,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z272 u14 14),(R (R Z5067 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1166 23),Z6418,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2018,(R Z7761 u116 116),Z2018,Z2018⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R Z484 u14 14),(R (R Z5160 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1359 u94 94),(R (R Z6824 u88 88) u116 116),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2244 43),Z3716⟩,⟨⟨(R u109 Z664 109),(R Z5385 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1505,(R Z7174 u16 16),Z1505,Z1505⟩,(R (R Z2460 u16 16) u64 64),(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4903 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R Z6124 u88 88),Z1004,Z1004⟩,⟨Z1784,Z7442,Z1784,Z1784⟩,Z2982⟩,⟨⟨(R u23 Z320 23),(R (R Z5089 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1255,(R Z6516 u116 116),Z1255,Z1255⟩,Z2060,Z3417⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5192 u14 14) u78 78) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1397,Z6904,Z1397,Z1397⟩,(R u45 Z2299 45),Z3799⟩,⟨⟨Z773,(R Z5662 u127 127),Z773,Z773⟩,⟨(R u30 Z1528 30),(R Z7294 u16 16),(R u30 Z1528 30),(R u30 Z1528 30)⟩,(R u113 Z2516 113),(R (R (R Z4185 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨Z161,(R Z4939 u84 84),Z161,Z161⟩,⟨(R Z1094 u87 87),(R Z6250 u16 16),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1850,(R Z7525 u104 104),Z1850,Z1850⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z356,(R (R Z5120 u14 14) u78 78),Z356,Z356⟩,⟨Z1304,(R Z6732 u16 16),Z1304,Z1304⟩,Z2200,Z3496⟩,⟨⟨(R Z588 u16 16),Z5268,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,(R Z6941 u116 116),Z1419,Z1419⟩,(R u109 Z2322 109),Z3874⟩,⟨⟨(R Z827 u78 78),(R Z5760 u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u23 Z1581 23),(R Z7321 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2558 113),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4755 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z931 u84 84),Z5992,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z7359 u16 16) u119 119),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u120 (R u118 Z2771 118) 120)⟩,⟨⟨(R u65 Z226 65),Z5040,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1152 23),Z6350,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1939,(R (R Z7646 u88 88) u104 104),Z1939,Z1939⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5146 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1337,(R Z6788 u116 116),Z1337,Z1337⟩,(R u107 Z2232 107),Z3614⟩,⟨⟨Z614,(R Z5368 u84 84),Z614,Z614⟩,⟨(R Z1460 u84 84),(R Z7054 u16 16),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u45 (R u43 Z2383 43) 45),Z4115⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4792 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z6064,Z992,Z992⟩,⟨Z1731,Z7413,Z1731,Z1731⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,(R (R (R Z5073 u14 14) u78 78) u84 84),Z286,Z286⟩,⟨(R u23 Z1173 23),(R Z6430 u116 116),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2035,(R Z7815 u119 119),Z2035,Z2035⟩,Z3323⟩,⟨⟨Z499,(R (R Z5167 u14 14) u78 78),Z499,Z499⟩,⟨Z1382,Z6856,Z1382,Z1382⟩,(R u60 (R u43 Z2248 43) 60),Z3733⟩,⟨⟨(R Z746 u16 16),(R Z5410 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1510,Z7191,Z1510,Z1510⟩,(R u49 Z2499 49),(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4908 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R Z6152 u116 116),Z1008,Z1008⟩,⟨(R u107 Z1818 107),(R Z7468 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2994 u124 124)⟩,⟨⟨Z333,(R (R Z5093 u14 14) u78 78),Z333,Z333⟩,⟨Z1281,(R Z6552 u116 116),Z1281,Z1281⟩,(R u45 (R u43 Z2103 43) 45),Z3434⟩,⟨⟨(R u107 Z545 107),(R Z5198 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1407,(R Z6918 u16 16),Z1407,Z1407⟩,(R u45 Z2308 45),Z3843⟩,⟨⟨Z808,(R Z5671 u127 127),Z808,Z808⟩,⟨(R u30 Z1537 30),(R Z7299 u16 16),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u113 Z2521 113),(R Z4270 u84 84)⟩⟩,⟨⟨⟨Z176,(R Z4945 u84 84),Z176,Z176⟩,⟨Z1098,(R Z6266 u16 16),Z1098,Z1098⟩,⟨Z1862,(R Z7567 u88 88),Z1862,Z1862⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z363,(R (R (R Z5126 u14 14) u78 78) u127 127),Z363,Z363⟩,⟨(R u30 Z1308 30),(R Z6758 u104 104),(R u30 Z1308 30),(R u30 Z1308 30)⟩,Z2204,Z3540⟩,⟨⟨Z592,(R Z5276 u127 127),Z592,Z592⟩,⟨(R u60 Z1423 60),(R Z6959 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2326 109),Z3881⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5772,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1585,(R (R Z7327 u16 16) u116 116),Z1585,Z1585⟩,(R u49 Z2579 49),Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4624,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5802,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1590 23),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u60 Z2642 60)⟩,⟨⟨(R Z188 u84 84),Z4981,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1107,Z6298,Z1107,Z1107⟩,⟨(R (R Z1886 u104 104) u116 116),(R (R Z7573 u88 88) u116 116),(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z377 u16 16),(R (R Z5131 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1317,(R Z6768 u16 16),Z1317,Z1317⟩,(R u43 Z2214 43),Z3560⟩,⟨⟨Z602,(R Z5343 u84 84),Z602,Z602⟩,⟨(R u60 Z1428 60),Z6969,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2331 45),Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4760 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z941 23),Z6036,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7380 u16 16) u119 119),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u120 (R u118 Z2776 118) 120)⟩,⟨⟨(R u65 Z237 65),(R (R Z5060 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1157 23),Z6372,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u118 Z1986 118),(R Z7665 u88 88),(R u118 Z1986 118),(R u118 Z1986 118)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z5151 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1348,(R Z6806 u88 88),Z1348,Z1348⟩,(R u107 Z2237 107),Z3649⟩,⟨⟨(R u45 Z631 45),(R Z5375 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z7070 u88 88),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u109 (R u107 Z2419 107) 109),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,(R Z6092 u119 119),Z997,Z997⟩,⟨Z1772,(R Z7426 u88 88),Z1772,Z1772⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1207 23),(R Z6456 u88 88),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R Z2048 u119 119),Z3357⟩,⟨⟨(R Z507 u78 78),(R (R Z5176 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1388,(R (R Z6869 u104 104) u116 116),Z1388,Z1388⟩,(R u107 Z2269 107),Z3761⟩,⟨⟨Z752,Z5609,Z752,Z752⟩,⟨(R Z1517 u94 94),(R Z7228 u88 88),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2509 113),(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z4913 u14 14) u78 78),Z139,Z139⟩,⟨Z1067,Z6226,Z1067,Z1067⟩,⟨Z1833,Z7493,Z1833,Z1833⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z348,(R (R Z5100 u14 14) u78 78),Z348,Z348⟩,⟨Z1290,(R (R Z6680 u116 116) u119 119),Z1290,Z1290⟩,Z2155,Z3464⟩,⟨⟨(R u107 Z556 107),Z5247,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,(R (R Z6927 u16 16) u116 116),Z1412,Z1412⟩,(R u109 Z2313 109),Z3860⟩,⟨⟨Z813,(R Z5716 u127 127),Z813,Z813⟩,⟨Z1572,(R (R Z7308 u16 16) u88 88),Z1572,Z1572⟩,(R u49 Z2531 49),(R Z4306 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4708 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z904,Z5956,Z904,Z904⟩,⟨Z1601,(R Z7343 u16 16),Z1601,Z1601⟩,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨(R Z192 u84 84),Z5010,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u118 Z1128 118),Z6312,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1890,(R Z7612 u104 104),Z1890,Z1890⟩,(R u109 Z3141 109)⟩,⟨⟨Z384,(R (R (R Z5137 u14 14) u78 78) u127 127),Z384,Z384⟩,⟨Z1321,(R Z6777 u16 16),Z1321,Z1321⟩,(R u43 Z2224 43),Z3578⟩,⟨⟨Z606,(R (R Z5351 u84 84) u127 127),Z606,Z606⟩,⟨(R u60 Z1432 60),(R (R Z6976 u88 88) u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2337 45),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4766 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z6044,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u128 Z1670 128),(R (R Z7395 u16 16) u119 119),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u23 Z2805 23)⟩,⟨⟨Z263,(R (R Z5064 u14 14) u78 78),Z263,Z263⟩,⟨(R u23 Z1162 23),(R Z6404 u88 88),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1996,(R (R Z7685 u88 88) u119 119),Z1996,Z1996⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z474,(R (R Z5157 u14 14) u78 78),Z474,Z474⟩,⟨(R Z1355 u94 94),(R Z6819 u88 88),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u107 Z2241 107),Z3688⟩,⟨⟨(R u109 Z659 109),(R Z5382 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1471 30),(R Z7131 u104 104),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R Z2457 u16 16),(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4867 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z6116,Z1001,Z1001⟩,⟨Z1780,(R (R Z7431 u88 88) u119 119),Z1780,Z1780⟩,Z2971⟩,⟨⟨(R u23 Z308 23),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1218,(R (R Z6476 u88 88) u116 116),Z1218,Z1218⟩,Z2054,Z3392⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5182 u14 14) u78 78) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1392,(R Z6889 u88 88),Z1392,Z1392⟩,(R u107 Z2275 107),Z3769⟩,⟨⟨Z761,(R Z5616 u127 127),Z761,Z761⟩,⟨(R u30 Z1523 30),Z7255,(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u113 Z2513 113),(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z4919 u14 14) u78 78),Z158,Z158⟩,⟨(R Z1090 u87 87),(R Z6244 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1843,(R (R Z7506 u88 88) u104 104),Z1843,Z1843⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z352 u87 87),(R (R Z5117 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1299,(R Z6719 u88 88),Z1299,Z1299⟩,Z2178,Z3491⟩,⟨⟨Z565,Z5258,Z565,Z565⟩,⟨Z1416,Z6936,Z1416,Z1416⟩,(R u109 Z2317 109),Z3864⟩,⟨⟨(R Z824 u78 78),Z5755,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1578,(R (R Z7317 u16 16) u119 119),Z1578,Z1578⟩,(R u118 (R u113 Z2555 113) 118),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4751 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z5978,Z926,Z926⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z7350 u16 16) u119 119),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u120 (R u118 Z2762 118) 120)⟩,⟨⟨(R u1 Z200 1),Z5023,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1149 23),(R Z6332 u116 116),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1925 109),(R Z7633 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3158⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5141 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u30 Z1326 30),Z6783,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2228 107),Z3601⟩,⟨⟨Z611,(R (R Z5362 u84 84) u127 127),Z611,Z611⟩,⟨Z1442,(R Z6995 u104 104),Z1442,Z1442⟩,(R u109 Z2360 109),(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4789 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),(R Z6054 u88 88),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7405 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2921 113)⟩,⟨⟨Z276,(R (R Z5068 u14 14) u78 78),Z276,Z276⟩,⟨(R u23 Z1167 23),Z6420,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2020,(R Z7797 u104 104),Z2020,Z2020⟩,Z3317⟩,⟨⟨Z488,(R (R Z5163 u14 14) u78 78),Z488,Z488⟩,⟨Z1360,(R Z6833 u104 104),Z1360,Z1360⟩,(R u60 (R u43 Z2245 43) 60),Z3718⟩,⟨⟨(R Z665 u78 78),(R Z5390 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1506,(R (R Z7176 u16 16) u88 88),Z1506,Z1506⟩,(R u128 Z2477 128),(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4904 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z6132,Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R Z7447 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2991⟩,⟨⟨Z328,(R (R Z5090 u14 14) u78 78),Z328,Z328⟩,⟨Z1275,(R Z6524 u119 119),Z1275,Z1275⟩,Z2062,Z3418⟩,⟨⟨(R u43 Z525 43),(R Z5195 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1400,(R Z6905 u88 88),Z1400,Z1400⟩,(R u45 Z2300 45),Z3800⟩,⟨⟨Z774,Z5663,Z774,Z774⟩,⟨(R u30 Z1530 30),(R (R Z7295 u16 16) u88 88),(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u113 Z2517 113),(R (R (R Z4186 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨Z162,(R Z4940 u84 84),Z162,Z162⟩,⟨Z1095,(R Z6252 u16 16),Z1095,Z1095⟩,⟨Z1853,(R Z7526 u116 116),Z1853,Z1853⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z357,(R (R Z5121 u14 14) u78 78),Z357,Z357⟩,⟨Z1305,(R Z6736 u88 88),Z1305,Z1305⟩,Z2201,Z3510⟩,⟨⟨Z589,Z5270,Z589,Z589⟩,⟨(R u60 Z1420 60),Z6944,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2323 109),Z3875⟩,⟨⟨Z828,Z5763,Z828,Z828⟩,⟨Z1582,(R Z7322 u16 16),Z1582,Z1582⟩,Z2575,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4756 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z932 u84 84),Z6000,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1625,(R Z7360 u16 16),Z1625,Z1625⟩,(R u120 (R u118 Z2772 118) 120)⟩,⟨⟨(R u65 Z227 65),Z5042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1153 23),Z6352,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1943,(R (R Z7647 u88 88) u116 116),Z1943,Z1943⟩,(R u118 Z3189 118)⟩,⟨⟨Z406,(R (R (R Z5147 u14 14) u78 78) u127 127),Z406,Z406⟩,⟨Z1341,(R Z6794 u88 88),Z1341,Z1341⟩,(R u107 Z2233 107),Z3616⟩,⟨⟨Z615,(R Z5371 u84 84),Z615,Z615⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z7055 u16 16),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u45 (R u43 Z2393 43) 45),(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4794 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,Z6070,Z993,Z993⟩,⟨Z1742,(R Z7417 u104 104),Z1742,Z1742⟩,(R u113 Z2937 113)⟩,⟨⟨Z289,(R (R (R Z5075 u14 14) u78 78) u84 84),Z289,Z289⟩,⟨(R u23 Z1202 23),(R Z6438 u119 119),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R (R Z2043 u104 104) u119 119),Z3324⟩,⟨⟨Z500,(R (R Z5170 u14 14) u78 78),Z500,Z500⟩,⟨Z1383,(R Z6857 u104 104),Z1383,Z1383⟩,(R u43 Z2249 43),Z3756⟩,⟨⟨(R Z747 u16 16),(R (R Z5411 u84 84) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1513 u94 94),Z7192,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2505 49),(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4909 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,(R Z6160 u119 119),Z1009,Z1009⟩,⟨(R u107 Z1819 107),(R Z7469 u116 116),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2995 u124 124)⟩,⟨⟨Z335,(R (R Z5094 u14 14) u78 78),Z335,Z335⟩,⟨Z1283,(R Z6560 u119 119),Z1283,Z1283⟩,(R u109 (R u107 Z2129 107) 109),Z3437⟩,⟨⟨(R u107 Z547 107),(R Z5201 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1408,(R Z6919 u16 16),Z1408,Z1408⟩,(R u45 Z2309 45),Z3848⟩,⟨⟨Z809,Z5678,Z809,Z809⟩,⟨(R u30 (R Z1540 u14 14) 30),(R Z7300 u16 16),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,Z2522,(R Z4274 u84 84)⟩⟩,⟨⟨⟨Z178,(R Z4947 u84 84),Z178,Z178⟩,⟨(R u30 Z1100 30),(R (R Z6276 u16 16) u116 116),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1863,(R Z7568 u88 88),Z1863,Z1863⟩,Z3105⟩,⟨⟨Z365,(R (R Z5127 u14 14) u78 78),Z365,Z365⟩,⟨Z1309,Z6762,Z1309,Z1309⟩,Z2205,Z3546⟩,⟨⟨Z593,Z5296,Z593,Z593⟩,⟨Z1424,Z6963,Z1424,Z1424⟩,(R u109 Z2327 109),Z3882⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5774,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1586 23),(R (R Z7332 u16 16) u88 88),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2616 113),Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26114 ok26114)
