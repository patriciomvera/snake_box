import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s40327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121131123) (lf 765702107344224292) (lf 57349)) (node (lf 88520954912905) (lf 3342703) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 819741997224149020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023635) (lf 8265069198701746569292) (lf 2023635) (lf 2023635))) (node (node (lf 40133852209159) (lf 1711434936395595868) (lf 7674638258362913259556) (lf 40133852209159)) (node (lf 1351843) (lf 116561319460892) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 1080977167783411740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 950357388916310052) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401546) (lf 3490073) (lf 1071986461069115448) (lf 918828891648401546)) (node (lf 130303739125901) (lf 927851487487967304) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 1008918478260535372) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 747685508200841224) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 7852171285) (lf 918817891967795224) (lf 7852171285) (lf 7852171285)) (node (lf 53331750395921) (lf 7600896326860307644468) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218402152652) (lf 7674638245168773726220) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 1204363) (lf 1117027414004498644) (lf 792727003643379754) (lf 1204363)) (node (lf 2080595979) (lf 3539321) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 12214255644) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901657) (lf 1062965519663857672) (lf 8120901657) (lf 8120901657))) (node (node (lf 84122371432581) (lf 16712081601) (lf 1071947978161717286) (lf 84122371432581)) (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 123155906297886) (lf 57729259987013) (lf 57729259987013)) (node (lf 1013430876934635680) (lf 1062965521945559082) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 113810124955783) (lf 3309861) (lf 8781713156148537688168) (lf 113810124955783)) (node (lf 1369155863667154960) (lf 819734300642738192) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 114912724033677) (lf 131953475846196) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642343) (lf 7674593206973476683784) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190542357) (lf 3457357) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 837764098891923480) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 9150503893848021368884) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 855771899660582926) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 4630814725) (lf 16577880247) (lf 855781796473192498) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 837748700024881168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 1116991671687872540) (lf 1581121) (lf 1581121)) (node (lf 1007711) (lf 950352989393338382) (lf 1007711) (lf 1007711))) (node (node (lf 2885804043) (lf 3514795) (lf 855780690384846896) (lf 2885804043)) (node (lf 11879637129) (lf 14228676692) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035271) (lf 7822284265248361283614) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892547) (lf 116011630624824) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398541) (lf 3260721) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 105562780467216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 43435743043599) (lf 109964048269376) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712081641) (lf 1071931485487300616) (lf 16712081641) (lf 16712081641))) (node (node (lf 954846693886673028) (lf 3490135) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855784546461073558) (lf 6715425574329711493144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745107) (lf 7379562422871689527354) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 7674647253467540111374) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4764803079) (lf 16712114409) (lf 1098982773421408318) (lf 4764803079)) (node (lf 106113677910161) (lf 900827138058944536) (lf 106113677910161) (lf 106113677910161)) (node (lf 1663171) (lf 1080966172666970140) (lf 1663171) (lf 1663171)) (node (lf 1663131) (lf 1098994317488193556) (lf 1663131) (lf 1663131))) (node (node (lf 42333143965709) (lf 3408145) (lf 9002947953457562779696) (lf 42333143965709)) (node (lf 1342130965958639626) (lf 837769597188259894) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443753096) (lf 864790096044884020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 1099008065611399276) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559503) (lf 3195197) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061901273685835922) (lf 7600896307069098344464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071970524325265550) (lf 123159530176596) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846250155) (lf 747685508469276684) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 3309923) (lf 10671546503) (lf 10671546503)) (node (lf 11511056563710617616408) (lf 7379562404179991855128) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8117540287063797563540) (lf 9150503900445091135552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175145169) (lf 855771900063236116) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 548871) (lf 8121131061) (lf 855774099891798052) (lf 548871)) (node (lf 720660063086346376) (lf 3457393) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126002723126591642) (lf 954849988058529820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023575) (lf 950336496316022792) (lf 2023575) (lf 2023575))) (node (node (lf 40133852274697) (lf 2023663) (lf 936838887815708708) (lf 40133852274697)) (node (lf 1351717) (lf 837759151492251678) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 11544018974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778271) (lf 950352991003951142) (lf 778271) (lf 778271))) (node (node (lf 17043571204103) (lf 3440925) (lf 8707746012778725933118) (lf 17043571204103)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1117009267364134996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 87970057486344) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 1080947480969052184) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 7379562419573154644020) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994217999302828) (lf 8781532961585907662860) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 1597587) (lf 1103514964915290292) (lf 936842191719497770) (lf 1597587)) (node (lf 12550660251) (lf 3416479) (lf 12550660251) (lf 12550660251)) (node (lf 1432179320012849182) (lf 13690830876) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 14564368537) (lf 116009215295500) (lf 14564368537) (lf 14564368537))) (node (node (lf 110511187370117) (lf 3162371) (lf 7674638261661448142890) (lf 110511187370117)) (node (lf 1324114369164140578) (lf 12482797626) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 57729796874309) (lf 6862999530218191224862) (lf 57729796874309) (lf 57729796874309)) (node (lf 876647) (lf 950363986791481392) (lf 876647) (lf 876647))) (node (node (lf 927828394321764490) (lf 3227943) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16174686381) (lf 954842291477118992) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629957) (lf 116560447045686) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642313) (lf 8560054936911655288840) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 3440975) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 954857689203769368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353737) (lf 9150666023434607001652) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 1062937482520002574) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13221568645) (lf 2039929) (lf 104464342564920) (lf 13221568645)) (node (lf 88521357582479) (lf 1116982327450206224) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543153) (lf 918834384642424860) (lf 4362543153) (lf 4362543153)) (node (lf 1007691) (lf 1062965520066510862) (lf 1007691) (lf 1007691))) (node (node (lf 10403029131) (lf 3211529) (lf 1062946276330897456) (lf 10403029131)) (node (lf 15637815461) (lf 878301994975412276) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035269) (lf 12081004596) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 129756532932664) (lf 1925283) (lf 1925283))) (node (node (lf 10035389090457605750796) (lf 3195187) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602945179827) (lf 136349106503696) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 123158187999296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 8560145008904202862600) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813060) (lf 3473755) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107989974220062870) (lf 6863008534118911098904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1744981) (lf 7527172404258653405242) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 7674701296663068655630) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 9597689991) (lf 1007731) (lf 1044949473497514064) (lf 9597689991)) (node (lf 123705863905425) (lf 286748) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 927847081589604380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321749) (lf 96767761342512) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887797112474035109892) (lf 3522833) (lf 936846584397103154) (lf 9887797112474035109892)) (node (lf 129205167038635) (lf 1008913531129298998) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 1116991675178090548) (lf 13893214411) (lf 13893214411)) (node (lf 16443580645) (lf 7010393326728413020168) (lf 16443580645) (lf 16443580645))) (node (node (lf 114909770817677) (lf 3211583) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579221) (lf 7379562399781945344016) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 136354475212896) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194667) (lf 87970325921804) (lf 7584194667) (lf 7584194667))) (node (node (lf 1253401) (lf 3228009) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8265006119719660945432) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 8265096213702441074752) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 1098966279941685268) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1138821) (lf 112434528969722038816768052) (lf 1062939682751217700) (lf 1138821)) (node (lf 972865490711134344) (lf 3277173) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 483381) (lf 100067101294620) (lf 483381) (lf 483381)) (node (lf 5973385289) (lf 950357387037261832) (lf 5973385289) (lf 5973385289))) (node (node (lf 9740205143287027277830) (lf 137455464202430) (lf 7674728330355460833316) (lf 9740205143287027277830)) (node (lf 10773348927598900822020) (lf 1409091) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893181639) (lf 1080958479173025822) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457348696) (lf 1098994318696153126) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9961593089371192508422) (lf 3440927) (lf 8781587035567761784900) (lf 9961593089371192508422)) (node (lf 1062944631225090188) (lf 1080987068958376032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 100067638165556) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 1044923083607834632) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 3408201) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751380) (lf 6641539518842936737816) (lf 134152566751380) (lf 134152566751380)) (node (lf 132505178595533) (lf 8265006135112823734324) (lf 132505178595533) (lf 132505178595533)) (node (lf 1648378493627318350) (lf 8707908114877520871436) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 1409359877) (lf 8121147495) (lf 855780696961564720) (lf 1409359877)) (node (lf 1946378261) (lf 107214597963811) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372703) (lf 16107044892) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711885001) (lf 116007872430092) (lf 16711885001) (lf 16711885001))) (node (node (lf 13490069641) (lf 3227907) (lf 7674728333653995716650) (lf 13490069641)) (node (lf 12282290311) (lf 12885450816) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877828) (lf 6863008537417445982238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 106994141370981130044981282) (lf 1062965522348212272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9346855575561) (lf 3195179) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460881) (lf 6862900443329807499280) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132676) (lf 105565599039546) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 8560081958509419560968) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 98966247473176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906966728) (lf 9150422830154240180278) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 7674584203072756809742) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11074183301) (lf 13872496543863466164312) (lf 129753110380600) (lf 11074183301)) (node (lf 720663361889681550) (lf 94568939978776) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953575585) (lf 1080963973643681820) (lf 12953575585) (lf 12953575585)) (node (lf 1810643) (lf 950350790772703252) (lf 1810643) (lf 1810643))) (node (node (lf 11476787339) (lf 3178765) (lf 8560145030894435418160) (lf 11476787339)) (node (lf 127555161342116) (lf 900827139937992756) (lf 127555161342116) (lf 127555161342116)) (node (lf 128107668971721) (lf 13423181896) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 1062965523287736382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 88520417992845) (lf 3359031) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 7379508356586416799760) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967695) (lf 116561655005256) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960491) (lf 8707800026287440527368) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3440993) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 8264961083723387158552) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762974726248130400632852) (lf 7822347331036307374138) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194289) (lf 8781587005880947834894) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 10134610055) (lf 2056427) (lf 1062977066146562152) (lf 10134610055)) (node (lf 1008894837821472912) (lf 98966985670684) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 1116998268757737500) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 116011228725310) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835723) (lf 3195157) (lf 936856480001851448) (lf 112711552835723)) (node (lf 1053944578930204834) (lf 1008913531397734458) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893197963) (lf 1116992774689718326) (lf 13893197963) (lf 13893197963)) (node (lf 15906676933) (lf 6493893499862860808200) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 3375425) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412501) (lf 711652306021744664) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523123217) (lf 7527091336166825705524) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722662989) (lf 1044923083876270092) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10330573011789929414664) (lf 3178861) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 7822320290746845429784) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 9150666030031676768320) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 9002749779680795328532) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1138823) (lf 136905641205973) (lf 91270202982438) (lf 1138823)) (node (lf 1946378259) (lf 3424633) (lf 1946378259) (lf 1946378259)) (node (lf 434205) (lf 112161729380380) (lf 434205) (lf 434205)) (node (lf 8120967257) (lf 950367282642059272) (lf 8120967257) (lf 8120967257))) (node (node (lf 110510650499207) (lf 1974497) (lf 9002947946860493013028) (lf 110510650499207)) (node (lf 15369347237) (lf 112163273670732) (lf 15369347237) (lf 15369347237)) (node (lf 13893165191) (lf 102265185058846) (lf 13893165191) (lf 13893165191)) (node (lf 15101304993) (lf 950363986388828202) (lf 15101304993) (lf 15101304993))) (node (node (lf 87420906365063) (lf 3178789) (lf 9003056057440805912656) (lf 87420906365063)) (node (lf 167130062790672) (lf 83572547584016) (lf 167130062790672) (lf 167130062790672)) (node (lf 112713566560397) (lf 112162266251316) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 6493992579054663139336) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074131) (lf 3539273) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930803) (lf 9150296712871999160344) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858284177) (lf 7600959377255090946100) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058063) (lf 747685508603494414) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 2483134469) (lf 2040055) (lf 1062946279820984368) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 819744752043212816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325111) (lf 864790088797028380) (lf 12819325111) (lf 12819325111)) (node (lf 761931) (lf 1098994316951322636) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3293443) (lf 9002947950159027896362) (lf 1006739467)) (node (lf 1035927981061849222) (lf 13691805772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 8855274911780210950174) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 950367285460631602) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 3326251) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 1116987275252531216) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 116560715481146) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145189) (lf 882780298319167496) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235077) (lf 3539285) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 116558433779736) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609906933904) (lf 8265006136212335362102) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 8781415869095107444750) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1105927) (lf 13872496542763149099064) (lf 936853186835775550) (lf 1105927)) (node (lf 855771350710796430) (lf 13087473688) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 918836583665713180) (lf 565315) (lf 565315)) (node (lf 1728715) (lf 116008409301012) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3293453) (lf 8707746005082144538672) (lf 7453250302387237781643)) (node (lf 127555161325704) (lf 1080962877555081268) (lf 127555161325704) (lf 127555161325704)) (node (lf 7969930299079227113608) (lf 15033794656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 1062965524495695952) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015049) (lf 3211577) (lf 97316511015049) (lf 97316511015049)) (node (lf 6863008549520194945170) (lf 6863008529720864587792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071971074416656582) (lf 131955086458956) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906726059) (lf 6493893502061884063756) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 3539297) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 7527109335172172431384) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 7822320312737077985344) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856689) (lf 747685509006147604) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13356032135) (lf 1007733) (lf 1099008062188847212) (lf 13356032135)) (node (lf 303139) (lf 107214866432028) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1008918473160097820) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241755165) (lf 129756533358700) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835717) (lf 3375385) (lf 1098992666072973368) (lf 112711552835717)) (node (lf 97318390292621) (lf 918841539252813888) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 1008908582655885370) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 720657313366704136) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638247921714299016) (lf 3522881) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638464533) (lf 819738698689249304) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 9150404814656219037748) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 6493992581253686394892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573028832560971784) (lf 3342701) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911211163) (lf 8855364980474223640600) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777863) (lf 8265069196502723313736) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 936830091722686484) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 90117) (lf 7852679253) (lf 792723705108496420) (lf 90117)) (node (lf 119307817394325) (lf 3375473) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078634) (lf 864777994168942620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728663) (lf 8855365009061525962828) (lf 1728663) (lf 1728663))) (node (node (lf 13745036271621) (lf 2056439) (lf 801730897383931940) (lf 13745036271621)) (node (lf 1368227) (lf 123156241842204) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 1080980466318344220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123160135106764) (lf 936838888017231908) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 918828891648401540) (lf 3522841) (lf 1099008059235991608) (lf 918828891648401540)) (node (lf 97318390243469) (lf 1008916280780783688) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1117004869317623884) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 765699906710355976) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3260741) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 927825091356753944) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 8264979113515059462196) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152620) (lf 1098955282677432332) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 1335435) (lf 1117027414004498612) (lf 801734202898137130) (lf 1335435)) (node (lf 3959676955) (lf 3187075) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 12482723868) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 1071972718918615048) (lf 15101272277) (lf 15101272277))) (node (node (lf 9731907717) (lf 16711950529) (lf 7674701309857208188966) (lf 9731907717)) (node (lf 8412526040113556504708) (lf 13087719478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 131951999451166) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 1071972721200316458) (lf 843877) (lf 843877))) (node (node (lf 711647915559436422) (lf 3326245) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369155863667154960) (lf 837748699420655632) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 130306960662733) (lf 136351522422836) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454243913) (lf 765686707202113544) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46730922074117) (lf 3490125) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424767508519) (lf 900814493675225112) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 9150512901047276126260) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 882793497424855054) (lf 1974385) (lf 1974385)))) (node (node (node (lf 9463472261) (lf 2023655) (lf 936846589766008882) (lf 9463472261)) (node (lf 88521357615255) (lf 878304191582781456) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592313) (lf 837769590141796380) (lf 4362592313) (lf 4362592313)) (node (lf 680011) (lf 116008006647822) (lf 680011) (lf 680011))) (node (node (lf 2885902347) (lf 3547567) (lf 882802288551723056) (lf 2885902347)) (node (lf 15637815463) (lf 15033983072) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614601) (lf 8265006123018195828766) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892515) (lf 116012436029496) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398537) (lf 3309873) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 109960827043856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 112163071557696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175145161) (lf 1098953083654176776) (lf 16175145161) (lf 16175145161))) (node (node (lf 954862087250813074) (lf 3359067) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220161190) (lf 7084360455804573614104) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728707) (lf 7527136375461634375738) (lf 1728707) (lf 1728707)) (node (lf 16175194349) (lf 9002812826777043746830) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2617368583) (lf 16712114393) (lf 936856485370658884) (lf 2617368583)) (node (lf 123705863954577) (lf 954870333587488792) (lf 123705863954577) (lf 123705863954577)) (node (lf 1613893) (lf 1116994970222805020) (lf 1613893) (lf 1613893)) (node (lf 2056347) (lf 116009483894820) (lf 2056347) (lf 2056347))) (node (node (lf 9887580933094851559428) (lf 3440913) (lf 8707908134668730171440) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 900827140072210486) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663051) (lf 900818893063913524) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 720652915320127496) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417976457) (lf 3244349) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 7822257235954015617040) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 131955623329876) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 765699906978791436) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 3342691) (lf 12282224791) (lf 12282224791)) (node (lf 11511308769138242404404) (lf 7527136356769936703512) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9003002018649834406036) (lf 8265069192104676802624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145137) (lf 936836693356052500) (lf 16175145137) (lf 16175145137))))) (node (node (node (node (lf 155659) (lf 66528305913909) (lf 882795697656070180) (lf 155659)) (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 1008893184392282140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108004269683425430) (lf 950340894362599432) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 9739988966106397196292) (lf 2023615) (lf 1062939679261130788) (lf 9739988966106397196292)) (node (lf 1315079680977813508) (lf 954870333990141982) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1630279) (lf 837764099294576670) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 116009617260582) (lf 1843297) (lf 1843297))) (node (node (lf 43432789811215) (lf 3522845) (lf 8560226103384309628990) (lf 43432789811215)) (node (lf 792728653582860428) (lf 1008919579315667022) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947084) (lf 1080987067414872160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 855771899257929736) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3293511) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1116976278524887064) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192721) (lf 7527136372163099492404) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 8560226075896518934540) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 1117027413064843444) (lf 1062942981286101034) (lf 7158066364012550996100)) (node (lf 12550627475) (lf 3441021) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 13825064988) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 950352989259120652) (lf 15101272265) (lf 15101272265))) (node (node (lf 13490004101) (lf 3187075) (lf 8560090984400371990570) (lf 13490004101)) (node (lf 1324114368157466630) (lf 13087752250) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535120437257) (lf 7379508364282998194206) (lf 44535120437257) (lf 44535120437257)) (node (lf 942183) (lf 950367285326413872) (lf 942183) (lf 942183))) (node (node (lf 927828394321764486) (lf 3309863) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751766673) (lf 1008885487810871312) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793800333) (lf 123157516910646) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196226605860044900) (lf 792708304966385672) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 83417800140907063963435012) (lf 3457359) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 1008900884732313624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085524113) (lf 7084387493895012302902) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 1071944681774759950) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 10000375941) (lf 66528440393785) (lf 107762877497400) (lf 10000375941)) (node (lf 105014166282383) (lf 1116999919636250640) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 927841584031383580) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 614427) (lf 1098994317085540366) (lf 614427) (lf 614427))) (node (node (lf 11476770955) (lf 3227913) (lf 1071953475719856176) (lf 11476770955)) (node (lf 15637717129) (lf 837768497676632116) (lf 15637717129) (lf 15637717129)) (node (lf 114912455598217) (lf 12215222326) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 134154579509304) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750792) (lf 3227955) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816485367955) (lf 6715425569931664982032) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858300559) (lf 131954281152576) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976939) (lf 8707718961494147710984) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7084369463003828371480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 7822320309438543102010) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 7674728318260832927758) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 10134560903) (lf 1007723) (lf 1062963872007028816) (lf 10134560903)) (node (lf 123708011454617) (lf 1335324) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 954868679756480540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321741) (lf 116010289201200) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887797112474236461060) (lf 3358995) (lf 1098976173398360114) (lf 9887797112474236461060)) (node (lf 129204227498123) (lf 864793393975787578) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772262603) (lf 837769597792239670) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 7674476113383164837896) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559501) (lf 3244351) (lf 114910844559501) (lf 114910844559501)) (node (lf 3557187621) (lf 7600923328666862616592) (lf 3557187621) (lf 3557187621)) (node (lf 44535523155985) (lf 136355548954736) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722712141) (lf 855771899526365196) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 31337759301641) (lf 3260777) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228341811) (lf 8855301930079440338968) (lf 4228341811) (lf 4228341811)) (node (lf 974937) (lf 8855392024062220468288) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 6567779561946705330196) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1204357) (lf 136905641320661) (lf 1071946882005975076) (lf 1204357)) (node (lf 972865490711117960) (lf 3252619) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 483357) (lf 102266124582940) (lf 483357) (lf 483357)) (node (lf 8120901717) (lf 74772361183240) (lf 8120901717) (lf 8120901717))) (node (node (lf 9740205143287027277828) (lf 2040049) (lf 8560226089090658467876) (lf 9740205143287027277828)) (node (lf 10773348927598900822020) (lf 1597612) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 1116987276192055326) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457348688) (lf 950356289807319082) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9961593097067773902854) (lf 3473695) (lf 9002947964452679057476) (lf 9961593097067773902854)) (node (lf 1062946280693858444) (lf 1117024662070427760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 102266661453876) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847527) (lf 1062937482117349384) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3424585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 6715326495137909162008) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858316945) (lf 8855301945472603127860) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194347) (lf 7674512145478718750734) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483101701) (lf 8121147447) (lf 882802294725836848) (lf 2483101701)) (node (lf 1946329101) (lf 107212047613968) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 16643981340) (lf 12953575607) (lf 12953575607)) (node (lf 14564270233) (lf 950367282910494732) (lf 14564270233) (lf 14564270233))) (node (node (lf 13490135177) (lf 3252619) (lf 8560172049193664806954) (lf 13490135177)) (node (lf 15503646887) (lf 13087801408) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 7084369466302363254814) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892581) (lf 1071972721602969648) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3244331) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686353) (lf 11543904272) (lf 16174686353) (lf 16174686353)) (node (lf 8117504253868195217548) (lf 109963645616186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915977) (lf 801715504221143048) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 100065759117336) (lf 105015642841255) (lf 105015642841255)) (node (lf 8265082710607389065360) (lf 7379562420672666271798) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695729) (lf 7674593210272011567118) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13221666949) (lf 13872496543863466164280) (lf 130852622024760) (lf 13221666949)) (node (lf 855771900802187414) (lf 94568201084952) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953460897) (lf 1116992771199516700) (lf 12953460897) (lf 12953460897)) (node (lf 1810635) (lf 950352989795991572) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3195149) (lf 8781505959779352690736) (lf 13624270987)) (node (lf 1044931881714614408) (lf 918841538447507508) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 119311039013001) (lf 13691617356) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 950373883738456132) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015053) (lf 3424567) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 7527082309176361648144) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 136352864600136) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 3473761) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 8855256894083166552088) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771141) (lf 9150512904345811009594) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 9002947934765865107470) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11208351879) (lf 2056379) (lf 1071984265401319528) (lf 11208351879)) (node (lf 1008911880453079192) (lf 107214463729692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 112713432342661) (lf 954873077803057180) (lf 112713432342661) (lf 112713432342661)) (node (lf 761941) (lf 116011631378500) (lf 761941) (lf 761941))) (node (node (lf 95117487743109) (lf 3277077) (lf 1044949469739221048) (lf 95117487743109)) (node (lf 1053936882281627786) (lf 1080966176089964602) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 900822191598796858) (lf 15772246155) (lf 15772246155)) (node (lf 15906676901) (lf 639585917635510280) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844690577) (lf 3440961) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825639461) (lf 94568200765464) (lf 3825639461) (lf 3825639461)) (node (lf 62128917192783) (lf 7600878312461798129716) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194637) (lf 1062937482385784844) (lf 7584194637) (lf 7584194637))) (node (node (lf 10330573028832560988180) (lf 3195245) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 7600977376260437671960) (lf 105015911276715) (lf 105015911276715)) (node (lf 974871) (lf 7600977402648716738632) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 7674638249566820237332) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204359) (lf 136905641205941) (lf 855775199403425830) (lf 1204359)) (node (lf 1946378251) (lf 3449251) (lf 1946378251) (lf 1946378251)) (node (lf 1423172670513905692) (lf 116559775957020) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6510288921) (lf 936823494854443016) (lf 6510288921) (lf 6510288921))) (node (node (lf 10268778631) (lf 1974465) (lf 9003074047650059616292) (lf 10268778631)) (node (lf 12148056197) (lf 136350985551907) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 105563719991326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101272273) (lf 950367284923760682) (lf 15101272273) (lf 15101272273))) (node (node (lf 113809185431687) (lf 3195173) (lf 8781713142954398154832) (lf 113809185431687)) (node (lf 167133284139057) (lf 6715299469142098378768) (lf 167133284139057) (lf 167133284139057)) (node (lf 130305886871693) (lf 113261777895476) (lf 130305886871693) (lf 130305886871693)) (node (lf 15503777959) (lf 738665109437841416) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 3375437) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 11543969816) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573265) (lf 8855337974269622157364) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 765699907113009166) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 4630618117) (lf 16712130791) (lf 1071953479075741744) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 878301992559493136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 900818886352863260) (lf 12819325087) (lf 12819325087)) (node (lf 1007709) (lf 87970460360718) (lf 1007709) (lf 1007709))) (node (node (lf 1812045835) (lf 3318163) (lf 7674647272159237783600) (lf 1812045835)) (node (lf 11879637157) (lf 13826023502) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614661) (lf 9150422816960100646942) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876131) (lf 1044951123972915250) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398543) (lf 3178801) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284441139) (lf 98965710602256) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898083468) (lf 123157785346106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016101) (lf 936823494652919816) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 123155503644696) (lf 135801968418983) (lf 135801968418983)) (node (lf 8855446076609772716176) (lf 8855301946572114755638) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510795824) (lf 7231916388498450808846) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1006706695) (lf 16712130805) (lf 1044939577892864062) (lf 1006706695)) (node (lf 88521357598865) (lf 878300893584719896) (lf 88521357598865) (lf 88521357598865)) (node (lf 581699) (lf 927843783054671900) (lf 581699) (lf 581699)) (node (lf 2056403) (lf 950367283447365652) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3326221) (lf 8560226095687728234544) (lf 1155085)) (node (lf 1400875) (lf 1080971125033140276) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 16107536496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 1098994321514725456) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059465) (lf 3277113) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273753084066) (lf 7379517363785671557136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 936862535504150670) (lf 136353133035596) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846282987) (lf 7010402336126691033100) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 3162467) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023605) (lf 7822257240352062128152) (lf 66524816023605) (lf 66524816023605)) (node (lf 134705007206549) (lf 8855337980866691924032) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177937) (lf 792721505279934484) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 7305658333200028598407) (lf 1007725) (lf 7674593222366639472676) (lf 7305658333200028598407)) (node (lf 319523) (lf 105564055535644) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 1080976068271767580) (lf 117111747289221) (lf 117111747289221)) (node (lf 761885) (lf 130856044986478) (lf 761885) (lf 761885))) (node (node (lf 774698310208405636) (lf 3408153) (lf 1062977062656868408) (lf 774698310208405636)) (node (lf 130304007577771) (lf 1008911880586788928) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 1080966176693944378) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041038983332) (lf 666607515399782408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7674638256168252850316) (lf 3547567) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64325255864357) (lf 837753097467166744) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 7084387492795500675124) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 7674584201973245181964) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520954929301) (lf 3162479) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001528610987) (lf 8265096191712208519192) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023641) (lf 8855365006862502707272) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 1098959680723943444) (lf 16846315699) (lf 16846315699)))))) (node (node (node (node (node (lf 90119) (lf 8121131109) (lf 801730904363253796) (lf 90119)) (node (lf 119307280490633) (lf 3408241) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004372998078618) (lf 918821190502694940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023623) (lf 8855446073854818779212) (lf 2023623) (lf 2023623))) (node (node (lf 40133315338245) (lf 2056431) (lf 7674647265562168016932) (lf 40133315338245)) (node (lf 1400995) (lf 123158389325852) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 1117015860944044060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 794719) (lf 1062965521542905892) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3375389) (lf 7674728344649111994430) (lf 1171471)) (node (lf 130304007577765) (lf 1080973874818842696) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1008922876307046484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927719) (lf 792721504474628104) (lf 7449927719) (lf 7449927719))) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 954846689523630104) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 8855274923874838855732) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 7674701295563557027852) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1597579) (lf 1117027414004367540) (lf 855777398426681386) (lf 1597579)) (node (lf 10671579283) (lf 3219847) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 12885426204) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368585) (lf 1098994316682887176) (lf 14564368585) (lf 14564368585))) (node (node (lf 110510650499205) (lf 16175079617) (lf 8707800042780114944038) (lf 110510650499205)) (node (lf 1368103) (lf 12482723875) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 136350046027806) (lf 57729796874311) (lf 57729796874311)) (node (lf 876645) (lf 1098994318964588586) (lf 876645) (lf 876645))) (node (node (lf 7600770206283894702214) (lf 3162407) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460909) (lf 900799095143366672) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 102266795671606) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642341) (lf 7231889363602151653384) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801155093) (lf 3539277) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 918828892184739864) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 9150539922645040398388) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 936836692953399310) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 10000343173) (lf 2023607) (lf 1062947379332612146) (lf 10000343173)) (node (lf 88521357615247) (lf 900827137522073616) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592305) (lf 864791188308672540) (lf 4362592305) (lf 4362592305)) (node (lf 1007699) (lf 936826793389326350) (lf 1007699) (lf 1007699))) (node (node (lf 5033517067) (lf 3383707) (lf 936845484885475376) (lf 5033517067)) (node (lf 15637733513) (lf 16107724912) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147913) (lf 8855392005370522796062) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 127550328823864) (lf 1990891) (lf 1990891))) (node (node (lf 10035244958226898321416) (lf 3326257) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816619602099) (lf 116557896908816) (lf 102816619602099) (lf 102816619602099)) (node (lf 100948774286038799349235726) (lf 113262583201856) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712016073) (lf 7231979435594699227144) (lf 16712016073) (lf 16712016073))) (node (node (lf 7822230218758660702340) (lf 3391835) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 8855247886883911794712) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990867) (lf 7822284280641524072506) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 936826793187803150) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4764852231) (lf 16712016089) (lf 1044942876427747396) (lf 4764852231)) (node (lf 123708011454623) (lf 1008913529116033048) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 900825483422728220) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126020867216195738) (lf 116009618112550) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 9887797105876965343236) (lf 3457297) (lf 8781695110963702595632) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 918841538581725238) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 918833291573428276) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 6493884492663606050824) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697043081) (lf 3277117) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639475) (lf 8855274904083629555728) (lf 3825639475) (lf 3825639475)) (node (lf 44535523156041) (lf 136353669906516) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 792721504743063564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 3178857) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404376) (lf 7600923333064909127704) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9002984002601856041108) (lf 8855365002464456196160) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 1044923084413141012) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852564565) (lf 936838893184614436) (lf 77978150488493595035746308)) (node (lf 972865490711134356) (lf 3506545) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 532539) (lf 1409052) (lf 532539) (lf 532539)) (node (lf 1777753) (lf 116009215262728) (lf 1777753) (lf 1777753))) (node (node (lf 9740205138888510980100) (lf 1958079) (lf 1098968476816965668) (lf 9740205138888510980100)) (node (lf 1315106070263537698) (lf 1409059) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 5302198343) (lf 954857689606422558) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 950373881725190182) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794827) (lf 3359007) (lf 9002947961154144174142) (lf 43432789794827)) (node (lf 1062946280693907620) (lf 1008922877850550356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939107644646129676) (lf 1117015864433901664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 882793497022201864) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (node (lf 99517749035156) (lf 774706007527112728) (lf 99517749035156) (lf 99517749035156)) (node (lf 114912858317001) (lf 7600923348458071916596) (lf 114912858317001) (lf 114912858317001)) (node (lf 1648379043718709350) (lf 8707800028486463782924) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 1089541) (lf 2023543) (lf 801737501433020464) (lf 1089541)) (node (lf 12550627467) (lf 3383707) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 14227767324) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 950356287794053132) (lf 16711950553) (lf 16711950553))) (node (node (lf 10268844169) (lf 3195139) (lf 936842186350592042) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 12885426211) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 8855247890182446678046) (lf 57729259970569) (lf 57729259970569)) (node (lf 942187) (lf 950373882396278832) (lf 942187) (lf 942187))) (node (node (lf 927828394254614662) (lf 3326247) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607917) (lf 1080943082922541072) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886822541) (lf 131953610063926) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 7231916385199915925512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840616371454885892) (lf 3490127) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 1080958478770372632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178546321) (lf 7379535399074901999670) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913457) (lf 1098966279539032078) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11074117765) (lf 66528440295481) (lf 114359947362360) (lf 11074117765)) (node (lf 105014032031887) (lf 107212584484888) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691323553) (lf 954863182198259740) (lf 106115691323553) (lf 106115691323553)) (node (lf 1007643) (lf 116009215361044) (lf 1007643) (lf 1007643))) (node (node (lf 13624254603) (lf 3293449) (lf 1098975073886732336) (lf 13624254603)) (node (lf 15637815433) (lf 837768491234181172) (lf 15637815433) (lf 15637815433)) (node (lf 128107668906181) (lf 12483657786) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 936853181668393022) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605734408) (lf 3277107) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213615283) (lf 6862999522521609830416) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405666967751) (lf 136352327729216) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 7674728314962298044424) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 3375457) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558581) (lf 7379517368183718068248) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 7600977394952135344186) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 8560226076996030562318) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11208302727) (lf 1007675) (lf 1071971071261786192) (lf 11208302727)) (node (lf 123708011454609) (lf 548892) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 1008911876090232860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794717) (lf 10738098232) (lf 794717) (lf 794717))) (node (node (lf 95117487743115) (lf 3391763) (lf 1044939574134423608) (lf 95117487743115)) (node (lf 129205167022219) (lf 878307492936286266) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758980235) (lf 954863188104085558) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 8781280757807751200776) (lf 15638241445) (lf 15638241445))) (node (node (lf 97317584773257) (lf 3277119) (lf 97317584773257) (lf 97317584773257)) (node (lf 3557187605) (lf 8855301925681393827856) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412361) (lf 6863008549512073887796) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742797) (lf 882793497290637324) (lf 7315742797) (lf 7315742797))) (node (node (lf 31337759285257) (lf 3309929) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228341803) (lf 9150449835259330035736) (lf 4228341803) (lf 4228341803)) (node (lf 729111) (lf 9150539929242110165056) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 738671706507608084) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1335429) (lf 136905641320629) (lf 1098968479770247204) (lf 1335429)) (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (node (lf 532533) (lf 105564659515420) (lf 532533) (lf 532533)) (node (lf 5973385241) (lf 116007603994632) (lf 5973385241) (lf 5973385241))) (node (node (lf 84122371432583) (lf 2040033) (lf 8707800041680603316260) (lf 84122371432583)) (node (lf 12148121765) (lf 107214464712756) (lf 12148121765) (lf 12148121765)) (node (lf 13490512007) (lf 98966650126366) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401457315920) (lf 950357389318963242) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 87420906365067) (lf 3490079) (lf 8707908152260916215888) (lf 87420906365067)) (node (lf 1450033) (lf 684626310076760080) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 105565196386356) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 1071944681372106760) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 134152566636692) (lf 6862900447727854010392) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709085573321) (lf 9150449850652492824628) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 9002677718788222386190) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 4630585349) (lf 7986798647) (lf 936845490254381104) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 13087408144) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 819754091852234780) (lf 12953575583) (lf 12953575583)) (node (lf 16711884953) (lf 950373879980359692) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379382255801213173892) (lf 3260675) (lf 8560226092389193351210) (lf 7379382255801213173892)) (node (lf 15503515783) (lf 13422362659) (lf 15503515783) (lf 15503515783)) (node (lf 99135754491495030974873608) (lf 9150404802561591132190) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925349) (lf 1098994319367241776) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3260715) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607889) (lf 837764098355052560) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707800064226900869260) (lf 112162668904506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016103) (lf 7674647250169005228040) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 3424597) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841239) (lf 102264782405656) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855378520966094717072) (lf 7527136373262611120182) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722499121) (lf 7674611224670521081870) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13221798021) (lf 13872496543863466033208) (lf 134151156957240) (lf 13221798021)) (node (lf 855771900802187406) (lf 107213927677976) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115624206496) (lf 864793387331960860) (lf 106115624206496) (lf 106115624206496)) (node (lf 2056413) (lf 950356288330924052) (lf 2056413) (lf 2056413))) (node (node (lf 11476885643) (lf 3244301) (lf 7674728336952530599984) (lf 11476885643)) (node (lf 127554490237064) (lf 954870335466537012) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107132035209) (lf 13825835086) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 1062965523690389572) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059469) (lf 3506487) (lf 114908697059469) (lf 114908697059469)) (node (lf 133602945163411) (lf 8855247882485865283600) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532717199) (lf 116561923440716) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 3490145) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023607) (lf 9150404799263056248856) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771093) (lf 9150539925943575281722) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175177961) (lf 9003056021156922195982) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 13355835527) (lf 16846315707) (lf 1099005863165591656) (lf 13355835527)) (node (lf 1008911880453079184) (lf 107214597963804) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 1080973869248479260) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241820701) (lf 116012436684880) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3293461) (lf 1062963868517138488) (lf 112709673787525)) (node (lf 1053944578863022218) (lf 1116994973108994106) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 918836590108311610) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547845) (lf 7010402333927667777544) (lf 16443547845) (lf 16443547845))) (node (node (lf 6493974569610265067656) (lf 3473729) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639445) (lf 10200776728) (lf 3825639445) (lf 3825639445)) (node (lf 53331750412305) (lf 7822239241346715402292) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148749317144652) (lf 1071944681640542220) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 84628054252196339615170568) (lf 3244397) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911276699) (lf 8855355973274968883224) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038938879508502) (lf 8265060189303468556360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 801722101290909716) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1335431) (lf 136905641074869) (lf 936839992696242214) (lf 1335431)) (node (lf 3959660571) (lf 3473785) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 136350985551900) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 950373879711924232) (lf 8120901705) (lf 8120901705))) (node (node (lf 110511187370119) (lf 1843393) (lf 792724797640802342) (lf 110511187370119)) (node (lf 15369412773) (lf 136350985551939) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 109961766567966) (lf 1646665) (lf 1646665)) (node (lf 15101272225) (lf 950373881993625642) (lf 15101272225) (lf 15101272225))) (node (node (lf 113810124972175) (lf 3227941) (lf 9003074071839315427408) (lf 113810124972175)) (node (lf 167133284016144) (lf 9663905808) (lf 167133284016144) (lf 167133284016144)) (node (lf 121510062301381) (lf 116560312827956) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266164902) (lf 7674584199774221926408) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496389) (lf 3391821) (lf 15944596496389) (lf 15944596496389)) (node (lf 34638441930791) (lf 810742501127651352) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595473) (lf 9150485879449511854132) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943823) (lf 792721504877281294) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 2483200005) (lf 16712130743) (lf 1098975076840013872) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 837748699420712976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1008905279020367900) (lf 12819292319) (lf 12819292319)) (node (lf 761883) (lf 116009215311886) (lf 761883) (lf 761883))) (node (node (lf 2885787659) (lf 3326211) (lf 8560090987698906873904) (lf 2885787659)) (node (lf 11208532105) (lf 14227767331) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147973) (lf 7527136360068471586846) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 1062965522482430002) (lf 1925351) (lf 1925351))) (node (node (lf 26939175837705) (lf 3211569) (lf 26939175837705) (lf 26939175837705)) (node (lf 92484965266054652776169490) (lf 100065222246416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 131953878499386) (lf 1695823) (lf 1695823)) (node (lf 15638241481) (lf 1044909887320424456) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283269) (lf 3408215) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 131951596797976) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 9150449851752004452406) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 7674638246268285353998) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1543577607) (lf 136905775554793) (lf 1062953976402378814) (lf 1543577607)) (node (lf 106113677910169) (lf 878301993096364056) (lf 106113677910169) (lf 106113677910169)) (node (lf 1614019) (lf 954865381221548060) (lf 1614019) (lf 1614019)) (node (lf 1728667) (lf 1044951121959649300) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932939) (lf 3162383) (lf 8707800048277673082928) (lf 42333143932939)) (node (lf 1342104577679573002) (lf 1116991674574110772) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8560262138234951729288) (lf 16644407416) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 1062977069569114216) (lf 7315693637) (lf 7315693637))) (node (node (lf 97317584773263) (lf 3309881) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929043885775664726162) (lf 9150404794865009737744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074416656526) (lf 116562057658446) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040943819) (lf 7674485122781442850828) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 3195235) (lf 10671546515) (lf 10671546515)) (node (lf 66524279119897) (lf 8855274908481676066840) (lf 66524279119897) (lf 66524279119897)) (node (lf 134704470204565) (lf 9150485886046581620800) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177905) (lf 801728704534691860) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1122313) (lf 958573) (lf 7674611236765148987428) (lf 1122313)) (node (lf 352291) (lf 107215269134364) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 954876376337989660) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305045) (lf 134154579869812) (lf 15101305045) (lf 15101305045))) (node (node (lf 918813498284261508) (lf 3424537) (lf 1071984262045827128) (lf 918813498284261508)) (node (lf 95119232770189) (lf 1080971125838446656) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 1116994973712973882) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252850312) (lf 3178821) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3557072917) (lf 864774695634042904) (lf 3557072917) (lf 3557072917)) (node (lf 44535388905489) (lf 7379535397975390371892) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 7674593209172499939340) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84122774184073) (lf 3211631) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 10603446300) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 8855446071655795523656) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 8707800032884510294036) (lf 9224480056519836713138) (lf 9224480056519836713138)))))) (node (node (node (node (node (lf 155655) (lf 8121131093) (lf 90170691354660) (lf 155655)) (node (lf 119307817394313) (lf 3441009) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998013082) (lf 927828389891653660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1630359) (lf 8855446074954330406990) (lf 1630359) (lf 1630359))) (node (node (lf 40133852209157) (lf 2056383) (lf 9002812838871671652388) (lf 40133852209157)) (node (lf 1466531) (lf 13087522846) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 1117024657037197340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778319) (lf 1098994318561935396) (lf 778319) (lf 778319))) (node (node (lf 17043571204107) (lf 3391773) (lf 8560172060188781084734) (lf 17043571204107)) (node (lf 130304007577741) (lf 927853686511222860) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1080980470345105492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 801728703729385480) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 1008889885857382424) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 9150422829054728552500) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218401956012) (lf 7674728317161321299980) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 1335443) (lf 9150688575524852891828) (lf 882798996190953514) (lf 1335443)) (node (lf 10671579275) (lf 3391869) (lf 10671579275) (lf 10671579275)) (node (lf 1432179870104240182) (lf 13422362652) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 16711885013) (lf 950340894631034892) (lf 16711885013) (lf 16711885013))) (node (node (lf 10268778629) (lf 136355549806784) (lf 9002947947960004640806) (lf 10268778629)) (node (lf 1324087979878400006) (lf 12483584058) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 57729259986953) (lf 6715425577628246376478) (lf 57729259986953) (lf 57729259986953)) (node (lf 942181) (lf 116010288349232) (lf 942181) (lf 942181))) (node (node (lf 927820697673220230) (lf 3211559) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686289) (lf 927820693310242832) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323533) (lf 105565330604086) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227529) (lf 7674611221371986198536) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46731190509573) (lf 3359055) (lf 46731190509573) (lf 46731190509573)) (node (lf 65425170161703) (lf 927836091439497240) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178579089) (lf 9150593965840568942644) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 1044923084010487822) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11074084997) (lf 16577781943) (lf 1098976176351641650) (lf 11074084997)) (node (lf 105014166282395) (lf 1080971122617221136) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356228145) (lf 900819985864507420) (lf 35738356228145) (lf 35738356228145)) (node (lf 679963) (lf 950373880114577422) (lf 679963) (lf 679963))) (node (node (lf 9597722763) (lf 3178761) (lf 1044931877552980016) (lf 9597722763)) (node (lf 11879620745) (lf 16644595832) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013061) (lf 9150539910550412492830) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925315) (lf 127557509644344) (lf 1925315) (lf 1925315))) (node (node (lf 10035389073414974177288) (lf 3162419) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100617462112403) (lf 131951059927056) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 116561118134336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 7674701293364533772296) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954862087049461892) (lf 3440987) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986125593821334) (lf 9150395792063801491480) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728659) (lf 8265006138411358617658) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 1062927584633225230) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2617434119) (lf 1121531563521933528) (lf 1062957274937262148) (lf 2617434119)) (node (lf 106113677861009) (lf 107212987154460) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042054213) (lf 918839882200645660) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810525) (lf 116009886548010) (lf 1810525) (lf 1810525))) (node (node (lf 9887797112474236461066) (lf 3490065) (lf 8781713125362212110384) (lf 9887797112474236461066)) (node (lf 102815948431499) (lf 954870335600754742) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181279307) (lf 1008905284121002036) (lf 7181279307) (lf 7181279307)) (node (lf 15906709733) (lf 630578718380752904) (lf 15906709733) (lf 15906709733))) (node (node (lf 97317584773261) (lf 3162431) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339638579237) (lf 9150422809263519252496) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 131956428636256) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 801728703997820940) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308769138242387992) (lf 7822284261949826400280) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9003002017000365523092) (lf 9150512907644345892928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16174948529) (lf 1062937482922655764) (lf 16174948529) (lf 16174948529))))) (node (node (node (node (lf 1106053) (lf 7852433461) (lf 1044925284241702948) (lf 1106053)) (node (lf 972861642219094152) (lf 3359091) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3959857181) (lf 98967589650460) (lf 3959857181) (lf 3959857181)) (node (lf 6510288981) (lf 950352988990685192) (lf 6510288981) (lf 6510288981))) (node (node (lf 9740205143286557491204) (lf 16846282943) (lf 7674701308757696561188) (lf 9740205143286557491204)) (node (lf 1315106069256880132) (lf 1409187) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 98531217785703672605851654) (lf 1008900885134966814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 1062965521677123622) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794823) (lf 3408159) (lf 8707800059272789360708) (lf 43432789794823)) (node (lf 1062946280693907596) (lf 1117009268907638868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 1117024660526923888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 936836692550746120) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3375433) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751396) (lf 86871619387416) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085573325) (lf 7822284277342989189172) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995278) (lf 8781587004781436207116) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 872488965) (lf 8121147507) (lf 96767761121328) (lf 872488965)) (node (lf 837756402512576650) (lf 107212584542232) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575611) (lf 15033171996) (lf 12953575611) (lf 12953575611)) (node (lf 15101272217) (lf 950357387305697292) (lf 15101272217) (lf 15101272217))) (node (node (lf 110511187435657) (lf 3219847) (lf 7674701312056231444522) (lf 110511187435657)) (node (lf 10847144912192639614982) (lf 12886237248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 9150395795362336374814) (lf 57729796874249) (lf 57729796874249)) (node (lf 942147) (lf 1044951123838697520) (lf 942147) (lf 942147))) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 1116971880478375952) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306960629901) (lf 136351656640566) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196222757368004680) (lf 7674638242969750470664) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 83418980840616371656237060) (lf 3539279) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104703966975552176150) (lf 1116987275789402136) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353681) (lf 7600896327959819272246) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 6493992582353198022670) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13221601413) (lf 66528306077753) (lf 127554087092280) (lf 13221601413)) (node (lf 105014031999119) (lf 94568200822808) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575601) (lf 1008906378532012060) (lf 12953575601) (lf 12953575601)) (node (lf 104576584825608356753915930) (lf 950349691261059092) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403045515) (lf 3326217) (lf 7674701315354766327856) (lf 10403045515)) (node (lf 96768164659336) (lf 878307492533633076) (lf 96768164659336) (lf 96768164659336)) (node (lf 128106595131529) (lf 12886310976) (lf 128106595131529) (lf 128106595131529)) (node (lf 1597603) (lf 950373883335802942) (lf 1597603) (lf 1597603))) (node (node (lf 79724190736521) (lf 3309875) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602810945683) (lf 7084360451406527102992) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858267791) (lf 112163608428616) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960523) (lf 8560226073697495678984) (lf 7449960523) (lf 7449960523))) (node (node (lf 1677910023) (lf 3408225) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813337) (lf 7527091320773662916632) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 8855355991966666555450) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194321) (lf 8707800029585975410702) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13355786375) (lf 2056435) (lf 1098992669026058320) (lf 13355786375)) (node (lf 864779649745617040) (lf 1597468) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 1080969471201902620) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 14161281080) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 3178773) (lf 1062953972912341048) (lf 112709673787531)) (node (lf 837764100167843978) (lf 927843788759089210) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 1008906383632629814) (lf 15772278987) (lf 15772278987)) (node (lf 16443613413) (lf 720654014831771656) (lf 16443613413) (lf 16443613413))) (node (node (lf 114909770817673) (lf 3350935) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852171315) (lf 9150539902853831098384) (lf 7852171315) (lf 7852171315)) (node (lf 62127843434569) (lf 7084369478396991160372) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194661) (lf 936836692819181580) (lf 7584194661) (lf 7584194661))) (node (node (lf 10330428896601853558792) (lf 3342697) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840811) (lf 7527172385566955733016) (lf 3959840811) (lf 3959840811)) (node (lf 974919) (lf 9150593972437638709312) (lf 974919) (lf 974919)) (node (lf 8255332403) (lf 7674584206371291693076) (lf 8255332403) (lf 8255332403))))) (node (node (node (node (lf 1597573) (lf 134706483601589) (lf 792724804620124198) (lf 1597573)) (node (lf 2080612379) (lf 3408249) (lf 2080612379) (lf 2080612379)) (node (lf 532509) (lf 109962706092060) (lf 532509) (lf 532509)) (node (lf 6510288969) (lf 74773166489608) (lf 6510288969) (lf 6510288969))) (node (node (lf 9731907719) (lf 2040001) (lf 8781587017975575740452) (lf 9731907719)) (node (lf 11611185285) (lf 102266124582947) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 100066161770526) (lf 15503843527) (lf 15503843527)) (node (lf 15101305041) (lf 116009885696042) (lf 15101305041) (lf 15101305041))) (node (node (lf 113809185431691) (lf 3522847) (lf 8781695128555888640080) (lf 113809185431691)) (node (lf 62126769446929) (lf 774702708455309328) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871749) (lf 109963242962996) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 1098966279136378888) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496403) (lf 3490121) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 7084261376612771282968) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 7527172400960118521908) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 738678309348737038) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1409392645) (lf 16712130803) (lf 1044931881311469616) (lf 1409392645)) (node (lf 1302559) (lf 878300893047848976) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 837768490630152220) (lf 105015911309471) (lf 105015911309471)) (node (lf 9150593986187708924056) (lf 1062965519932293132) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 1138699) (lf 3285391) (lf 8707800044979138199594) (lf 1138699)) (node (lf 127005875298439) (lf 13423370312) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 7379535385880762466334) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990885) (lf 950363986925699122) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3309867) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080969475564863632) (lf 1080958478233501712) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8707854109071898132620) (lf 113262180548666) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 855758700152291336) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190661) (lf 3473749) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322675) (lf 105563317338136) (lf 135802505322675) (lf 135802505322675)) (node (lf 8855446076609906966672) (lf 7600923349557583544374) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 8560054940210190172174) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 7231862348606289805445) (lf 13872496543862660726840) (lf 882809991307231294) (lf 7231862348606289805445)) (node (lf 855771900802154638) (lf 10939990040) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1597507) (lf 900822184887795740) (lf 1597507) (lf 1597507)) (node (lf 1810587) (lf 950357387842568212) (lf 1810587) (lf 1810587))) (node (node (lf 13624500363) (lf 3260685) (lf 8560172052492199690288) (lf 13624500363)) (node (lf 127555161342088) (lf 1008913530995081268) (lf 127555161342088) (lf 127555161342088)) (node (lf 8560262142083443769540) (lf 14228488276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 1098994320709419076) (lf 7852597349) (lf 7852597349))) (node (node (lf 88520417992841) (lf 3178809) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213598867) (lf 9150395787665754980368) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532684431) (lf 123158993305676) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 720654015100207116) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 3514795) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136281) (lf 7379535382582227583000) (lf 66524279136281) (lf 66524279136281)) (node (lf 134705007206597) (lf 9150666026733141884986) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 738678309751390228) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11208417415) (lf 16846250171) (lf 1071986464424575084) (lf 11208417415)) (node (lf 1008911880453030032) (lf 102265520603164) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111478853765) (lf 954875276826345500) (lf 117111478853765) (lf 117111478853765)) (node (lf 761933) (lf 127557510103144) (lf 761933) (lf 761933))) (node (node (lf 112711552868493) (lf 3326229) (lf 1071971067906097208) (lf 112711552868493)) (node (lf 97318390292645) (lf 918839888039215168) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 954865387127341114) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 7674485120582419595272) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674566190327676371080) (lf 3506497) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852204085) (lf 810731499300290584) (lf 7852204085) (lf 7852204085)) (node (lf 62127843434513) (lf 8855256909476329340980) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057873069) (lf 1098966279404814348) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330573028832560988168) (lf 3309933) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610995) (lf 9150503878454858579992) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777875) (lf 8855355999663247949896) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 9002812830075578630164) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597575) (lf 134705544077493) (lf 1062940782262845478) (lf 1597575)) (node (lf 2080595987) (lf 3506553) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244535) (lf 12080021532) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 936823495659749384) (lf 5973286937) (lf 5973286937))) (node (node (lf 13490004103) (lf 16712081633) (lf 936839987327336486) (lf 13490004103)) (node (lf 99517413499013) (lf 12080930868) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 116558836432926) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101206689) (lf 1044951123436044330) (lf 15101206689) (lf 15101206689))) (node (node (lf 113810124955787) (lf 3260709) (lf 9003083079038570184784) (lf 113810124955787)) (node (lf 1369155863667154960) (lf 810727101253779472) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 130306155323589) (lf 123157382692916) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 747672308692598792) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 3440973) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170178103) (lf 819749700382408728) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085556937) (lf 8855355988668131672116) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 87970460139534) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4630683653) (lf 2023667) (lf 97867272749106) (lf 4630683653)) (node (lf 10551960982613777367054) (lf 837759150552727568) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864796144299327646) (lf 1080962874132037660) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778315) (lf 87970460459022) (lf 778315) (lf 778315))) (node (node (lf 5033271307) (lf 3350935) (lf 8781451916583824146480) (lf 5033271307)) (node (lf 15637733541) (lf 14227767363) (lf 15637733541) (lf 15637733541)) (node (lf 110514274869385) (lf 7600923336363444011038) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 1098994319501459506) (lf 1990887) (lf 1990887))) (node (node (lf 44531361882121) (lf 3244337) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319406406334308386) (lf 102264245534736) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523139599) (lf 136351925076026) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905372803273) (lf 1062924286098341896) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 810731505810817156) (lf 3424599) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322663) (lf 136349643374616) (lf 135802505322663) (lf 135802505322663)) (node (lf 679955) (lf 7527172402059630149686) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 8560081961807954444302) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 2617319431) (lf 16712130793) (lf 1071961175657136190) (lf 2617319431)) (node (lf 123705863954585) (lf 878307490654584856) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 1008908577555300380) (lf 1630403) (lf 1630403)) (node (lf 2056395) (lf 1062965520469164052) (lf 2056395) (lf 2056395))) (node (node (lf 15944059559941) (lf 3375377) (lf 8781587024572645507120) (lf 15944059559941)) (node (lf 1342130966965346338) (lf 1116999922052169780) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8560262142083443769480) (lf 837768498280611892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 1099005866588143720) (lf 7315693605) (lf 7315693605))) (node (node (lf 114909770817679) (lf 3178813) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061900174174208146) (lf 7379535378184181071888) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071971074416623758) (lf 136353267253326) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943787) (lf 738678309214519308) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 3228003) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 9150422813661565763608) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002018649834406084) (lf 8265060184905422045248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 87970862792724) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13745036271623) (lf 893021) (lf 7231916400593078714404) (lf 13745036271623)) (node (lf 417827) (lf 116559171977244) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 1008919572671741980) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305037) (lf 950352990869733412) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3473689) (lf 1099005860212703288) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 918844288233209928) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 954875282731991116) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 738678308946083848) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638256168252833928) (lf 3195205) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852171301) (lf 900803493189877784) (lf 7852171301) (lf 7852171301)) (node (lf 62128917192781) (lf 7527109350565335220276) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 7231916387398939181068) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520954929289) (lf 3285391) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001260109995) (lf 810734797835190300) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 9150666034429723279432) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 747687708834709540) (lf 2007157) (lf 2007157)))))))
set_option maxRecDepth 524288 in
private def p40327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cec29d8efd06ea13828cec92719cb289449844e1857613824afc75905e523d60c1833c89c313847a388f51eaa1bdc8d6828112be0fa41f58f35070e46724afd1ad0a763bf44af894d9dd608cc60648b7916e25324afcf21235a3cec2708f47073a23d47aa86f704f614ec77e8281009a0a8c16483871e9e3cd4381818323b11abe11980bd08360b748e2895e89c33c8413d853b1dfa46b479d91cf1ea2138479386af005a013402a8eeb1e9a14d411980bd0dba140c67291b301d23cd4468818307360fbc455894706791abe47a8f5509c23c9c37b8f2104f614ec77e91ad1e760a0415182c9070e3d3c79a870303060e6c1f791d889c323d47aa91cf0dee3c8413d853b1dfa46b479d828123ae0a8c16483871e9e3cd40c1839b23b602dc06880cb1dee3bac031803709c2249c45788ad129200343578340a3b73bf479a81830e0609ec17783e923b30cf44a488af124e0aa28ebcf51009a01547758f4d0a6a140c66951cf9e4223d48e78f54a3ab1d643c151cf8dee09ec8d6844f0fba1e0c3a487530eb23d4c7938705239d474649888af124e463a47acf2111ea47441648f4ea3a7471446851d1a35a3cec1ce8f4704f61c0c43e8f510de6113c3ee87830e921d6479391cfa3863bdc060918f124e22bc49882e0a38f117402a86f9090927ae22e80550df2121a47acf2104f614ec77e91ad1e760b247a786d7109e1c0c47a85c90b963d3422e80550df2121c24e872f13ca27ac45588b7124a256c27080631dee471c8e6c7dd239721f47a848f59e420b247a787031e76213c36b87ff0a763bf470e88f51e9a117402a86f923961cac39787a3093a121c24286810bc6189c3118f0f08a6229a8e5c84f04f627944f389eb115622bc45b892511e2256c27083e30002472a47ac2c91e9e1c0c79d884f0dae09ec29d8efd007e23d43d1872b13ca279c4f588ab115e22dc49288f112b613841f191cb800e105c0d648f58a763bf401f82c91e9e1c0c8d68f3b109e09ec47a88ab2393249415451c79e760f8c22091c3a3863c3a47ac4590dae25f44f2846d0e5613dc3b987871ea122ee45d88f4a38b288c49751c382ba0cda29dd1ad1e760a04028853b1ea21bcc15182bb05920d8c1c2838b1e423d3c79a8f5504f61c0c1cd87ed0fba1e0c3ac8f2707de0aa419f91bf924e46ee5128948a36f059c787453ba36e14ea8d8c007068114ee02891ad05020a8c37b91b48a6b14ec3298534a35b0c1418182f71ea23bac793874d017a46b48d88f4d23760aec7908f3b237e3bf48e181c70bba46d28e1c27d0302062c79a83ef07360b8c4998a1306ca252c19e51c18c66137a8dfcf3b1dd608cc1ba8c1ea37b092c13751bba3623d3437c83051ea20c0c77582f71e4e46b43a68363236e3bf48dc8f35070e46d24fbc0e913ee23664e588d8a37300dc119845d017a09f41f7818305c624bc45588d111de03a40d684f70b9212228dbc38b236b21f47aa51b186063bac17b8f27017a0c147a8874d04fa1b74281803b236246cc79a83ef05c624bc45588d101d208cc43e8efd07163d528d9c03b08b20e141c38efd1eaa08cc2e580e908da260646a8a13130146c61818eeb00760c147a885030dba116417b8f27235a02f43a682c91e763d3c8d888ab11a2255c4be89f101d211b423487750466172420b84190e523bf41f381e9039146c67a88eeb017a1d3413e91af925e0b828d6c0bd0e9a09f41408013005a015414f80511e9a3bf422c86dd0a0608cc07488d111aa22ac459892f13020b8c23683e907de172c79a8f5523571fdc1af51a9846603a28d3c337234b113478751a393ea4686509891ca33f1b7c01e8292a33b1fdc1af80130545466e1bb8f5493bf22cc4ef86b0a3333bdc7a9919781a246563af82f2a32724bc51189f0a3231bfc39547898cfa188c35047878f0e1ad43c4518f84fa018c155412b945a2432094c129003204aa8c6c7f7070e209a8c5c37d1df92dbe5ab880f16dd46262bd87292229461e02f87030555461616b82cf0dda1d1a8c1c0d70cc946063fb86e9104145fe068875905e945f6225917b9432286c4b95179943a45de5058994a2eb1704311860aa2e7163c8b8c4e90ab545be26684bd0c1545b63af87a0a2d70fcc1b086c505e943ee36282f0a18f431c3db87b521f5431e86387b1219145a6204916790ee21d43685165a27a09648b1c2270055138638182ac89b713842fc84da8ebb11742ee86f509111d6e3ae875b0cc94586319820ea2bf18cc108515d939e456e51489b2a2b3089c06c51578cea173c8aac235136a454e50d8908a2a319bc11a868f229f241c8a6ca29139d452e2788560a2930a0414182d4935b182c4418664918323044d651478376083a8a2c49109d216342ad51438922157a8a0cf091e020e6c783513f8ebe0bd2201c90d145a23e2109c6350421082610985fd04111006201866308011e3e37f87510f1d44f60ee822504b144ee3ce8126a2731ba43a351378d12085c6de51358452094a19dc33b075944ce56f8add0da144c631083d710a936f6211913097db1a1430786690d212f1e5e391331b7a0f3c6ca4bc797da2f541e68bc6a2670f641e98d78a263074c11d512f9ea63d443d48f2ea25b1a142c5861b0d2944ae30d868c819b03240668664a25309f41f682dea24f062c1ae512584f20a3a891c04b01f9) (ReplayFast.packedGroup 6 0x3c843828f53077a3c9c13e8067000a0a9c49388af126248448d940679e421c147a9888d1e8e3c841de84e11e4e09f435482e1126222bc49382a700ce018c49788ab12ae24ec45987050e0e1c2416b871f1e760f947978e1f1c36111c18d831907c60f8431085f51376231446f8a03028e036c3dc8767061d22ce1f288b305363322459d20f09c21aa479d83bd1e4e09f4797844911660b7c1f68f47199e10cc66548b389c23cec907828105ae1bb41518f210e0a3d4c35486a3077a3c9c13e8931115e249c153800511663cd41c38f55236248461f691caa41f3cec79091d58e0a3d4c1ce91cb911a3d1a8d8c3bd1e4e09f416f892f115627948e58753232122ce1de8f211e4e09f41f286a90d560b844988933115e22cc79d892712960e6c8d882a6a33328b450a50fb877a3c9c13e83ef2365253679d894d052a0ef42708f211e4e0f9479790fb1e6a0e6c68883ef0892344c68a842b080143ee4a68295053200842708f2f0502466422491d506be1afc87d51d5852a0a6405b802100220ef42708f211e4e09f41f28f2f050238741f4822d05ba24bc49888ab115e24ec493831b0552463c3d183971dee0d7406380d30d8a21d4775830f0cca1abc3c08efd0d02071a8ccc94d052a0a6437e90fb80420ef479383e509c23cbc14084491a2a43ec689835907da10cc7a350fb804a08b48b3842f080d253605b8025077a3c84793827d07ca0a04664829d21f60fa416e89331166252c4a686ab0dfa1c147a98f3b242e3cd41c3834d1eaa1b443a991ca929b02dc1de8f2704fa43ec1f482dd126222bc49383e519923c84154918f1dee031c8cc894d1df946661c28f3507363cea87dcf3b077a3c9c66683ed1e8e13847978449199e2b3e2288f0e915322a400643bd89c23cbc79d8449077a13847979211159e3c8415f83bd09c20a0490a82f30eb21d7c3f48cda959f2b3c7a383bd1e760a048cc839b1e6a0fcc1778acf1e8e3cec8cc839b1e6a0fcc1cb83bd0502008487d8360a3330ef42708f2f24222b3c7a383bd05020bbc667842b19952b3e1de8f3b05022b3c455892523aa3c8413d839d05520a9c3828063233147568ea9219019603449075219877a336c90ac2bf1e9e0ef42708f2f05021ecc4af8f50a41f3bac1de84e1241e3cba8eac3bd09c23cbc8ea921181960344775920f82f23bdc0998b32a3ab2b3c455892523aa3cec27087590ebe3d4c3f482bf1e4209ec1ce92078e0a0aa2567c4e11e5e24ec56787a306352b3e49d8acf09c23cbc06580d11dd63bdc8f4c13306312b3e49d84e11e5e2b3c8ea875f225e0c6a8eac3bd240d2b3e567829d077a4752567d209077b0f942708f2f05fa0a5477583bd01a2483a1dec4e11e5e0bf4775829507ca483c2708f2f05fe3d4490a8f21057e3d3c3d983e505fa0a548f48f3b08920a5c14c82811c3a484403987170ebe44fc15c83bd0da20d4c56751e99dd63d4422e8f4d0a6a140c5694acf8d9621d401583bf845610121dec0730e2e0ae489f875f07e60fec1fc842b077a0efc21b8acf024604b4368802b02fe155c3fe81930c1647a410181c8a42b138479d82ff052a0a6414082a505ae485489f8f3b05320bfc14a84e1054a0b5c90a875f0e163cbc22483e505022a8468a86d124323cd41cd8d11085621041e1521987e60d4c7a3839d1a21485e13d839b067d485613d84e11e5e11247a883e51ea644bc382831b1a4224ec3a088ab124a0aa443e839b1eaa473c79a48ad915a0032909c6f30f0548463f48d20a41f3bdc0bc8133167548365098962a417092c787520987ca3322903c28105e5481637f87ad0e5546463c187a30f861f547a98f4f109e4642901c7610cc9480622e91ff8a5a12228fec4590dc2172c23651fb8a52145c33249479446251a8fcc1f71187230c48151f78cbe14da8f9ceeb017a1bcc7aa83e509c23cbc0ca8233006e1abc07180e907da04bc09984f71e8e3c3c77b91f30faa1e028f9ceeb1dfa00dc11983e50d8e47cc2e485cb23eb12247a651f3849611440d781e904dd47c622e8488a3cf01e43054a1193fe28428d7c8d3235b289449e49f9915646ba45fc5570c150f961f291f08bb722fc4fc43e587ca062c8d68efc87cb176c1f283e923cd466e51189248bb70d8c140827d04fe3c9c79a8f3b23360a641ba83771dfa3d540c591ab0fee0b9c17483f307fe0ff42ed519b9e760d8c14091ad1dfa014415186f723350f961f291f19e6a47be1b28f3a925322cc49449e38d6222fc4f151e98baa177430584db23bf117c03a85570e2a126a1f2c363050246b477e805107ca0a8c37b91dea3c31d3416f43e59e7646b477e836305020f9489387f723350f968f491e11e4e0a648d68efd031601441b184e11e5e0e5c1a991b3125e22ac4ab837708923d54411884907ca07a40df51ed8f0247ae3aa87570cc925a64b48426a3d346b477e818b23cf0d8c14091e6a3c346b477e818b06c60a048f091e7a356477a8f0c29907e60ffc1fe82e705d247843fb91dea3cb0c6c8f1c925144624ea8f0c3630bb6477e7aa83771e75176e14091270316014470e82b708c219942ed81c6856f1b4401582b70da200ac42391dd83ca0f228edc02105ce0d7a8ecc93b0639475e14086f70fee0a8c009835ca39f1fdc41151b38a760b7c775874d06123d428d6c3751e7514ee05e82dc89c3)) (q (ReplayFast.packedGroup 6 0xecc7a3837308860fb468a83451a6125260398f3b00ce3c741b9918b1232288c49786bf05661c5c7a9875122523d1c4a480212415252614380671e3a09e41b083e905c602dc90541139dee122479380c1234a3c844a48f3b050e019c78e827906e622ac1d9918b1232288c49788dd05c20b743a6875107d23d447a987c70e2e1e8415c853d064a01640898237087d462e0338f1d04f2462a455c0671e3a09e47a383ed05ba24cc4978a1314462474455828d1dd61b7c1838f50a34b12247938f3b00ce3c748c891a51dee0dcc498c06304f224c415586a30d520a3490e9222926309e449289271446289448c8931051a1a94911519180ce3c7413c8f47073a0dcc9138a231232462e146918b05161b7c7aa91911ea146968d291bd1e1d48ae06985530246481e038860a92cb27fc4b251f583160e248d5494989123c9c79d80671e3a09e43a489491dd60c1c7a886df06e647d4790828d1232288c492892f055e3d1c5018f5324463bdc0a98f0f0496481a911c0c105c1481e3ce812894071c1450142af873a0aba8facf3b00ce3c744a48eeb06e60c1c7a886df09123c9c13c828d0e92019c78e82791232288c49791f505c60fa44fc51f59232288c49786bd050e02dc0608ef700e6054c15c83b31e8e44a489d8f5293f31d240338f1d04f20b8c1f691db1e8d25263a484891e4e3cec0338f1d04f200e405e837313f225228edc3b3239546f60ae91bc93f327e448c51c991e627fc48f47078cfa178a37ec6310e8a219a244cf3b050e019c78e827905f60be47a88eeb06e61b7c01c8293123a247c50989ff13ea23cc911922b1dfa08cc38383bb06c20d6c0108013005206041ca82f5227e06b435a87491ea6172424487750f4a20844308f4e891313dc28191f487770e5c17c8eeb1dfa08cc0338f1d04f20bec7a886df00723cec1b98293123a284c46a89191446249414383bb0022009405b82eb23b603a41ca84f70a063d3437a8489090a1b442e986fd0926137c388922d1e410eee1cb82f91dd63cec0338f1d04f20bec7a886df00720dcc14989191446249414382f5227e1d847a9920723923c841dd8890a3931c148e45207872e019c78e82790766481c790522b85f63d449158389236948be14383b306c245ac35f8019057148b613c82a8a457062c17d8f5105f23bac9118287235646d2911c0671e3a09e436f80391e760dcc14989211396261448e8a1312c60fa41f98f470886106c43e82331eaa3bf41c4818b037e070c0299222a45303441795227924a24bc15752258dbe4492911cf4d0b92488622c850308d9487e007920ba416048a90ed1c51231486e4e58984a433466c48c52158a3614bc33251c980ce3c7413c91c8a4231c0c397520f81960bba157c3ed05be0b743548005055d482624a802aa3ff02f407451f388b2172c23551ef84f2030416e89331426247414951d58f4208dc29e8112a3970a1c35e86c50572006c1b051298ea244a28d9c91b235a0c6a8d8c2870032008415c86bf06c1464637780671e3a00b4020803d00723d3477e8eeb08ba17748ff518b84f21b8c1bf828ca1f71c143a88a029c3f02e409980e29c3724bc49282df05ba1aa400282aa99c309e416e4acf8f461e024a6c6250c1522ae48c80671e3a00e44558f3512922534892496980a617740e3494d86c6019c78e86d30dc61b947aa8f4d0fee20a42ee918a9293019c78e88af84f20a2a455c91900ce3c7401c827923de0a2a3aec03909c31b6c89243bd80a61d72033c28109c23cbc1de8f2704fa019c15f8f3b1e9e2524224894d1e8e0fb48d9892f126222ac457893b06360c643d687b31ea63d4438b83091dd604cc77b807305720e5c4b4494d89c23cbc0338f3b08920afc7a7894d125e22ac49d831b0f5a1c224a6c949052a019c1de8f2704fa0a0487d91b31e6a0fa41d9835906b6006c35f82b892930ef479389490e9a3d4437987511ea61d243e187829293019c15f8f4f129a1bfc7a98949239527f63d9831a929b019c15f8f4f1e7613847978449241225341c38f550dae213c4a48f47111a3d4c3d6831b0e5624fc4f4ca1313d125261de8f2707da25224a6c3bd1e4e3cd41f78949a4120a742708f2f00ce3cec22482bf1e9e0ef4793827d05be24bc455893b06361e8c3d687b31ea63d443a9878291a708b4115802a87cb01cc15c4067877a3c84793827d07ca3cec03388d31e6a0e6c1548927115e24c44a483ef242e1ab416f48d380ce3cec1de8f211e4e09f44698f47073a0aa449388af126225341f691b2929b0ef4793827d1e4213840338f3b11a63d1c1ce82a9124e22bc49889251156279416b86ed24120e1c1f68f5505be4784352874923223d42469c88d11a6019c27082d71e7625341de8f211e4e09f41f28f2f1ea61d444fe8a0311562344477893b06360c640978acf225e338414d8385070e3bf407d91f2940709f4492892f0556001417049fd89c2112479748d380ce3cec1de84e11e423c9c13e8f2f111a3d4c3a888d30556463c002805905c224bc49888ab115e24ec4fe84491dee0ef47938f530ea225342708f2f063204bc787824b024a14f43c848d3877a3c9c7a9875104fa13847978925124e22ac457893b12620b8405e8eeb061244bc462c449063522ce51288d280cf3cec79091d500cd1c264468f528e0f1fdc8da40679166) (q (ReplayFast.packedGroup 6 0x19bc30d91b303e649464e8924f943623f2916c83b106e1b42486d22d121949362a887a0a49721c443786d0a493171443787fca48f21cc21d8890a48b04742ad52438b821a042f152418b82178a2efc46f0bbd48fe3738782a47b41242249030a47717042ef49d593ae275291cc90711f5100e20181f2a46f12543055235902a206c3685233868a1002918c7930f2e1b42917c635041948b651689cca44f10c490fc1e304a5483e31a8e1aa41b089c08a8250a1f718542de90fa92ef27544eb8976a41706541c651f583b200aa8eac1310469473641e81e323870d141e251bd845244d420281dd03c60d728dbc43703c644d28d9c61b0d2146b624884dea34f28a4513518b897226ce4d98991945226424daca1b136945362de860f0ba244be8ae8beca1f717440f98f55936628a447d4efd936628a44874e1da29a289a70dc1db041924564eb8914920f28a44834c1593aa275c50f4a0383b6261642283c4925f075c89a4925845a13cc332491d844e094a147c041051d2406340846f0bc11c661ef862103ed1c2606591948a371c6c38c860a888f1b14364819106bd10a650f83e593ae2402145c9471231044e37a85dd1055040e089806702060b3a089c11305162464511892f02060a1c0338f1d04f20f947a383b3239646c421482f51dee146c793442985de0b621f2c3e51e4e040c214839705162464511892f050e019c78e827907da0b7416c80c105de3bda214c1031e5e0f947938f3b088e0a2c48c8a2312ce0fb421343e59e76040c797844708523bdc1f280cb1dd604cc145844f85c60c621f2c11302063cbc143913f05ea1d641f244298226040c797828701a245fc89f83e5a25e46cc14542e3a35a246a089c06702060b3c1718f2707ca3cec0818f2f0516246c512893d02263d1c2238319025e0c6c3d183e91232288c4b382870e2e45b421383970572003c00c807300f23bdc2ad813309d203f477543e580ce3c740818f2f05c63c9c145891b144a24f479d81131e8e111c18d87a306320dcc49089cb130a256448c8a23124a0ffc1fe82871c3a3d4c89787ad0eb23d3c373878109ee48548fd8eeb1e9a00e409984590dca11a477b849d07ca3c8438882ef0e8e0e5c42483e287cb0e74382922c85df1c441f242e39e76040c79781131e8e111c1f480671e3a0a1c13c82e30516246448d8a23144a24bc4b38e1b127a0b747908319016e030438b812f1dee01cc15c8123072e08dc21442e380ce3c741f482791ea61d4416f893314262474145cf3b00ce3c741b9918a82270fa479d80671e3a09e41f98f2706e6462c48c8a23125e22347a9875105bd040e79d80671e3a0dcc0338f1d02063bac01c90fb04f2044c1f483f31e4e0a2c05e8919144624bc17187510e11044e8c5891914462494089844f1e4d044e87d8113050e019c78e827905de0bc401080d10d8a0d849178ef7072e3c8403182a6889f43ec227918b1232288c49781031dd6044c0338f1d04f202f450191cd0fa23d547a991910ea23bf41718233081a3052501d0fb089e462c48c8a23125e019c78e811304f20cdc787815d1dee146e4558708852703543324103850e044c081920f1e4e46dc7a881030526462c48c8a2321f60a1c28d8153234e3d4c3a88a031e420ecc039920aa34f054c87d81130f8e469a4fcc70b05a9146e8db8f5102060a4c8c58919144624bc87d8113050e019c78e82791dee03044988f21076627e44558f530e2e1f1c15c87a1003601e41b0855b0d6e146c3c251b782060a4c8c58919144624bc0338f1d04f21d348db80b705c146de08991b721f646f43a681030526462c48c8a23125e019c78e8279244546de3a680671e3a1b7c08182932316247450989f51232288c49790fb022609e427b87750f46113c8e18ef701820b8c20684131829040e87d81131e76019c78e827907d20fcc79383732316246448e8a23142624bc4fa81031ea21b7c3a682e3016e030477b8153236e13dc3ba87a3234d46f68db8ef68207387487d83f707ea48540898102a36f054c90f80fe820746dc080c1010022040a49ac96d13fe24d28dad20d123943ee87d8f4702263cec2218ccea34b1d6417850fb88a63c3a244c635077720e443342939e76019c78e837906f63bf48c88f548227122479382fb1ea246d43fb80671e3a09e479d837309123c9c17d8f510dbe0be477580390526247c4ff88f3022607a414391a521f6110c20b8f4707e60eea8d2c7f700ce3c7413c8f3b06e6122479382fb1ea21b7c17c8eeb00720a4c48f89ff11e6044c0f4828707d2104c1ddd1911dfa0eec0d5818106c1464614391f4a1f73cec2448f2700ce3c7413c837305f63d4436f82f91dd600e4149891d1426258c20d82331e1e3bf422983891a29252637a882289133cec0338f1d06e61224790918b1232288c87d8f531e761224790888d2321122679d80671e3a0dcc13c832723162464511892f09121c5c4a48f531dee22ae3a892228913044c0f48f3b00ce3c741b9918b123628944ac84891232288c46e892f06520c9414382b900b201cc77b88ab1e8e03040338f1d04f20b7417083e90e921d4421f91d51ea522ae060841d1155122679d80671e3a0dcc1cb83b307c2110c7a34113850e122479391a51e42044c0398325064e46f4905c949057146f68d28f2109123c9c79d80671e3a) (ReplayFast.packedGroup 6 0x4c6e3ff85e691df22a44775319900e44c298bc0550df20a8a98acc150d294c4e2f784b0a6231ca442c530f8256273434a530da5b226f439484b10bde215a97fc4e50a8549b61c282bf078d494e38f82d8a4470d141e051e1a3c20392910c5130cc9478645888d4a37320f443351a5915a23228cfc49109ad45ae3ff8880a2af011402485e0a2a307948a6c06f0c15451e23c923a945b1ffc0ca85e494531ffc3b38880944b077c0154a2392be266a50dc36d2371286634392fe94271a1492942af84fa0aba357c27d0d5d283e2de915694171a148a84a018cd245324ffc28722d50a3e372828e93f71a1493649f3850a46924f7c27b2445278636e922091eb09fc47a453b84fa14ea4eec27d23c1276e13c919e93af18a48a3423d8d1208f2153c27b054d1a563428694868309fc1a0433f84fe0cfa1a1c27f06850cf613f833c855709ec15542a984f60aa2170c27d05c10b7613e82dc85bf09f416f42e584fa0b92234c45908d111ae22c846a88db1164236428d84f20a322a2c6870a8917462de85d08b9b16f42e646938d0a1a4a120c689048108e63448238847f1a2411f45498d0e15222a1c6870a85151e3438546852309e4148498b93ae262a473c9d711cd265e4eb89969163284c45848cb9426232a4e0ca25138122b651288ac92ff28944bf4961944a2582478ca2511e1246e512891a939728944f949a194162682472ca0b11c917d650d85f4937b286c50c498d9452263245eca2911792676514899c8fe328b43f8496f945a26f20c2ca2d030923ae4b788ea939325bc50049c792de27ba4c3c96f130d123e4e5848e919b272c466496d93fe25b24adc9ff12b523ce4ff88f28d63288c35848a9944622a24e2ca2313f5259e511896691bb288c46e47f1941e1fc2358c9db0d61270e4f086b093832774358464f9392193a4dfc9c70c9d26f64e1864e931b271432745f5937e17d24c5c9c10be926264de85f4891f262c24748ed9312123a475c98d091d06164758184917b23b40c2400d917a003245ac8b5001922c6458800ca6171c0c156c27b05591a36342868ca613074c11dc68904751a3e342868e8bbf189434085dea60f075c1295131906644c26dec6891b794b5e31992d6a3fb00fc8fe42ef85060bba455c27d115548a614292288e130a14384517f850a45fa8c6c6f7231946ae14391aaa3af0e1c8eb53058e2e45b289fc285227d0a8e14082a289031174240448788ba121a3fec5c50ff9064e2e3819285730a0c15c45e78b82179a2f0c5c10bc117962e085e489eb118427a448388ba120a78ec0c92245121622e84848937117c24d42f5850a0bd2178c28505e10bce14282f280cf019c78e4f3582063cd21afc28706bd0d86143836086bb0a1c1ae4359850e0d621adc28706b5449e1439126a607076c10952c58c564b12957c437255d492641f9248a603075410552ff8472192c2a2512b8c361a140fb925122554bf62748536a3f347e44ec52fb887a4a3297cc4910c154bde3ff8866a5eb01f4979c46309b14bc621b81e307894b1633f859f0d41264e96289929347275c4d1499193222672977c1db041d4bb64d984b0a3671a148d94995941617bc4ca84b6a5d7045408c802aa527188433d9292a5d3075c93546918d0a1a42973c1f70852215a972c4e925c719fc2c78530a5c306ec94d52df8d12073411d52dd8b0a1ef296dc19524814b6650d899292f749440f74903920612cc4bd8998921725ec48552d783ae096c057820a9297284c4a552d58b8e182a969c22522c54916248859924894b464198856a59f257c4c752cd81ea00aa2e7c5bd0b9d4b2e0cf8675101643ea964c48d096d4a9e33c92a6a58f1efc50c92c59436281a961c281071d22e600689cb11714a8621c92a0a58319bc10b92578d12495a95fc22d232b0a148ca52bd839a07ca95dc345071d4ae61bf9088a56f16f40ca85d0934f45dc47f48e992f623a24afca2d134d07e6142895e83df07e42f681eea56b16f430981a9101619d42e845df8b82177a959c0e10ad60522480c5c1120128265058a08a5430d145015197908a465c92352738c2a49ca513c5972285178e2e085e287870f0c513519790e610e41149197255d454e31092a091fb23f48a98234a5634a1442a52938b7a068494941b5837a06d401552af83c64ab61148258a5571ca425b52a98c0e18141e252a781c208d2952c4e90cc94a8e3308538a54307cc2148854878728a450b43c1878218241e1529f8cea06840e690faa53b497c428529b83b64a66314820ca52f195432b8404a52b16f4949c8070ba14a462a88128a51f18a4921528d8cae487a945c43923854a26057915ea50f1e944405285a2b6285a941c77323114a062de84650b9946668cc83ac92a328b44a8527f942e21528ccd19912a126ee51689bb0be949f641f88430da149ee4bb844aa4f31ffc42a497992f625e24d5ca0b135549de3b980e10a1549d604481f6a4e706840f9527181c23dca937c80910a90cee41983d1067549b630c866f0d21465e8cb8406a4d710ec89a45e38376178a934c61d24cf1ca442b5265868a0e42346c6170b0a1a32931c5c50cc94986066802aa4bf17bc25b525d811207c292dc60924b310b489a51b38cde46ca383c5c10e0d495e8d981cd13b208ec48bc97b122d495633f85a50d41254e50d8952a4a7)))) (q (q (ReplayFast.packedGroup 6 0x2c5c20985d110a2162c5d081a7086a21cc39487250e4208a4202833900fe1924434886b0d6225f45d3407f91021fc43b98769287d00365f689d31412274492789cf22b626744e686850cea16f40d092930ba2173c6498a9b153a33c4401880d04c2074459c81f10b16020c044807f001a282c070813d10fa21e423487bb0f7e25bc4be874f0dfe1ac2006c64b0432086c0068987174f49dc2344ba58aa216e25d1c6b112f9150625189ba830b2ea4606823704e2519466b812f199e16f433a818517562ebc20c880726c6104c5f68b9d08c62e844e689cf13a226748ad89bd0ba210bc4398541173e0d1495f45418256085c34481d3106608e44dd88510e3e1ca45d180b109b6158c2cc85a3174e2e942a087730466142a0c2c1851a063362a33c34510e64afea1e884508024afc4484d03839a068433a82170d121e8c96091b3142610744e689cf120e456c2e885cf06ee118c3ff81a10cea08d406d85bd08264a4c43c8cfd19d225bc1a284e309f6100494b838f1a0614e4909c759242506160d0818519de34348f0c3d721f506160e681a10cea085c34492c12366284c4e689cf13a204ac483915b249e08e411a85d10b9e07c405c803500b611640d086750b7a4a4c43c8a9b19e225bc1cc84fb030a478267cc41319f1519644b8ccea8c70a9416b5461879e07caa2fc7ff137a44c2a2ec0cb05e5516e1d6895111f151662308664a77720249dd54578dee208298cd319182a2fb2a2ac6690d1d514e3cd8558a8a324345f6544f900e4dfaa26c0890e524e1aa25c425044627340959308a8931d8c06b82f2a88f17f42fd842b2385511639b873d0da123ae475800ca8871bbca20c7530da150fe4e1921b08d150f61a2943b90e610129e5c10b2796151aa1cc10b047134164e8924f139a25440e881f303ee065403e839105ae0ce415283ae975350e45d4861b1a0950e630a860f175550de1489435930e248aa19c79f0f3a1b42a18c6f1090950be015942d844e047c128542b842e08ea8bcc4b122f22142a14c49b0c15288e3b985451446142aa13c5cd250b4a1442854259316287a9e9d3d30471508e95987a90a1550863749139283f1afc411541d8dea1202a0dc4ed0a71453e8a78690a8331fd44115417818e03eaa0ac3d110a9504e4398890a8231c3c89c540f83b60842a06c4910ab1502e34092430bc21ffc2319312a81319242855407937a4b6498953ad8ee64eb4282540589ca25baa01c8370ff950060278482a7ff182410653fd8cc214da9fdc6f5090d4fe624692fea7ef19a4307857908ca4d429fac11b00554d5e9ab85d0a7e7121c3788536a7e301cc15c53ef921a1a3a9f6c0ad04114fae0568210a7d30d4c3fe53e79122091c33253e58bf2181c10753e38e761b429b5d2d9137a4daa9f0c4e90ac14f7e31a820ea7bb1be48f853db871a46041ca53d98c1208429ebc9ab13a54f560eb8210a7a717c42a253d18ace4bfa9e7c42504464c229e6c83706b54f2e3258238a79312442db53c780da0b429e2c4630ffe48ea9e1c90704694e5e0709396a78301f40a253bf83a20f5c93953bd887a094a9ddc3dd10a94ee62318506a76f1c2c3d0518b88ca19c48c585cea76b4ac42e8531b81124c6a9d9d24f13514ec62cb9374a75f123408593af13513d567aa85d0a75f4b6425b53ad8c9222029d5c673034a203c2e853a983c6211421e83c4a6fb187c3ff85e708c612e49be84b2a74f197c29c53a5908a10f44485279a4f249029d1c7450e7612129d0c06901694e7e00d81bea46f01c491b52b78ffe4ada9cec3dd03e64e6e2f98854a73301240218534a72f19e4483899d046a192c2835395809603ea9c9c4eb0da14e4695a880b25614e3e42083490ff94e36055847709b14e2e1148345255e101420088772451272e3a586d50e5a1dd44e589e6a713128442843ff87fe19924c4c5bd09be136c24584631312456c2e65387a6e210a496853858dd244e49c1c6bf10414e060689194935324444d48a18a6ff4dc42149130a6fb17c442781f6a6371ca498d537b8be212ca98dc4b9096e118c2f885ef03e221440ca931aa6f31d9c3dd52db8ffe4b6a9bbc75b0aaa13d2968c3d725a14dd6248855aa6e713b4299537183a20f5c0fb536f891a15129b6c04909054dae403929d8e524a729b4c6ef0f054d9e2758664944b0794512535ba6b626c28aac67b034245549495365839a085c11c53638cd2201c5f69361a2ba17329afc66f0d22085c9aec9cd26b704ac11c53598b9e4d5e8ad89cf0d214d5623285cf0a0a26844db53538cd2202c99a53518b9e456c4e7868ea5db19c423292ed0b9d4d3e2a187b9118323045064991896226442825349a69222429a6c1dd00554d2e3b987baa6931e2c2a453478c361a529a2c18b20854d0e38f8866a6831bd4242533fa50a173293fc4e90ab120ae2468548904b20ac35b8824a1f7185440386730ba243ec8ad85f324fd4cf641986150b7a201c3399131142a285c4dd915b0946173299dd12505c70b8c19153398c96151299bc669100e4cd6347915d0ba14cce0ee8192a6631c5c15c532f8eb61e82996d1c707294cae8ad85cea65322e44e153278dd61212992c62103424a4c7aacf5503e14c8e0ab80a322c9477615891dca64308b40da531fa5521362989d31310a14c763b987b8a61b26f4986931108c6) (q (ReplayFast.packedGroup 6 0x18caa8c7050555553e13393eaaa9b1e8ca91554b8ef21b42aa4c0632a8f1c0c15555458dfe1e32aa1c0d1227d550610b866f046951563079454aa7f271c496553d807222baa9dc0d1075701cc09643a9875617cc1d441fd83fa4afaa9cc38f0bba0e32a9bc07900e6156aa9ac75905f648a2a99c6ff2a6554be05e952eaa671b6ca519530a49b1d4c38b87c5249954c601c9124aa5f1d4418e8b3905c154b635186a90ee93fd6a968ff506fa420aa96c36d06d63fb2a95c62f04d249526ffc6190c2e37faa94c7f706b9380e35f8813227137ee021814f29b537de6fd8df70ada380aa93c6e90e161d7c89c88130da154960c783b506b937ce2bf8df29beb15a42b78df49be715cc2c28df29bf7159c2bc8dfaaa471d4c3c05521823e4562a8fc4cf0dd60124243551d8312033c015551b8c2e1a52a8cc07325b5545e0f1843104c2095aa03c61d0e52501aa8ac629014206e4105551385e20bd40658312aa231cec433550f90ce083ca86c0490dd6133c242550ba1ea43143d990f28f0b1d6437982ff0f09542683b903b0f6641caa83c2f50615532e30c94cb0d29541650489d2a997532c4e95503893a1d1aa80c39529ff062c1b054fd802200840e054fb801e006c0e054f9848a033c0914c13966a304c0708cf49617007400f927c96072c44581856f16154cd63079334a9ef23a44ec54f584ba094aa79d3ef047153c606693949a07340c42b54ef814e53b604d802aa9d704743d054e98096071a9f8c71727e1539e30c8690a9cb151c31c868ea9c719ac34754e1886a4baaa6fc121023e00aaa6ec04f29b7031c07e54d9882635f2a6bc0892971535606580fca9a7186c2c380890d2a49449b854d180a2179aa67c05100aa1782a66c6c10d8e1e8298ac6b50f414b6e15c88430e2e2242802c46f200923be01892df047e191c10b8221043e016c2fa81ad08b623ba933c9bd249e4b6a5d3c6190b0a4c5493349018c4a177c48087ff032a2e9a13fc27b04fe0ebaa65ca090f7535e66bc89ce8c87244c4d589110d12190a4d3c6210e5202240fb89a70971190e085848d0bea190c2a253c3a786243aa64c62103e5531e310944ca5b7188489892db03e52e9e4198ba6a98b1fdca61c6ef10455306311867d297b48eca5e9240a97f490491d818b297b014c0df52798caa195c2034403906618849e782231222100c4de819524f152ee28d82b8a97303842be8146a96f16e4a5885b6a96b44f4a5a825922ca198424c855aa96b181c0f0855b296713c401554b18c4a2402a57c75709e952b6025804f0bc14baea4892eaa95751143a352eba5d6458ea48825704aa07848b154a98146025c0154d0f809a343a5fdc0c7024d270e2c38bfa89cf190c27284e71376270c030848e9747142c28784e7174611aaa53c61b0d212cde2bc866d0c361a1489581f30062129c04084ad1376190c2df85070a0a1db44e188bb166d5296058817ca9471cb4a50c9c71245527e15c82d2a93b197c298549b84520952a4cc5fd0c0e1372a28d4512611525e8988c152365525624c811b0ab5524e05884d8a8d31b6c892921905554d5637a84dca00b02c49aa48eb89421c044754fdd9fba0db4a344fdd9fba0df48025491844a0774129548f901e28029abc66926ad5236a1a8468a91716b40bf5333844a4ccaa44c42503a60cec1118955122a0902a43c72d011a521646689eca90715442db5481808603f2a3fc56728fb13942a353918c264e42a3dc22b06b951e60e881cd194d33be0e88ceea8ef1fec1ae534d83c24d325f8c6130c3a2fc2a3ac1d1039a3002a39d42510ad51c631585ab09bd51be40392b0a8db085c96f546b80fa1362958d2b10b990cee0e9833aa8d30dac7eb433b884a0ceaa32c1371f59100e0e9840326114ed64388890a717468446a535b861645fc18953558e8616b426d52bf830e079a93bc0510dee0a8a268c61909a1478602991f097f7022489544d18c2618845fd44c189a2130430551b58e1e1c34305515d8cd217426bcc99d0a1533968da828c860333941b783009a1f1bcc18482a299cb33948234d0d88ca173a685c8551a0730543474cf98c4226f492788570be607ca677c1cd1969339e06082dc99cb0dac80a430186fe40120fcc30103f132461928312991f0ba43684ba98c26201c33993b4974f07448a94b8d900e35e259ccce512792cde0d680dd11712c5e7ab8eef027a3e7254ec58b0d252296059880383b6457a006c00d19ad1d3e0cf8a1284db067ca30400d801a2e6a132c42b068a4a5a006cccf1006303400688a504ca09b459b8c910e9e228c68741c9a2ba4ad20e1c1c90026070a54dc07d05b1282e2c080e11415294e0d08a1294a34f5c2a44a4f900e2152434c7110571200e6678c0d001a21a444b880311362034685486991362eb2406cbed22ba4a4a401c89b1a1d0036006889d199d1fc630893548e9f073410b915525264c94098935a8e4b067c1ee8a128437013407d418581a200aa006cba9181a0614a328cd7199e00343928bab191e34340d0821b100e285c47d939d19ce086467c4725999e2fb44e7821b14a22e3420991971741086e8ad92932756104c6498ce919fa0866218938a801b00345d58cef1a1a01fe0d091e0801b2fb44e889bd139e469c8ad899d139a19d42de800d149e294c5c68baf173e098440393631066) (ReplayFast.packedGroup 6 0x44063099294a1eb432488087af21e959762a58664acb71bc43ab8780acb3486c490828eacaf1d643c056558d7a1e02701c6e91c06208ab29c75905e959462fd85fd0789454e0e69152ac9f1ad43628822a9875904a614fe79fce4142b26c3090f0d592e35a86c510413f9e7f381ed1e2559261e083c903be0d7ab23c2d12c220b62b22c6f5076f013c8f843b5876e0ed430556438fee587ab20c6b70d8a1e02b1fc8092c4958f62b394e2ac7720cc1eb81d322a50f0e1e1885481ff032c07f53f5822e4fd2b1cc9b5137d58de1738406ac6b477401556338dde2082b18c3d7106626f44a99131075a1ffc19c8390ac5f12642b0562d83ee12bc826562b892225320a2c8e502894f1e9e382d8ac530a7c18947778eee1b42b13d5a7052a4f1e9e380b4ac4b186434889d1137a493c9ce5623823a09529e4c4dd2792136ab10c6f123c1568624895a0a82b20cca0a44f9a34e456c33b8613100e173427c95e4a6c315e423293610d1d587e37b8822ac3b224432f855d0ac212442dd561b8dde5866a9193b50f01585e4399183080d5856192845489f313e444056138dde544ab08c06d0571583e140838cac1b202c2e84d778c4207dc42b807d0e3e0b5a5e9c29d07292f165e283d707ba35da5e2cbc507a22f4ab05d2bd24a2529aaf1c8072bc558260078011024546b6315859523594b1e9638856ac0f1ffc1ca55ffabfe40bab01c423039a0f7c9bf9131142a288409589792c0558160e683df12aa25441f2891512e21c64b01c23f026e112a0fac29503a220cc4de895303ea44c41d681950ffe0ce41c95601a07a1a7c87055fd906607341ef8a15142e287c0958951234e0f9496f83ad2b4a193419c819511021ffc1c95409a0721a7c86e4ffda23a3ff42e5910e938357f4828463b8c7650223b8c35f07951dae3b8876b138157fe34f90c4abfb1a7c87a52e78c424b9a4d1c7bf13462832958d2b12bfa0f443948dbaabfb187433884651016509a1e1c3c3110157ee40488071b1d57e614a82ceabef117c2e1860aabeb19ac34655f381da03cc01553018c5206cc980533f8c264cfaaf8c34b2bd957be2fb8603041557b60ea8192a7ff17ec9ff55eb8c0217141af83c6abd3137c26c95e78dd647c2721ce430c1557962de8671131929fe53f8a810055024e0dd93ec81230244000809290a7214c2f58858a31715ec394918aabc719c4309872908ca4cfe99f8858a7d7076c9f555e1872a0e343fb8360a5631874338846510164ac2aefc0b304114dd62cc9374abbb211441f835cabb71dcc394857b09ca12349a755d98cee1194a37550b84ae09542fe86570d4152962fc86a0a8c716b4a52543d8b361a842fc85fd0ab619841284d0d8ce234320fac1d1106618844de924f12a64b440fa83b10e3e01f4a3150c7a18e542a136c1d104d94dfe310937ea70f18849c353538c324d4a8c5c61123154bb630892eca623185c9884df79be637da6fac5731be94cd63349334a71b18949c653638c1e4d8a9b8c43928794b4631092d091db18849b848bd8b7e22f222dc45b11d9123e22d848eab371bd4acd54f583ae53d20fec06b03f95486278952097e318845f853bd83c64ef29d5c61527550a3e13c828e93c300ec4f055d78ff21b1435f87a10ff622429a8c60f0cd24d4292cc1d724b1567e311959ea4ef0e2c93b55d5869a4922a59c55f0aba1264a5955d38d1a16144e98a090f7d568e1a2829d0536568a92cc25d24b125362e0894ca6ef19940699376a517211494555d183b602cc4eb55cf80de12fc24d55cd872a0e343fb8820ab6f160428795b728a9572e1148250ab93170c22f86352b8f20e4305523da47a57162218445205d426e22e845f0c4a524a845d09b06ee0dfc845509ba2060dcc84d55c39012201c56a52e388ba118497155c1883a1152adfc6230cfa48eaadec45d08c219fc2d28530ab77117422f862b0b56524aadcc45d0d961ae431485e1247606ec41155ab816656aa88bd11521b61ea488b55ab88ba117c31984dc87f30fe43325513aa260c32583c8452b552c0658385670af22c02583cb070ada2bfaadbc9a113a556d622e845f015e18cc26c55b38b3a56c6230845f28a556be31385e0ab5b18d42e1845f107a56ae0ed860aab53078c1e455a7852a0c9416c55a587be5322ad1c3c105620acc469916708094b2614a838e932715bc96489930f7d568608b84f10ab54d2e2c1934aab3f19f42f0559b8bba121a9f1c73527c53356acd8cd4a66f186499b4403884a0f5c201559d8d26243411e559b82162ccaaccc6211066074496883d7142a25441d75201809e1bc49005597801e00440965595850e0a1420441f9819607e2ac9c7650da1461e13d918685170a2c1a1559182ba04a2ac7c75105bd56363f68342ab1700e4ac0558984464b7aac3d587124147260d591c92a79561e466808aab0b2334490496392c6252c19f5583807202e4ac0d56b05214b9e0e692e6aaff326c6a2810b168155f63a58774aaf730bcabcc4131a7555de098805b011555d60978270aae721844105571893a16c2ab7d2192aa555b698282d29bb3185c6ec556ba716038aab4c05f2aa1559e24e84852acb1ad417a556381820b82ab0c05f0559557e0978128aabb01a4096555b8ea20b82a51c6db0f5a1bfca51828caab31eb4aabc6ff0e59555609780fcaaa7))) (q (ReplayFast.packedGroup 6 0x17f43c586a10ac6163c4d38807184e1ca41108859164e2854246812b12be24542a1864b25bd269e6398b292d4e31f24bcd6df18a207341ef92c50b4a49542fe928b12f219cc4038719188e20cc211944f22fa01f418a96f3182d1c661ef88490e524cfc42c8a1f07ca1c6425589a692f307341ef8c73189a1ca421196b7270e2854510807d025625e411f844b020a0c540be4c7b8dca0a42628c1cd0d12374463d8d63100e2cb4b018c5098f71a240e68dd10cfe4b1427b8c7b2df1374696292550bfa31d4641928b267a3142614d6a7209a163c6e849a7a0de4e1483448c19182105c3c492c50b4a13dc63d81cd07be158c4d348c18f12163c2d28563258a105c4608c1b881a2dea460cb8317122dfc58a810b091a0c5c39496e311822de43c596c4891f08b446981b508f6455cb7d41f583ea10a620b8c2883eb226420b81f50787103461141f5adee0f7c20686210cee105cb6f84292d024bd43b995d9093a07d46108833091e2ca440383c3226107d6b6f84172dee10a4b4092f52bb218ac0e683df0cee1a242d58c21106607d4a128c1a83eb578c0e683df2dbe02c4193817d03ea5a8aaf1c423184157663b9862107be19dcaec84232bc65adc14a95fcad6f20ccb509269100e31caaecd6d718994bd631081cd07be19dc3448c8318a2201c41996032bb22cb463a862b0b564bd2b40c3df2dbe211421c8345282630c43b99371252e1004330822d2e0208dcb5b96810d4217e42fe855b079601cc09156818ac62704b40923cae0310e44229413068a5adc2cd96f98d4217f494555e39836578c60b44298f12158cb7c8c310ee610a461056ffa95a03f2214c67d0c4607341ef867724ce24444cf8a2b1b7a192c326850508522202b7cc7890ac619f431181cd07be5b7c4228439068a504c9b88401045a30c4b7c96ff0b2a269e58e89a7184d5bfe14285b5260a53341e58a25037a5bf623b9157295a5beea678056adf30d143c4859b2d6f4c141e043c3ad6e0f0ab7bc41716e94fe62b293f8adeb1864b7351018ce644024d9c673091a18741068211032a01f488089b3096d5bce07b817ea94b19fc2c794a524fd5bc62c786a0addf16ac3c456eb8c5e1a824aac4792b7d245650e8a09088a1ef21d6c83303a60eb44aa89d5122a5baab76d6a1142a287c09589d52dd736f431e8690add3212445356e78cda1a42685c66d0c32342ab72d6c7114d23063de88c10a915b8e085861d1066108c0e98643047d5a9e0e696a6ad4b069487d4c818f42504a63dc1cd0ac631ec63a8b2d0b1e0224b528c80a73717b49cd454d8a9a182ab70c417081a30da4a4c5e112924902b6fc4152dbb105c60f56dba83e593c3d056d9a3be182a9e2c7290c3a26f49e285ef24d15b3e2bd96ceadaf311caf18c50adab307cb69c1a117612f061ea83db07be2f02b68c79b2d895b2e23296caa56336ec6c98ddb10664ac2b67c67108ca1ca498956cd852a0c4ab65c6130ce21732b64c1d92cd95ae6b5c866481ff0bf407f53558c6602cc14a93e52b9a0e549ed9354a5e7158c97956c78f9e5b16422843928255b0e3788480a6271874989548b865e522ab60c0b322c15afe03982d2a84f184ca1356bd92522352b5dc19507294c4e2e689b722b645dc50b9312a2fb45f442a56b990e6585c20384f58ec613d2b5bc64d142a04ac6de56b5868a4b228a9c48d1321123e1ef9153091d5aa639492d0a67b4cf4a2756059012201c68e55a58c461c1a4a7c62b0922165426c448fac060f7c0e686210d1220cc21195a52d52581448883b1075a36f411f80630fda191c10f810b026e0d0c38c9387129e23e4381848f13755ace150830ca413117c90456b18afa0532b57c3dd07ae35baa12c80725eb16f431092f510aa122ca1256ad83e20654acf51038c4652b488152f58c42215450b8a1f22b60f942e692f503ed5aae45988c8a78b26f496c8859278a12c2b54c3df039a20cc21195a512e6112ab53c0892d4b042c24693b30e315a8e0828911047d26562068d3c91ff4b9c4ca88fe934f269c110842988c61ffcadf42218c42022439481f70852214a032c065043e088445a88f303555a8641983d510a95a7e058969d8dce1d1ab35c295064e59aab4dc9732b4b0f7c4de924f12a64b4489895a50e320eb41d887ed03060d0c8df9186a8b70e5437795cca3335a6c0155153884620cc0e6915307020dbca2d94c8a2a720cc0e691312332454a8a1c59922855a6e51282b1012e046c24c807aad3302c426f541f8d66507ab4bc37d21195a5635c86cb10455a4e3658820ad2319642b0568f8572125c38b8560ad1b1c5c16b56558d665952b45c6b90d821d1ab44d1b50e8d5a1e3888746ad0b0b3c17782d8ad0715843e7855aacff031cb3f568185f61e1a8ccc36d233159fe0348122acfb0f241e0884106bd522e057948aacf70a04a9c53dd80aa4f725edc46517b559e605882d6acef0654b3ac29507295406a80838eace7031c091567183160d7a9a0c4990c15380e9938e032b7d440e31187072682567a87fc4cb22ae1212866d103219a1ecc87f50f78f5243dab37c0d705e959b624a894cacd7025cb34c2b1059d599e14082850615143e16c944522710ade1438351056d142628486390a1d44e616c82cf0e2244e2b32c42f08a9598e14a8c90acc310cc22a532789924c9ab2fc18b0809) (q (ReplayFast.packedGroup 6 0x1c1c0dc8e0318e51c1e3118707284231ce63990749b1b10646c94d8990922edc3c485630b5616bc2cd867718de319463487730e521394246899108c656fcacf81b90376380c639d4c320e12f8633b86230ffe202438395bf08c62f840dd8d891b2631cc6c64be18cee2fac5f08be518e71dcc30e872909ca454a4a0c9411b793146a138a1508c626ec24584d89283250403289af0c325b9c4e7915b0cda351c94a819527d930a620c8d6e92db1bc4377923a928325b44a080650832345260bc80928292fc620c8d9095ef10646c449af8476305a4b6c23b00ca024c5db4941847601944a08b7d0c325b9c4e889bd0c5218640498c39101250549f58c44922f012c0e0431f935e245c11c423b80ca0c7c5f8823b0b4a085c0e68af722aa25b49924af7a4aa188c6a3423b97e2085c0e6806504764554992929301b601f44d88ccf025608e40828c728477019411d8d4707ba0f5c87f831f18a201943c485630b56166c6149171199e36cc8be8af915ee362c87d8db4a2fb1ca41ee83d722fa5abc6c68439108a139424694130f164d3a8bed18b22fa36da8c5c4e5091a4d3c3c596c51a4d36ce6c48db322fb0d1421c884508020f049829412a2e31d9c3b98af915ee362c6da8ccf052a0c9c9b8966b062603cc46951038826370a11dcbf100ca306c6a38bf121fe0c7c03287890b56158c33e8623042e18840e691711a821ca49e28911140e08e411d87b90f7e041420e878b062a504c416885725ce287c03e83e502ea07cc0ca9102a2e31dcc6a150ff98a201946a550fb868a4dc4b35829526420e32734c295064e0c4a6e8c62107ae20cca394dcb89de15626dec0651a9131465f88217039a019418f85af0f120ccc6a39155264a036c03e817e92db036c03e8ccf064e05fa18fc065063e35224a0c06518d90c7e3458849063e229a3b6c59322e10c7e0328bf1042e46cc18f8321039a27340958239020a169c199817a864303dc667431f80ca1a2c6a18c2907d22fc44248c51114e085c30c96e7139a04ac0e68239020a4b044e8924f00ca1a2418f83d706660c84a318db286431864b7389cd0af20ccc3d1812f064239a481a859d0fc236dc81b848d109a26ea190c321084e25b44a0431f8f46085c0e68239020a04bc0fb807d199e0cbc817817d063e1f6c3f087cf127641448279053138a1db4aa24c73864e05d2628cc2917e2212445381cd258210640328d15042e1864b7389cd025608e4082841d139e241c336834507825b1c439884511221f440bd817d01b60af49058234985301945f88c1b882634c260bc065176d2e16422843917092fc60328c24975313949dc4b85a462504a5b9c425164d2d8e50f89d52de92d8603a92069653205c9c74b278cda495a590c7e3114d293e336960a948301a40154a3d8c26293a510c8072d9d26ce33b93ac934f184c4cac8072d41262e0708465141d25e611595f0922b4fcc29948ef815a0c9c10882d9059e076443448c1814e06dc10448318a425002353c0450381019620b88c100ca105c353421f881a1864b7389d1137a27344a8812b10660f5410f46a78d4e0f5461046a7adbe0d8c20686192dce27444de89cd12a204ac6108833043f108c0e983ad2dda36f41d88857047e200410f80630e060d0c8df82aa80cb0194b6f92a10787105c1e1453f8b0e0532032c41700ca30bc5ba853f2dbe0d8c30c96e713a227340958951184218640e6924f07be07dc95e86891066108c98c86a68a7f20c4b7b84170786230431081cd2dce273409589cf0cda5b7c34496c710e610e442288910f361f443e19371042a4b7c11c8445185639a481a90390a7e21ec4c648c180ca30ba435c8170ff921662098bb49063019422096e88d4f09fc477448f8db60a420ccc19519f1019644c8417091e06640f496df06c61a9c03288590c5e503c0ed8e1b032a1034630883118b24b1433f952b18ae1a8459187290b12163c4d98c5a9063103403e918b114a315a353c40d0d4e0664317867f0d42163c2b192c52dbe123c20b883110d6310c62d8b232dc6315a353c48f082e23042068417091e3174b6f81990c5e19f40dd86a691831e242068c5c90d710340498c5c90b310346214831a5c230b2247c19903d25b7c1b1848f082e01949508c2080cb201c33986130b7a1a2441983d50846074cb50946f1752285422c803f025625444dd8dbd047e09fc032482f836e57a43038210891f123c20b8c2c891f5b7c0cc862f109217043c4867d037620bcadc959f10e614842888665041a076424782872cf520be0cc96df0e3306ec3c4867d0c5e1a9eacf92410dea43fc104454385ce1022233c3430d4e0a420fac29516e5068e20b8b84833322640fa92c511822fc42a18979122a10344ca89a7100e19cc0e692c503321c64699419987be43ec0cc81a3100e19cc2de840d039a1a242b1858f14421ca4110931310b228f45208b6108ce285c50f89bd091a469c4c589a9106220bc087810d265221ac3b4888094434b1469949a787be4b146e58b630b1230a24bcc543082e4b144608bf1122a10340e685a5258a3174339880718c21c6462b4915882e306c2a1c417258a23045f896df16ea31444bc8543122a201c0e68689134e2c8499e8b24934f07341ef82212c06311a48acc7316525134626454398a207341ef867f258a211421c928b2826) (ReplayFast.packedGroup 6 0x5bd44e7915b199209ac5cd929319ae274492781d307ae53240ca9497100a20043ff88ed137a4b441908ccd085e26744e689510cde18644198a8d1522499c92185e5252e334c2318339075e1c0c8c3889b166e249c66d84e70ed615fc282426b981a074c10b96f5139a04ac11c81050642333421789d1137a273c8d3899d0d162a4c547897904d6335c31481bb26c21ffcaea9241072a490c2f292790df2471caef96c1113647d4133860905da3354b0e879f0da14d860dd86290c321a2c41988510e3e226c66d872919a252c4aef80b319a6099c9e492958afe4a52486c419181923ae13393ea894307343924321a79e2434b7a426b8d12184c33a88072e12332c0e9883304d65c0c668889d19b24d841908729094109aeb848ccb1066074c40382170d12184c2de8a8d1522099c1358b3319b22fb49b19357139a27440cd81a7025626ec4de823910a2042c083810911d55c2640386130b9221240ed841308323334664842b068a511c1e083c510825c141358cd926ae5c1e0ca9457a8ae0e42b82c21105821152b81c8072e06227466c57038c264d5c0ca95deacdf19bc348565b832a07b49be538f901e4cd24d5c95f0256513231ec913271e26ac2f485488c731a4c34a86390c79451e3368692903320643139146a61f4c3cac4543d84c650f28aec60f22b951c6115947098cb183c63253e990824fa28d8c5172cb534363088d0c8ec71d8cb37463f87660fcc8d891cb05e9139e31f84e6a8171874a05526787ae499aad1c2812b454dae308936aa73b18849ce5527850a549a480c3d71201190e2b886429eab18547aa51bd928246f2b80c4eb0ec95bf61c393398fee20a26eac80f1ba9357e0858d5e8c7b17b418f45478c7a1a4a18fc10b063e151a380c10b0aea4ce4349841d139a2244095895f0f161c02b7dc5872a354ce62ba869326722732b7cc77d0b4214dab7bc6f710515bce4868692addb4f8c16c56e3a4a207c2b35c5dd2cd55b5e3778828ad9f0d441e242b786a60adab63c37d21115ade7ae813d1f795abe2e385c506b95a0643994590a6e14cc378926291f323e4927812b13a25a02b53c4970ab55a8e274962ead03529c31e92deacf7189c9214a4f8c36293ab35d3690a71583e00f802508be048c2ad533992be04ac085823f047a17c499c560d8c365b9a9e9c61927a5582e059949897975abc5e183d11795580e0e5820ea3eb02cc1ca9161053647d2ad0c5992b4103fe02680fea93318cca4c820eabfb0a541c655f187aa108c22555ed89da0362a2cc5c328b15796a2d8310abb3080416b5457a8ae0e32acdc58b0d2951cea398b690b16376aa95c7150f41539639487b8a92b14e429a84e90b7151ce2c3858516d951c61a895eca8df1e6c4535463850e583aa29c09d22c15096274855ca7a719a4b06498391e6260a632c6690b990eb62108c64843f0eb410f526f87b649ba250c6192dce27444de89cf22b6273440384a08c9b15d4085895f0256193432493d2a61b11ec2f044a1894221420ccc6190e5237942c289d103324c329e5c45305b14a5623189b28e0350949e544a18cda18642de929526c626ec01f86d90e021284396846913cf25fc4f353cb8aea4f2aa26c10b2899513e3b9850908b22e8a94ec08925394de63c59378a89b4f2ca12c5f10a91500638f8d04a50f4a1c42850a987da42a29f9c80710a14f66274858d28194f46044814aa78b15d4335868f139a04ac4af93b8a4c71b448b39262a77313949d6c10b27a54e3e489812b13562734a72538789d21644a2953858b3a514a99fc35103254cf639495d2a29f19bc8a79540a50b4a142e852618c0607649305329892e182a0e4c1c917d94c862078d30a5eb17ec9ec52e783aa06c410552e183421742965c1cd25954b7693e8890a5970f7496552b18466142292bc41d112148c627d95e4a41749042f38625238d481e23d85e6a37f19a40d2880b2c49462e37891f0a2fb062c8b8c051038d454e36f828c97a30f541ef8bd0a1ff0f7c5d950fbabe605d27a6c0532b35380e158807a9bcb161434a4db38f1636ca6dec9c9125936ee39492dc9b671234a8d89cd12be4f425edcbdb17b125e60d889789b1b05d40bf8599025936260e98423047d31ce31981b92df9319e1438283079531962118d24900702bc4014c518ffe5692614c7af20992f8614f830a875b0f6c30c84232dda0dbc1d64af7911a41624d7c10522892626a19889092830a1c1428400905f168cb79470780fa127e0ca82088643184c2de8851284e285450f89bb13aa127c347423b935e08eca958849114e019411d85a7015a0ccc190817e894f1df41978312894b5254469423b80ca350c11d894100ca1a2433b89af18ce1c1c63985bd100e184c4178af72d9e11946dd92b10b9a074c41989b1284e26ec24684a7094a02b44608de50906166c7a6482f900e18bc33b85ab015e26246228209105e30a24c4c0af0b56184c2de862f0d12074c419898917c21c7c6284af78e0e25044d7862f00ca319457b8ccf11df0a544774c7380ca08ec6a34c67913225025f0c0af10a21c7c944860728e11c1e4a089af0c5e4faa259c48d0aca12ca11dc23b00ca1c1c5f180931b161064633470792821e242d580650e0e18746a0470780ca08ec4a08849176e1e242b185ab0b5e166c5f08d8901262bdc6c687730e52))))) (q (q (q (ReplayFast.packedGroup 6 0x952bbfc32b04c21152b1fc67b033e58fa1ffc3fd07fd5df63318254a5c319d4970577b903a59ea9bec675034208d20f7d37d032a07bc0f8884f03d55de6053820eaeef20742f154f7a9ee1a4a482d20912095d2e14a974a8a7f022429f577583aa48ba07ac6610cae168c23980f50a65537629094dcaee70a1c14183c0951b1b645465771845221cc21d8406aedf1aac156570b8e0a1d44b8549efa33647148c786a913dd5db67e68ef7095a3f2a858d0b1095a3c9abb5c6e70f01457e059915eaed307540d8922e92f725ec34852bba8464aeabb3c3450856488c1c7976585761152bb1c13103e15d862db85df0b71032606480fc9bab37546c3575fa71603a2baec287050a102abadc5c506bd5d660eb825095bf570c56f55fb9eca04c478243ad875a325c20f8c989313492c4c44981930203a2ac0c8450c1537b636f958096df2dbc4038b449b2b57ec6f6880f1b292c3e261806f09352b7e587880f15bd5d5e6988c9b084a349a1f8c3f1074a3492a95c60b0eb654aa21fc1db03ae10fa930c1d524c15976126965caeab162439490da99b33364ba9cc0d113a5d4620b8ccea39b10dc8e6574f823a545ab4bc22704a150de020943708d11dae3b583812d2d420e1bf9082ae9b0dbc846574b864a569c168974980da4b6a054c09d015258de01588d32c6d564612d92e893cf092cac8446b80621b5c25685cb08d6279c39755618066558490c9124ae8f1b7ca985745ae8a425436e9090ae8b1b9436f910e9a0f1dcc68356f18cfe5bc2ba1c2e700555d064148866ae7f20dc893573d87ae49a2b9dc5fb2e215c4eb898256ae73071c1075737852a4f8c168569b839a108c41995f1082a5a6ab9ac58f28495cce9bb8890a38720f48e141f383a20f5c0f957318c0617dc10754e381e203e40154cd38ace538c66989ccae5f25044398845080e4774469543f88b250fa8e8d1d113dd1ab616e82df0006002c145c6a50d5a0a2c14855938b86171432c865b2b255cb6b968fdf06ee3fa2b96c37507024152b95c6eb090d5ca63a69562929713242404467926646844a58466876f1bac1db572787d60fbc81257258e9a0b92ab7c77d0a69468e8d18290a9e755bc148508781f603241284ff7a10e0df41bf836b1fed421ea79836d0702421aa79cfeb06de3fc2454c1351ec90e0e3d4957c84f31e9cabe40dd870609e437080dd052106b6a7981ac81bb172c22c8919123e248445488f3243606b406e91fcae471b8c1c1803d05214a2601a928901195c761cd971c925b24b449c970b8556001417056ef83c6244c3318258847f074c11f52758c3e49d2a8ec06917f54ee61128250a413257c0958217277118e62cd863898e702bc319868108de52c42d18c7309b206cc90480ef26e553ce4c1846ca917060c0d551f58712449a42ec6e910ba208a6c6c4ef0ac123be00d8021024d23ae0c4822e81a7034c13380af0c6623ac8af820903aa363407988ef038d363613380af0656034c8af81d903aa47d4104863311d623bc6c68011038d31de334866b0cde31da9aec21726ba1a4a069c0af0656034c190c28105060b3a069c2672dde02bc195863301a6024c47591f52cca0c84980caf108222b5a190c267065659945558ac715460c845435289ab0a0a3a069c267015e4c0406995f303b24a22681c6191a05342e40488331a1552264178c2e9af319bcaa08907139e1a4a69dc6771af120be20c8d1e8677085c30c866f29e5034e0578267065605fc2d5856302ea522c98085c1105e457c10491f5039607640ed81bb0372547401580d301a20cea650c8091a15254e69d84111a3d215e30c935e867759940828455061e107444396550cca0ae433382d70e3e5c8c19d8c9718425674695433b90660cec30c868f139a274409589bd10ae0f4464a959d2e1630da19dcca1067630f4a448c5e8677085c120891112a634ec19d8d1eae4730cc6528d692b3b085cace572184ce02bc1044d7989ca159c3b98d790d255c7e66a94f7a9ee0522b8ed19b128e55843558340ae370b748ce82a8ae33104c60f57178c321ca43469715982a2142b89c6352e2308441068069008a5472b87c5c70b82071ab86c5330a724934448570b8446074c2128240ae13016c017813101195c0e06882f4ad7306d4ad2561d80d202d4aefc011024d568e21d822910e65ae22f8c5ed0be212daa8cc22910e6491c9c08406a87b4b6ca8c81e104b107ae30f85f103d612da2f1c6290bc550a62159423068a10041e0838d071e0acc15881b5103e205c17686d0a84710acad150eb846606b2644ccd904d7332c66e826b19114236846908706e643aa846c36506d64232a02c6190d2931460ca8c50a7d715642ae849902454f4641495af10454f2601b823301c54eb605c80e4a6c3146ca144bc188822f045e351f583ae09748af519f92be04ac9d64fed8b1a467a66ac66b0b021a4a669c6870cd65012668c189037d2e9e2e085c510512cde05991ac9523161c9e84913908a224231cc11d287a098c32986570ab6181c12845478aea26ac4e685470c710c7e272856b021619e4070821704720c7c4878913133a2394a114a8f805e1b542818a8d895a11a2486c3f3227d1dae7fd837f1fd9139e3ac922884d724346648c0d10665bd44e7915b04d62e6c1eb929319ae139c3128cd111362e9c66d44e7981a) (q (ReplayFast.packedGroup 6 0x228c4248abb08ba005c05a968b0b7205c478790691f4a5f8c83141718f462aec2b98b0281035f5453c842f0d8e228c3d1884908ba009436086b9003e02043a38625213602c4bcf83310b4605a43c096cd28ce0bcc434927915fd0206bea842f08ba117c0408625213613740b7817108a90206bea842f025e227445187a3066a29bc22097e715762bc45409197108a2b0c2b989fb13a24b644e6866f0c32085c34384571096340c04081d307ae215c5308a2f021e043424684b1096e26ec01a808b0b7e4692040c95f02561a1c22b8ae314ba28c424684b7039a2c9c4dd8a19010e020421385bf021a4aca425c9fb13a2493c4e6812b0cde186422b85f31066212c42b942b084e2974518912b257a043c086896b0062496e0cb88b0a32f228c3d18a6f2faa2a044168ac30c325c544fd4ae987ae2ba2578c729156d29e6bea842f0f46228c4248a750bf62a0231ec6c70d7218f2367c3d7253d0cd6367833511322a1c53c8609299a491a53cca87004a007c21d926b255a098c0934335866a2b0a367c3352fce2bc4bf3889d14f10cd654386cf2fce0cd45554c81906607444dd4335804a007c216833504c2049c956860911362a0257fd23b0716178219ac42d004a007ca4d8127085a496c540833508a92a0636386c1190129fe130979e94fb189453ac45d002e00a40df96950bc9297e57394971501293614a800c934f06849ab46cf950e1b3cbea4995af26526a367c8732f9e199c451861908ba1a444e689d112be26f492789950d9e269c8cb8a7d14ea28b460b96a1149a5f2453949a790e65f3c33388a30c321a444e6895f0d9e26544e889bd002e00a4012801f14fa29d44d38a7e8d9f21ccbe7868b03c62114afb91970d9e1a0a4cac8732f9e199c45186190d2227344af868b132a078c95793a5108a1b3c082878b2bee1a0c3128afe932b265421d8229004a007c20b8a5e932b265443997cf0cce228c30c869113a2493c4de89cd12be11745609197154628b68988a2d03e5465e43997cf0d0210ec11485fb0bfa189492382590f16041457f499590e65f3c33388a30c321a444e7915b0d16172434186cf25262652367c8a3109211743678025003e4abc8cb88a72ade049a4cac43b0452009400f899514bf4bfc52f499590e65f3c33388a30c321a444e889bd28ae265452e5457887608a4012801f25ff075cac897d695ff2aec580947d0a92123457f5137868a515a31ed5bd2fd218f2451d137158e26ac4518ac28bd7159c33585eb0bde1a3c9eb92fe91432284bf8c9ab1565051e4ec88e9028d2bb631884dc94f32bb420b8a78a26f2b1c89b97d5afce2aaa89bd7d5226e2a1ab79c6812b5d44de449868b150a225c55d94cd2d8a2acc5378aa3158a44dc2b996f29357105c537463d88ba11842d2867f0a6517b633782170aea042c31e89ab0bd94f1e00b845f04e2078c4a6968b278d5fbe319845d08be02cc26c57ed900e2c32bf5c5310a665fa607b8782afcf104c53757e5886a53d2bf1c10b095a2912bf0c80714c55f7e18b844aa2331c7cad55075a2321a7c83a4dd183a23742ab7c5a701ee55babeec6812b715f6e2e1845f0c522c1ab77c43d2ddd5f660f1827704ad5f5e0938258a11b5c9c8205083a11a420c1bb908ca7df4fbca154a858cda19ec54248a391462acaaf8c25b2be15f5641c924711265332be9c81d2f6d5f4631485e0af9f08a4a2c57cda99a5b12bc1c619032a5e0abe5c6192f055f263ff97b78c525edabe3c65b0c154ace458896a91bf042c46f92b2a75f07349d747778ef61dda49ac427126a0b92b7ec9c912710cde17b8336abbf1bdcb7e5461ac82544a9f9c1d128c14b3e308872927e526860998ee28a8b003caef44b3891a119427284b3259e1512283c9a10a0d49460e883d729924944a73529983764a62be2c411183d5f0e2098c2eaf83104c69e57bf882634fabdec419184521a6167886905b15e7e1988454abe3075cbcf517b90660f5418b926922f657c2bddc0890e5216249348a1d143e45dc1f2979caf73198429857b783761792b82d7052445519e2179466af6b06ecbbd57b3903a5692323c1cd063d190e32185f50c8e50e2482c217120a4a9a92ec61f24b94ece0858571091a07349d99274a75f187c04493aea6c3479c9b057b183524cd2939c5910a69174633985d0a3eb1fdc8fa5239a47249ca546c035151959e61989678af5f02b413a45d18c2217422f6c239139a17b434757ad8c3609b29f5c6e70f821e0a094c24d019e4fac094553f8a424c9a8c7c7030e5a54fc8c757ab8c5248eabd4c7e7114d5e9e8a28d5f9abe32928f9c03f23e55c760c1971c930747f401f85cb130556360c1958c919f261c467808ea4334864ab457a58d8a20a2a42c72f290a023abd1c809163d260e4c181aeaf43127405a579f815a084a47fc1cd0c420f7c3948589011223fc93a579d8be249d2bcdc8c1005550be0eb88c122be084410685b5013606c4a17579981660b52933c1bb2b4944460e892669ea73d4c2569110af2f01cc0935781af023432a68c05529a15e569de866327495e4e13b827503ae4ab2bc8d34d0c155e3e42283c8af1b0cc40568174af170e841d185f4af135814691578790fa3ad2bc2c1a10b9d08ee139823a839f016c0e781f0af07201c9ab57819362257c9fc5733a4d610ec43986092e66) (ReplayFast.packedGroup 6 0x162c040845d08c21d9c7fe855115d21ea40a48a9101b6296429c865729e92ba655b8729002e41cc12e8ae921fa29641ee8aa09ffb1d9c7fe841315553f5655b8ac50102118422f85610f16225c56394e508be020423085610f16156c92792d9137a2adc56286c10d7221247ea44f58d821ae45628ac3146a5fc40b88ab7152a274c50489d1249e4b644de858b0102118422f8025003e048c27a85610b761e2c8f98897158e3f563a387290f7a3f5490997dd14b13f5656387290d961ae45608821100e4dac09b8fd4a3e72b0c51a8a9508be0204230801f004a048c2b0878b13a628242c58feda9ca2a1644b8ac682e31ae4562808108c2117c012801f02e2048c2b0914501922ae20b8cac5146a2b0c2c58171228d0326a918773019105c65428a932fe2005c0128a6f01fa1b1c35c87812cc605c2542c9d1249e26f44e7915b2fe210d454283151586020422e858d27b229bc7f68ac72fde186452c92932c7e2b045508625145a1a0457f8455154622249e34fed8102117431887451fd92a165618a35158a162c040845d08be4a745638631250e04145378a8523e653dc4ec80e111d22ae40a5858d28d54a1e5618a35158a02048a28ab919aa274c5049286a53b2b0c5628a350b16020422e940513b2274c4748a0914de4a1c082814901b6038455c858d27b24de429a52878102118422f8561228a1e2c9a58ab8a50b041454852718102118422f855b023a2a1c35c86c71586041422e97eb14de195c3408ac10c1e10649af8aa103a64dc45515189958e2b14040845f08c2156436086b92a462ae493895bb0e8e462455b5271957229bc00b8025146a03f42c180e11f194996040846108be4e142c98ac50ee62ae2909c5630c4202043b98ab90b1a1a0498d8ab69ffb2b0c336808108ba118422f855b16220414562877315722a4c298853501ee29bc32b868101b628d427a8ac10b1610ec8a394f7139e44248ad889729ea2b1c9498a58819302043c58a351586162c35c86cb0cda47cc4e98a0915261e6c22e80170052117c44287bb0f720c54884871f2426225c56394e5156e56ac06484d70c4a208456081c11ff9032604088970b1a032400b80250d0603f4312966314e9032655c8a35002e11842e186652f9e29bc064827124e1484e012913f15562a4c208830d052a2a828f9c693158544265598ac5062e28d27a5c45d22121184040845f0ab64dd455b84ad1e9605bc82e51e3818e05542a89796a34b1f4ca4143ad875a5d5a06ec03d01b937b601c8deca32f10eca8c512b84c25382875c03721d54466337935c94ab010452a5071805e55da4d3c60f134d07ce31081f2a08b076cbc7502b84ce5e3280fc6152f092b262e38ac895031b945404de585fe484a1b8c3712b1936ce3a993ea9a0b0554a6e4bd9829e59fa593c61525c1276e1be89da95771b848f9485d8fe6217227ac4611575035e06b84f490331a0440c4b11ab620202586d5b301012c269718080960b19dca27450fadda143a581c61d25392c0630f962c95e30744b184ae9864a589a573c61325092b9633595b695c718849dd4ad5845a585a564c6032bd51fc633887f0894f03dc2534abbac1e020254ac6171bc92a06020846c94f319bc9f74a658b025c7a531c1d72a2a4baa530c043282d297e43a93e894bb07b40474a5b8e9a02f44be8987238a236c172841301d12956372948d051d291e3178635114d2916340930c84a719943018252946f1ad4bd24a31850a004401280d122c528be5c0840f17b12866a848a1394261ea43d69070942740e43d2903693570c6c8f182a89147127424d43f1a0ba411481583f1203d212e3a883ef05bd17b6337959c89a349ac3049246834f10b408e949a81bf19d406f81a7046902064d580811565115e36386cb004a1ae42158265068a56e42008821066b0d1496482f281030204bea842f066a0cee133979e866b226c4518a6f067627ec4e6812b0cde5f544398081066a085c55d8457083228dc3809439108a074c564445793f627444de89cf234e2734095866f0c3221cc10b88492542115c2f693c50e0250e4326882d03a634b457292872fba201c57344578c3211745238a3b1066115cb8b88512232291222bc7ff100e5edc5a2433b913a2b0a0b8c41915410206bea808111365f32040d7d5085e21cc55d88a3066a29bc44e808102e2117452c8621039a226c5888d2d13f60cec1eb89d10ffe284c4de924f032a28b42f385fb0c4a1a044488b05160236cc584433ba92e2a8a0b8c457100e2b02040c89d066a29bcbea88a310922aec00b86cb00521ae4040882109a20704425913708ae5f840e697ed0ae627ec19d810b072a201c14a8b4515ce0cc441983d702e2341222bc84b002e00a40e084d10d96212435c882124ca0e5414a8a5508ae269c574929e90971344ae1884b1432106456a4a19934e4b2c56b484b94ca298c0e48a5a8b7f0a549ed4171810205c4220800c88af297c58641718102005c01481c12faa5994451884905920c9436586b910425cb4ae68a9481031e8c44e97d5066a08dc22e801708c21b1c22f8025010209c40b8862508ae599419282cd01f613642db94b72ec21a04b354457afaa189444e8335046e09c422e801708c21b1c22f802509ae16dca5b97610d02599419280fb2cd505c619a823704e2007c01281250f46))) (q (ReplayFast.packedGroup 6 0x3d347294007867a0de400381291ccd001e3518e2b000e0e6c74a828706f229041528289059d0de619f83791d36010472094f31d46223419e40078d4638ac19f8919128e466c0038e0f00be0a9a003c2a9054e1aac00380630682390474a828714811a8e19f83791d36010448f895b067a0a2406d86a315863a9455083971cce2c442e083e307c2213c0f48e9f001a0b341854ab7808a0fc2550ce670d460a2456185c70b8a2adc74a835d072a01142e08aa095870a2419e833f06f23a6c02086a3123e2adc74a89650b8a171c5618ac51ca60e5c119836107d2106c2248b091ccd2b16144833d067e0de474d80410d46247c4ad8ab71d2a036c2e08ac31ca608cc5628e67158e2c462248b099d2604a472094f3111a3a8a563c28907c60f8442481e92bca0032562c5c50ca2303c18886ef27a12b0e2e085c7008a0e240e34ab7854a197432d85c10b8e1804301833907360f1c2048ab71ca601140e082011ccd2b06022970e956f171c0ca82332bc230d2351c33f06f23a6c0208921119a236419e82a51c1e017c559808d1cce383c2558e9d1566010414485c1059e05cc0948b451c8211949d643799246271c49088cd067a17042e386a31c5600e455b8ac106f2383a560c5c50b82547c74f870315823a7448a849d0e5a1cbc3d88849109e3a84b198ea4922b19642e0865112292b062e084cb09064fec28f8ea5157321f4750437980be2acc1bc808b1ca607a40e04ab382622aca55bc33d0092014c7078e5300be07b41bc9071156704f47208e6702523a4a48ac91509051a8e49189c7124223342e0804f15663a743518e9f2a3e5cac707849d0066017c0478a5d03d22a4e5498e529567013c2e0953f0a423a7cb2284830e063a9424e884f0e5d1a8e2e092011d42013c38187b10e5a1cac24e884f27f63a9219fc6a30b822ada19ec2a50b82180430183c9067e0cf4493891b15662ade37286df1d363a84900953d1c552ace19e89271236180430182a507920cfc351c291005a00cc01e8e0f1ca62a8c733433d8c02180c15283c9067e3a641ce85c1067a251c48c8ab326160ab474f86a3052201040198e9b2a3e383a559c5c10002017c148848f1c1e1b9474f951f1d350cfe1b183672d5e3a5219ece99073a180430182a50792197432d85c50b8e0dcc20383611d2a0fac19e833f000e5dba520c0430b86171c0638a409557223474c4aa38b82171c550c20103812a4e2e085c7122d29662fb866486f300cc1bc81ed2b0e0a424f3c6810a6d1136b8e88c6825311340ae824b04ea1a7c34c826f0c5e279c4458a5902512a463f385ba94b3196491545538a063b4a094c15d111a04a44f388870aa622340ae824b0d3e156432c8a58950f140476a4a858c224a022a9c5ff0aa6199252cca5909e2048a537d74d2105296603880750d3a29623b5c76b06ea0dcc1bb8ff094b3222c3054a35806622bcac2808e91431c14ab046c1a43a0b9231ec6a505c917b6153919d13b90fee3a883fa8b3b1d4405e83fbaad2467417043f987f60fe227ac02f027e02321f8c18b038105c6114943a8193117c040846101921e6c2b0810509ea165c55b8591157217b456383f1158618642b1866d0d1e2764474859d146a05c4a5c8a6e82e3032404084f50b2e2adc2c88ab90bda2b1c1f88ac30c32158c336868f139e456c0b88ac113a226f42ce8a350c7a01f40448a5903ae5f6c4eb8aa3182e2a8231ec081019213d42ce846108be009400f81232d0517b645080c889eb2c4406443f1913203220b8c8072d950326040845d08c21b1c36086b9158a03240b88ab90b1e2c2433f853307e24b1444a8ab70e8e227456387290c7a1e0c8848307206d0fc604080c902e22ae42c7845d08c219fc299845f0ab245cc2e1801f02a253e4442866482e305c45638ac50ee61ae436384f70f0203240408017004a1b0453791890b36165451a80fd156e1d1c07087291f2105c644a80c982e22acc06486b90d8e2b14561808108c2117c1f88a87023a49142b0855b156e1e2c2b1859324ca546c55c878113a6282454843f182e22acc0648ac515860204230845f07e22adc2c284f51572164c938855b14de2aac08284210bd913d635c86c7158a2b0c064817115660fc455b85852a36274c50489cd02560204230845f09ee10343b98781155613d454285610f162a463dc87bb08be020423085610ee622342228f4a950b020408285511b125b1455144f581021174230845f0ab61564835910f0f16055c3dc84ad1ea10fc6040846109e905c60648ac3010211840b88a8707e213d62cc93752b6a041452c861b039a4d7c53743f195862adc562858502e22a1c064808108c2117c1f885930ab629bc08291190bda073420e833b14b10fc655b80c90d721b1c562808108c2117c3c083f10ab215840b0815f1432225cb4543f18f162b145618ab92bea274c50485850ee63fb20b8c0c90102118436386cb0052117c01286c10d72007c08e82612a2e10d42b0855b29360ae41b0859305ea548c93283f081932b14040846108be1ae40b884f5157216ec064855889eb5fc454284f52fe21b0435c8ac5146a2b0c2c58171156e2a544e889d314123f544248747152629bc55b8ac30cda10d400b801f15224cf418a8ae914b202d4b1f95a715412ba612e84549523041421a8ac3146a2adc54a89d911d2) (q (ReplayFast.packedGroup 6 0x11ac1b180071cfe0a040f68e0f1cce290415e82cb1c823a2474f839b2a92249c8dd89e511e90ab654d8e531d2a060c74b844108d60d8c19f8e8907360f844ab89592336251c478834129161aac00082ac867f2a6c0fa80071cfe180c2fb82bd057e383c1078a931d3e0cfc5bf4a9b8826196c32e84091d2a3a5c23580071cfe1804301829515463a641e2839919d527961f589e483eb07d4715846b000e39fc30085f7052a0af41658e971d3e2a6c729823315560e1c7528867109e3072555ce891d2e18043018e95078e0e6c6084a9b9d3e3a2474b80071cfe180430185f707160e1475288671d2a0f1c427839b19e107d64d58441089a3a4c715846b000e39fc32e865b0c0617dc707813d052a0a6c0fa83851d2a10244f6954f04222cd435183eb1d3127b62e085c7038107d67078e971c5611ac0038e7f0c0617dc729820f046607b40fa49e588a23a624d5c0071cfe11ac2268e931d2e112414a8cce88d7001c73f85c10b8e45c42e385c50cb61974235840906ba0e5c203842b07663a244d58e2b089a3a4c74b84491ca60dd41198c38935711347498e970892001c73f8d0f1d4227941658e9f0f661c0c4d549e5800e39fc026844d1d263a5c22485c10b8e383c41881c51ca607b41ba8bc2906317042e386030bee5ce2235c5c50b8e1804301835f1d2a11ac74c83eb1d2e0f141b283991ad911ae2e285c706be11ac4f28e971c563a540038e7f0c02180c1b283c710620af470749e59d2a001c73f86010c0627b474b83c706ca0afc54d446b8b8a171c1af8e9508d617142e3835f1d2a27947158e97089a3a4c22489ed000e39fc54d82bf1d120e6c6b78aa388a2399a54dce0f000e39fc6878ea11d3e0cfc5498ce305322e9c43e8ea4952717042ff85f709ba137c29093dc93db113474980071cfe343c75082cb1d3e1ecc74b8449057a3a24381839b135527962e285c706be3a540038e7f13ca383c15e8e891d2e0e6c1b28ac11ca608cc61a49e58b8a171c1af8e9508d620c603e80071cfe180c2fb8e97101e394c107823303da2dda407c5c10b8e45c2235c3651d2d11360038e7f0b8a171c4078e0f089a0c0c71582bb064a0c9c14a8e891d2e11ac1af8ac91d2a2b0c1b2839b15662d2a235c80f1c1e001c73f82bb1d12017c1648e9f089a0a541818e2b005e0c14750865d0cb617142e085c7080e1024559835d072e4c2c493892b12fe2334547808d1d3612744f5444d901e383c0038e7f08d649dc729803105760b247448e971d3e017c381844d1d3612b452e88c723360ab41cb839b23ae3a52226c05f000e39fc93b8e53006217044f59317093a0d8c1c38a5d089a3a52235c80f000e39fc2e085ff0c0217dc752846b05760b247448e971d3e219c36b884f10624f744f584df0a3e2ae2418ce9f0e06383c02f80071cfe17fc2fb8e9b09ba00d4256872f13ca27b48cd88cd055a023c1e7839b1b3a0e1474a446b9d2e203c7078e530062001c73f85c103da0aec1648e891d3e017c38186d7109e11ac74d89eb093a5212407c007058e39fa396c0492315170e0b08ba486f31c2c2e1433f8b8220c219ec80f10123422003ce97000e3a241b9872d1d26112419e833f123e246c4ad893d06f20c624fec6a31ccd170e2e285c30dce5102351c451199d0de674986a306f23902351c137058a383a1bcce93089201cc38882b9058a0e5c70783e1027a07a40f68a931c550cfe1b9833e867b1cb4749844906e63a7c36d828d123624f419e89fd1d410cf61bc833d1ccd0de62e0804100723a6c9008e2a867b001c7448a9b1c1e01b43968e9306e63a7c36d828d1246271c2ed892111b20a0c2e185c10b8e0cf402483790996462c900802b1d3a13dc71580b70282039219ec0071d122a6c707806d0e5a3a4c1b98e9f0db60a3449088d908920a0c14485c30b82171c74d833d1c560c2c00680a70402582c0158e530d4602dc8d4433d800e3a241418a410086058c5518e53155612742548e9d0a4e0cf2555c72d1d260dcc36d828d1242486c0038e89050617142e194a315763a8c752871728852a6e396828915351cb65628ac71d461cb42218aaa8e5b001c7448ac71d460b047078717050617142e185ff0c0217dc39687530da21b9c37786f11d3e3a944338e9b09ba213c2568ddc8e5b17fc1448ccf0622001c7448ac71d460b0470787d105863a7c0198373115e248c2ed892124363a842e085f710fa3a94588872d2a5a13dcb228e9b09ba12b46ed4b118b821ec43b98e9d151a3a6c29096448f8f1f1c584c7530f412b1e3c580071d1219642ff82c105863a7c37f872d0f461eac3d28e9d1d422c242b08ac69613196c3008e6702522242563ce670bfe17dc34f81730b6e16e428f84dc8e5b0dcc7078033091e248c4e386db0512170430185f70e561cb4427849d095e12b47528e9d1d361f9c9fd941d1e9a013c28f8e53041e0c440f68bac958b114c7334ac39d32110c30086031d2a0f141f583991b5520c624e84ad095e3a6c4188e9c9543016c09b808c8d4713dc27f85031d3a3a840b7869f0fb616ea1bcc0490b824fec9b684871d4a13dc378884f1d421ecca96872a867b19642ff869f0b665a0c2dd408b80965c3a003c373067a170419f8921119a001c37286df0dc61b6c74d8ea11d4a3a7c900951f1c56383c01c805f15660234045849d03da) (ReplayFast.packedGroup 6 0x416c19e905d0dbe225c1f4887d10fe227444d90610dd20a24146904908aa246449082cd06620b0c4a3921b119a3c2c80d803300be119c41194670da60e241bd46d39e1641247f0820914ba07b45d68b9f175e2eac235c8332e2d119e3f587f7242e410207dc42f067a417407d810190fa418207dc42f067a417436f844107d20a2414684551232247c4908923064a0cc48e289652436176c07d8f6b08ce11ac7f040fb9ce20fa408084f713da417c38490252ee249e4b928ad5018203ecb048fa088cf10bc22a8331064a0dec1c48cc886f710bc19e905d1ce2225c4398401252e0bc4a78964b1ed617242ee89e120ad0a261448e2a867b10bcb0a842f1ce2225c439889b0f0e13dc752900906f61d640fc82f10f0648fc9b48f6b0d02148c29486d320b6418401c833d20b2415c24784a929190dee2178ea52012226c3c384f7204a3a8c3a98db308ce1e0c82d86b30de21e8482b837b2036295414784a9123241644f785511f410dee217905b112e21cc769976720c24124427837b19d13b4e96d806d14aa12b47854ea3913a225c7514ea59136227444b86f30f061d4c751d6c509a23222750c43320893a7e10681d52bc13a763d28f709d37413c0f68f109d33076cb824e978cfe5baa74ac86f0fe62242427d04920b6213c8304e93904a5cb2744c11f229539fe2009477080d399e733900706fa3f7a733c37306ea3f5a732ce6506fe0ddc8034e65a0aa0dcc80a49698cc208ac4b4853886cf403482683672085394e824836520813906846972707da408a715d04906e64022711c7db0f0124ae13380a1041122e60ec9452916f0d343fe48b58d02189c91d437184ba075cb899306832f20cca4b83d725a2065c476805b116a22e445b892b06e2461c1d74b27a2b62c9a4f3c6812835129e3be956f01ee169c253830f13d61d8c4f34e1d801e0cc414d88689c1f15fc98e4ddda9de08226edc9d1137a273c8ad861718ca12b44284dab9b564f7a0a3c14728a936ae10481d704e9353e2e588809a030654b014af1a49e2bc467fc19503e531de39485890f7930663d387af20710bce0e183f1071d0bc6179944905e208b43324b11905a17bc9a44171887605c24f6c7a52af9272e36e803b08d124563d289ca89eb034409343fb87f604ec0a18eee87f73c1409c8f9c87c340d4787813d1edd03962a885b4806f182c6d58d4f02ba182c0ac83e1006e014c10889ec806f17040b08159006e27ac16484de806f0574328815302c2196429b9535000e13dc09780e5058600dc05e8e771cc62c4427040e582ba0564706803702ba19440a981610cb214dca9a8007017a13dc09783fb09ea245424e8e6500be05740b0812f01ca39d227ac0372a6a001c05e84f7002a0de4732805f1cea39dc25780e581ca5aac27a43fb89ee00dc05e80e511a24714aad8e7a87c3353c0ae860b02c2054c0ac8cff002a30647068e750a0239e4a9a83e1000e0b0c1bc80bd1cca0fec73d4c198c16353c0ae815302c2056467f8053005a04bc60c88d501d608cc7264c19983205740a9816102b233fc01685c1025e46844658e0d18ee120435a8327245131de2e093dd09be0b0c7328c771cc533fe2e095e912293066097815902ba05840a98c1898ef017c0469125093a1b4c2404c19800e17049ee84630ca21a846ed83111a0233fc60c8c770c1e1a444e782332655376e05e85c123165b0c1f08015005a1274161837901ca235446888cb238a3994aad8e2300be02326a7c15d02c2182c73a860b1b56054c0b086590ca214cc0ac84d902ba383473984ab09fe353a6d5c15302ba38a25fdc15317f53676375916f0c161d1c31384869b131a049524d6f8c4e182a6acc8d3144a4cfa67bccf71ab216146a74cf78af216045a14cf1adba3452671c63109b13076b948c1796720c72608c43504c2588a607c81f24812e9644e8d6896ff1614b2d819896e71dacb388a6e96c7003c9cf4b4b913a34aa588d38b01c92b2615983c8958f06a40cf8be6958b25b43c04ac19582104c4398d1308322b06be28ac0958718644048b6328292b064398c2295730694635498583c610cc4c24ab384462dca555ce1d1101202e1ee81a510163fea551c6eb0dd248ea401c26710052a6e03994ba95270a64185830d0efe03f22a9c5c72eb50d061a085531db12a1e36f91a30ee927f6125815f04e927963008603078926ae2e285c1104125762e285c12ae5252e1f4917e924f1bac4a548f79cbe3b842e58ed491eb1b743d4874b0a061dd2478c87d1dbd22eeb5e95488d5723644a191e88d471c5c168446b8466106a233c75326d111364f788d0806f00e401b8e4e87c317042ff85f723165b0c02484de868313fc543433f87664cc2156c7c52a450a2e371829083eb0a2c23382e4800f001c73f846b052a001c73f846b03ea0e1474a82ad07d63a642268e931d2e11244fe42ad800e39fc23581f507163a9474b865b0cba0e142048e950b82180430185f719ee201c67e8867057e49b4744839b19d507d64d58e53000e39fc23582ad070e3a9474b844103ea001c73f85c110fa3a84184833f03d20034733433f83ea001c73f887d1d420c242e092011d36172c19f803f08d60d8c0d788f71176261c4ae91fd07ce13dc427964d0faa3a7a19fc65d0cb617042098e670d46101c67b42ad9ca63a541568e9703ea)))) (q (q (ReplayFast.packedGroup 6 0x34763b98d1ca3531de4a834783a3d61e0a752cea50d4112ce30885650965468e05693d4a10f421c1c7519d832a283a8cad7af25dd46260db829f0719461e32886590a7145c632e8258a29703240155137a5ee269a891c051062544660518868a1fb076404a8210a11b0a549649087a56e0e32841c58f24fd41ce9a187be8a87079451288d30a85289e3cd8a26931718444c550718efe552a830c25f25d1415e35987392c8d4116246856525d941060db9778a04b19fc2c792fc8fa31f44812502b83c64a2a52ec11d14b93fee63383c51ff60b62812c4d11fe2057413b50238586406e422843d2b513fc6923843b0c124ab2205c43b0452102a384d13f2a861c227a5c5150a4a1992694c5c91a51270e0e889c29da713049b04e998d7e3a62752c65704a13a8e0d4948e9d331b143d04da58e661e826bac3272e6d1db608e876c9acb1c5c1e44d398d064dda694c1a9109d34762bf87ba99af17dc54049958876265266ac26324d617f492a4cc795ee41b2662c417191b08646a34bb989de1d9210ccc2d113608624f2c841078908667698d3904323a646aa8bb91a3a2d1466a89cf234e26742c080e124b219e444b8cd7198a331c3b986190c76142c64688810c960a544f24cd7977234e474c8d551a3a2d142c080e11af20654439842f112e34a466b8d618b7e5d2a694cd392542086268ecd3906760862684c0b310d1341ea6a830c99db07641084bb9913a35825d5c0c925d524ae0db892a86e356b41b84a658f6641a210cc89d04311b0e36186c90f41086610c8c2c8f0f0384532421997721e1c10c8ea51ac11e1e5dc88970f0d27963ff96bb14151e1e44d8ff113ca086474c8787085a08a44398171287a3d2a3c3c78719d9086674c8ff113ca3b4c8db8261085a473410c834512824bc49648295108220841c686b91d4527964f28bb88cbf197c330840493cb358474c86831fe2225c20c89e5175636946ba9605292d2eae7f88e990d0635844f28873085e225c8d989d1137a34a46b28c8925a21c7cba547879aaa1104684800d0f0e341c1eb905093cb106474c8d1d085e225c919946717560b9c17489e5066a1ae4b4949e588560d144f2923311362114b62946725162b543af8a25066a508cb0d838d1ffb012c6484ffb868e52a27f8cc2d1a73104c69c4fed820a40aa7c8c43108a93a6644e84f71ac2099461649778c3225da6b1d44b2b3535763378a9c9aa3195432f8532993f04f48174265882630b41328d38982b075c48e979a930b03e4b144457982a5a82132c2651f210cb637686f710cd09966aa898524b2327c6ae8d5108565dcc0ed8ed3068a0994a2392232552279420083c51d32146c4208267226e115c0ca82010d16359430c914f01b6335c17486d105421dfc1c783130dd21bd419684dd292935766a881db0856470c7694d519fda225c69481d30cde10bc7f8887306762d1444d8d65106627ec42b89cf020a042c4838d631aba451466b8d512e965c5c2df81952a8221f4099933c867710bc19d4ff19aca2b0c68e4feda4b2327a5f0c6d10efe5aca55ec0f917c126166168f91130a34e2545c9cf2cdd261655e8a8b1da60d144c24a8b957a10ac5dc868b1aaa46cc4e6812b1da60d1413283c113ca5dcc7f68ff1151621cc422946715aa4a2c9b88295064a2894330838d2cc203e4029970d1ce209c27f8d365020a10ac1a289e507821004132889b2d8a519c56a928b0ebe4c1419a8295064a077c8a2838d0382011489c4fed88565dcc1a283c10802470c1a280c919ae0ba41738a25053e0e3c15992349fab067492d4ed38832347255ecd551da62af47ea4fe1907222427eacf91185903be07792cc9f23105c6a34abd957a34e27a8c19524b92af66948c2d157a10b4114889710e65dc40b8943d1e963d4422984d1146246527a8c441001a11526bbc83307ae35da55fc52106252af65dc91b313a2493c4de89cd12a2074430d889b1ea24d7c0828d63157a2afc44b8d6510660f5cb9e94c91aa206740cb9145021a35727a8c42f236627444de889710e6331c968871f2e9632327a5c325052a5d2c9ed8ab7059d069e13081a69da730b45dc8ea59a5246cc4e8924f2f5a3472751c219085648cc173912308560d144f29447244608a40f184050a36459c95d86ef2cc539c644b842f2d8a226c919937124461d7c173866104564c14a5483352846394e9ba913892ef566c4bb97de9c570c4c185896d2cad35ee21892ea841718bc12f81d704152a0633f92a494f759645404a7794f629dc20b8aea94f710342098a7a958f5b846bd4ab9958e2ae45be4d7b9af6104c61c4db38af2546a4bdc61b12f5340e4198d0297b7099c9f64bd780be1c0ca434baf8ca6195c06c455988be11842ac8080877f0d2c1df4a858e621b42338c67115092eb65ed8bd69757005401381c128c52e7e10b81cd24724df21aac6cd108200ac1aa87fc8ee31afc4238770973b006c00781c694c35dccba78a5d81024baa427d6d51a39208e0218a61210d1c2606a82508da720f41e44467a366539c5ef437b840201140df433d89ca1fc2144c315028604dcb5b41018d664e0a07dc42f067a4174080842f01f64024144904908aa0c9415d82c724ee406c7858fe1041207b45ce9467070e2e7c1cd9040851310bc07d9009112e0d8cb218e5281f710bcb0a842f01f6) (q (ReplayFast.packedGroup 6 0x313a70ec0a31c39208e0eb8823272a0822661c081024e01cc92b4c0b9986105c60552a38cae4a8a92bd7732e760f226bdc2611af52986218892b14c137663078dd895d71e2c92b945088170a1c142840b15d55286142818522c9525606493e2a91f0324925530d908a10f498691dd1829513e6368065181508ee11b823a9bbb076c219825d123a3772994d71716bd481e0ca87ff240e086292fc11d0eda181c12b51bb8c4a46ea581c589011226f496c924f16052dfe5bf81ed24be5c5a581c1ef1605192e41993288a0f26dc3258506a86350c45bb83cd16f150c61e983d918694ece2e48417034250c2959c0892d61190e246861d0d12074c41986431351213624685710d0e18840e6810b27664acc4d4884d0c8501be0379172a1db19cca274783890e1e0a860d0c121de1ecc876517580d601bc8ba53a1a7424feaa46c89926ad4aae20b8c229be319f4bbb4cc1a36a131424d4c099982105c6044d938c3a4aaa5f5cd8b079e36d25e5cd9317d52f1e5e58bc69b2737c41ee8d92a70318bc9ea531d8cba2d82818d0311ed604f47854f9f9e123da40988f9e993f3c2464f8f68a5e74e04a4d4649ab424c72286c6490c764bcc286548ba83e1e82a43c86105a9521650387bea907105c618547f87be1ca404485892f3951f67829033095a40daa3dc065082e2ff2a27c6771aa94ee609f8f58a76f105c6194e07882e309a702c1cd0c364d7a57dc7530aa24eda273c2ff09cd079e0f3894c95072bec5414dfd829e54726fbcdf71bfa38142b28e069beb2fa41eb8db89a530b44167870b2d3d213e4278d29034a2dd2447c88f289d37ce6f98df495f7105c57d51d783ba4ee2230c45f08c2475a2a5c54b01ad51ae0a8946aa8ef1fccb0f546b80e6092cb39545d999e0ca49ab54498f9651226dec74b1b79515e38a8206a8a7058ca40421b81960bf410d544f8cca0fe406a913ea89712742dd54498e164e42a21cb412883105c58e5357a6ae30c28f2c7a923c94536035914ca877195cbdc51f78caa47da9d3c655274d50c655c8bc2a7fb195c9fe542f83ae0962a0ecd49082e30ba151c6f900aa0ca4151541789d254da4fbc9f713d950560398bfaa80b02f44c04d6f8b8235ba9ffc75f276d081e10381ff0c1538067008c30a7f74d3412c424f81a2093c09653ef85a21c5cb234aa1895a2a82075ca25078d039e9c28bfc8007039c00180ea811b00bc04653ed8a960fe4b8153eba38a5c2a8f2d1e52ad116d624e85b487071b7c1c14485893a12124f9d4a12ab1048e097812285e31d4c17d89f310e60bc29f4c74d23a14f163af93c4a7af4f1c9c59530a78f00e48ff53c585f25172000c00105554eee26491c6a75f01cc27a539f8f4a555a4f7c9ef12320a3a4c0c03b130211a23c7d55b2dfa1e3a9c9c0b90262038a2d9c49d0b654e462a8916ca3b3466c8ec441f984a308c20f8c209c03309418b8b1c9bf31d84b814df59bea37e42bd8e00a70b2c740858c2a85271d643b1829305e94e0e2238664a4071d8c90151d3a3a6556a978c0890c3e4b6492792f0a6f706fc668965e8f0714d429986610f054de613091b6894b164c27484a525494dde0c594e8a6df5c4412b4fed81b63fb2507c0db08c6283a110d7bb0be608829b6c95527254da620b8d30a5d7459c9755367886a5dfa88cc00f052e4462978d37b24b923ee47d925c908321041a992f0a6bb04dc25b5357882e352a1b8c4312ee60dc29a5c6292b725c429a4c4171a294d0e0708b4ea657105c6a6532987a24e42564c417176d211e4238ac8a63b2894b1550578532415a98dc7ff100e178c662529b85320c4a8cac629232a4a6a98bc4131ad9023e019808f2b0a272a986c1b1068e4cca6dec705055636f43c6530ba8620c4a97fc3292bf1483692191c692ef0f544bb4ffba3ba078c7fd82d926464832903c681240d4bde4ca926b09a207843cd84f4979f2b0c5c94bcd979a11945e752ed8cea19e46aa508d868a42328afd15f1af92ea65d4959ea5d7323c2034a6384b6298a482c56b120915662ac94b2a5d3206ca8852e3882a5b824f6c6d513d946960b091a4a41315ac90452e18866280a205c8730815272e01984e0916f140c4e5487590ea22da4d5c6ef13552576374895ca59b0e1cb21501f8cea407a635c21918d54b2e027953e8f271e5c3c9879b01021b42948c1612521468e8d1942e83df18740f74a2d881a5a6a287c621145902a64a080a886430c8428752bd88725cba95bc3212dd92c0e2c48b029903188464049158dfe2452959c571275d43fe1ea90fe962f095c48e812693432c5cafd813713414a7e15983c0a53b21d45945287903e2552940c2292e6529160de8a44a4ef06cca385271868a4bc2936c79505d22ee292dc54f0c15339e272925a961b471467345d394be174c3054a85887621cc114975d161a5dc40b882e705d20d2c1a694a92eba0b5c39c8a84a4cb49f492350fb864e43ea91fc635103a06ecbda97d304124ffc91f525b8aca4dba92ac40128f6101a477c8ef22794916223875aa473189c40e81bb24725f4a91fd50d10cd48e6bda950ea45701d42ab84f4a45320ec916916726cd47ae2b391eb28fd485e952887722ce48b49944a518ae6294434952138b8225b48f651f38e66219a8f5d3d70d2547a68b69770a3af156c04051c382c60c4a8ddc4750bc9) (ReplayFast.packedGroup 6 0x47ac2a4963f1bc115262e088450a6a401423c91df0ba62e12287c0ef01f6105c1d28ac92366273c8ad819f198a4f4c6a643a5843a4abc08e808315824e9421e81e3112635948f4426181de2b2210ec0fb01de069e20b932081f7020c9a480ef912e155407780fb0c3609848d987d113a249ac92781cb04da1c9469740fb810603bc21a889711361554130949115821a2c8d989cd13a2257c4de924f043a08a4268926b034e526c07d975d287a1e2c2fe81cb0c060204082912b074a18dc3b88ad925a20f5c28784771be616c42a48b011b312b666b891eb1ae51dc66d191eb1b410e9610c81c3134e06845298fd9073a2e3210ec08301de10d444b855504c20874608811d0cae095c2fe91b3139e456c4e88b13252608648889316843b2b64077808304c2226c2aa88970c361dc41d28da91b0a367c5e2821d10da39b466943a58ee215cc130843529220d648d989d1249e273c8ad889715821a2c98b8add0b622c4c949949703e60f5c10c87ff032a40fc824862524820e9432b943d20312c4e2098d8695bb4164821839920992b66041889b0aaa46cc4e8924f139e456c0778435112e098492f808115ba36a46968ad92526525c0f9920722552b76041855501de098421a925f29220d643b8857315ba168c82c9043209a0e6498b4adda36627444de931715ba5aa4a6c4add84c210d492f8081112e2b748958331014633a40078afd852e21a2077c083113610d444b826115821a2c42293bd25f65e549bc95172e9e1e2c077810508321dc48f584131afd15268f58549091a365a3b8c4131b011d6e1e88d0a8c6f1a043ad948b297903d607a857f17f103d65fa857317e503beba7808103c6319c6bd95170232198432e937904c2524407780f523be182c31b847b0a725c343a9877129d52be630d91b3149727449278a4a952f10649a44a85882e58fc6f34a5781064d22525c26d1a4d1f468d989d1249e186c136840f2c7e36c22aac08308322ec2129c4172205020e54b80830d165dc4129855504ee4bda2aac68b01062a5c12987d1149621cc8158229087650f4542425394962a5cbb882e702e20d344398083205608a421d943d07d2105c2058a572366274c504868b16b609dc4ca84d124d601c427a922b0aaa229c3c585fd0396180c2a882531a4e2d9c589881d0d0233742f281b515fa2be48848d1c99bb11749a6847f28652d9e8d989d1249e273c8ad861b082e068480f8a5303e2118c03e8ce328e62bdc1ce901c96b72a5c525977105d205c41a68873010640ac114843b287a0fa420b840b14ae1a2c4538b5b052a0c9c6ba82cf002e02040b7815727252d762f2846325612d6e439822908765dc434588a71072491c935949b0bfa180c08e916d0e1644dc589881d10cd2c4e3458d3909ee0992253d56f08de129a582d1c726152a5e0418417183529fe07b94b294af020c5644a4b81065d42524d08d285208624f2c0c903690d261a489e48107226c0414a3985360e522f8c435064a52e2041c0830be22ef411493711a5a074430d8873086a250444b91b313a2493c51c83252e964e54a66807d162607c40ca8a3a947310d411493711a5a225c9798453299a35aa2f8d7c10107225c04185f1025e10d451c894104525dc4439817120564e5417482e72e960d340649445274228eebb882e902e20d34a228295072a16fc40f952724c928e621a85f10106225c51c8325082628ec69f94cd1a4928ee14a858b228e273c8ad884503c65dcc1e291dd068e0d2442380c929ba34fa51cc5f1112e020c2c5914708260a544e889bd025e10d451c80c914ae2efc5d98bb50c3220cc114977110e605c49ca82e905ce5d2c1a694b4947321149388858810717c42098b9b147235744e7915b086a4a4c6628a3b01064bcc2298a48810735744e7915b2526274492789bd133a162c0978a9719d623b4a63949725a2020c679880510021c844808c13160a33d2524d4cd199528eea338ccc9473225c66e45f194fe50c48d989d1249e4b644de89cf22b6186c21a9401064a0a5420994e11492533451c8a3b16b25dc44398171272a0ba4ba5834d00fa1c7ca228b5b0b0a17c425b81f10bde0654b038850949310d444b8295149629245ae8b6703a25dc44398171272a0ba4ba5834d00fa51140f88195072a16fc374952725b9538621a8897052a0c9442281e320565dcc1e291dd108e2d9c52183470692537694994d5198a207c5e981bd036a52848b280c706155356368924ba496244c3af8753061953368d9861b1066525ca64c7ff273d52e622992f294ff10d453f8b329aef07446bb54b78ffe5aeaa5ad4450e3e21443ff8395274301149d05431886a29fc58c52f389a24bccbb85401886a29fa9cfc9d1137a0f5ca0092d09beb0f74b524bd197a237d2427c5c9109d4e4e23094b494c309845304df7882e578a5e3c41728612f065e08bc69be737cc6fb5381805e4e4a701c6d5273d093e038824e83cb0794701526d90ee49b2991c25f2701302610c8c08832f065c0f952298c0248a26b2c83b1ac93056a488c149d3f025c99149698cae25a270dce1b1d3d129e19784a6a48b154c92251eb8cd647aa1aac6cb06a94f8e43a93e310cd52ce838831297f3159c5fc5395885a0a5419288692d0a0784956536f8b7a068480f89bb094607c292bc1d726de4c1a627cdb9082e))) (q (ReplayFast.packedGroup 6 0xdc40eb841301de1a2c20b840b088e25e4ac889952ee20344040812104610206077837101061a2c2239591132a5dc406881d712f2104c20b840b0102155631489d7208253b21b8c0ef0aaa03bc223868b010656444ca81d710e6104c20b840b04521f444bc83710f36491c2fd8605270e1a0ca2c863686e303bc20b8d4701de111c34580832b222654bb884f500d20dc49d781d70fa24bfc8cb85fb2f06083a1b8c72506e11f46077868b0e4a229a3c1c1b714711c9644984470e4a04bc04181d701de1a2c3c18839132a491c6b7922b2ee11e0e3928447010604bc077868b132a104c20b840b0f0603bc2aa47839072491c0eb95c912f205c4bb89197069a1e0ca6f9433036e0a7c3c3c81b07291e0e31a916d09ea1c2c034886707124f7a3adc0fb09324b4a392c68b010603bc209872526d2075c33784171072224cac88995248e35bc5b681050f16155c2458a5116d51c96041863503ae104c077868b082e4da4ae48839112610ecac8899510e6102c9238725168a3a8c5a7897902e25dc48cb80a905d245840db838929be3694433472581de105c6ec868b0106104c9b4863503ae19bcae488392b222654205924716d251cc082878b23be1a4420c860b139a2d3c2e385c512be20ac5b5943329be1b36196881b036e0e522f8c437128113e60d493f6846318a406485f0828f19bc34889d1137a273c8d386852f96201c1198231110221440a384f91bb62452325c0ef152d18de090811f0be341040154555882e351c7518d14888f105c0778c1a886306ec40e97d32f6a4cb21b8c0ef26550d5614392c2834f341c18940ef9136104c077808324b20d541b881a7086208642238a3f15e62b842c5875a888f09740eb97e50cae225c21a934b04ad10c60d4864b26a634b42c58b58834f104c041889724b209740eb843115964a640d3443186e2104c041825d03ae10d412b97e50cae225c0779259086235b46c296f5106627444de934b22be4b3c10c443186e20d54209808304ba075c21a8257020a5f941128657112e03bc92c9299043210c422392570c6620cc22a83150cde4c6c28796f52f9627640ca823311d24f04104450fa6522d92223c6cb06c25c1cbe544318106097421a8455082603bc92c832519d50dc62098083086a225c92c8cfd04ba58521aac413010609740eb843504ae225c92c866f023a0204218844710660dc41aa864b07a208645318af315de15cc6504355a4b22b2c12e81d704ae0474040925906aa298c6c08d85043215cc99b8807032a5c5c96b8d7c888f020c12e81d7086a095c08e80810826225c92c8af51bae374c1aa8a630ae6361c10c8dd52f6110c6041825d03ae10d412b811d0102104c44b80ef24b234b46d88ae11b5e0d5453185731ada08640d49352881f103cb8c437184ba075c94c81a706ab09740eb82571256297213fc4191b0908763d290de834f0a1c35d82810d9a20841c740ef810603bc20c92592e32344a077c1a7010609740eb843104ae489c33193a5123a4b84423889b01de330c2a888a52ee64a341b8934b020a19747c888c1261a0c5419286b90f0e208c3c18a98834f020c970825d244e198c9d2843103ae211c44d80ef2ee64a341b88257269608644528ea100e62114330891d292249640d3835f23562dbc10e86cb06aa06a46ee915d29d2014c8ad970d139e33dca2a421da4b25c645a641a781064b8412e92270cc64e9421881d7108e226c077977324b24c342098a4281df09740eb843104ae489c92c8a61088e53aa041c417010608742aa91b301de186c52540ef8d1603bc0418277236e069c10eca5701071064287855501062b0410e91b304fe34444e8924f086a26f4114943d0be235da287c083112e348a13fc21d0452020c44b8ac10aaa03bc0f1889b2d8a2114957878b020a406cbb893050a1e348c4ec88e9139e456c949821901f658ac13f8d9f29ae366a13fc9d31412346413f8d168a1f274c50489cf22b62d545ab9293043203ecb158b5316a209fe3948e0e843b106444d85550106225c077850f0c6e1c943e89317043a07442c591b313a2493c4de89cf133a27344a8866f162620cca6992d1226207cc1eb8805100209fc390819d082621f41198acd174635fa3e8c8972366274492787d1032a4c5c0f98b128fa3225c10e821929624c5c2098d8729a635f23b8c5fb107e2522392c4131b0918de0418ac10aaa225c07793a50c6e1c9419293a90ee21f444778657044e33448c88f1d227e534418548ef864a1f4411291ab11dd1f465608325086a078c4228c67274a096480d80732a861f44542835f0042004c014913b15261b42542c6c52c82575c1879513023e013407e48ef8cae0894223920b28c20d7a3b8c0830aaa225c31b8725064a4ea434087712322062cb3881bf0bbe1adc35f94d1008a1d1c16c47718106155444b863701061a0456093a52752491421a81e3108a319c07787d10f4203ec112822723561dc23e8c6bf0f3e23bc1af47718d02179c22e847b2c691c962098cde8c6f087410c45d381924baa2a4c2990da1143e2098b4c874b0b9c73f42618b0e4bc210ed1b3139e456c9498b1281f717046c440ef843a03ec077841715f2098210ec0fb01de020c56081e3087a21149d28c67043a46dc957815f023a05441d28ac90a1e0204082878b0d16105c4538a850f86) (q (ReplayFast.packedGroup 6 0x274492792d9139e241c30c868109ee19bc20b89130f160cec0a3826b1b7655040f88319005e46bc9d6433b9092177c8a296da81df21640f5823d082627ec4e889bd001a03bc19d8b6516b22404b548b5e867707344fd89d1249e4b644e789070c32212400686810cde0e7c19d8331299a34b4135954103e2036c03e8ceb1cd20a54ad3877f2d0e0b3a1cfc9fb139a04ac9b28105039a274492789cf120e186400694b10b460654aa081f101b601f41988178867736b419894cc81df07ac42c808108261a2c07782712cc20c9459940efa58210740e6823d13f627449278619001a03bc0cd8d3281df4b041cb89fb139a04ac9b281cd13a2493c96c89cf120e186427b8417067655040f8802f01dd0cee00686810cde09ac69e41eb847a020420989fb13a226f40068cb9172a2cc40f58cb112025aa465b41eb810258fc654800d08660cec040963f195232e44fd89d1249e4b6430c8849001a1a043378cb703321ca42c281eb04d607c4198807d191603dc73495f92b4e1dfc159874683371894a58846f0bbe168c0ca819a86771894a58846f0bbe168c1c492a9292509ae2c28729033218645bf423d912e5efa0cdc1f1071201f498f4147883235f206fc295064a02a645c8d08801b0864751889b0152037c0a38d210432003410b83a701520cec44b88250c1e19bc34889d1137a08f4bc48d23199234645008195033634440e9882326be26bc68b419b81922a7c21796c5108a297ca38879f286641c48ee829929c632420a3c2190c1e19bc006833b01521a4406f89cd12be04ac2178873112e346c2ba944d0216193458881471a45037e31b80a991360cec11e92a1112e21cc21780a9043235acbe5880319b502a63928217067608f4950889710e610bc4bc800d0432183c040868b0b160e9ca2a89d1137a09ac0e9935f0192322406f80a90bea0414bd38d5a81bf003410c860f03a64d7c08381090b1651544e6812b042e50e44e7890701be27444de85bd0d0a0e7cbe5880726c620cc411819b08b221444dd8ab5115a1c8422d439f8432183c0e9935f01021a2c0068c89042e51442c5945513a628244e883a70b7a1a146a98d5b1abe0c94ba5839f0e3e16fc3c581950f7221f4500426b867608f49508219112e21cc217808104d634bcbe58803832a3582135c89704d51c960408ca30432020419d8897047a4a8440188c911ba1c922fad7cb100e4d8c419819508c617d442848dd994a5f2c0ca93548e4b183c337869113a226f40408c932f96201c9b18833032a118c39248c98432183c3378081112e1a444e889bd193a3294411c833259d17d638f9498874f162c307866f0d22273c4ce80e10ee618ec411439f89d2041496c96a30ac25a3c24585f5074e0e7c84e90a10f5a4d72411c60f0cde1a444e791a701c21dcc5728d4f14150cee209833b1a25192ebe388908677226c44b82190c1e19bc348833b13a226f44e6812b047a208c32584131a7e34f469297cb1066065496793551a65208e44b823d1046104c452c3251999208e10c81db08263334219834925c220046668d3f101b59dcbe54801ac9620848c696128c9733349e78cca89f70e54514830c847b08f4325800d0d160204097827109f61526217961489f70864307800d17da2e6c1b8c9d1249e273c48389cd0256085c0d081cd26ca5d8c9be423d912e08f219dc08108263262006c4190676003459d433b86763a8c10c433b912e0864006833b10020dc2223c0f301da3564af94371801a225c10c96d306775e2450040efa75a03bc468400d9136003211ec4470432020440389a7171d003619d821917da27444de8371112e003411e84fb10662d1c96797cb168606549aa8b3289f70dc4006821910462cf219dc897001a2d2211ec23d17da273c4e8915b249e2d2419d93bf16310cee9498b1a847b1a2c04082710c1e19bc11e915b151508f61a2842b24465d94843400d912e0dc410c860f06762fb44e6812b001a08c6133821704790446040826a801b0dc444b88a504320cec5f689cd0256085c0888231261220cc20e979f10e608645f689d1137a183c20b8807001908c610c8bed139e456c9498bb282230dc444b88a504320cec5f689d1249e273c8ad8907139a04ac10b83630c1e16f434284fb03a64c249af8bbf0342269c9be901f14a607c40e7803b01721b841cf85492e12231c46488dd12fe0444118846889f72fb44e7915b120e273409582170b7a19bc342841717aa07344d3937d26ca407c529887900760f8c4b7895909f622cc9d64805868a201219dc33b114a0864406860f0cde105c70e88ef106610bc439979f100e1a444e889bd001b214438f974b001923be10c8081082e2e642178873134e5e7c1df87ff038229341ca480d810232d44068b92847b2f6cbcf8195083a453c7f6823c914b0864411c60f0cde0d145f689cf22b6201684380c92845200e0408c9686e3226c1b847d18832344a392c8510e3e582a1b8c4130c960dc444b8b3f04321c9413382170fa25f2c400c19517b51f466d88cfd28a20cacae0472584ce08645f689d1100659841958cfb19fa33ccbe585850e0f1c1c9b5464b912e104c10c8bed139e456c5da92931a7d18de0408c948a9307349b7444781023292205c41919510dc60408c98846321e466940ef92ce109a041c77724da1522040c64b0106) (ReplayFast.packedGroup 6 0x10ae07e81a70de20ff2088c89b0221103e4a08299052e4b34a3b94190a860f120f3c0f705fa49e49054111811a044400680810d1610bc439889712820c9422a827103ce2d8c9bd8051008a005c025886905b20b3c1858313108a5b141599305021a5a720f3c00d011a04443458081085e0c9422a8271112e079ca0f840f0856591ca10885d016221a416780772cd910aeb27941f2d2a250443985c1108a5b148ee87a1088e043418991392986028c34084a4881f593ca0f9695128221cc14b961f28ee4b3474a84010cbe10143d082e704564fd4a54919926ea461420c845a83cf003404681110d160204217832508aa09c444b887303ce1dac207842b282617ec42184310bca1bacb23442b8d160204138888908b60b3c69491c2881f21cc42291dd14be10ac16c815702de028c230840f2d9e0cea215d6c512821c2c21586b90dce111c189442ba9aa29f43a341e7801a0234088868b010210bc192845504e2225c14c8297085610c4a0981e7083210bca09868b01020c9422a82711282225c439800d0b82116cb3c82d702ae05bc04b846111a60cec202818f06ae4bac38a845288b7170496d807900ee59b4229c60b0c1a5b9c4e889bd176211466918d111a425aa468b41e78596079a218c9410bf6210c41f877114ea195c97541e78b82222438587470c4a52c42f29241277645bc94b9279031e0bf40f3817888570a5c14c8873108a5b148ee8a5f0f16103c42383c506a20cec22f845d129a179c34084190d8e44cc56d8ad115a61ca4135440f8bfa077c53a833a86434b343fb8320873f2504187831305ce0ba414b86d1144a211a088c89b02210e464bc81bb0c52178cbdb83950722195422e829f073e22e419d4111803e003411e835503d6044207ac873037618a4bdb839524861e0c22e91c7117202cc96d80f505ad0d560dd881d08625b0430486fc847b0c94006801f03d60234439842f047a06ec31485c12cca037cb3a82952e9644e440f81ff2d1108f60dd881d247e5ddc1ca839108a2114c1aa9278803f226c11e801f0d16020444b8c88803f1a2c040801f04e21524046440b9e2e21f4789433b928258da198c61b039a47e4a53401f811a10bc11e8897003e0442176c70b282503d61df89410056234c2028407069a0bb4a22401f811a21cc1df979f066208f470e8941052a007c0b7816302ae025c23097430615007e11e808d112e21ccba582952f3e0cc44a0800d2d0a0b3c43482b5003e03d43a391392d3a1adc5e9966314fe065406d914f1af2186430d8dff0afe2fda07ac059003e0a54167807900ee0ad438f8941025e0d8c1f4849d0c4a1cf4b36927d105a20fc44482e914fe450c200830b02d2136419d8195081603d40818091146a231c83e8b0d1f61102e1ca87ff061a1d9c18580db0cde186ca5389cf13a226748d389bd09f621442868d5a80f701ec8a543fd86160c4c1748780874f186c0e696e3294d0e7e1c2920d0bc9079e2e084bd246e079a1aac2e907fa0d3440e83550c4e0e1414f82a105fa59ec2f28b0508ba4bac91691f286770c2c18680db02d203dc0a886f12a4646c46bc914f0aba186c07a427f902e575211ec08d001a10ac4a080c9285108c629881f90a65023620980811932104c04640ef97b602b408290fd036643ea046c7d10826226c19d808d001a06ec3148217112e03bc337827f1a7e5bd44e689cf0256241c11883a7073e160407092a7047a34f21d3c907042e19bc59a8c1319f61604953823d8ee6469c4ce863b22d608f21cfcb59052a59d441995e10ffe0754b60850e846300340dd86290cde099cb9092991c36072c8e3942b2f6e10743ff8455065608c219dc00d011a07ae0dd862925de076c2e097db08663a841a482bd2ba20e5440f81ea811b104c44d8bb5112e0cec0778d3501021a2c960841d073e333469e808d04e25852046cccd06565334046439f912e34fa087c6b50d7a492a086c59909224e34324408d825e27340959365020a4b044e98a090cde105c3b98aa9084e2a944b589671276023469b83191a3a4cf43c591431a6502364658773139a04ac9b281cd0c362744927866f082e34ec086810f1faa0c640f8933d01190cee337846684ff03bc69a426b8afe383ca829146847b26740ca8b5c828f181444840ef8832051c0778d12828f103c077c89b01de00340a397b5082634fc69e89fb13a2003431481bb0d02178ca5885e108c61ffc2c594071a6508c66758cf308d633ea0f5d463086621145838ea125de454438d89890935051e077812f01021a2c13888970826051c0f5823125821074452845484631a2c040812f04e22f745ef8bc90b162e8430c81d3064a570453c41eb801a225c20981470d160204077812f04e21a04b308bb50c3646cc0e689d126be041408581eb228a34da0f5c32519fa33cc5818cfa828f1a2c04080ef025e09c40068681172a32ec65c91b3191627445818cb7064a2404b308cb081df08f40f5841301de051c59f41eb882608f40778081166207ac44d8cb883d702040068a8918e632dc314866f0d1a1ca42c289d1137a4b64a0581bb0815051e30c966f139a04ac11840ef81de104c59f800d094e3332077c1eb047a104c4fd89d1137a003442c963f01de09fc5a6826b262e0e7cb54814684d709fc56089fb139a04ac9b28105258210740e689d31412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a41958ac1085e099c1368941183e0ff4a3c91b3139a27444a889bd04ba0a9496d8097056a10c422883d725a220cc1d7871f06724f2c92484010532323a228c111195d10c60888ca684bb02a413383fd236627444de85c1085e0cac229829703ce0a642188891094a0c3c12e967908a1114e16782d102c60c4c69486e7086222421fec1111721069e10c81a7001a30d498c8b76833f02a41958ac1085e5994133826d033e1922136cb6308562bf49bd419f885e2b0405482670ed60a64218889103ce0a5c2e0832b094a0c3c326819f25b60af403b93f1260a12640bc860b0ac6183434a89d1249e0ff41368453022232d2229c3dd0942114a0cfc66f01520cac2178297053212941878891004a250412e82d700fa025ca5488d30056101438a818f0c16183434889d1249e0ff40cf826d074e25ec1ee8cb487fb02a4133811107f919363b581e71582170414b829908621294448845b28ea193415f8c3307ba2b0c40490cd1a5912964a082ff2c32495493c8401094a575a326c30f04ba0b5c03e816f0c9a321c62983cf218d193630d83dd03ee493c4e896f488b7116c5c5425d85320a5c4a082cb0e16461412e916d0b32046c0bc46498432069c0e1800d1016116a2f2d37b01e6448a2a4cff506e60dd41b28fea8a1f3ccc1b58f1a894f533ca568312886b37ecb42410f8d8e043a216c91125bd0e7e33894b727ed0e460ca95e086a31afc39a883b2e810c9690182f485db1524287427188225ef2118c65f0462100212ec3a50057459c469802b080a0d5c97540a9913a02a207ec09b19d9037e0e88f548153225c05485e501fa037c216894124b208a414a83252ee2226c31b887302e24dc4ba5939505d20d34a1e825d04e21a0407d97cf147651140de961d27f509c655b85be81bf03f405483252cca10bc43982712542037c10c800d2e961c7c2df81951ad219ec4038ae7106634aa06fd2a110e610bc44d85c10c5206ec1c8974b01be207c1764347a5360e7a07ec0a9094e03f405483252cca18dc41784332ee621148ee800d0102170413892772fb618a40158b07014e06e49f2425d85a20b3cbb59481062503f6054882f064a023400680812cca226c217863704e218a44a085c1158203f414c829704ba0bb41a38657045656e419d809b03b20b5c03c83510c15097631485c1086a097439b8346886b250432b822b2b720cecb648351907e49f41749254868f10141a3840705d2250493e941306a21c5c38a820705ad0d46203840512824bac8b68357067607649a042edad121d1c30482ec84bb101412e834780521b2c1ae425d880e0ba420289410da249f41ab96c9067503f63148ac101fa1a0412e834705a25d2416c43478c521704a108aa32d1207ec920425d8166177c16c886910ba5b2207ac0f516e902a644d80a883d70e540c5838e81eb20cc4e8945f273d02a605480f503d60974064843303c60d2414a88472ee621148ee8325021e5354a89877f0dde1b9c1ca82d9008a45946fd935a84bb143c0f5c1eb015203d480d843303c64ea444b884523ba4abc81596c52ee221cc92c8351275e1544617864d13a226f4927825d190e30fc5c483dd101246fc9cd9275043258ac63a425d8b1630cc0648c1f16ea0cec1ee8809273a0a5cb6341eb815210cc07a81e3108e4ea4bb9884523ba0c945198b2b165a097459181eb052a0d241a3810f29aa544c37786e7072a0b64022802b22ca031c9ad425d886621148ee977304ba2c5444b8b2f2036078c957902b2d8a5dc49d78557163e5e8cb7a83dd237e274410c89bd129a4c44592425d9466097492c8c15164607ae2088b1e81eb02a419280f504e2598207acc2f01ea02a428784331406076c44b832503d60d2410c8801101a30ca07acc2f015210cc42291dd0c6e0c94501835106a621ccb6281db25162c7444b97730cda2ff40648c1f0e0200ac61580a7052e1e74a1982d906421b9c7fe876a815330bc6188c21163a02a444b832501ea10d4619858b0cda0c9430c88330d1e27444de850f16ea53248984435886a2ba207acb1d015210d444b8325045221cc92c943d0c9a27444de924f186635dc5ba40a9912e02a45fe8649186502a6192966504e230cc35c8c2f0b8221cc21783250c325bd44e889bd0d6e5d2c14a80f503761c7c05487ff10a2504489c882d040d1ae66198873085e30bc10c8807140206546b086b798422b0c60f464da28e5b9c2c5861b1711192661796f5139a04ac61093cf1845190e619808d1ad118ee43988d3080d18de2178873004917d6274968289f713ec2088c631586310a2f2c08d2af1129e04684a68a93104c3e8450faf8a308a286d0d107d642f227dcc5f082230f2253c4190826360a23fc6610cae14cc184853088d7147c55f44678216190a1d2c22d00420e92230c15702c605bc185831308c245b4838855b0ca638aa215c04526f5069e2338c850832369a012c02500320044010833a81fb069c07e842a88cf0034619445f883230ba0ccc619158634b452796e7101206640ca89cf188e26748d386252962178494a8c4888b72b0c5bc445381020ff430d80810cde1a444e889bd07fa1d3c2f98ae319dd0ff65e78b98834f5bfc71540fd8d024a5c93c952905ce004c07e81a70dde0ff2215c6290d024a5c21585e50372449cb2081a6885710ac23f804f07f9) (ReplayFast.packedGroup 6 0x20b664184171bd503de07b808c9047520c0068d4a901b5a5c8a5480ba92a201635b88669007032c1334801a3364faa088c75f08a9032606481108057032401540838192020a3adc0c90eb51f4606494e28f0f03245f047778192537a2aac0c90aa90cee064833a8ee30324a50474f81924f8a3a3c0c92f211c9606493fa8e4303249b6470781923fea368c0c920e1150e06485428d97032491446c78192485a35cc0c91d3d1ade064922c8d1f03243bb46718192468a326c0c92699192606492608c870324b9b463b81924af231bc0c92d71183606492b68bcf032493142b781920ada2f2c0c92be5177e0648a2489f7032446944a58192458a250c0c928891186064943288bf032491a445d819249f222dc0c922c9115e064916888ab032436844538bee180c1084451819218ea223c7d504cd10ce21892b921f1108e1b1876b14de062c21181be88630dcc1bb9098885f34b43b98db48847108c3b5442b997a105c602442383f63992207c1d503b654a21fec6ef26710f2e0a0952e86bb20e445343478c6a219a195c55327050c8638b87c6862321141418287087a078c1e5430f861a105c535430d801a2aba14ec7df039509b6b33808c84cf0c34046400d801a023212ec285050e100455342418d664c5211ec263087646f2111c655293906160648285030907de30d81cd08460f4c47c81f681a7034c487421d89523d220f7c30f0119079e1b2836f20a9073e6e28dc108ca370a0e5c311011906d630c84572de9069e40d832d0729066e14e8786811b303420b8ccf112e30340cd8c0d011a5d4c20b8c89199d02366068417011a333a0cfc7ff10fa41ca0cdc08119b103ae18a80eb01dd06666ef841718f104461428c8e821f50740408c1e811b023466c410d8102507207ac0f521b6438c3d390e481eb03d43d887ab21cd03d610e90dc81df445c3d787b5224103ae3d687b7223502a60b9869f1521023600680a9011a0034a33408d811a3032054c0a9001a106466440a9981a003644d80a926ce0032069d15b120e4df4918901e8127085c9e1946c810f207445a4029802600a40c580ea803f46a4189400d912e0034077889d010e2e9411e8ca4802f21bc594400d81de007c44e8087002e003444e9578802f02a4195966104ce10ccbb993712516488c9198345288e5b1404982952d6a08ac30382b32bfa4c14365801701a60702006c4332ee602a41959661011a003494592232466511cb628093253a0a54b5a860705664c14069c4612272166484d401f81a6007c44e9579010d034e00f80ef01a603242178873077e02a4195863712820a54a5495a7059e1c7c1528b4b25a2566450f833907ca33fcafe40d3913a02a4195966504ce2eea00fc0ef113a021c069801f01520caca668c96803f0234054832b2cca099c00f40d381de227404380a906560234b328267003e2e3a043cc33010e30ba049c0a906564a2c1a294470c6e39c495d82950c0e2894afe815702be014c26c9138810f186404980a9065619b406996612dea27344e7812b22b60434219977301de02a41958c31052a2dd40878bfd052a02a4195951302221d9c422843323ba5bd44e98a0913a2493c96c89cf234e273409597730cda18640978441039a03d40648a6d14d2308c613886d044656242c2872903ce574c44082390f160c643ff83eb122624fc1ca8655032a06d40f781cf117a02dc04388b082230864bc1945a81eb0a54b7a89d1249e186405480b12b4e03d40cd976a821b10ccbb980ef01520cac9b8928b244648cca2396c5100a0a54b5a8a49042a19840e58607056645b410c881714ce08e423081051ca503d610c978327b5034e04996f501de308430c80a9065603d2049c0ef186630bc0548267012630c410c866d01520cac133966101a60434623868d0b0a27443839336821b0864403866d10665c5c61340ef913a0324077810d0222307c0468d1e821b03bc088864301de10640888c2f158210cc489878b01520cac22a82672ee6211430c84110cda2024b7a8b7b18c258944e88df507ba06544de82192622215462b810d2962316c2f58c58822310cc5608913108a066468f80a906561154133811108a23102088c0a9065611541338c1f001a27ec4e98a09033e044465691dd0f165dcc52f81a70ece1d4c0f38cab021a177cb2a87a083cf1614a7241a7aee617942238346833302a4195843308aa099c5608913108a06640cfd41f2c9e1e8441280252ee64774207810d2272028ca54842b1ab10666054832b08661154133819914be2b044899773033e10ac9bd85e5052e34a43a982d905661b9ca55419f94be1dac0f38297068e0bfc95e419994be02a4195843308aa099cbb9884503861dac8ee8297088e4af46f2834681df03bc0cc9301011a067c539419980521b2c1ae80a92d2a117400b8ac106565994217826726f64a5c2f38adf0332069c56b41998c92117a077c19904ba254c054808d188230fc5ff8c35186e29c433681d3044620cc2128ab316ee099c0698c3b0d1a5c5c4e6880702560864120862901dd09760cc8953033f023427d419981520cacb32842f04ce067c3ff81991a3e069e60f83fd0862525c228419981520cacb32826708be1064b27882508b630cc054832b07ba2b0c600866d03320cc494b807d0641067ea4480a906565994133819f034e)) (q (ReplayFast.packedGroup 6 0x86cb6e44699cc208cc71c40ff801a17dc2ff84dd0dda17142e08469101e03fc2e0821b2dba2a946c740ff801a17dc2ff84dd0dda17142e080ff08d3218441340ff901e03fc54c821b843639841ba8eca84370ddc1c08e5881ff203c2fb85ff09b2180c8b080ff0d3e25f207fc2730b5609ba045c5ff0bee022c07f82c9058e137207fc00d1a1e013404e82810cb619642e285ff0bee03fc26e84d90e861bb42508737057e1d1417e876504360554076807a8437536c2e085c5104e226cb9880db0cba17142e08601114e223434f84a50ba648f4b248e01193632345db8bc1173d03fe687809d093a0a042ff85f70596290426b816501fe001c14c80b3057a2e9c2e085ff0c02180c2fb84691136219c10d86d71b2a2dbcb6e8a51062e390c8c78e8a84373b5c77086dd0435226ebc38eb088d3194432e88f084373b843d98e4b0cba194452e918f11e1027610d880f0cb2194404e85390b82171410d96d708d20bfc0038abf0b3e13dc2e08e291ce639f472680bd04c9086e23486590ca2027429c83050502171436882ff001a2afc2cf85a10b4612742ff86030bee226c52588a7245e1ccc10d84dc949717042e386010c0617dc0e0838b04220b2c4c1c347114d11a632c8651013a14e414085c50da2003455f859f0b42168c2ff85f708d2292c26e8733114d11a655f85a3001a167c13b81e904ea1964328809d0a720c142e285a109ee170414a96d708d238044bec41701022fc2234ce551d563ad471683810466260a04ec2810b8e180c3e88469013a45842e085c7052a53a2234c309001a2afc2cf85a3093a17fc2fb8277043639e426e887d12ba39f210dc2771ce613dc14085c10b8e011c16581c11cee393436c803f08d225f48e28ac30612086c5208e79000e5ca471e4ac39ce613dc32c86510a7238a417f80070466501255fc5ff0bee136416584d6834708640d18be6957b5b745e14abb83765f4255bc39515512ad61fb83f524292ace733897e955f3ee47db87ab1f692aa63b5897e951b0e3c4bf48cfa9221ddc2524035895a2a3401a88ce947712bc51d90f0954f44d4518864c954b39cc72685cb1cf92a7e74e8f7480f7180c2ff85c700f50a7614e830a95335b7461c4a978fca1f5c1894a938b8e1dda069c21701a651b2548c5df25aa452a4e1c66d07a6270a06bc0d7295e099a35cc43b2935110605186b881df0c3c07740f5888203d2402c30f100908f6439823c8053008401448dd864e2372464c36316e5039e09780e688cf0ca446443db8ae2119a1e6c3db07990f2e3d783ca867b159419e4a8b808231ea533c28314cd0446142811095130a1c3fb84548ba725042e94a7d94fa0c2a542d14b14ff07642aa4a6d81f229b22a2c12f0a8929f63ee81ca94f318748bc4a7586520a5404d966894e71dac53781c30316530252ece8f10fa3a42478c65b0cb223c452e4a719d0e21f474249a7824218da454c7c306250fee03481848277269c09d8f5702823e7209dc13b115104de1fd90351f4a04dc7874a6d852e0c4a535d435157528a6779813b1e550a261448a2894d3205c9334a67818e01cc8a54a6389f610221e6c417079a314a530cc71010237ba52fce090cc9297676e866482231c2c0884a57868a0232529cdb901023112528c41707b60f645c5406f80d201ba527d52923ea5dd2526c0450bbd1cb68f096c30e5a4582525c20104ed2926a4788909487477c3a34a3fa43a556a51dc4ad09523cea51cc635038928ce00c80790e8d0a2609c828894535adc0a193b8944b55ac8924987a82e0ae2170c03905c1099601d800d23fa172c4c388db01d2105c1328de88d4b200448c42e1817a4f1c46a88d12342471489286a505c1282e2919220935f1fdc9e849a7a06a3dbc0998fa4931306cc8a5435d86ba504a41ac6b306a10ec641a87030761261630d930e92ff0034678497b8f824ffa4b7c033115d0a2614496b702623e024a9cdc7082e317a35cc6b9175525365e38b7d18720f3c62249498102308a405c80b18da103462f493f82a205740f7480b882e104c6e346958f7e541434a40f5882e313c1e98b8681df17dc2e2880a81d703d407587b301dd24ee35b8d6e92571c7422a491d8e625a32489c1cd1ea924068978c6491f3335cb7848ef8c6a0d1c8dc93cc811b57f404644a7894e023246ed11901190326064808c803f007c04648d3adf20232015c02b0119232682b808c88ff11fc04648c7a6b60232041c08301191f463e8808c917b261404647878f0e0232235c46b011922e697f808c874b0e940464025804a023219dc33b011922c6734808c8ba7174c04648ada3120232452d08d01191b46368808c913b5ad404645438a86023244dcabd0119225eb3a808c8b7f16fc046468f8d1e023242cd51301192156ab7808c8c87190c0464851abf202322f2c5e50119211e964808c8ef31de4046430986120232182c30501190a5e14b808c853f0a7c04642fd85fa0232181c30301190c1e183808c81f303e404642ff85fe023217bc2f701190bee17d808c85f30be404642e985d20232175c2eb011903c6078808c852b0a54046432f865e0232194c32901191df63be808c86270c4c046477f8efe023214cc29901191dee3bd808c85430a84046430b86160232193c327011903b6076808c81e703cc04642e785ce0232417ce2b0119) (q (ReplayFast.packedGroup 6 0x3cfa564c6db242113861f6839d0bd9000638191a112520004270496392c6106a086c10d083d13d60348dfd09ea07ba563cdfd00d213d40e54ac390e637e21e2c5df07892afe21d8724957b0bd422e9246951b0ba4517817080f725e403d4a5f8e2e478c9c881ca94a3034412683f90649292e24e8f4c945f1ba454443fd87120ff2383c6010e0d039656392e301c928960ec914d041d27ae5378a8c931718a4a56864893131e745dc498386520b624becf3f1e72140c773497b864e0b62495c64d2b9502a602180c7015123de6b3808118dd234e01c8a2491931e4c2309304913709cc73348758d761b243c0834090ab1cec37d484f8c5e0842416c87508a901d603a860a843b08747a39105095a442a10ec21d1e8a12bc883421d89560872413c38522f9203e06593728fd306e431480fc806300c45eb476d85ea44fc9da476589fa35523adce791cee1e9473d47078bfe171449546fd82a203b407987248c873e9c7d587a51f51183644496d88b7711e442a45b1909e30b2283c7e910451106006945c85370a5419381a305360a1422091cd02e24fbc1a6949488835c0c220429b864e5dc4185844102a20a6a220c29510720c9c0d284411126068ca91976b2caa1aec44687072c8d110614a8327034a068caf880f704da0c2c00f801900220084220901b05a2190caf0897b10de53f43ad876c88834cc421e81e308b50a6e220954327e2141c140829b111a2eaa283c327059e053c1854441862210f49d481e31756224ca48844104ae0474aeb835f05360c9c0d1860c89832df40408be88943352424dc081184906e60dc898880eb01d4260854f093511a60c494e887bb117444843d194a231c41ee8b7c879b0f3463883d11889094e2b5825281ab03548c143cf8ffe225a1b4c0e10cf2262c68684650a0d0d46185829306250d06140828504cd0cde2249408865b58bc8a542538cf203844829209032a266c5d4421b8a920e344bf4219806653ca0f6d501119225fa0e7c54912fd07160e28e5706fa3a020e2c36d06d6393a0d2c85903471d7c3a9826681ff55fc20b938481cb104420c8c54815301a48a5407b8136452a01bc5c10152086418183050152170404589eb0cb2194429c8d55034a073c01b807b105a0b1cb9881a30d3e1dcc7f3407b858e014416485c1011627ac0548305039e196432885391aaa069414080ff02e601ec07282f705320aec0e2407b860a170404589eb0152073c14082bb066e01ea01bc6030bee17fc300808b0b8227ac18280a90cb2194429c8d55034a073c2dd80370b62158414085c503da0cb423041ed860a02a42e086590ca2022c4f585391aaa073c2ff81a50b6217dc30086030b7600dca378560839f170432c86510a7235543f381a5868238cc71b84fd1c6902a618280a881ff17042e38453038101ee32e865900f502a62e085c7015203fc0d2407b81b201ea0d2c2950b820694aef80a8834b086c4bf40ff80a20e140e340a981fe0c0c05482f7000d02a675e8ec91c6e170404589eb1daa196432885390cba196c2ff82db07de102400681cf08863b4473c80a902520d042ad8ed91b923734254856f1dba1f8c6e740ff85760b1c0d2830304a607b407f425380a217042e3838b038d07b632d865d05ee10242e0808b13d6001c32c86510a72203c552802f017a003412991ff11a24714b9283ef10fa3afa0d2c2c70cb219442e0808b13d60c0c29c865d0cb65cc417b8007081206947198e311c4e38bc52f83ef03da2eb20d2c3030cb219442e0808b13d614e41a8865d0cb60bdc20497310c02180c1e381a506d2396c70c81ed1d810da617b8007001a170404589eb0a060a541648369178e2faa0d2c00d2e62069414a8abc86d33b0470a8ec7095a292a0d2c6f70ca25cc43008603078e19642e0808b13d614e42e28363104e218451781a50a063b020d2c1a5079e0da42348e2e86d30da41cd8e5088d3170404589eb1d72384475d8503095a2fba0d2c5c1011627ac23484a1034a0da45e68eb88943170404589eb1cb639747058503095a36fa234c5c1011627ac7198e27034a2f321a8c6510cba170404589eb0cb6196429c82f7000e10241a8880f10fa11a475f83ef18b10d462e0889b1d7a23dc1f78c5c838b17fc300897c8117022c2e093dd0df217142ff86010bee00340e282c9058e137c2d0859f052a20a437e88a6838b07140068983011601542e093dd0df20a042e285c70c020a5441486fd06a20b5c264883103821d946ca8eb51dc23b2c76d87b50e862f2a1a8c6590b8e1944265809f0fa214da0e2c00d1306022c02a85c127ba1be414086590b8a171c32885f72402147c14a88d30ef21b4441484a106a20b5c05981c50eca365475a8edf1d963b6c3db8bca930700342e0808b27ba17fc2fb82bf057a137c2cf85a100aa180455f97312e1e0e2c4c14abf8b82022c9ee85ff0bee0afc15e84df0b3e2afc15d82770b82022c9ee85ff0bee137c2d0851f00aa171c0e08e6b1cde383473b8e4d1cf207b43d98bbc957f17fc2fb85a32d31022e14a808a954b21f47124a4b9c623b0401d850314b622da3c2c7d70f0925f638e9592913738dc1198e5e901f03fc281887d1dad03fe43e8e38813b03648a5408b81161bdc5d3408b8116203c00680ff013a170405980b10eca323410d8a991b164ecc9a18e268ecb) (ReplayFast.packedGroup 6 0x87446f4aed95da21e203dc0a700f519a6334935896ef1ea46de4b73a1aa12b486d4b6f9856105c4874a6b94d65c8a5b6c8071989137626e887896232c4420b8c7e96d713042be45a18b4221e25b4c05f1b792d9e8ec9550806f00dc2a981c496cb0c4c3778b509343219c40d838b16a104ee0bd813b130905d60ba89a113092d7e02f8b5d8e0651a25adc63f050525ae22490508b5b16b443c49138342244a406d1d710190a2e1bf828a926b109c4b5892905520a9c354800512692d667d081311ed52d5e2568878887f18d421f860a96ab470443c4b5388923b0a5a8c3132cae0c2a04fc09f10f12d3e2e38746969b49ec9a34b4b892221e25a4c76d05d65c0a5a3c71f0e525e6443c4b45912a22c259bc71f0e522cdc43c4b43883225fa5a0c62b10f12cfe2b1857b0da50ade17482e7056d28ee51d90f2967b2c5420b8c068daf10444bf43af83764bba018c3af0dae00c259dd3f910f12cd691996c504fe2324911479d90721e743cf8b3388be1d3a563cb81082e2b1a214c4291485082e10592e704bf06dc8a5410d84be5baa006c00d0219043e006810e9137003444d43d1801a0f421e6c00d0799130600684c081ff003407f4a99801a2a62598c00d2f5110ae006842a965f0034605435d801a0d724a6c00d129910be006842e950700345414199801a0662596c00d28dd2cae0068c4e96530034a27423b801a08ea593c00d17a12c96006957e883f003420f4b23801a465253bc00d14ed2ae60068ab8875b00341d649fd801a27f2523c00d148d2c860068b20887f003421f4b1f801a365258ec00d2dc909d60068274956300345584aad801a2ab2139c00d04e509be006826e963700346da4b19801a2f9258ac00d197d2c4e0068db6962300346f14ac7801a2f8a530c00d1889297e0068d9094a7003468a4a43801a350a513c00d1a91270e0068bb6932b00346014993801a32ca4a9c00d193515f60068b9681cb003414a80e486770efc19d43698afa0da248bc189122d25261a0852d04d9243e0068d4491ef23dc80a83811fad23de1bf837d1fd102be0578878867b0cf4bc087a52089237e26d887891bb21140f192f8816702cc43c48b9944e067a458d3b70541229e962887890574b140cf480ba412237a3cbc4e90da7503443c419f801a1b4c0cf8c248dfb3d1c1f58f34833f104c0cf46d3881a067a346ceef0c733e8c2568fa6886b10d446345e5852a0b6224dc3e9065f0f0c250427784ee08f600690ff047909de00693b714c108f652983d70981067e006819f047a34c2110c729062e187404483df044221f44c9423da556067e11e827715ce0cbca20823d04ee2b9c1978953001a08f413b8ae7065e067c20b906110f22dd461094c729190cbe44a82a1113221e40068b4120c22b945db8d4b0832531c4bf902b1a4d0a860068d4c847b09dc14d800d283a10ec4a0977104c618e466a84d117562264079916d1d325954458823c853700349558d3084ef020413b82a118460034345829b2dd2067a14dc00d08761a2c1ae878b0cda020443c88f70b0a1a344e6895f065e4abc14d88a6865f0034082811d105631a214dc00d10f21a2c21d835d11ee19b434689cf22b60204006959116fa0a6c61c93ab18d6189c0b8829b2d5e20e4bb882e711ba10ec4a0822914862afa150c00d04ee02044a48c25001a0204345843b06ba38043c58879033e5bd44e98a091b764d5a13bc277001a126a13bc6d30786003420b841515321a2c439843b2ee205c44a0941309a20ba41df8ff1069a17ec304884308ba1a3c2f282a1065e1ddc82082768da7103420b87970f36308c21d89410bcb003420b841515325dc40b8834d01920a8421d902b10e608a4a1e83bf0d161a3c369832f158e22e2197c32f0232179418946d3801a10ec114899529360cbc37e8312833f067c1e145c383de0c2c3798780833f003421d93b71072504c0cf8417082a0a6c54c419f882e2c7400693b70b8610f444981e31072225420b887913861034971880b18c21b4c2c396fb062e273c4ec89d322b623a45048a5f0c6a48e4487819f18ba04148ae814b032a01f46d54a5f801a5f649428b7a921f10f418881e3285e5bbc32e93612082243a4e1c5c312a740acb6f460da49a297a2e1c00d276e20e444a841710f2103420a8a99130a170c13b860d10e610ec0b88941132a504c89a8025069a17f40f0812725d21182306c00d082e254c5bd89c31885170e9db8985082e1034611800d03ae18d441c8895082e21e4449843b132a504c411860d1c02162458884431d4e170c7614b119d52170c7674985801a510a3b8c77100221db2487c88d0c1a15349c948f98842261243cce0716211a262c792a511f217fc7678ead025245ca069c68928da034c4878879164d2c460068d4093071d0414a8982961b0034b6888a6960f00344534b05801a09da1b4c1a106d12c062459082894300342504afd8086011c18948f7801a23da57cc00d18d215dc6374af5801a349a579c395116a0bca577c1d923cd2ba60ea81b1041d2b9e006941c95cb00346124ae38466173a283d16d039503ae075850695c3080caec81fb0a352b7e74d8fe495bb13a4b534adb8616149c1334283a9220a0c53384a495b3406caf04ad786fa0dd48444ad3998a19d45734ad181024cd46354acd82421184b514acb8f4e)))) (q (q (ReplayFast.packedGroup 6 0x32caaa4bcb836207541064137826e05f25e4c7db10452986720899588020a6a212c413081a298421288912efa26525e3cb4b0b3213625e2cb41027e1a82526c84509b229343054a91908a2a4221ec1e3087a5e542a88256978713a45534bc18092120a589cb4116252ed62d28bb4964b1d9c59241bda95a06f48ab94cf08ee015a5dfc89910452ef65a585990abd260e4c1882297770c9c2f24bb9a1022ede1b990c4875f18a41d74bb581ee05fa5d9c2690b4a3a5a5cbc77d10452e0e08a880c96e31bd42434b6d892a182a59dc89310452c9607b853496370ca44114b198926135a58bcb4b0abd2c4e2d586a0960b0a540cd8b50959b18c45a584de8c4b189423785e0957f137caf384d8957b124ca474aa79696156a097c12f2f4116d609785b48b6704bc2d94a8d825e512a24ec12f093916de09785b6824b04bc0924127825e049a13ac12f04e926160978b0484df04bc137417f82fe26120bbc177130905ee0bd898482fb05f44c245a38b4626122ccc5991309029605289848b5b16b44c240b18162261204cc099130902be057898481ef03dc4c245a78b4e26122d2c5a51309164e2c989848b37166c4c2415582aa26120afc15f130905a60b4898482e705cc4c2416782ce26120a8c151130905860b0898482d705ac4c2415d82ba26120b6c16d130916be2d7898482b7056c4c2416f82de26120b2c1651309028e051898484c7098c4c24327864e261204bc0971309053e0a78984823304644c2411b8236261208ec11d1309045608a898481db03b44c240f381e626120b1c1631309025604a898484b7096c4c240a18142261208bc1171309055e0ab898482b305644c243338666261215bc3f3056d022e0ab808a947728ec46f46898cfe1a2253fc285157929cebb688de94bf0074566498984522afa4a0ca8d2ee123c632888f08e5b1bc4396492586c629ca43bc877124919a63078668801b00341d648c9850a232243cc285154d054e0a9967288a325042284029804e00a21b8c61506e103fe04080fe806f0d8c01b4871809e2e5a2dcc8711311127624e85b8890312742404487893a121a241c49d0905137e26f887889af135c43c44d989b221e223bc47710f116362c688788b2f165c43c44c9899221e2265c4cb10f111be237887888e711cc43c45a38b4621e22ccc59910f113362668878814b029443c44c3898621e225fc4bf10f112f625e8878897712ec43c47438e8621e239fc73f10f102c60588878815702ac43c47378e6e21e223ac47510f111c623888788e7b1cf443c47338e6621e2262c4c510f1133e267887889ab135443c44c7898e21e2269c4d310f1026604c88788c4b189443c4495892a21e2249c49310f118c6318887894a70c3c22a48579636105c624465f96e215f22ddcb19082e2e0a2cacb13082e312a041c281010508c694b823086ab583430d81d107a647e211dc93323422a2a0ced08906ca42120cbc419082e0bb407f8a5e820f1fa4bba40ff9686105c4a982170b2a2bd40e9830d10e609fc08389790376065c45896f510ae2734095895f26121074012819d0476504c3c5879b0f262dbc07f85bb103e10a48dd8b3a847718242aa419d8d162c1a0cbc355020f105c2ca895315622ab457a83e91386041c45888930cbd041e34591b313a2493c4de89cd12a238140e9866f24a208ec0ce8985020e065a32fc41712a61a2c4e192c1083a3814186835d160e0a54313881d10721e743a780ff064e068a2cac68b14fe2c1c53f88b12dea2744927897b0d16105c20c8a53068a16544e1823b258238140e68985083a0414592865f276221e47a88a568b2b1a2c2ca4a7f91261a2c5918b4283bf077c99f497b882e254a4a7c4612d8923763d18b068c5722c45d98b6c8923078c3c4932705aa25ec1d982b1162d0c462ff9690833f078c4228311033e18ac24891ad129e2374be386eb0b8a11849d247458e8a21e22d5c8790b5626122d4c5a910f1167e00d8a7e815b02b44c241f39162167c8988c5103e52ece33e931b101225fa2cfc41711624efc64645079612141a09fc59f10f104e609c8ee9026a3bd209cc139027e3d6a5d8cfc91f0a04c47a34ba9975240ea5d6c7b50f4e432a0bcc17913092eae421860a97533c5409e8f7495af2b5c5d483731fdd2ea656b8ff8835b23dc4bf403f807e06b25d2cf0507c204fc7b24ba38faa208a5d0d0b1095212bc7924b73a16a42cc2558f2889b7136c43c8ba117462dcc7974ba3895212bc7964ba189b62e8443c4b9584862e525d0d0db1e6212ac86b4b9faeb213025cdceff095a402a5accb591e152e6628f918a972f14848f84b95848a091c22d4b938c0645c25c8cf871dd63e2c5abc4db16ad2c8e21c9773164524fe49f8984971f1b449cc4b8d80fa05d2599d30503dd2c8e42296c5068a48cc583875f253e5944599459583762c8a27ac59510f109a61348984816b1a7c77b408b81160924137408b84de22640458de52ee20392045c069008e02d4315808b171a0b1c27a4b8da5f222249ec4a39831628e443391b92e7d2e2e78b9465207928e63138a3890b30ca414a88588c6718cc43c482d88be1adc416402b928200aa5c4c86105b1264e600841713252dc620b8b70970b21840f54b81a0d641b43d4903496ff11248264b7d87f20d725bdc861160d2de61a5838c843b) (q (ReplayFast.packedGroup 6 0x22bc48c919b238a065a0bbc063009605dc1338107201a54347878033030241ac36f8291123247148cd90290586413480e8197855e20046634177820e1bac031804b02ee1f64185804f090a1d0a0bbc1072a1a3c3c0c086eb0096018c806902902ee0c1c7b780bd058625bc80e89190b3a4714836819707da2bda0bbc1070096018c185804f24024e8c3c48b06820f012c031900d20d2041c81a826706161bc4296804f090a0604a51906d0f86548a083c063201a41a436d804b20520ca40bb81cb1ede1bc405e8039020e06041488919238a065c1f68af72ab641b20cbc2e50e921e02083c1771ede018c02581cb20d20ca44118107201a1b6c73a84f70a5211cc5e28b070c6220e40cb81af110e47ec119830f09f508ce031900d0072012c81480bd053609c4209975f052106be025902920b211440c8c3ed053505de83483291046041c0258e75009e0c1c83587a520da05dc078852b0a322f145838631110a2234444866514c20644143914b032f12548a684de82ef0ca4183906b104641a43d2906d02ee013c8f8818115ee1e24025902907da0a6c43e8b0720de5dc440e819715310606031900d06fe0df483783bd1fc505de37a887d20dd041e031900d0db61ca40838063060e41ac027900d054e22c443e906f02771bd4243881d12fd041e0258063201a40a40e58f6f0de202f4a988919123e24848e288f311b2041c27b93d708260b72083c063201a00e40259029017a12142408053009217247f18f0f06fa08cc9e48089035d018e03182c7020d04de3f18822820f018c182906b009640a4787904d020e41a419482bb104640743d2805f20da138457b41078592018a041d0691e1e2d5c831406380c60f84184906b1e1e0a5c14a804b2052413404182bf203a017c4bf837706ea0d948378fe3208646448fa83e9072e17b2041d04d07c204dc16b8a6712fe0dd41b293451fc5018e14b82950502012c81482bd05964074834904d0e0625fc1bb837506ca41bc7f19043031646448fa83e9072e5c6c05b80c1229601a47d2404b8096018c041810705f640d43d1900d0eb204ec1f080d1118e0fa47b78177123624f40c090690f5a41b448c8967209a4fbc2248397084e2bda0c0c0690dce413422487810632048c41584a082ef00e415388ae820f018c041900d00963dbc83597471242486c0258f6f020e3c3c0bb8fa501a2018c041900d20d60c4c193887d20de0604836913f058a41a454790630dea0b5403988c927e2210409142c580c6020c806804b20d60c4c0838f0f030241b43af87a305862184385888d203a41345908af722da28bc1e0839d0886409421741818dbe1e9483482c310c240748268b2111420e6c3c49181208505de082813102ed041e031808300960c4c835900d1ede0b34160974720d2407448c919b020e55247d241078096018c041900d062641348358f6f2e8e0b3483487a520da550c18a807d064e04140a588e513a6451c3b9806901a2048c8db8923138e0b0480e8429273220ac0c08367164e2b22041c04b05ee0bfc81a83e120d60b2c53240638096018c58d813a80c7208c03183292069018e068882300960c541f0806900c6550c08381270f321f0c1898afd052a020c1fd904d12fe0d5c1b29042820f012c18a83e10146041c14a8299209a25fc1bb836506ea41bc8218fe3056e47d2083c3151152208a031c04b062a0f840688823050a41b41c1900d06261d640839063051e246c49e831d062a012c1f0838301a2018c836806905890e0e17f82cb01d50b16025831507c20a1418981810eb2041c4f94063862a0f847b780451fc608cc5bf8ae48097032c03182f9206a0bf40fc900d20d60b14007802d01e629b40258043009e48941538fe31e1e418c48f892311e6176c09381230e56208c4bf8899118224348368bdf0706022423284c1082e06ba486d5430f321f248db949e8e570c5c39542c5921a0b1417c903503f241ac17e900d0dbe018c0658dfb2aaa3c3c0198b7f2675243616282f9206a07e48358b8115ee1114395c77314850b1617c903503f241ac17e900d00c6032c27b82a722a6248c2ed838320da068caa1887d20de0b143d18a650e161ba4430888d15122c1ca81929717890b1681a900d09ee0a9c8a989230bb60e0c83689c701ee1b7c411952d11321f24834872b10922cb46fe96bf024d018e17c806305fa4034153c3732099018e0658fa5206a04dc17e81f9201a41ac8a989191236466c49e82c5203a018caa982a720da41341cd839d2086243482c42c5858a413453288c4899f1dcc4114367813602cc0c0cf6f201a00e4097818101a204ec7d282c1059a4074834806316b906060f4900d1ede0a148a58181099e3f8c0c581b106ce25fa267c03906fa08cc8e4410782760f84034900d1ede1bc4024914b17c6041c411877d2a1a1214a999068820f01248a587a30f5a41a4a8f84cf0f1204bc0838b0697c70f8402486f1015a2f84058877d0a52121c41187890f5a41a4583883910ca21845c29495297e2b043fe43e187c205fa5f0c17f0162028c2424a658f6a29925efcb8101d62f763a1882293e7403483187d50f860a3c372906913e641b25edd02907de410a5c0cb81183240ec3da907697af30a48294bd5ad8a0a6a5e9cee31e0a05fc0a08f0e97a31ea45e7c7e110452e965d2817e979b) (ReplayFast.packedGroup 6 0x456c4838953042e0a541ab839f032a1d149538bba812301f420b8a270c1e19bc2508693139e456c4838953042e02044e182a1039225fc14a839f0c660d5c0ca8235254e173c5dd80910a061c7c3a188cd1046250c18c869486af0a5410492ef041e09d40ec832710d103fe4e6812b082e03fc14d93cf15ea0ebc36b408195ce07a40408273082e254c1ab835b991a03fc1acc41305350d5e10b91b3139e241c0d0837126fa0c9c06d866f1c0a0e9c0828b8c867f0f7c45843218ac6162458b857716dd05de2068176827304e45d842dd86522c2419089f8858b0c0c0b3827504de18bc10782c512fe1524207876a858b059c13782750c5e083c0ea81d925de0c3c18195e1058a0b5415c86b30d322254439898b2b990b160b3826f04ea18bc9778303041e225c43082c50cfa16fa162c89703aa5784430830f10e6262c2df42ab84ea09bc5a093e509bd0aa67e4908f215e24c4851427d90721224433812f0c61061638a88a28287161c588413d890e043e24984de805f0fa44634009828600240878185175200bc09e9039202e1e8c5b4413d827a3dcc7b0805f16ed050e01787db0285064e2568f70805f09f4411802f055237940c98b06855300bc5838009030a2ea441182dd20722864430887d207900be4118185175209f400481430ac600bc0c982ff14320b74430940910fa58020c9c849030a2ea40878009055204f418b81931ec63d843a288611002327c0448f7712ae0ddc1f3402f8012050c34b8823055606145d4810f04fa158c0ba826d058a07bc50c80d1052a0a6414b82dd1cd6405c7b2940904f61c14017874b067e4c9c81985030dba0d5ca1f887d0fd6587c81e43579cd6158c2da95030d7a507c9f69601247648f458f433fa94a04fca81870f0e1a1d1c18ecb6102490b7609e87a91ee50b1641186f31bca0a5414b82a9027a0c5c0c9831d058a530ca0f9503027d0b167bb95bf163d0aae0a1869b030a0aac16288231432219458342c58286043c3f082d68557050c3ed81430d36043c583886505ad0aa681090170b3a3d920c2c10f04fa050c0ba826d030a1bcc3e28295052e0bfc15482ab168218c458342ab911a0a9c15542af8f8a1bcc28f9522855729842a882ab058a008415742c58aa61f141af914b0ff6033c50595228557006c038967d06b10aa60ba87c505fe0a5c14a8551093a1a6c44682ed054f22144448451263a101a0c2c14302ea154413e81ef2a860a5caaf888d10f1043e0a18175021e15443e7924d1665043e0ba827d057e00240a18ba9030a139c37987db10460a5414b81931cd640dc8108f65017a0a9c15490330db20aac27b858d027e2604aaf8419021d0aae13e82bf00122ea40a181850fb6208c0c98175052a3d9464f82c5055640b41b2897e858b48f452180e115c90aae03983b32caa0ae2154c4e700e609b428f84c70976170cb2082ed0eaa298c27d84072a4a0ed454d42a7a8fa077628f8484832704f43d68f70830b05d4039827d057e00240a1826d03de28640688299052e208c8a58127024616442cb949103ba0894242947d0c7e06140c9427d82ea0c2c06882cf00e6231c09191b710d1002600482cf02ea002418580d106263c140a1924d00e62ea44638123236e0bbc78887ad179100267828ee3028605d414a8297054e0bfc78180bd00123c441628f01249a2ea464f87ad2ab62ce446240099dc63c1415382ff1e0602f413e8297052a050c15f8c9f1e02112416e8ba90e0a1d44aad893312520aac1548009072e450418e8f0d067e1fac3fb89df0dc23c5a19fc35b224e0fa477c83750d5d0c7628f932685bb223481883ed073a24d2153cf1303de3c140a18175054e51243f08ba90f52208a153c1ef052e0a544bf82a705ad0b167888f051dc6050c17f8f03017a1c0c0ba826d0fb6208c3d68ba90aa2223481883ed053614ecb8d8933072e24a41d2954700b2452c157d49102490a9e0ba80d104da01cc64f812702460d94467863f1e0d061664f814302ea0c4c14a813d1ee6112415382d700e606144bf818b06ca3d9a153c2bf28923d848f28f74828700cc5e98ba5028605fa119c8f703160c020d7c0b102fd065e2c38ae6830312140798be08107039446340638b162b9a021d1c52e5100ce019906300c6403414789192336471402190350106060466340838066012c81481af01060b040cb41af809640a41618197a03a0abc826418180c64034019906300960a3c48c90291002407416182c10105010e5bf806300960c54185900d0066418c147891912ce47148cd86e5008240a4153804301f206048368af7111a0fb421381af05be47bc1cb80590d523e949f882ab20390606031900d0066418c025828f12324714814958f02ef104c572404396fe060418a8063201a00cc831804b051e24648e29029008641b440088ab2252212cac7901d1f4a416482183e9076610d2021c06300960c54185900d054e05dc13380330346065caaa80432ed6020a0cbc06300960c54185900d2052006405b80c719c23e941f68bdb1262416419f901c8303018c806803320c6113c147417780c640340199063009640a43d1832904ce0a3c48c89c502ee41a43e1906d0ea255120bbc06300960ca4223403380c6012c0bb8033020f099c296830a8067012c0318107201a40a416682c31e1e413480e803306e6))) (q (ReplayFast.packedGroup 6 0x169404c8269082e2254458835910e60c3c4e1833b198a01fc57a928b14ae0d1430186070a8653f40298a4c867711bc13f84d90a6a124c368420b89d24bf43bf85330092121a00bc081013209a420b80171385053e5a08b4b157d051e5a08bc6802f020444a88b1014a085c0e68017198a4a4c8aa93251362036c03e812b064e08e45b781050b3605e200bc01710e60d6200bc081112a22c41b888230cfa188c052841716de166c08a8147002e09fc57a84030535051e18780810cfa188c0e68217112a22c420b814f08c22bd48888911047251b4082841d028e157a08ac0810cfa188c4b68114829f0c3c4a78358822b020433e8623082e207c4aa8aa32b7e290c9418474814b037c4bd4099810202642d284171486020404c85af0ac616ac2cd88230ee619ec06f8081082e254c5b784e5091a22544588a210c3a1ca4aed8c8d13221e2c33e84631576567cadf89c3032a1ffc209829b2d8a58ec57a409981be020420b8789022a4bb44a98a43191a053c19e882304162c4c05280af013219544e180d30826107419d829a867b01f40408417113e22c44038913015a270a0a7c11501021064458814f01e62efc20b80810f1232345218a2116822afc5a58b6f0ad200ca105c57b0065053e193817e822b037c0408789113219fc350862d198a22c42fc8823178a2ecc20b8953138600cc2b78b6f22e604149b28efd2525037e04080df04c620ac06f8367022a0e940408263082e0d6c079837110460c3c326820b138606840a795cb06b1053e20b8a4301e6036c1d286750102098c3c48105023a053c5b7856909ca0cf45a08abf0916288a105c2630c5e3a9408c814f04150d6e1ad83a707830a5418943a781be0c9a08ac08104c600640088023022a03b45c185fd0d422ebc173835886cf037c04082630b4a16bc2d5859b1046020420b8a4316de225445895db0f1613441ac435b8102225406f808106ce16ac458861d0b5e208c394859b0b4a158c3b3835b082e2bd45218b6f0cf21a1c272848d1322118c2328c8d0c4619f455d896d13860f5c6e896552a063b121b3c0df06ce0e9604082630f1233121b3c0df06ce02041318417074a5244a858105023a046408a830f14862dbc8a580f3064e05fc03e84b301490e9621d835886eb0c3c8a54367810207ce131882a837b020420b89c303e62bd206fc3c10102037c5a0836706ea331433e81bd074a03842c187a30ee60d64040867d0b8208a4940843b15aa484c34f95551f190e961b38428873b2bd4040889500fe22c206fc367073a037c1b4c417138632341b48a4281bf037c3ff83750b120d9c1ce835b0102188c33e92412b7e0654231841713862bd452181d1272e23ea06fc35906ce0e741ba835b0452037c20b8a43010219f431185890f46484c3b983a70102207488e869f20f1037e1b3839d06b64bb420b89c3191a068420b89c315ea323404480de86cf0dd41b3839d06b60e921d3c3a711610d9e04083e107f6106445883671989106644a8080881f1ddc5e143fb88de56fa1f0c359078202041ad8417191a11bcacf91f502e10f06040836716890ed620b89c286cf0e7420b89c306b6105c1b343af810219fc2988a0f0a6d0e9e20b89c3298e2bd21d2c081082e270c57a8895298e22c21cec08108260e0e830829a86eb208c1b8c89901010d9e03f8af486bf008c00a955504d90d6e209902b05350a8644e829a84bf1a840198589168108d60db829f17120e520e9c0fd229507260ec8095042503febb4914b036e0284104409183b22db2040c417144e0d6c20b8a270942254c04880811386072410b8ea312fe2fb44e6812b082e2bd49e7829b28a221cc20e830f01fd072620b8a271d4625fc04089c3082606a6950829a81ff009403d4091882e128451380811386254c04882750352183c10b830f082e03fc45888932606208c57a84191ac651444bf829b083a4b9c1098873004a08240ec825e8353105c250809104ea289c04089c30c6a0a8407fc49f2f95024620b84a1144e2fb44e889bd139a183c2de86850102270c4a980910bfa18cc31a82a1039225fc4038901035203fc57a41a983a620cc9c489ba81ff4a2c1ac4091882e289c25089530102270c0488a4301fe105c51384a1083225fc04089c3046a0a840d497ca846b105c51384a1083225fc5f689d31412254c10b80811386224c41c8823046a280420987ff10fa0a6c2448b2310e61c7c57a8aeb0f7108d60408417138612840d4c19506ad03fe0d4863301fd06a62e485850ada208c5b78333083203dc3be897f24e60c4c45e86f9090d03fe0d4846301fd06a62b184d916962dbc07b8573172e14d207fc5630c1e105c3348901032a4bbc57a81d326be04144038bc311622dbc4498573104502460408417138612844a98a270122158c2c0857f0af2159c05788230c662dbc5a584d909be118c39f82a113f603fc9b18c8c8123105c513835b082e12844a98217144e19bc34989cf120e456c27b80811386183c04881a912fe0a54843839f067218cc0598f3506ae065411a92a701b60c9c5dd85ad0e7a2d420d4c1a9256a13e495388b1015e0d9a048c417144e19bc34989cf22b602044e1807d01220d7c4bf83678c6a183c33781a909f228042e787450ffe118c1a3860509b90d7e04084171386024431a807d144e19bc2508693139e) (q (ReplayFast.packedGroup 6 0x261400440df802e2b92069c31715c902d681f836d1fbd029600b82c9111a557c07386428133124cbe340938cc219641f9952b28250206193831280ff1f3c2a8849c80c310ec4458439257e182a00bc017168501765e18b6e802f005c06f80990102018433f8bc504de017403f80990e8a005c06f80990102018433f8bc504de104c14d871f0cf604fc02e8b41082e22c431592a115ea20cc04980a501661362052c8b108c611bca138cc48127124c24a84c505722142030c06101320174049874300ff02cc2f240619046024c00b805d06be020404c8b4101660a5442882d90e221cf403f80a508aa29a405a814f00c102d63c187f711590296049805d010202645a081a300c22d2c6e5407f8132024c059882301022d0427a8061802e037c20b895314862dbc4828d01063d017602e80e101be105c21480d312a5017600b80df0132020433f8bc504de04fc20b807f1132208c070811508c602945a08363061e254c6468b6f2abe042c33a857701660a5405a8fc51f622ba44b78a35123e016402e806112b61f444d483e71eba26d43098ae281c3045423180a5010202645a0801701be105c27a8b4b01c219fc5e2847108e609bc1878953191a085c059829509be1d1439b88b10c26040c06d919d0589040e8418899204a1de4a2d837908ba07ec6ce40e181022264411809909ea0454052807f002e037c1b1841727ba254c4e18a4301c2160c059814f115a003c008804f0206048c7ae8f7b021228d208ac08101322d0408a8b6f010206842148099027e0dc4411801701be105c2bb829512a6557c0858fb114aa3f2a0d0c0df082e254c04080991682034c08ac4f51696136416684d681a70c5400b880b16dd029603f8081082e19f40528abb1385029604c807f002e037c040841708de0294137857d158e1e2412984f50b75029604c846f08c602046f888b1062a005c06f841712a6290c070825316de226441185830ee62cdc4d18508813301fc00b8081082e026433e80a501a60c542208589138637c455d81bb24ce22c423187ff0e52501c4cf8a07145631dc4d984130f16290c14d8a5715ea20cc1ed8a7916022dba069c09900fe105c069809301320204bd988b106e2208cad287ff2b3e118c00b8589280e28ac209829b133e26cc3118295082e25e41878a43148a041c1738a8481a706ec4e1409981be105c4a98371083222c420b8823198a28845218419002e034c0ca830f198a0a54049945b0131034e4588cc5100e208c39485890cf6085c8808ad3136226dc4dc85f30bde04ac8bb890b047247546c94099810219fc45888230e52005c2c4867b100e4c4c2318217082e026408a80f901a6104c111829b0c924a2c5b783db15e90456040867f052a187400b8217082e506c0e5853909c62dbc8cf83db13622bd445284eb05e9034e040862f08260a6c4bc87d10d3e03f204cc675010222644118729002e162430e858f09d24b941d78463032a0f3c9894093876a01fe00b81e900fe13dc0498369082e037c4a98093002e01fc07086790102085c0e680992f66065447e925c8133005c040867d0c4601fc04983711046038427b88b1160624244718295254e4acc0ca8315181e567c417804f0909024e04088950102005c06f81e904de01fc04c8417012616a441189530c8e2dba049c081002e037c0f4826f0132038420b8033012615ac10b8b148133226427a88230b0600ca049c8b101021e248aa8cc480ff005c06f81e904de020420b807f01022efc20c88b1002e029442680df03d209bc04084170b1200cc5b7858f148501fe4538a42802f105c03f8a430126005c41181a10e862eea00bc0df082e254c04080930b562d043b988951162005c2b487a304fe139433c80d30cfa01fc08a841305360264282850b08c6036cadf8aff064e2d9204cc30f01022254069809904d2266c4cf812b137a493c0de946c84ff020404c82690769034e040809904d2106466288b100fe005c29e80df082e254c4e18a43100e034c367841d08262bd414d922311325b149829232834302c4049c295064e005c246807f0102026413480df082e0c3c4a989c31486073430f867909ca15940d08c8d0c4619f413f833d06b20c4c13384a701b605a40768093103e2a8c83a887d2229024e20b8a430cf2037c4a9830f052a0204242959f2b7e06544f28817059e024c15882b501920eb21acc67d0c460a54193876712da264423195bf102e20741678bbb0e221a3ca81433d8cfa188c30f807d02c6028c25b8313133225b446184852d5909fe04084170342323433e862300fe0a54193809924a6058c189830b0eb20dc456241a1802e105c03f8a430aca020404c82691386037c24681a108ca411419e871f00fa2eea03fc0170102026413484170b4a226433f882301ee01fc2b7848d112a22c4394867b04fe3314403931308c635442998535164a138c275877f269e1e2c193826d08ba104c448829b08720e744e1427f864e020494385c91132208c44a88b100fe1ca430e8017091a15bc07b85a509ee1a1c04c826901be105c1368413053609fc4a989c3039a0a5418986d106b229ec258898f133245dc09588c3143a50ac0dec1bd083a2cd21acc081112a22c420b8e832126374438596c515e90cf620b89531386073430f890303e10ceeaca882c80ff02c40408b4101ee) (ReplayFast.packedGroup 6 0x23444e2833309823d043a5878c85c7038c15f80c11dce08ac00188d912861e8c1998f2b17765b7c191422b80f23c8c07182ff1e7e030477384f70a0225f479d86f900aa12142d640e38666030477383130efa0b8c115821b13d6038c1de89211e72236400184ff1e761f5c16c42e3866603041898f1b1e561e8c7738f1f0faa1f0c79e8f410db62d9c002844e845701e4791833301820c4c3ac8f1b1e561e8c31f8f37088a0b8c0608ee700721d741458f3d1e861c4451740e39e36143c4f58a8b077a3ce2060c0791e460be417e82d903f23cfc79581351e821ea4411889900f23c8c0fc8f3f10fa0be417e82d90e3e3d0c43088b110a6287c4ea8f2b026a3d043d486e9059e1c4407b8285291e030417496f52af5030643e871f1e8621844588853142e456c41187e11e761ba422e84f908aa2a244bf821b10d606541de91010eca3ce203cc327007a130416c80791e86038c1158efb07020302115c051070a25fc51c88091161038e03c8f43007a0c9c2608f3306de03065dd897e80f30b6c193803d09820b641408e150dee2eec14b82d70e2e03040f7875314a62a243f987f51e660fbc14d845714c608ac4bf807900ee0db43058efb0baa071a060c327007a130416c8f3d1e560c2479f87b305e23074779403d9e82030479d80e30666208c3d387ab1e7e3cf4182803c81c7030479d8f411e56038c1e58ee681c73cac16d80e3096e0bc60a88f0881c73d040608f3b0f5e305a060cf410182142c79582db1dce0c2c0f780bd0de6556c49b88d901c6000c016803b09ee3ce49dd84851e7a16b41b440c19e820b6c199816102d6208c77984b71dce030449b88d901c6000c01c803b09ee3c6c79c830527763cfc3d28f3c807b00f41a782f11dce02f48e980e2869f0b6c201403d9e360b6c020803d00723ce477d8ee7259603dc79d83b7077a17641a78f4105e2100e79582670f5e2e8a178c333060e2b2c41141bd9e363c8c38584f9037a28bc2628f430dc613043e688231e760bc42c48583286e3ce4200828b007a00e477d8ee70bb214ac1db44019242236420b8ee7060e138a0decf231e660fbc14d888d080104d678d8f3f0dbe13043e688230e1638549e2875f22da3b9c01c84f90522248446c921b026a3bcc2a8954301a23cec280800310fa22242c48f43116e250479c8123099a2d8209ac4c1278a3b9c01c8f3f0dbe0a4449088d90f9a1c2c08280b9080604d40de80e909ee25f499384c90dd6249c0298a8d2a06044433e86271026490227ccf1b06fe143c5178f42898b13147798f1b09821c2c791850503961b9c3a982c31e3e24c478d837f09f1141626082c325963c7c4f78f38898b13043e6870b25220b0c2a8944920365dc43e38e991e46072c14d8bfb07de006c1b08f328983131426085050a1705a47844505898a1f2c41180d31e55140e1f78f3289cf1a7c78444c589823cac79d87c910461ed479f83091e36131427b80f70a5a162452a8f38898b3cac79d87c910461ed479f86e72a4513067958ee7098a3cfc0f784c109ce3cea260c70b0f964e44779888d1e6e111428186ab0981140e09984f70d56000a262c4c50a063bca262c4c50f821d4c7958ee70e1604cc28285930f41141637387c12a45140e3e08afb0989130626083fb1e7200b499344c58f821b9c7958ee71e760504262800309ee548a262cf2b1dce3cec0a081790ea6223479b84450dce1c2c46a88d111ae46848e28965098a3c6c463803907d20a2c1f384f99e862a2428744c59e6e0bfc79183ed0a750d3e79d82f109f23cac3858f43061e139c79f86e70ea607e4184845501ee03cc0768f231e3613141bf897f072a0e3c1a6834f053623ac8a583ed02323cdc123817c89f33cac0a08ee70a060c2427c45039e5605047738f1b0a061b9c3e081f9104616242c18a551e72041ca9145039e5613e679f84e78f6a13963e4882285e33cec7a182f109c721f479f42f18f9a208c70a82f11e460c1c1828ee71e3602f401c86e306fe0a2c25089210b06236420b44c58f923cac70a8f3b10461ed479f86e723d9130601d83fa896f3bcc79188ab1e8112ce20083a7053512c65d08b72894f07ecaba403f8046049a00bc017007d128600b958a893f005cac14475802e2be2232c01712c5113e00b88d2888f005c2d842e1802e0b82220c01727ad10d600b894c81cf005c073442f802e2ca2213c01713ed107e00b93808837005c4c04419802e47fa20bc017278d104e00b841e8807005c6f643fb802e387a0d5c01703550f9e00b841a81c7005c07140e9802e03a2001c01700050f8600b8c2087b7005c62643d7802e31f21e8c01716e90f3e00b8b86879b005c61643b5802e2ff21d7d0bb07d6433a1d3c8df043a0fb41f58ba121550e963a282d4873b3f84583407590ca217c8da807486e32a34318874509ba0ef443343698f5a208a1b3c32906bf0a64189435b88de135a1acc07102450cf61938589086243e218fc01715320bb4b6283cc858b2d3c8a5427f9682188c2434253802e2a6420a8ae4828715c40a142398b12292c56b40d3802e034a10bd0f5175a43dc86240938ec619645b0812d02e2193404941c59fa23f343d28fce837b3cec0988fc48343162408ac9850065042e00b8a992e1e0712084c017153204bc1e8898516c602d2081caef01220b5c3f0849c81c3))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc17c8ee700721b7c3ff831500f2384c70b80e9001602fc05d90eb035626fc3278615136a23940a585cd0ac609e423182e3026a3d02061c07f1242236448c894700863c8c00b82f71e360be47738039050a01e470a80c30dea014c2ee8a4b077a031427b8f330a1e03a405b800b01723bcc07183e905d20d0c3f58821019218c435b84930e66043c5b087470b1a0492071c0431e46005c17c8ee705ee3c6c01c807f1242236406183bd09ee03a405c8ef3016e177449185db000204a479f40c3832a01fc49185db1242486c46c8919128e010c791801705ee3c6c17c8ee70072000479f87ff1c26385c79c897d116e278407485c9016e002c05f80bb01723bcc06180c51e66143c07183e90253550c17a8f412c9627b44308f3c81c70d0c3f7887f2c721742062c3892671030e0218f23002e0be477382f71e3600e403f892111b200044be80e901723bcc49185db1e7e1acc3748f3d05c627b47a087d3272101fe0218f23002e0bdc78d82f91dce0004ba38f3e8087000479f807905b61d3403f8f1b03961b7c02186f5018624cc49c91a10bb6276c77d85dd077a21c427b8f3b0eea09e43d88f411e7a2184b2581bc8187000479f97291de6005c06183ed01c63cda061c2db000201fc0e580db1e7e005c18a80791c26385cb9280c3018a21ec43f81450c9d038e0948f088087000479f8f3901c613f479d807f1e36010400b819100863cf20c8c0011e7e3ce407184fd1e76005c3f284ce81c73ce403f801703ea038c11d86e910c2064459091cf0d02188c1c485e08477000479f807f1e723c6c02080171e7a0b8c021c7e710461e9416a8f41244a183448c80431de507d678d8f330a1e0fbc5458919238a1ab2071c07f1e363ce402080011e7e1b7c3a6807901c60d8c5438a8b286e1e8c48c89210b12471490d8f3b08da17240c88f3d0f4a0b547a0860d2e523bca0c8c8612301038e07181838dd221848e740e39e720b8c03f8f1b002e01e41948a7b14aa17245468895104901fe0008017060601fc79c897d01c501fe03f80011e7e005c1818ee70dee1d3402a83bd090a3bec50d8f33070e4b3415187450576208c79e8f1f0f621c0c3d293e91e763d047798895234901fe0008f3f002e01e427b80e31e72060c1c392cd2bbe0a8c16482bb08de208c79e8f1f0b121c0c3d293e91e763d04779889500fd060e27b80e31e7201540008f3f002e0c0c77386f705021d3416d8f3307de286c14d8efb07161774b7b89690d7e115a071c0011e7e005c1818ee7017a00ec52d841913c223442e491c52bbe140cb924001802e0c1400b800105f63c8a000cf1b0dde005c1838ee7007202f40008f330a1e0fbc0fa81831df6038c0a0841709ee1e041de87491e7208ec172414191aa23448d091c50c7a0a42071c0170fb21f7c3be83bd05c5000600b8f1b0dde000407187dd1e363cf436d8017060e3b9c3c084f70881000600b83071dce02f43a487531e82000478f81411e7a1d7448c91c505ca44a41f491db1e6d0506161801680031d4c7a08017060e3b9c05e955b126646840008f3d2a7a0d8c43094c481c7005c3ec8f1b060e3b9c05e82db0dde01e40de87811e8213dc8e9841680eb005c78d83071dce02f416d89191242471446c841709ee29f4a91955b1e8101365b08122802f3cac07184c11e82013479d801717a23cfa00bc04d1e76139c071804d1e761f5c58380e3009a3cec3eb8079002e149c5468744802f005c79580e3009a3cec03c8e151dce327c0998ef300ea0924253401781c6013479d87d71df605040c884f70a4e147c2918ee71e722c1cad788611e860e0413286e10b96002c00b419182823bec07184c11e82013479d87d700f22a342db84c90a7a3ce40c88f1b0f0a0c247918ee70ea202f4157955b1e3e24e438289c90f210abe15f80e2832329ac5bd8f42828301342738f3a809b038c2608f411e561ebc41187d501c613047a08f2b0f5e208c03c804d0e86161c44c8a26809b013479580791e1205047738a29088a3cdca3582ce809b038c2608f411e7e1d2c79587af00f23c240a08ee714520bf4791804d1e3e1c1449689c90f19013617e8f230dda0134063871100e651ac01581911e6d038e07182e31e5601e479d8f0902823b9c5148f3d0f6e0abc075804f018e208c16c829505320b5c48e897f00e651ac015827085c73cec79e8f390952237a157c2d900f23cac0718f3b02820c24773422b8962237a071cf3d1e5601e416c80e30fb6208c6f287ad1e460c247a08ee7193e0abc09980bd0d3e3ce477986d90aa201fc2db84f70835038e16c829512fe10547958f3d1e7e1ecc16c829505320a5c411807909ce1f3c7a08ab1155a038c11585b3090a290c29e897d05fa555479180b70f1d08ae3a586ff0daa1ecc27b877513e227d443e86b113d23d0c3f592051092587a071cf3f1e823cac3d98e03138e251418d407980f23c8c171822b1e7e0bfc16c80c181823b9c03c8f2304563cfc17f8f1b05c63cac071882309823d043d78f3b05e23d0c371837f093e3bcc0af8f0885e31b9c4308b510b4a2c1a115c2e31e56038c115882285c70b8c79d81731e110b8e03c8f2305f63cfc17b80e310461e9c3d88f41026a3cf2115c7a90f663d042608f3c81c70ccc17182d70f4608ac03c8f2301c60bfc79f80c11dce000c46d85db2a5a) (q (ReplayFast.packedGroup 6 0x2adc37a8485025201240ee85210396144428e8079002626141008ab704362dc42e083ff00e9004e09480130592004c094808d009e00dc19980818fb60c4a01bc129006e02340278013152e0124007808104c201e408c87e7062605d407082d30de2594caf781d7090246dc3148a9a8233048c3f38174811b098409484850dea2ada009c01300f22c1a01bc08100f204a408c804f03960a7401b4013810204a40098119009e0a74046411983ba099c0e5816b0a425552046c01300f204a402781cb006f0c2c28f8a8d064d004e1308129002600dc37a8481103a2aca01bc261025206b2009c01302520b22009c01305d20a14040826100f204a401b800f009204640b0851108d611f423d8327093a048c0d68255105a1cd4046425592fe4ce47ee41ad912e06b20b0c037009e01e40948a8d064e0c4c37882a2823300dc03c8129023209540b0811d08d655c212ac049009e0c9c0ba4119802608a403c8a8d093a147428884d10aa2572c12a860307f100de00982850102098403c8129006e452c159892b0232048424e42b3825201e41308013006e0acc175897e85670acc2a442eb84c20b7444b42b391360d8c907952911ed00de01b82b30696063c4bf922f11350ace7ee897f05ba0e4a01bc87907e64cca009c08104c200dc00982f50d6a1214243977b05d900de0408129006e013c159965305c71f9c18942b3806e0124040826100f204a41598327151a1474288847d08f60bd489f86c50ec20b8c414838d073a18fca4342e3912e25fc1958ff68567013c04081292ca60c4a01bc081025200dc2359566806f00dc03c80810fce0a148a5822f0c9a1c2419380c5951a127409096a2806f0204130812905c625fc01b80c500f21e8c1938a8d093a0bd428e876125490206094801103ba0acc04042e385ba0e52159c2e30022077400c826100f204a4546849d0a4214440e582eb05ce03441808b07011a04bc73386351c3625fa046c12905aa399cb4782b312fe0e5404686f515110c0637584871cce25fcbbd8b0685c7004418042c98fce11aa130c2e3059204a402981dd063614840e582e71496065403c856308c60c8c14d957b05da1034b7d935113a2323413085e313850c8e094831b064e11aa18dc2e30592014c0ee807902520c04546808181da0202180c1dd02520bc4076833306250b8e029851d0bb2120a164c05303ba01e416482e301961f9c54642e380a60b2499381dd02520c9c189816505b10b26525805303ba0b2403c81290a42144423583270fce072c142849d05c621e44958a9307f10b8e24e81cb05c615440918071003601a45be85f70b8208440e042e383960ba414282e307fe17dc300970f06221d3c59642e38602211c4bf42c98252014c0ee807905920b8c29081cb050a0bd489f86b50ec2121c2e0831b093a4a940c488eb22961ddcb51431b80a60b24178c1dd05cb1f9c06542e3951a1214aaa95650539032e094846b01950b2602981dd02520b24290816b090a559413342c980a60774094808083bb1bc40ee40cd8ffe0b2203cc079177d032e1898267009e2f3203cc4630196033428f85210a3a14442d2858f0252072c03c887f10fa0c542b18b4508c61ca4a039313140e1ef43c580df081a0a6c17382e92d8a0b8c2ca83d722f62cf423c8a7e85c71ca42468a7910660f8216ec81d16e101e603c82db8e522d1215fc0d1057701a40934079862a158c3df8a0d132e01e403e808901be10341e8829b2646557c0738fc71c92110c1fc869f20b903360668563057e0aea164c729280e521215fc6f509021ffc029846304a65ecc4589407133e28ac4d984288577033415bc05302522aa40298896819b158c094848509061ad437886f50cfa188c92080cd0396037c20a840d12fe0a6c0dd82e7066a10a43b983d107c20f4c4e040cd890a1bd424186230cfa49042e086f101960c542b1812908c6036c0b59555019a0adc52187730a122694474908b12fe06ec95989c2856f1034157c8730535032e3d1812908d60a8c37886eb0626099c02780cb2aaa166c13c816505a64c1450c42a3890a013c5a842918ee610a213cc16902e60c4c3788b5084cb00e49c580e8847702241e841f580d204ba0dec415157106ae27d8456832318ec17382b708720f120b8c97f163a09c20a2c275172a199209ac2b1056613ec06484570766174a094c29504a5049621d829a81c705c414d40c38666208a03fc867097a182a03cc4b50bd212e203ac1770535010e2c585771621005e00b8001060a01fc79f400180023d0c00b8f1b06fe010c03c8f2300fe3cfc3bd83070fb23b9c79e803900ea123a03fc00110fa3d0a03cc0011e86005c17d84e2808700047a184e3002e0bec0008f431e360dfc37183071dce00e41488919238a010c25b875300f206f479e8ef31e123c8c45588230802160c79d84f71246271c3b383152ac61aa434f8a8d0e5e532c573404380f2208c00b82fb1e463c6c0008f4306fe1b8c1838ee700720a4420085831e76010c7a0855105b9010e00b82fb1e460c1c77380bd00023d0c78d837f0dc600e451f82908003010c791801705ee3c6c03f892111b20be4773803900023cfc07180e90172030a071c0170a021dcc79d80c58fce208a061c0011e7e01fc48f80431e46005c17b8f1b01863bec1be887f10f6248c2ed892111b2) (ReplayFast.packedGroup 6 0x55740bd869d054a452c44582c9065207f403094bb19820b42194d59f16f22092191c2ad0146015a0d7c08101ee145c19585c1090e0124acb8178810303dc193826d04861de43bf81af064604a4237810708e614a428b83291766020444a83dd065626ac159408181ee0c9c1918129020e2b0c040432b87f20a4a194c0f7064e090c3be8b07025202c43a282d8864703dc19382430efa0c6c1918745160d0c8e07b82e5035e1e5c19382430efe1de4136867f114e2d04299826308ba13b4152812d01010c6e05888de85d710ec03a41af81ee0c9c121877d035e19fc5a082eb05ca14cc33084e9265e0ac458c42eb835e2d0407b832704861df41758b09056202c408742eb81ee0c9c121851708e604a40d78b41114e19fc3bf877904da2f0c5a5811b02ae231c26f84fb0e16179a0d7c0f7064e090c3be877f04da0c6c5e184e91696046c08e8117035e18cc05782eb09be04a408384730a521c2c1bc88c7111e00aa0d7c273035d0c6e19380f7056202c446f81292ada041a180cae70ae62dba179c2e905350bc63858b088563090474c870b02222c2415842eb8c6602bc26c42e58ca2196429942c9956e2494022897f056645d431b42b385e62ada158c12903950ab6acb804502f10a968a68b6102f10a8e173829a853b3ab475787ab1d650a4628683af0f5642fc1f590d284c3126408d855a848704a4189409d85ce027210dd14d025d07767568e47026638d20ccc1990f2e2c420edc275006505ae7d981311ef9027627d809c82331a04bbb82ec810302c40bc403788ba2922016c6f10dd603aa006d05b20be245482e4001801a00dc00085a9104604fc016869f112a22c406f83d107be0a44828402d806e000409f811900021a7c06f86f1005a00dc00085a9027e46c43c0875501021a5c33240cb881a0236268829a81031bc401b80010b5204fc3c087492c82020417d83070b5613d426484cb0252023423b80cb2abe0774126822914c212441b040cb881a0a6c11480e71f4e3bbc7cd8f571f2e272c05e86c0811b00dc00085a9027e595404082fb060e16ac27a84cb2c422e640078011024e1054206897f0536295c11482b901ce3e647d58eef1f3616747ab402d806e00042d584f50c06170432e802d1732003c00881270d3e09440738e3c805b000401b85a90cba17142e085ab09ea04fc26484cb02522254046824123e221c4410800f002200b40e58a7111e2049c982821b14ba2d7c552408d90461a7c3ad4081825200dc040400d800200dc09f84c9099604a416a800d03b6076415c86b3011a1a7c104408d80a607ec1de91e10e32108c4bf400d8d3e213a000c037025202340b580cb06520034000408f80a606ec2ee897f147229ba006cae701be003413a81d70996131c107827503ae12ec2638463032a19a41e685c1037617740d9860b12fe5774537400d95ce132c263940f001a208c25d8463009e22c410492f5032a0dc4334846f0799013e4bb83e0801b1074006892f04f1000606f804f006e132c264812905aa02344c2816b01960ca441183c300024124785905d20b640243d2837320be25fc3068fa116b2016c29082f90ee6023c91983d310ad00061e18439009e00dc26584c902520b54152808d130a05ac06583150ac60984803844b048600044b88b2b12fe25441b583a884c30f441e983e080032614000904f200e414422582430daa272c4b88973079e2cac491895103a22bc44e383b10e5d013e01b8129011a26140b580df04c2013c14d84210769013e01b84cb099204a416a808d02d6032c19480df130a107413082790562452425d84c72d8a21cc30680251522013c2218f9e84f337dc1da4261883a12ec2638261001a44d4a4d86031a0a072c43c805308ee11cc733854b12fe0e3434183fe84c3107490f81e30cba560212ad1b70535090e5a683d0844b19341ac421b9c6e38840988e4882d7086c01b816b0b2e147c37884bb04aa170411285d71c461d4c3aa8d8d2cba0e72112c037098e132c046851f02d6165c12a8477061e1704112821b0de212ec09482610486233c33880e105f65484445874684c317044c281d713ae182c4bf884514de1fe489393df16622d4212ac21b0a3e023412a898503ae1cb212ac51f2c421bc4094825512fe23dc51b8e2284ab147cb10821b006e05ac37884c9099604a4711875305aa0e34268843d2395086e01b816b0a3e1bc404684bb099604a413a8225001209545cc800f0022048c10d8e2284ab09d426484c704aa2acc55b881d1661095628f83bd07762cc2121ce6512fd089601b84c9099604a418382d884371d4c6c641dd819e006c112812282d7147c04687db0b6d046637882ac811b00dc26484cb02520c9c16c40818992132c16c40799726182c1218664806f04a4009803702e611ac13c8129002600dc0b48173010100de0098079011a00dc0ee80cb0fce121c3758b71130a12245834037825204642358053006e01e4009898504ea075c9ef8b308233023403c8a8d09021dec172408d80f204a4046804f08f62a343f38080811b01e404682f1151902360ee80cb006e004c03c81290a42147428881cb050a17044c2827503ae04640b0808d028a275c560408d84ea006489f808c82c30fe495641198b8209d40688245064a21cc332408d8fce031201bc049025201e400989850402))) (q (ReplayFast.packedGroup 6 0x7cc03081e10422127400081e32b9601d20f1c5fd0c0e078c26e874504ee3e7a128c02b03e601840f08211093a000426984c301560b1c160829723ae0a9495191870396094414286090e8e0b9c4f382ed29fa2b62152c06103c200ac14b91d703e6127404f80ab0a260bec8ac86b914ee452a14bc07d0056078441180d303e6158c08282bf029623944e99771228e55ea0f0c061000200ac2d0877d25461f9c18981ef00120afc023975904a20784097421183ae127431980b304210a4e4458a4724b5095e0eb82572b960a4c406888d2d450a4e46082ec850349ac35c8071024d09c6000802b09ee557c0738f9714aa3e8a04cc29b14ee55ec206948f0cda254c380890e80c300ac0f98275013201840fe87cf1fe20cba0fec02b130a09d40fe8663110e50ba0fec02b130a1274319827503ae0004583883903fa197495182470c161de41ce84930f4107f60158275130a0baca174061813200ac0f9827500c207f2130c195081a2b4457341fd8b2200ac4c2827503ae2e4ca178663073a291c444854c813307cc015898504ea075c4fe824501321644274854f0aa20e7432a865b148e26b204cc02b03e609d44fe8001007e02643be87e70f9e4e9c0f783dd05d20cba04cc1f313fa00ac4c2827503ae000424e809910e60094bb8812703fa0ba4585409983e600ac4c2849d0c6600fc4fe827503ae00041388845169207f41308099249a0f220fec633005600fc09381fd092a192a01fc01d007d09c60f9802b130a12743198275048a27f40eb800104e202649d3839c81331de41ce845d013200da138c413053618cc000888511123a64aa181fd00420d841308a0b000e0fbc75b42618042004400081ef0396279c16382952e7107f6319802b024e0aec24a809109ba194432c83790a7107ce34f81c981be2254458806510560ed20d7c1d52eea06cc3058835161d05ee00e845d229905e600e8015025d05d6372844081ff02e407440f79de23eec2568fbe81df3bfc7cb81311ebd0206393844080a30fd414d402b80a200ac2c985a7064e2b6c14280ff0102037c20680f705360c4c43982e701de05d4169860d09a254ea077c02b012e028c27d914b0b8e282a028c02b0b4e16945838327052a03bc01585a710460a5c14c897f00a220e414080ff010209c40c88435205e413c3d9905081df2b044bf805101fe00ac2d285630a3e149c379817902ea011c3bc80ef14163344b798ae7079a111c9c740ef974e03ba0bcc02b0de6147c4bf805105020a5c0bc88b5038603fcb9641798056056c3bc85230a3e2b0404085930b4e2e9c50580cf19a24f4435f8e99006e09341d582d680a320e414080ff010200ac2d180ad04260d1c229863501fa08240ea8a4b00a20e2c3e881c722960c9c560817513ce033c50540ff825200ac040816f02e60b62041c1c901fd020601585a70b4a2c1c01585930b4e020c2d285a305e2020407b826d0ef21b9c28985230d6e1cd4a4a85c5006e523c430832b14161ff456d83f501c902063b3871f1046158c18a808081070c9c07b8313052a00ac2d3859301ee00049d385a5160e0c4c0f793ff0dda1cd41ce886101060fcc1764083a492032417640818f7e28344ea951b15cd00ae193802a80ab48cc14d402b81ee042c01581f300aa018621d832e80ab03dc015806104da020402a808304861de43bf81290a52121c22e830b118e007c2e0913d003203543b88ac110de078c1b09538810721cc11482430efe47ec2e0848680ab03dc03080810022012402a801f035e05e2030c0f704da14d4040806106161dfc3ac808308ba05ec008876d03fa028c0d741fd814605e20bdc0f704da14d4030830b0efe35443ac808307ba1174015817b16924e4c130417b810603dc040806106163544015826d10f200944c48157035d020e07b806105ca3544015843b06a219fc197406181ee14d46f2806101ee00acbb8808280c300acbb880f702f6098c197402b81ee02040fe8061005605e403a81af84da090c3bf877908ba21cca0981af04620a4c23f82ff080d0a4e18582d902220d4cb4241af90e609b4121877f0ef21174a0985290a2e04a418582d90e160de4088950307fe2184a01402b81ee06bc01582e700e900ae07b81fd00c2090c3bf826d0ef211746f28293054a19fc3b6941300560986158930505a100ae04080f709d22b74130820b0a6611ec01542a58cfe020407b815701a21e24105955c85270a4c0bd8b4900d20344a09955d0f3e028c0154293815a09ca0fec0f702171df4121406181ee223403088951116221c0fe810b035d093e14a897e821703dc1218de5049e21844328ab7021605e40bd820104e5042e55b82ad01a245fc09683f3054a0e3c085424f81ee093c1218de50efe1de4136808105261b44164871b05a10b2607b824f04da020438e893b2a7605e40bd82730912081c0508b7105c90a4e2e282930c16218ca01863f05a1093e127817902f607fc13942938b8a1afc2fc82a5114507f607b8243111a0184443826d284a49fc24b86d103fa37948bf83f32d8a500c4c3886105a107f607b81ae80c3221c07b8b070cfe090c03084e924fe17fc19581ae80c303dc03081af82520c2a030c77f160e2ecc33f888b110e03dc1368de5035e0b94299880f05260c8c0308bb502f21a740494061ad8a0c8c583888b04da) (q (ReplayFast.packedGroup 6 0xa0414d409987d202621fbc6b905350fd63d193fe8217042c41143f38f46141a08cc3e9023105860b0829a818b1e8c06241ab83560a6a09ac1350535024e3d1809287df1e8c54643eb8f4612721ebc7a32ae10cee19d829a87a71e8c2db43cb8f462c121cec7a307390a9e153829a878b1e8ca8143c38b42208a1b3c36710450efe2d78822876f20b414d43b185361e8c59143af90ee0a6a1d6c7a316c90eae1f4885910450ea63d189a0872b0fa45a443938f462d421c8c3ff05350e2e3d185c280f701ec14d41ed87d207b21c3c7a308e90e0655a829a86f32c3414d43779172208a1b8c3e90e110dbe4a0829a86db24ac14d43698f461832192c3e906490d963d18874834b0fa40d243618f4654aa120c7a304810d7e3d186c286bb295c14d41df83be0a6a1acca7510450d4e1f488ee86a30a6c3d1835c869f1e8c584434d8f463a621a5c45105350d162f8829a8193032414d433588ce208a118c23105350cce2fa8822865f0efc14d4025804a0a6a195c3e908250ca63c9882286471b2c14d43058d8e0a6a17bcff105350bd61f48a7685e30fa41d642ed8f46586a174c3f905350b9e3d18a4685c70fa4a8042c987d25782163d77105350af63d1976a8563568c14d42ada55a0a6a152d68105350a5e3d196548527565414d428f8f4646c213dcad5053509de4bc829a84cb572c14d425789f60a6a128d371053508de957829a845f49ac14d422da48e0a6a114c3e92321089e3d1916c84231e8c98241fd88ae0a6a0f9c3e9227d07be2c8882283c70fa411741e1845a0a6a0e7c7cf104507263e18822838f1e6c41141938f2a208a0c8c741104505d6114829a82431cc441140ff8f461e8207dc3e905e903be3bd882281d31ce441140e5880e0a6a05dc40505350296204829a813b0d3414d407587e60a6a038c353053501861fb829a80430d1414d401da26a0a6a00dc34b0535002621b829a800f0074003877f0036001c000877f001200840158061003e034417b807110aa01d2038c02b000e1dfc0048021003e01c403acb070b1e1a7c268955e80e3001c01580010efe0024010801f230e218c42d8b61248e048a030c77f06bd00862a88240803f1ad4b81801b8532072a004c01b0d3e007400d80070efe00240e5831300024a8c9d386b50056261413a942f111a07f47f893a511164f8407d82f50bf22cc4008802110aa4ba4a9481c7039d0076003877f00120b8a00dc0070efe002418980010392006c37d8b311036094a00dc73b1641002614c8007800200ac030801f000e16842c688232abe01d4090887304e20c1417b80a52546101a003c07501ca027400f8061005602ec09180690012001c00081f300c2007c2c8854f0aa200ac04e812300e201a4039801d274e4a8c07d91870036003c5839487073a0a4c0e081ac803b00743bc8b0708ba521c6b7821329f606b205dc0e50b22208c03080010242001c05d82fb02ea03a47af8f571ec627bc7b082c10586064c77140e9805613dc01d80ff20023e5c07780bd058203a42268ffe81ff00ec372828f088224847cd88d901fd05d601584f71f463db48059027026211047868727059a419205dc0e50b220484003806103e6000427b93a7254656540ba80bb1f46419c80580b904ca5d1a0bad3a7254656544118f731ebe21f45838f7710c2218c7b48a9f06e61e744bf40bb8076039427480010a72199c2c8802b1046034c03081f30ac613dc583817501d202ec05c80bf1c7e38ec7d4887b10fa26347d688e110c218e40a5417588b2235446d91a1051e4044077876f0ed20b34160900f1ffe1c8c3d2827b13c6404c3f58460800f000418282f7274e4a8c00341218056208c069806103e6000427b826d001240cc7b28f9d160e00ec05c883901d223548d0828f2006011c14a902f032225fc1bb8365086a40f4527902c81cb007c03081f3000200ac27b955f01ce12747d18f570efa1f9c3e787e100760c4c7d480091f3a3eac7d388f5084e0af44f880051f32466caa8409d803e00ac00c80110042008c27680e52abe027403a40e58046004400c807509f60b9c43980078b22039403080fb0812001c0e582952bbe209cb96897e800f018400084f7060a282c7148e73000e05d473140e58056208c06980611cd607bc4398a0a803f01840f0801f2a4228c4a168607111a3a2200fc1e100c2078c072806103c2078c14d843d0056163411b81f30ac6007c08291d705da55ec53b840d228e185c12b8af513a22dac0e8924f01120e440f8401f8ac600040f9802b03c2164441180d300c2078c08f8a0911ca0a6c108801f0b1a13dc0a581490112089c9518121081a2e7a113c76705f61efc256872717361104813412183c204842a8854f00c2078c21e82110b2207cc00093a72546461c0e580fb14fe1af436282b9160e521c1ce8839035a10fc0e194ff071d08460f0859103e60184015801f160e0b04163807d1046034c000856303c6047c472814b020a475c1768a77010e2b6412b86a6823f274c8a38ae6803f00ac0f0858d00c2002408f801f03c71ae42a884d0803f039400f411f8032004408f82272eb204ba0f0c06103e6000401584f703c2208c24e80d303c609b4735800920663d9426a80ab09a6130c583903710721b643a380b70835078e03a9771005601840f1807501a20a020f1c2510056) (ReplayFast.packedGroup 6 0x1c01585350252072c15182f30dd647dc9fe8293004e2adc02988dd08ba09fc812867f07ea14dc1ee8a7f012601d4073838f063e3f12013c0070a6a04a4013897f02262b5a013c3631162001c121802b0a6a04a40e582c3059a0a8c17986eb23ee4ff414988dd204a0fd41ee8a7f00ea557c073838d1dee3ec47e28fb31496037c02f83df146900365a084d6800f009c4588007001a2efc09f802b01a600a43c58c77141a0f944cb80df28fe0f42014c02b001a163c09f8bbf000e009c458869f01be0f4411088ff01962cf2013c8950019001e129800d0d3e001c006862f01f203c45e580fd06e9003603588dd005200040138087061e22d440988190c4e0034035800701e200ac0d981b90fd20dec13a806114be0faa014c0070002009c043897f061e22d44098819001a065429280f90ac606fc66886d7082a0c8c57389c30cda1a4c30d89d1249e4fcc57a81350051009e006806b000e03e401a80770112070c48b81c1052a061c0f5881b0132218c0134099805609d42c68270804f171c013802b000e14941f5840d060902260158007006a09d4006806b0a4a03e4078863501fa0dd42e381d50362062410980b307d62b0495240778056001c01a8275001a065407c80f10002158c1868ae7191a4cd49c787ff12fe0a5457981eb0c6a074a01ac00d032a01ac2b1802b00ee0c345738c8d271e25fc069803480ef003400380f900ee5c3c2348ac11e9501de187802b00d60c5c57383cd006b001c33680db0ac600aca7b869313b223a40a6805b00fa274c5048295001a065403580f901e2000427b8669266a1ffc57981eb03d218d48a5803500c21ef43c580c480c31d1424a84dc801b01ac00380db0ac600ac006898504ea075c46e93df00fa2b9c336869313b223a4069814c801b0c3c03b802b000e018403585270a2a1494000800d07d6022446e95af0132225c0cd881510c2118450c409992fe034c0de8fda81130c0c17c88dd035a20e42dc8861113625fc0cd881508be118424b871d0ac20ad40a9400d801a001c030858d01120c0c13840898056001c293806b0b1a23743a28089107218c428a852501f2000427b9033143239ac52a88852b8e400c3328715092a0a6404c825681130c5418b8a1315ce243c2a38952801b01dc015800700c201ac29380db01f203c400084f70bfa180c3038609016a0c3c2ef80890b1a1d1418e84dd229a452c0c68f4b110a221c1578425001902262b1821b15ce19b434989d911d20f44044853f08163c4c3d9886115bd02d646e806a80ef001c07c80f100ee07540ec837480ef01ac173820c80c301ac05a806103ae01da030c00701f203c4187864d000e00ac05a806106060c5429280db01f203c455b8e6712fe0e3406481030b1a1894084941505aa0e949ed4109a3ae203413282c9092a0792081c5630112270c1e7866d29ee1034082836c8193001c181806b0a2a03e4000802b09ee3c347068eff1662216c52a8863290e28cc1f5925b05060eccb4740b580c20c5400380db0ac600ac03dc07d029a239408f406180d6001c29385150a4a03e4078800100560d04326807b016a02ccbe8809b07d6452c40688cf0b8e4cccb2e8a5100c2099c16582952bbe0d4c46e40b5845e02d41b88267052a1b5a05aca1909aa0314097407b800e03e407885270682193411786d7052a0e3456d8b5b059d01de10988dc80d7001c29380f1005607bc58d834100ee01ac03d80b512fe08243f48b9d29d2075410988b1104a20240938b8a816b01ec0358077000e149c58d834103de145429280f901e2000401582750c9a02d416c82cf1062042410180c91da62174bd540b5800e0bf414c80f90a4e2c6c1a080f1005609d4326807b00d601dc4bf81ef0a2a14940008831020606449ef8ae102422e749bb80b482430b5c00380f90a4e0d04078864d27be18d400088b50372216c5194103906209d4326810904060324bd581b928ee040a064cb9d0191042610785fb039e2b049f3407b80d6001c03b852716360d0428a852501f203c4015809b2296171c03d80c99582051203dc06b000e03c429380f900ee07bc292800116360d0404d914b12fe01ec14c82fd019222c440481092fa23a4a084c7e9031620940f3904681932c6c1a0914b03aa25fc31a922f0fd2062c41a80b5882206aa03dc5c70466399c3f48205104a216c0d7406b800e01dc1e18b1b0a4a03e4000802b00f604bc03680c9025e01ac5b1806d130a25fc14c972d135e4f4405a8109106e0f1c21a407b800e00ac4c2807712fe0f0c29384f700f60bf45e781cf082a1b5c4e180891e063c4478a8f1313ba464c4f6407b979e2c6c16c4077800e149c58d8341078607bc07c80f1000200ac14a807b02422f3c03b914b024e26148eb80e70d1901de169898500e601dc34680e709360992090c007005601ec07c8b1b052a0f0c097806d01932f3c168407b96360a5456d80070a4e0d0429280f901e200ac14d8275019201ec04d914b172a171c19240c9800e03e42938b1b068203c4015829b04ea1934292800115760a5456d851505b221444c180e902424f6c0d8914b14ce0d640f680c90b8a05820f6c29507561b14b2581ec85372c6c14a829b000e03c407c852716360d0414a8adb0a4a000455d807b0136452c0f597692c9603ea14dcbcf05b1007e1f4801e8503)))) (q (q (ReplayFast.packedGroup 6 0x16242c5804316962f0c3188acd150629040264061911a00a602f80f1001e001c01580eb0efe2e5c3bc852d01a60a7426d802905ce02140bd8887242a0184a12824d0245018602f8007001e03ac5cb802b01a60a74014808500c2221c90a80f10086076c06f8247081a0a02014c00700be003c075852d172e00ac06984db053a1de4184877f01f2021c01a882b0d3a05ec09787971bfa0c840144087800e00ac0d081150f2e010a042c00700be003c075852d172e00ac06984db053a1de418481f90efe0b9c0bd8061073a0abc560886f05ea0a443c387d1031e01ae28d82d080c3001c02f800f01d614b45cb802b01a6136c297810d17b25cd419080e71f79017e030800700be19fc035810d177e0c1c078807b00ee49fa03dc00f000e00acaaf80e70642071203bc02b2e6a12640914061911a001c02f867f00d604345df802b00ee557c0738895116201ec042849500c102160078007005616243948fcc80f703e402f867f00d62efc03b835f000e18bc4428649111200ac74b810d060e003c3e885c70c160d8438a943b0312228cae782aa80ef017c003806b0cfe043418180f1001e00ac274807702462f64a9b82d480ef017c17c80f922e612641a5805f177e00ac0038bc30b1245cc302860700d63a5c33f810d05f20c0c03b82c104020f2456b82f1055101de02f800722e617fc303867f00d6043431780f1110a4a940f18189041d01ae02f803505f205dc1634035977e19fc00380350055019e2c484de80bf2c6c46e800f0056001c02f81a109121ffc17c858903b60b1c035811900cd01ae003802b00be16240ed81a111ba075c18a80db00f64f7a033c007005609840ed405f8056001c27b805f0aee162c0218a8303322d2c0308985000e2f0c07c800f11ba223456688cf17b10186007800701662d5202fc007006600ac07c800f000e2614059863311be043c26f84710a5614642ff8495061e523c0a240598cae0162026c747009901760078007001a135c31888dc806b09bc12f40279386019432f401b881a0e1a007c177000e00ac0078bbf0036076c13a819117ba22c42c3842e80370c3c00781370216006c17e82c68037003c0138035026e2e5c13382f3003500d600780e8804f003c272401b88ba08b2007c02b003616242bb800700ba00d4013805f03c200ac0ba8123001e00d4013801b0b12162c4468ae716820a9a02fc2af111a039201ac01b004e00d202cc0070cc250ec1838532806b00ac2c480070f2e0c84163955e804f00ac00d85890aee162c00384f7050a0bcc1518129004e1e5c19081270576557c0078495033219fc5a0810d09b21bac237845d056625743a34027825200ac00d85890e16089c5a584e905e600d41518285000e01640ba836f004e0a9455b84730cfe011429a84d905f618cc0704059805616240038bc30b16048c0398069059e0bec812874504ea10bc458403585460a14015801b0b12001c07c82f905fa00d402f870b044e2f0c01380590245009e015801b0b12001c013840e80bf00ac2c480070f2e0c84093805980e60b3a01ac02b0036162400380350f2e37f4190403585fa0a14015801b0b12001c3858227178602a45ec802781c60dbc0c58ab68037001c0138035060e0be4181805f00361ba4375822328760394161888d00c221f485c90992226429c02c911e80c3425485b910f214a446c02cc6a51515006e0138061050e00d4181805f12fe006c3e8805905f20c1c18a80f901b61c7c003802b00ce01ac84a90b70f7e283447382c3214a24c40a4406b80be001c3b7887d21f242e484c80070586429c14684e112324434400888d223d019e4ae806680c3009c01a830300be25fc17c8307071a0e3c3748995000e218446e888d058e0abcb8080a500c250ec525873680cf0a1c003802b071221848c088dd0d021e243128623058e0abc13783c50c9246d202fc363000e017c844837f06d643e40c190e880bf0d8c00383730862060c0ce4035800e00ac01a812901a62ee201ac97f052a009c38f802b006a017c13380d30ece25fc00384f71d5a420486290d50f7e1b945458041286e281448f892122b6259490d83e708da110c3398611219e0e04843405f800e00ac27b81f92e8a034c84090dd21aa21f45458041286e438449088610dd2486c1e2846d0b92040201ac02712fe001c015852b0a321bac08380d31d5a01dc86240278e3e001c01580270ece1b9c01a805f12fe093c185806701a63ab47c090c50f7e00e4502915b00d64354294851700ef0e4417490bb071e54e4867839910c2208422187eb08c901ae00390c509ee1b945459437123e24844b2921b07ce11b422186730c22433c03a908680bf00d402f812900cf001c01580d32101017e003802b01a62eda01ac0270ece1c7c003831502521efc50389bd006a017c430843280bf0d8c00388b11012214c1b98431298a067201ac007005600d40ed802705f61de4373897f112a0abc030805f059a001c27b8f271dd60b8403340618cfe00ac1e28bc5168209bc187845d08aa171404e80a5115a024412b405f800e04a401584f70e1e1c2c93f80e72abe1cdc7ae8fb51f62021420b80bd028100d601382fb058d00a600384f72102295486a4027800e090c01585350252072c17986eb23ee4ff414980270e8a1cd41db897f04720cf443e908a804f) (q (ReplayFast.packedGroup 6 0xc84069801d001e13dc33f810d0086039c0948f5d1f7a3f347d882fb0db61104557401f802a004400e800f000e04a4043867f006a20ac34e801f11be137c23885ff0052072c8fb853701aa13ac53f4029802a00440438035000e20ac00f8797006e003c34e84df0bfe181c46f8471021e19fc28b8665110e00a201bc17702e900a63bc80350056198c12c803f006d007e008808705b600ac2c4800f000e08ec7a740158022007c043801f002219fc00a806f0051005600f8129000e01242fd86010c0a013441f88431106222c02c8015171d016601a867f001e001c015805900ba1b44b19817906b5017600e80070056072c9fe8285057e035439240598cfe0074003830f05661b443908536809b001c01a801d0056216c41e883b106e2adc492830f0da201144bf81cb27fa07ac1c782e3057e0a8c4ff87248093007c01a801102ee08b2023c40d05ed00a600e8007005613a43cb820b0a6611ec097401f82520044059801f000e19fc08680431d2e080418781ff05ce00ac2c480d3001e2b5c55b897f071a1fdc3688029053a01aa014c0b3003e001c33f810d00863a5c16080288087004400e902500f500a61008ab7000e00ac2c48ad712fe0e343fb830f0022007400784f70efe1de436882fb0e0e117410384972abe039c7e68fb11f6a02047ae401f800e00ac059858903b6029c04d8011003a003c46e883904fa08b43ff886d003614d43b397c30cda2aacb7d401b800e00ac09482390275004600e800f000e00ac008801b11ba2234444801f025200a417380b3014e0d1c2c481db008608041878ad712fe069c40a82dd08c20b94a2b83f28087075c917930714960162014c011000e00ac0318114803f007413680070486004444488dd110a006c015801f008616245e18b4b013e02ac318805d00ce013200fc02b01a6007413680111112223400d800703b6045475690cf01360b9c0eb80a70112116c3058557057d006e094801b0022001c01588dd003e16240d081db03ae4f7a00fc129003a003c003801e8037004400e800f000e006c46e801f8c622b3408783f28037004446e801b005200ac2c48011110a22344448049003e001c01580d3008d007e00e800f000e014c24386f1003e4ff405d834707e10126008888d00561624003804900a6121c35d82412726076a024c01d001e001c0158b9114e604cc023c08b03b500a60158589003a003c0038a4b0a6a0ff444684b304620bec4a582890df9006e00888dd04a61a04003802b2eee0682008c0290022007409483f30e2e003c16a401180522254120834d0022011c02480452b3e208455b4011805200740078007005600442e087890c4622248a6801b08de14d458c834e8037061400d4011805209041af801d001e001c01580110a6a0b943bc834f08ba1c54006805f003620aa02fc007002200a400e8535069e1c541af82410ef21174172805f0cfe001cb7580348037081c34e821a80230044014824106be19fc00e8007025209fc24383f30d4212fc389888d110a01e400d805f0b8e027c8a5401b8052004433f801d000e00ac27680250a6e017c32e95ed05f6006c0ee4079972601e42768746802300a444a8241069a19fc00e80070056557c0868545010a0aec034812f09da14cc23788210021021601580290a8a0074aaf80d31056092c1248241011604a413f808507e6170438a8baa8117007400780070a6a136c10e82fb011502160148241003a04a404283f28117001c00782c707da08aa042c00f000e09fc09e40118056557c003882b0cfe043415d808b00220aca014c029010a001c33f801d09d214cc812877f009209fc350806f08c61d9c0158bc30b12082c0978895040222c406980cd251d021633f8007003a13a42998029009201bc2ab867f000e00742748533204a1dfc13f802b110a2224033830f0099019e3bf8023019e11842e291fa80bf081c01a404d858a048a014c79f003a409401482fb062a001c0158885009a00d4415819f058e0cac02f888d0271017e274867f001e001c0158557048a29640338688809b0074812802905f6001c094800f111a013416a9149130e1b4450183b906921b5a026c00f000e09744ca86d100e2261c16a40298252003c16c401d801e017c030801d177e00ac069805f001e001c0149755168900a6094801d168200a402f80f101f2003c003802b034601346fe8557001a2524238845d0131013602f8029034600745df800f000e2f0c35180fe803b021400e805f009a2e5c1a0802901e203e401580910576050c04988b1111a02cc4c284a501ce10bc7ce8fa10aea11144874093809a2cea048c085003a00ac048819701650246003805f009a2e5c0148b2d032602141a080f101f200ac049809110b602641998bc30bfe086a04cc225148222fa049c02b0bf218c40fa83328123003c8dc833510090216007805f00c304a416c401d800e003c02f804d172e00a400e802b03b60184004812927dd0076003802b03b601345cb811501e203e402f83410c9a00a40078061055a00740ba808505fa0b4416c93ef14ce08040ef40858252099a030c05f005204a40d2404d800e00ac03088dd009a076c08a82e701a6075c02f8007219e3ab4ae38089050a00a438a80f9000e02141134089a1520b1a042c5572725013646e883901e203e400780070056) (ReplayFast.packedGroup 6 0x9c5a083df0e3e004c02b83e1005a170433e911112e6281c048802b083a1e2c12e801504f219dc00f808704f60bdc3ff89a6805b001c008802716821c7c009809d003e201c1e6401fa2624dfc50a8a1700fa26748d388810c821914640848b002a137423180668023004c0038057081a0f4400888b107be1884b6f8017003a01dc5038833137a33e442981950ffe201c1ae95a507b5005e02a801480232254003c0070022261431a8022800f001c008898504ea075c573802d00ae018c458806100fe083c029804f003e110c51d8016803f02144e98a09043a092c023801f111a3d4a023c78b008d013e03f8011130a09d40eb841512fe275c03188b115d2410414a8061041e014c573808513a6282430b8007005a015c38f80ad003e1d9c3a59745011e110c02c804f10060c4a02cc78b11621cd404289cf22b627444e6802d0586016474690a31e42092c42f830f02d6182c2ac80e50032228a02cc97f052a185c01686850136092c053902300b1029e3828617005a1a141d183a107363cd40538131043247447bd82f920f9029e7e58e450a81026e7a38ecd220a423c251978b1141023e02b90c5002e4224161828d2432427a03fcae70022261413a81d700c622c4030808513b223a4016805700fa026c053814b061e04145ca942f081a049202cc0d5073e0f6a003c007002209d44c281d700c2008a027c29520820394189401195ce00b40198007009e18cc00880b327a90046573802d0066001c027863301d62d2c00080b3281e137413c8745002222c2027cae7005a00cc00380eb169600040278063116218c43a284dd00fa01fc1da8ae7005a0f4430d805903ee0f640e688f913a225fc92783e103e206541ae407f95ce00b401980070002018c458874501d62d2c31884dd00fa013c1da866d06620f42031c8490045013e573802d081a013a029c0530252018c04780e080c318d43a280b327be03e426f88df0c0a17fc030807e81f303ac0008b4b15d9013e08a898501d60fdc2a8808c8023013c0084007800e0fbc00840f18022001c1eb40ef966e0042075c011000e0f4a074c00707960042072c0072aa9038e5eb801081c3001c24140db800e2f0206bc007029d0356003885681a70ec400840cf8022001c1d640cd8022001c1d440cb967e0042064cb470021031e008800707250316003838b0021030e180801081830da400840bd8022001c1b240bb800e035a05ac00728a502b634a801081570d4400840a9869e004204fc26b0021027600390ec8133430400840938022001c1764091afbe0042045ca210021022600382bd0021021e00382b0810b2a5400840818022001c14b407b851e004203cc217002101de963801080e7574c00840718022001caa6406fa4d20042035ca9d0021019e4d9801080c7001c9d14061800e0ef202fc211002101763d6801080b344b40084057862e004202ac773002101360038acf002101262b48010808715ec008403f8f6e004201bc7b1002100d62bf80108063160c008402d8b160042015c7bb002100a60038682804f1ca400840258b0a0042011c8dd0021007e3de8010803b1efc008401b800e355a009c0110b060052004c00900a9004606f96df177e2b9c59d88b10026006c092801103ae0ab4157817504a20cbc16380d10526037c30c96e713a226f41f0883307aa28f42aa83cc80232efc0098011130a006c008808d038e049415780250501006e5df849b0027037c59d88b100222efc13a947a8023001c06f80110186004c03e801b177e2cec458842f00ca10ac0568027003a0d545e4816513260c4c14a81708037006c5df849a8037037c00880c3024a48f2009c01b0186008c00980290252007c169402981be008c00880131e1a41942578033077e2f240e78b3b20ce22c443e840d00ca2f540468b2f036a264a009c0c30022037c00990330892412a009c00700261bac0bf80f30909007e00380110186004c0948181003e05f40bf80ef27e2071c0d280c700e60954096402381be004406195c50022037c01184ad00523c2a011c011004600cc06f8bcf20b600a659d88b100ca103409283b48047030c00880df095612a47828f110892030200fc007005a060200ec0330af202c200dc0c317ba0182008c0df000e006c12d8011167622c430c868b02ee0ed4214821f0cd60f8434881a906f22f544e8897f16de1e2c4de85eb24dd006e003842900221a2c139801d02ee36cc4e6895f0036339c9fc81050f160bda00ec17700221a2c139801f046e054400e401f800e10a40088b3b1162006c30c866b0ace58f44e689d112a226f492780110d1609cc11e817707a20f84071883303a24944681913111da0ce4018401d868a038c5ea807103920d9c194401b96de00443458273023a0dda00ac007085100465df8ae6801f0a7c02b4007800e007458d810a800f004400780070056005400f801b284a1e5c93f85890c0e181401181db11ba12249ef8213045a08a4525824b072a0e9a011c007002249fc24b85ff284a007433f9025021a1dfc03b8023019e523c540401b803e001c01580292abe006c33f810c8037007c01580150052557c0eb803f0a8a0044007800705ce2374244883927be084c116822904960e541d3839d0c96006c37a8abc80530044003802b02ee0c8401482f703b500a6003802b0022))) (q (ReplayFast.packedGroup 6 0x37c00280170625001606f80810002001403880a90dde1bc43738019000e166a00cc0012b7e0f3400680150002225404588b0800b037c04080050de61bbc373841512fe002c16c82d1081a0a84b08400581be006410a80050002000c1da801f01be000413483d1082a25fc06f8003076a1034000889517aa22c413c83e115e210b200cc0df000a01343ac86c90102000400183b5004609a41e88415081a25fc0fe8021112a0f844588a2d062a006414a81690615008e06f8003076a000400fc0651689006606f841512fe10343a48001062a015c22480331d8642b414a869905be422406383af126602d48d0896f0079000600a80df082a1034011867700aa0004002897f01a6007c040800b017a009422482952c8e006438f874501da01cc04180f4804b037c000800b247a223405e801f0102103420a897f01a60014011902f01c60a54b23801901121d145c280ed01e605543ab832d01e1007e00a800500020154007c32701be25ac81c400181be001c00a80df004620e4206800300aa00043c5888d04a6034c139827915ce00d48a3809f13a61c7c50484890056024c22490ee8003000c13980df082a10345ea8023107225fc000815d02ae05440748635019a0bbc428400181be10544bf829501be10341578bd5004618d420a897f004a003c00f81bb0052080400080ab1776037c20a897f081a21841c7807500a20c9c18580bb02d219945a98eac803f008c15181e101da029406c91f5070a13cc1dd80890395003e01186350006007c00780a106ad007e0ec809527bd003e18782772296095c15180ed01b213cc19380c4800309dc31a82af1072009c188802d02d205cc000816f017a00bc512800f003d00be13b8635055e07ec0db95c70932007a016c2770c6a0abc41c855d0abe198427884ef092e1264149833b0d9a452a013c15d022e055c08d80bd046a452a012c0150046158c0218631004a02bc0618bc700262c5c094807b02ba05441894025800609ca00bc007064d000e06f8003000e098c17583272479000e57380df081a005c345802310720494163822d0f16005406f803500aa451c04f89d30e3e000c504802b062a11142248098802f037c00a868b004620e401a867700aa015c03589d3081a282400b802a803f095c8a5811709e20a8c0768baf0cc9007600a80430062158c36284ef01962a9c0388111127d006e27a86a10ca62a9a00cc313018e02043739646802f1e2c11640138b321b4a005c327000b001c06f4003800607e417f82fb019d000e00d800306e60012001c00300360dfc002400380361b6c001801d03f23e0a002c1f90006006400d86db00261c7c24f828d123624f4002800b002e223400f816f1ed5005e4468f848017111418c40058db60a3449088cd093e01747c780011f120104002816f15423bb2002c05d1ee9000e00c805d000600940ad816f1f56009417d80030032006c051809702de056c0fc82ff050a0014151914b0db6033c0058ce507ce11144468fa080170df41b5837f1f2a062c7e14005804a000c00d86db02de056c0fc8f57089e02dc0f94003804a006c0fc82ff0eb20bec0098285002e025c05880a3006e009c36d87671eba3f2c3ae844f019e247c49080b7000a002c05f8fd3142223648a580dd06fe000c7c987f1031620443f68fc0803700940588759004a005c00c805d03f20bfc0098027005a425c7bd9091005e41ec01c801b1f6100e6009802d004a00de0ab804a805f1d6400b82ff212207e47bd803b05f6033c0369331111a0e5c8479089088a10c41f1895912c222cc1f383fb005e3ec2016c0250032017417f816f202600940b782fb111a48f406f401b807622ec1fd401983f20bfc17d80130e3e0064840800120fe006c78c84ad0b3200b40af82d3018254ec4a5808c805b000483f8f19095a3de47d7841f11aa232cb84401b85f6006417f8013210205bc801401983f2006417d80131f02006c772816f1ec9006e17d801903f2004c7c080011efe12b4944805b1eb2057c7b240198eb20bec38f80190036005c26d401b805a02dc00d402d8db6113a00dc2fb000202e400d8fbb02be40ca00dc0b9000a1c7c17d80190002006c25680f702be3c1200dc2ff0eb20bec2cc92891de2057c169805f2a7603ec046401983f20bfc17d80cf0db6007400982fb0eb2005c00c86db00363ef40b78f9c803700e40fc82ff05f60a140ad80d121c20dfc14584a112320014005894700d203747f980452296062c85d87ed005e0d0a00cd0d502b63eea009c03f0032006c17d875905fe07e401680171efe41fc00986db006e127c7dd8157206500de1b990c2805b006c012c71f003f0bfc17d82d88037007c00d812924a5006e01f8019006e007c86c81290626158c0098163005a009406d80430f12006a016c0130161007e0098326803b02e42274019802612a42b1871f08c60c6a006cb4b0019005e378804c801313d406b40078012001c2068383082a25fc0d48279052a2254458801500aa00c402b801710660f5404889c112e225cc4ba8081025626f4504806f147a0074059871f01de03248a480e7057208fc00c859f1811005e004840d082a25fc0d483e080231bc403d80710da500261e88007112a5b7c00b88b107be004c003805700222704aff82fb081a0024137947a8023103400380111162) (q (ReplayFast.packedGroup 3 0x37c0008005000e48f400a804300622c4c329804916de2234009400781be001c006841512fe002c1e0400d802a00040028031008601242b1800d02da2dbc0088146801b005400280430062158c000800f02ae005c0088bbd001a1b9c0384017802a00140248b6e801f001c09480c70dce0b62003c0150002001401882690092058c0b3800706120b643738089003a2dba003c01501be00142b18055000e111422490ef111a01e2003c01500aa432400a80df000a00c4021841512fe2eec1e88745067d00160028017001e005406f80550002001c0b383371381003e00a80df00aa0014003800e802f037c20a897f052a) (ReplayFast.packedGroup 1 0x1501be000400180050ac600c402180491682001c3c4800b16de0ed400d8b4b00ca056426f88b100122f1c43082b68017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40327 : (runProg 6 (evenMask 217) (s40327,get4 s40327 0) p40327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 15] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 Z2947 62),(R Z7294 u16 16),(R u1 Z3 1)⟩,⟨Z602,Z3825,Z602,Z602⟩,⟨(R Z1513 u94 94),(R Z5061 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2233 107),Z5818,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z150,(R (R u62 Z3179 62) u64 64),Z7428,Z150⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4168 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R Z5174 u78 78),Z1778,Z1778⟩,⟨(R u109 Z2360 109),Z6306,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3437,(R Z7763 u92 92),(R Z297 u78 78)⟩,⟨Z1131,Z4596,Z1131,Z1131⟩,⟨Z1959,(R Z5483 u22 22),Z1959,Z1959⟩,⟨(R u49 Z2578 49),(R Z6765 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,⟨(R u30 Z1326 30),(R Z4913 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2064,Z5601,Z2064,Z2064⟩,⟨(R Z2781 u126 126),Z6976,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2993 u126 126),(R Z7320 u16 16),(R u65 Z28 65)⟩,⟨(R u45 Z633 45),Z3864,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1575,Z1575⟩,⟨(R u43 Z2252 43),Z6014,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z178,(R u128 Z3308 128),(R Z7528 u92 92),Z178⟩,⟨Z927,(R (R Z4372 u23 23) u87 87),Z927,Z927⟩,⟨Z1840,(R (R Z5230 u23 23) u87 87),Z1840,Z1840⟩,⟨(R Z2483 u111 111),Z6434,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z344,Z3495,Z7843,Z344⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z4756 u78 78),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z1982,(R (R Z5517 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2633,Z6800,Z2633,Z2633⟩⟩,⟨⟨Z472,Z3675,Z472,Z472⟩,⟨Z1368,(R Z4955 u22 22),Z1368,Z1368⟩,⟨Z2087,Z5629,Z2087,Z2087⟩,⟨(R Z2836 u87 87),(R Z7060 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u107 Z3041 107),(R Z7345 u16 16),(R u1 Z45 1)⟩,⟨Z750,Z4007,Z750,Z750⟩,⟨Z1625,(R Z5124 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2304 45),Z6118,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3337,(R Z7644 u92 92),(R u1 Z206 1)⟩,⟨(R u84 Z1021 84),(R (R Z4400 u23 23) u87 87),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1869,Z5271,Z1869,Z1869⟩,⟨(R u113 Z2513 113),(R Z6542 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z369,Z3548,Z369,Z369⟩,⟨Z1278,(R (R Z4816 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2009,(R (R Z5542 u23 23) u87 87),Z2009,Z2009⟩,⟨(R u84 Z2672 84),(R Z6845 u92 92),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z507 u78 78),Z3722,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1407 u92 92),Z4979,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5708,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z7122,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3089 128),(R Z7375 u16 16),(R u1 Z92 1)⟩,⟨Z811,Z4088,Z811,Z811⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5144 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2326 109),Z6226,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z262,Z3393,Z7676,Z262⟩,⟨(R (R Z1065 u22 22) u23 23),Z4470,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1889,(R Z5433 u22 22),Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z6694,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z389,Z3599,Z389,Z389⟩,⟨Z1306,Z4852,Z1306,Z1306⟩,⟨(R Z2048 u111 111),(R (R Z5572 u23 23) u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2725 113),(R Z6918 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1434 u20 20),Z5012,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2203,Z5765,Z2203,Z2203⟩,⟨(R u128 Z2883 128),(R Z7180 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u62 Z2959 62),(R Z7299 u16 16),(R u1 Z11 1)⟩,⟨(R Z612 u92 92),Z3829,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1517 u94 94),(R Z5067 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2240 107),Z5954,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z159,(R u128 (R u127 Z3242 127) 128),(R Z7447 u92 92),Z159⟩,⟨Z883,Z4210,Z883,Z883⟩,⟨Z1782,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1782,Z1782⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6350,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z305,Z3454,Z7799,Z305⟩,⟨Z1140,Z4636,Z1140,Z1140⟩,⟨Z1966,(R Z5496 u22 22),Z1966,Z1966⟩,⟨(R u49 Z2591 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z4917 u78 78),Z1343,Z1343⟩,⟨Z2068,Z5608,Z2068,Z2068⟩,⟨(R Z2786 u126 126),Z7019,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2997 u126 126),(R Z7326 u16 16),(R u65 Z32 65)⟩,⟨(R u109 Z660 109),Z3875,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1598 u23 23) u63 63),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u107 Z2272 107),(R Z6038 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z182,Z3317,Z7572,Z182⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4379 u23 23) u87 87),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1849,Z5236,Z1849,Z1849⟩,⟨(R u49 Z2495 49),Z6462,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3501,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u84 Z1240 84),(R Z4762 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1986,(R (R Z5526 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2645,Z6813,Z2645,Z2645⟩⟩,⟨⟨Z478,Z3683,Z478,Z478⟩,⟨Z1381,(R Z4960 u22 22),Z1381,Z1381⟩,⟨Z2092,Z5647,Z2092,Z2092⟩,⟨Z2844,(R Z7064 u16 16),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3052,(R (R Z7354 u16 16) u92 92),(R u65 Z65 65)⟩,⟨Z755,Z4038,Z755,Z755⟩,⟨(R u30 Z1636 30),(R Z5130 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2309 45),Z6154,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3352,(R Z7648 u92 92),(R u65 Z225 65)⟩,⟨(R u84 Z1028 84),Z4424,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1875,(R (R (R Z5418 u22 22) u23 23) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2517 113),(R Z6554 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3555,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1284,(R (R Z4823 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2021,(R (R Z5546 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2681,Z6858,Z2681,Z2681⟩⟩,⟨⟨(R Z511 u78 78),Z3738,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1411 u92 92),Z4991,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2155,Z5717,Z2155,Z2155⟩,⟨(R u128 Z2871 128),Z7146,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u62 (R u45 Z3111 45) 62),(R Z7383 u16 16),(R u65 Z115 65)⟩,⟨Z821,(R (R (R Z4133 u23 23) u78 78) u87 87),Z821,Z821⟩,⟨Z1754,(R Z5150 u78 78),Z1754,Z1754⟩,⟨(R u45 Z2330 45),(R Z6245 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z272 u22 22),Z3399,(R Z7691 u92 92),(R Z272 u22 22)⟩,⟨Z1077,Z4496,Z1077,Z1077⟩,⟨(R u109 Z1918 109),(R Z5440 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2550 113),Z6723,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z394,Z3608,Z394,Z394⟩,⟨Z1310,Z4859,Z1310,Z1310⟩,⟨Z2052,(R (R Z5578 u23 23) u87 87),Z2052,Z2052⟩,⟨(R u62 Z2736 62),(R (R Z6922 u16 16) u92 92),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z565,Z3795,Z565,Z565⟩,⟨Z1466,Z5016,Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z5774,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,(R Z7186 u16 16),Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2970,(R Z7303 u16 16),(R u65 Z20 65)⟩,⟨(R Z616 u92 92),Z3847,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R (R Z5090 u22 22) u78 78),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u43 Z2244 43),Z5986,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z166 u20 20),(R u127 (R Z3263 u111 111) 127),Z7468,(R Z166 u20 20)⟩,⟨(R Z907 u20 20),(R (R (R Z4315 u22 22) u23 23) u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u107 Z1815 107),(R Z5218 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6394,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z323 u23 23),Z3463,Z7820,(R Z323 u23 23)⟩,⟨(R Z1146 u94 94),Z4696,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1970,(R (R Z5509 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u113 Z2605 113),(R Z6774 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3653,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1356 u92 92) u94 94),Z4924,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2078,Z5612,Z2078,Z2078⟩,⟨(R (R Z2813 u23 23) u63 63),Z7027,(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u43 Z3007 43),(R Z7335 u16 16),(R u1 Z37 1)⟩,⟨(R u30 Z677 30),Z3926,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1604,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1604,Z1604⟩,⟨(R u107 Z2276 107),(R Z6062 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u84 Z186 84),Z3321,Z7612,(R u84 Z186 84)⟩,⟨(R u84 Z970 84),(R (R Z4383 u23 23) u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1858,Z5247,Z1858,Z1858⟩,⟨(R u49 Z2505 49),Z6478,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z354,Z3519,Z354,Z354⟩,⟨(R u84 Z1244 84),Z4773,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1990,(R (R Z5532 u23 23) u87 87),Z1990,Z1990⟩,⟨(R u84 Z2661 84),Z6824,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z488,Z3707,Z488,Z488⟩,⟨Z1385,(R (R Z4966 u23 23) u87 87),Z1385,Z1385⟩,⟨Z2096,Z5660,Z2096,Z2096⟩,⟨Z2852,Z7076,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3073 u64 64),(R (R Z7358 u16 16) u92 92),(R u65 Z69 65)⟩,⟨(R Z772 u111 111),(R Z4062 u22 22),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u128 Z1661 128),(R Z5134 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2314 109),Z6178,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3372,Z7662,(R u65 Z232 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4436,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1880,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1880,Z1880⟩,⟨(R u113 Z2521 113),Z6614,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z381,Z3572,Z381,Z381⟩,⟨Z1292,Z4829,Z1292,Z1292⟩,⟨Z2032,(R (R Z5553 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u49 Z2694 49),Z6870,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3760,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1417,Z4997,Z1417,Z1417⟩,⟨Z2178,Z5732,Z2178,Z2178⟩,⟨(R u128 Z2875 128),Z7160,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R u109 Z3145 109) 127),(R Z7388 u16 16),(R u65 Z125 65)⟩,⟨(R Z825 u78 78),(R Z4138 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1769,(R Z5154 u78 78),Z1769,Z1769⟩,⟨(R u45 Z2334 45),(R Z6262 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z283,Z3413,(R Z7748 u92 92),Z283⟩,⟨(R Z1090 u87 87),Z4536,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5451 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2554 113),Z6736,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z3614,Z398,Z398⟩,⟨Z1317,(R Z4904 u78 78),Z1317,Z1317⟩,⟨Z2056,Z5590,Z2056,Z2056⟩,⟨Z2746,(R Z6927 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R Z587 u16 16),Z3810,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,Z5023,Z1477,Z1477⟩,⟨(R u43 Z2223 43),Z5783,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,Z7200,Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2986,(R (R Z7310 u16 16) u92 92),(R u65 Z24 65)⟩,⟨(R u45 Z625 45),Z3860,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R (R Z5094 u22 22) u78 78),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u43 Z2248 43),Z6002,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z174,(R u128 (R u127 Z3298 127) 128),Z7477,Z174⟩,⟨(R u84 Z922 84),(R Z4340 u22 22),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1828 107),(R (R Z5224 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u128 Z2477 128),Z6418,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z331,Z3488,Z7835,Z331⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R Z4737 u23 23) u87 87),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z1976,(R (R Z5513 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u113 Z2616 113),Z6781,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z463,Z3660,Z463,Z463⟩,⟨Z1361,Z4934,Z1361,Z1361⟩,⟨Z2082,Z5618,Z2082,Z2082⟩,⟨Z2819,(R Z7054 u16 16),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R u107 Z3031 107) 127),(R Z7339 u16 16),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z4002,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 Z1611 127),(R Z5117 u78 78),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2299 45),Z6094,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3325,Z7621,(R u1 Z195 1)⟩,⟨(R Z988 u87 87),(R (R Z4392 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,Z5264,Z1863,Z1863⟩,⟨(R u113 Z2509 113),Z6506,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z3525,Z360,Z360⟩,⟨Z1254,(R Z4810 u22 22),Z1254,Z1254⟩,⟨Z1994,(R (R Z5536 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u84 Z2667 84),(R Z6841 u92 92),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z500,Z3715,Z500,Z500⟩,⟨Z1400,(R (R Z4973 u23 23) u87 87),Z1400,Z1400⟩,⟨Z2100,Z5667,Z2100,Z2100⟩,⟨(R Z2861 u64 64),Z7104,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R Z3078 u64 64),(R Z7371 u16 16),Z88⟩,⟨(R Z776 u111 111),(R (R Z4068 u23 23) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5140 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2322 109),(R Z6194 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3378,Z7669,Z244⟩,⟨(R (R u84 Z1041 84) u92 92),Z4454,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1885,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1885,Z1885⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z385,Z3582,Z385,Z385⟩,⟨Z1301,Z4838,Z1301,Z1301⟩,⟨(R Z2043 u111 111),(R (R Z5562 u23 23) u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2714 113),Z6889,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3764,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1425,Z5004,Z1425,Z1425⟩,⟨Z2199,Z5755,Z2199,Z2199⟩,⟨Z2879,(R Z7174 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u62 (R u30 Z3165 30) 62),(R Z7393 u16 16),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4148 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R Z5167 u78 78),Z1774,Z1774⟩,⟨(R u45 Z2338 45),(R Z6278 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z292,Z3432,(R Z7757 u92 92),Z292⟩,⟨Z1124,Z4560,Z1124,Z1124⟩,⟨Z1949,(R Z5459 u22 22),Z1949,Z1949⟩,⟨(R u113 Z2558 113),(R Z6748 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z402,Z3619,Z402,Z402⟩,⟨Z1321,(R Z4909 u78 78),Z1321,Z1321⟩,⟨Z2060,Z5595,Z2060,Z2060⟩,⟨Z2770,Z6934,Z2770,Z2770⟩⟩,⟨⟨(R Z591 u16 16),Z3817,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1506,Z5038,Z1506,Z1506⟩,⟨(R u107 Z2228 107),Z5797,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),(R Z7251 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 Z2952 62),(R Z7295 u16 16),(R u1 Z4 1)⟩,⟨Z604,Z3826,Z604,Z604⟩,⟨(R Z1514 u94 94),(R Z5063 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2234 107),Z5819,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z152,(R u128 (R u127 Z3238 127) 128),(R Z7434 u92 92),Z152⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4170 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R Z5179 u78 78),Z1779,Z1779⟩,⟨(R (R Z2381 u78 78) u126 126),Z6325,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R Z299 u78 78),Z3439,(R Z7764 u92 92),(R Z299 u78 78)⟩,⟨Z1133,Z4604,Z1133,Z1133⟩,⟨Z1962,(R Z5485 u22 22),Z1962,Z1962⟩,⟨(R u49 Z2579 49),(R Z6766 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3637,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R Z4914 u78 78),Z1327,Z1327⟩,⟨Z2065,Z5603,Z2065,Z2065⟩,⟨(R Z2782 u126 126),(R Z6999 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2994 u126 126),(R Z7321 u16 16),(R u65 Z29 65)⟩,⟨(R u45 Z634 45),Z3866,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1578,Z1578⟩,⟨(R u107 Z2269 107),Z6018,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u84 Z179 84),(R u128 Z3309 128),Z7540,(R u84 Z179 84)⟩,⟨Z934,(R (R Z4376 u23 23) u87 87),Z934,Z934⟩,⟨Z1841,(R (R Z5231 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2490 49),Z6438,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3496,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z4757 u78 78),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z1983,(R (R Z5518 u23 23) u87 87),Z1983,Z1983⟩,⟨Z2634,(R Z6808 u92 92),Z2634,Z2634⟩⟩,⟨⟨Z474,Z3677,Z474,Z474⟩,⟨Z1369,(R Z4957 u22 22),Z1369,Z1369⟩,⟨Z2088,Z5635,Z2088,Z2088⟩,⟨Z2840,(R Z7061 u16 16),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R u107 Z3042 107) 127),(R Z7347 u16 16),(R u65 Z62 65)⟩,⟨Z751,Z4008,Z751,Z751⟩,⟨(R u30 Z1626 30),(R Z5127 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2306 45),(R Z6130 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3339,(R Z7645 u92 92),(R u1 Z211 1)⟩,⟨(R u84 Z1022 84),(R (R Z4404 u23 23) u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1870,Z5272,Z1870,Z1870⟩,⟨(R u113 Z2514 113),(R Z6546 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z372,Z3550,Z372,Z372⟩,⟨Z1279,(R (R Z4817 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2017,(R (R Z5543 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u84 Z2673 84),(R Z6846 u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z508 u78 78),Z3733,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1408 u92 92),Z4981,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5709,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2868 128),Z7126,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3090 128),(R Z7377 u16 16),(R u1 Z100 1)⟩,⟨Z812,Z4100,Z812,Z812⟩,⟨Z1731,(R Z5145 u78 78),Z1731,Z1731⟩,⟨(R u109 Z2327 109),(R Z6234 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3394,Z7678,(R Z268 u22 22)⟩,⟨(R Z1067 u22 22),Z4480,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1890,(R Z5434 u22 22),Z1890,Z1890⟩,⟨(R u49 Z2531 49),(R Z6715 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z390,Z3601,Z390,Z390⟩,⟨Z1307,Z4853,Z1307,Z1307⟩,⟨Z2049,(R (R Z5573 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u113 Z2726 113),(R Z6919 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1435 u20 20),Z5013,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2204,Z5769,Z2204,Z2204⟩,⟨(R u128 Z2884 128),(R Z7182 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2962,(R Z7300 u16 16),(R u1 Z12 1)⟩,⟨Z613,Z3830,Z613,Z613⟩,⟨Z1518,(R Z5068 u78 78),Z1518,Z1518⟩,⟨(R (R u107 Z2241 107) u111 111),Z5962,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R Z162 u20 20),(R u128 (R u127 Z3244 127) 128),(R Z7449 u92 92),(R Z162 u20 20)⟩,⟨(R (R Z904 u20 20) u22 22),Z4232,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1784,(R Z5211 u22 22),Z1784,Z1784⟩,⟨Z2435,(R Z6362 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z309,Z3458,Z7803,Z309⟩,⟨(R Z1142 u94 94),Z4656,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1967,(R Z5499 u22 22),Z1967,Z1967⟩,⟨(R u113 Z2602 113),(R Z6771 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3649,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z4918 u78 78),Z1353,Z1353⟩,⟨Z2069,Z5609,Z2069,Z2069⟩,⟨Z2787,Z7022,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2998 u126 126),(R Z7328 u16 16),(R u65 Z34 65)⟩,⟨(R u109 Z663 109),Z3876,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1599,Z1599⟩,⟨(R u107 Z2273 107),Z6050,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u84 Z183 84),Z3318,Z7583,(R u84 Z183 84)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4380 u23 23) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1850,Z5238,Z1850,Z1850⟩,⟨(R u49 Z2496 49),Z6466,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3505,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1241,(R Z4763 u78 78),Z1241,Z1241⟩,⟨Z1987,(R (R Z5527 u23 23) u87 87),Z1987,Z1987⟩,⟨(R Z2650 u20 20),(R Z6819 u92 92),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z480,Z3684,Z480,Z480⟩,⟨Z1382,(R Z4961 u22 22),Z1382,Z1382⟩,⟨Z2093,Z5653,Z2093,Z2093⟩,⟨Z2846,(R Z7065 u16 16),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3056,(R (R Z7355 u16 16) u92 92),(R u65 Z66 65)⟩,⟨Z758,Z4040,Z758,Z758⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5131 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2310 45),Z6162,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3353,(R Z7649 u92 92),(R u65 Z226 65)⟩,⟨(R u84 Z1031 84),Z4426,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1876,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1876,Z1876⟩,⟨(R u113 Z2518 113),(R Z6562 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3557,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1286,Z4826,Z1286,Z1286⟩,⟨Z2026,(R (R Z5547 u23 23) u87 87),Z2026,Z2026⟩,⟨(R u49 Z2682 49),Z6859,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,⟨Z1412,Z4992,Z1412,Z1412⟩,⟨Z2175,Z5719,Z2175,Z2175⟩,⟨Z2872,Z7152,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u62 (R u45 Z3113 45) 62),(R Z7384 u16 16),(R u65 Z116 65)⟩,⟨Z822,(R (R (R Z4134 u23 23) u78 78) u87 87),Z822,Z822⟩,⟨Z1755,(R Z5151 u78 78),Z1755,Z1755⟩,⟨(R u45 Z2331 45),(R Z6246 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z273 u22 22),Z3401,(R Z7695 u92 92),(R Z273 u22 22)⟩,⟨Z1078,Z4514,Z1078,Z1078⟩,⟨(R u109 Z1924 109),(R Z5443 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2551 113),Z6725,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z395,Z3609,Z395,Z395⟩,⟨(R u30 Z1312 30),Z4861,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2053,(R (R Z5581 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2737,(R Z6924 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z573,Z3797,Z573,Z573⟩,⟨(R u30 Z1467 30),Z5017,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2213 43),Z5775,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,Z7191,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2975,(R Z7304 u16 16),(R u65 Z21 65)⟩,⟨(R Z617 u92 92),Z3854,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R (R Z5091 u22 22) u78 78),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u43 Z2245 43),(R Z5989 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z167 u20 20),(R u128 (R u127 Z3295 127) 128),Z7474,(R Z167 u20 20)⟩,⟨(R Z908 u22 22),(R (R (R Z4316 u22 22) u23 23) u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1818 107),(R Z5219 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6402,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z326 u23 23),Z3464,Z7821,(R Z326 u23 23)⟩,⟨(R Z1147 u94 94),Z4712,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1972,(R (R Z5510 u23 23) u87 87),Z1972,Z1972⟩,⟨(R u113 Z2612 113),(R Z6775 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3654,Z455,Z455⟩,⟨(R Z1358 u94 94),Z4925,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2079,Z5613,Z2079,Z2079⟩,⟨(R u127 Z2815 127),Z7047,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u43 Z3009 43),(R Z7336 u16 16),(R u1 Z38 1)⟩,⟨(R u30 Z688 30),(R Z3980 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u127 Z1605 127),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u107 Z2277 107),Z6074,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3322,Z7613,(R u84 Z187 84)⟩,⟨(R u84 Z971 84),(R (R Z4384 u23 23) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1859,Z5248,Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z6482,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3521,Z356,Z356⟩,⟨(R u84 Z1246 84),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1991,(R (R Z5533 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2662,(R Z6829 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z489,Z3708,Z489,Z489⟩,⟨Z1397,(R (R Z4967 u23 23) u87 87),Z1397,Z1397⟩,⟨Z2097,Z5663,Z2097,Z2097⟩,⟨Z2853,Z7089,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3074 u64 64),(R (R Z7359 u16 16) u92 92),(R u65 Z70 65)⟩,⟨(R Z773 u111 111),(R Z4063 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u128 Z1671 128),(R Z5135 u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2315 109),Z6182,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3373,Z7664,(R u65 Z233 65)⟩,⟨(R u84 Z1038 84),Z4440,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1881,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1881,Z1881⟩,⟨Z2522,Z6630,Z2522,Z2522⟩⟩,⟨⟨Z382,Z3575,Z382,Z382⟩,⟨Z1293,Z4830,Z1293,Z1293⟩,⟨Z2035,(R (R Z5556 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3761,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,Z4998,Z1419,Z1419⟩,⟨Z2195,Z5735,Z2195,Z2195⟩,⟨Z2876,Z7161,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u109 Z3147 109) 127),(R Z7389 u16 16),(R u65 Z126 65)⟩,⟨(R Z826 u78 78),(R Z4140 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1770,(R Z5159 u78 78),Z1770,Z1770⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6266 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z285,Z3417,(R Z7754 u92 92),Z285⟩,⟨(R Z1091 u87 87),Z4538,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1936 109),(R Z5455 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2555 113),(R Z6738 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z399,Z3616,Z399,Z399⟩,⟨(R u30 Z1318 30),(R (R Z4906 u22 22) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2057,Z5591,Z2057,Z2057⟩,⟨(R u62 Z2748 62),(R Z6928 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z588 u16 16),Z3811,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,Z5029,Z1503,Z1503⟩,⟨(R u43 Z2224 43),Z5789,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),Z7232,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2987,(R Z7312 u16 16),(R u65 Z25 65)⟩,⟨(R u45 Z627 45),Z3861,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R (R Z5096 u22 22) u78 78),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u43 Z2249 43),Z6005,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u84 Z175 84),(R u128 (R u127 Z3299 127) 128),Z7484,(R u84 Z175 84)⟩,⟨(R u84 Z923 84),(R Z4357 u22 22),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1833,(R (R Z5225 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u128 Z2478 128),Z6422,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z333,Z3489,Z7837,Z333⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4739,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z1979,(R (R Z5514 u23 23) u87 87),Z1979,Z1979⟩,⟨(R u113 Z2617 113),(R Z6783 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z3671,Z466,Z466⟩,⟨Z1362,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1362,Z1362⟩,⟨Z2084,Z5621,Z2084,Z2084⟩,⟨(R u127 Z2821 127),(R Z7055 u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u107 Z3033 107),(R Z7340 u16 16),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z4004,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1614 127),(R Z5118 u78 78),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2300 45),(R Z6105 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3326,Z7637,(R u1 Z199 1)⟩,⟨(R u84 Z1016 84),(R (R Z4396 u23 23) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1864,Z5265,Z1864,Z1864⟩,⟨(R u113 Z2510 113),Z6514,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z363,Z3545,Z363,Z363⟩,⟨Z1255,(R (R Z4813 u23 23) u87 87),Z1255,Z1255⟩,⟨Z1995,(R (R Z5537 u23 23) u87 87),Z1995,Z1995⟩,⟨(R u84 Z2669 84),(R Z6842 u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,⟨Z1401,(R (R Z4974 u23 23) u87 87),Z1401,Z1401⟩,⟨Z2101,Z5668,Z2101,Z2101⟩,⟨(R Z2864 u64 64),Z7111,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3079 128),(R Z7372 u16 16),(R u1 Z89 1)⟩,⟨Z808,Z4072,Z808,Z808⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5141 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2323 109),Z6206,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3380,Z7673,Z247⟩,⟨Z1042,Z4456,Z1042,Z1042⟩,⟨Z1886,(R (R (R Z5427 u22 22) u23 23) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2526 49),Z6666,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z386,Z3585,Z386,Z386⟩,⟨Z1302,Z4840,Z1302,Z1302⟩,⟨(R Z2044 u111 111),(R (R Z5563 u23 23) u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2718 113),Z6893,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3765,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1426,Z5006,Z1426,Z1426⟩,⟨Z2200,Z5757,Z2200,Z2200⟩,⟨(R u128 Z2880 128),(R Z7176 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨Z139,(R u62 (R u30 Z3167 30) 62),Z7405,Z139⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4150 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R Z5168 u78 78),Z1775,Z1775⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6282 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z3433,(R Z7759 u92 92),(R Z294 u78 78)⟩,⟨Z1125,Z4570,Z1125,Z1125⟩,⟨Z1950,(R Z5460 u22 22),Z1950,Z1950⟩,⟨Z2574,(R Z6754 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z403,Z3620,Z403,Z403⟩,⟨Z1322,(R Z4910 u78 78),Z1322,Z1322⟩,⟨Z2061,Z5598,Z2061,Z2061⟩,⟨Z2773,Z6940,Z2773,Z2773⟩⟩,⟨⟨Z592,Z3818,Z592,Z592⟩,⟨Z1507,Z5042,Z1507,Z1507⟩,⟨(R u107 Z2229 107),Z5798,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),(R Z7255 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u62 Z2957 62),(R Z7296 u16 16),(R u1 Z8 1)⟩,⟨Z606,Z3827,Z606,Z606⟩,⟨(R Z1515 u94 94),(R Z5065 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2238 107),Z5828,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z154,(R u128 (R u127 Z3239 127) 128),Z7438,Z154⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4172 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,(R Z5184 u78 78),Z1780,Z1780⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6334,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z300,Z3451,Z7797,Z300⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨Z1964,(R Z5494 u22 22),Z1964,Z1964⟩,⟨(R u49 Z2588 49),(R Z6767 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z429,Z3639,Z429,Z429⟩,⟨Z1341,(R Z4915 u78 78),Z1341,Z1341⟩,⟨Z2066,Z5604,Z2066,Z2066⟩,⟨Z2783,Z7010,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2995 u126 126),(R Z7324 u16 16),(R u65 Z30 65)⟩,⟨(R u109 Z657 109),Z3868,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1584,Z1584⟩,⟨(R u107 Z2270 107),Z6022,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z180,(R u128 Z3310 128),Z7553,Z180⟩,⟨Z936,(R (R Z4377 u23 23) u87 87),Z936,Z936⟩,⟨Z1843,(R (R Z5232 u23 23) u87 87),Z1843,Z1843⟩,⟨(R u49 Z2491 49),Z6442,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z348,Z3498,Z348,Z348⟩,⟨(R u84 Z1238 84),(R Z4759 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1984,(R (R Z5521 u23 23) u87 87),Z1984,Z1984⟩,⟨Z2639,Z6811,Z2639,Z2639⟩⟩,⟨⟨Z475,Z3679,Z475,Z475⟩,⟨Z1371,(R Z4958 u22 22),Z1371,Z1371⟩,⟨Z2090,Z5640,Z2090,Z2090⟩,⟨Z2841,(R Z7062 u16 16),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u107 Z3044 107) 127),(R Z7349 u16 16),(R u65 Z63 65)⟩,⟨Z752,Z4016,Z752,Z752⟩,⟨(R u30 Z1627 30),(R Z5128 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2307 45),Z6145,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3341,(R Z7646 u92 92),(R u1 Z213 1)⟩,⟨(R u84 Z1025 84),(R (R Z4408 u23 23) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1873,Z5299,Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z6549 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3551,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1281,(R (R Z4820 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2018,(R (R Z5544 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u84 Z2674 84),Z6856,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z509,Z3735,Z509,Z509⟩,⟨(R Z1409 u92 92),Z4987,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5711,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R Z7131 u92 92),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3095 128),(R Z7378 u16 16),(R u1 Z101 1)⟩,⟨Z813,Z4104,Z813,Z813⟩,⟨Z1742,(R Z5148 u78 78),Z1742,Z1742⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6238 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R Z270 u22 22),Z3395,Z7679,(R Z270 u22 22)⟩,⟨(R Z1068 u23 23),Z4484,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1892 45),(R Z5435 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),Z6719,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z392,Z3602,Z392,Z392⟩,⟨(R u30 Z1308 30),Z4855,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2050,(R (R Z5574 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2731,(R Z6920 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),Z3793,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1438 u20 20),Z5014,(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨Z2205,Z5770,Z2205,Z2205⟩,⟨Z2885,(R Z7183 u16 16),Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z2963 62),(R Z7301 u16 16),(R u1 Z18 1)⟩,⟨(R Z614 u92 92),Z3831,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨Z2242,(R Z5966 u16 16),Z2242,Z2242⟩⟩,⟨⟨(R Z164 u20 20),(R u128 (R u127 Z3246 127) 128),(R Z7451 u92 92),(R Z164 u20 20)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R (R Z4313 u22 22) u23 23) u87 87),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u43 Z1789 43),(R Z5216 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2456 u64 64),Z6378,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z315,Z3460,Z7806,Z315⟩,⟨(R Z1143 u94 94),Z4676,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1968,(R Z5500 u22 22),Z1968,Z1968⟩,⟨(R u113 Z2603 113),(R Z6772 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3651,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4922 u22 22),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2076,Z5610,Z2076,Z2076⟩,⟨(R (R Z2809 u23 23) u63 63),Z7023,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z2999,(R Z7332 u16 16),Z35⟩,⟨(R u109 Z664 109),Z3881,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1601,Z1601⟩,⟨(R u107 Z2274 107),Z6054,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3319,(R Z7591 u92 92),(R u84 Z184 84)⟩,⟨(R Z960 u20 20),(R (R Z4381 u23 23) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1853,Z5243,Z1853,Z1853⟩,⟨(R u49 Z2499 49),Z6470,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3506,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1242,(R Z4764 u78 78),Z1242,Z1242⟩,⟨Z1988,(R (R Z5528 u23 23) u87 87),Z1988,Z1988⟩,⟨(R Z2651 u20 20),Z6822,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z484,Z3686,Z484,Z484⟩,⟨Z1383,(R Z4962 u22 22),Z1383,Z1383⟩,⟨Z2094,Z5654,Z2094,Z2094⟩,⟨Z2847,(R Z7066 u16 16),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3061,(R (R Z7356 u16 16) u92 92),(R u65 Z67 65)⟩,⟨Z764,(R Z4052 u78 78),Z764,Z764⟩,⟨Z1659,(R Z5132 u78 78),Z1659,Z1659⟩,⟨(R u45 Z2311 45),(R Z6170 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3357,(R Z7650 u92 92),(R u65 Z227 65)⟩,⟨(R u84 Z1034 84),Z4427,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1877,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1877,Z1877⟩,⟨(R u113 Z2519 113),Z6605,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3559,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1287,Z4827,Z1287,Z1287⟩,⟨Z2028,(R (R Z5548 u23 23) u87 87),Z2028,Z2028⟩,⟨(R u49 Z2688 49),Z6863,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3758,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1414,Z4993,Z1414,Z1414⟩,⟨Z2176,Z5725,Z2176,Z2176⟩,⟨Z2873,Z7158,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u62 (R u45 Z3115 45) 62),(R Z7385 u16 16),(R u65 Z117 65)⟩,⟨Z823,(R (R (R Z4135 u23 23) u78 78) u87 87),Z823,Z823⟩,⟨Z1756,(R Z5152 u78 78),Z1756,Z1756⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6253 u16 16) u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z276,Z3403,(R Z7743 u92 92),Z276⟩,⟨Z1088,Z4516,Z1088,Z1088⟩,⟨(R u109 Z1925 109),(R Z5448 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2552 113),Z6728,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z396,Z3610,Z396,Z396⟩,⟨(R u30 Z1313 30),Z4864,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2054,Z5587,Z2054,Z2054⟩,⟨(R u62 Z2742 62),(R Z6925 u16 16),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z579,Z3799,Z579,Z579⟩,⟨(R u30 Z1468 30),Z5018,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2214 43),Z5776,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),(R Z7192 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2976,(R Z7305 u16 16),(R u65 Z22 65)⟩,⟨Z618,Z3858,Z618,Z618⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R Z5092 u22 22) u78 78),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u43 Z2246 43),(R Z5990 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z172,(R u128 (R u127 Z3296 127) 128),Z7475,Z172⟩,⟨(R u84 Z920 84),(R Z4320 u22 22),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u107 Z1819 107),(R (R Z5222 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6406,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z328,Z3465,Z7833,Z328⟩,⟨Z1201,(R Z4733 u78 78),Z1201,Z1201⟩,⟨Z1973,(R (R Z5511 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u113 Z2613 113),(R Z6776 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨(R (R Z1359 u92 92) u94 94),Z4926,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2080,Z5614,Z2080,Z2080⟩,⟨Z2816,Z7051,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u43 Z3019 43),(R Z7337 u16 16),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),(R (R Z3996 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 Z1608 127),(R Z5115 u78 78),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u107 Z2278 107),Z6078,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z189,Z3323,Z7618,Z189⟩,⟨(R u84 Z972 84),(R (R Z4385 u23 23) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1860,Z5255,Z1860,Z1860⟩,⟨(R u113 Z2507 113),Z6486,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3522,Z357,Z357⟩,⟨Z1247,(R Z4802 u22 22),Z1247,Z1247⟩,⟨Z1992,(R (R Z5534 u23 23) u87 87),Z1992,Z1992⟩,⟨(R u84 Z2663 84),Z6833,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z495,Z3710,Z495,Z495⟩,⟨Z1398,(R (R Z4968 u23 23) u87 87),Z1398,Z1398⟩,⟨Z2098,Z5664,Z2098,Z2098⟩,⟨Z2856,Z7101,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3075 u64 64),(R (R Z7360 u16 16) u92 92),(R u65 Z71 65)⟩,⟨(R Z774 u111 111),(R Z4064 u22 22),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5138 u78 78),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2316 109),Z6186,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3375,Z7667,(R u65 Z237 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4448,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1882,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1882,Z1882⟩,⟨(R u49 Z2523 49),Z6638,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z383,Z3578,Z383,Z383⟩,⟨Z1296,Z4834,Z1296,Z1296⟩,⟨Z2038,(R (R Z5560 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3762,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1420,Z4999,Z1420,Z1420⟩,⟨Z2197,Z5740,Z2197,Z2197⟩,⟨(R u128 Z2877 128),Z7165,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z3150 109),(R Z7390 u16 16),(R u65 Z127 65)⟩,⟨(R Z827 u78 78),(R Z4144 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1771,(R Z5161 u78 78),Z1771,Z1771⟩,⟨(R u45 Z2336 45),(R Z6270 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z286,Z3418,(R Z7755 u92 92),Z286⟩,⟨(R Z1094 u87 87),Z4542,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1939,(R Z5456 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2556 113),Z6740,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z400,Z3617,Z400,Z400⟩,⟨(R u30 Z1319 30),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2058,Z5592,Z2058,Z2058⟩,⟨(R Z2757 u22 22),(R Z6929 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z589,Z3813,Z589,Z589⟩,⟨Z1504,Z5032,Z1504,Z1504⟩,⟨(R u43 Z2225 43),Z5791,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),(R Z7238 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2988,(R Z7314 u16 16),(R u65 Z26 65)⟩,⟨(R u45 Z628 45),Z3862,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1572,(R (R Z5099 u22 22) u78 78),Z1572,Z1572⟩,⟨(R u43 Z2250 43),Z6006,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z176,(R u128 (R u127 Z3300 127) 128),(R Z7502 u92 92),Z176⟩,⟨(R u84 Z924 84),(R Z4359 u22 22),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1837,(R (R Z5226 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u128 Z2480 128),Z6426,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z335,Z3491,Z7838,Z335⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z1980,(R (R Z5515 u23 23) u87 87),Z1980,Z1980⟩,⟨Z2626,Z6787,Z2626,Z2626⟩⟩,⟨⟨Z470,Z3672,Z470,Z470⟩,⟨Z1365,(R Z4953 u22 22),Z1365,Z1365⟩,⟨Z2085,Z5622,Z2085,Z2085⟩,⟨(R u127 Z2827 127),(R Z7056 u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u107 Z3035 107),(R Z7341 u16 16),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z4005,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1617 127),(R Z5122 u78 78),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2301 45),(R Z6106 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3327,Z7638,(R u1 Z200 1)⟩,⟨(R u84 Z1018 84),(R (R Z4397 u23 23) u87 87),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1866,Z5269,Z1866,Z1866⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z365,Z3546,Z365,Z365⟩,⟨Z1275,(R (R Z4814 u23 23) u87 87),Z1275,Z1275⟩,⟨Z1996,(R (R Z5538 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u84 Z2670 84),(R Z6843 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z505,Z3718,Z505,Z505⟩,⟨Z1403,(R (R Z4975 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5669,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),Z7112,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3080,(R Z7373 u16 16),(R u1 Z90 1)⟩,⟨Z809,Z4076,Z809,Z809⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5142 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2324 109),Z6214,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z256,Z3382,Z7674,Z256⟩,⟨(R (R Z1063 u22 22) u23 23),Z4458,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1887,(R (R (R Z5428 u22 22) u23 23) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2528 49),Z6674,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z387,Z3586,Z387,Z387⟩,⟨Z1304,Z4846,Z1304,Z1304⟩,⟨(R Z2046 u111 111),(R (R Z5566 u23 23) u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2719 113),Z6895,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3767,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1429,Z5008,Z1429,Z1429⟩,⟨Z2201,Z5758,Z2201,Z2201⟩,⟨(R u128 Z2881 128),(R Z7177 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨Z141,(R u62 (R u30 Z3176 30) 62),Z7417,Z141⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4152 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1776,(R Z5172 u78 78),Z1776,Z1776⟩,⟨(R u109 Z2356 109),(R Z6286 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3434,(R Z7760 u92 92),(R Z295 u78 78)⟩,⟨Z1127,Z4576,Z1127,Z1127⟩,⟨Z1955,(R Z5461 u22 22),Z1955,Z1955⟩,⟨Z2575,Z6758,Z2575,Z2575⟩⟩,⟨⟨Z404,Z3632,Z404,Z404⟩,⟨(R u30 Z1324 30),(R Z4911 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2062,Z5599,Z2062,Z2062⟩,⟨Z2776,Z6953,Z2776,Z2776⟩⟩,⟨⟨Z593,Z3820,Z593,Z593⟩,⟨Z1509,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2230 107),Z5807,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z7279,Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z2958 62),(R (R Z7297 u16 16) u92 92),(R u1 Z9 1)⟩,⟨Z609,Z3828,Z609,Z609⟩,⟨(R Z1516 u94 94),(R Z5066 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2239 107),Z5843,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z156,(R u128 (R u127 Z3241 127) 128),Z7442,Z156⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4200 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z5187 u78 78),Z1781,Z1781⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6342,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z302,Z3452,Z7798,Z302⟩,⟨Z1137,Z4624,Z1137,Z1137⟩,⟨Z1965,(R Z5495 u22 22),Z1965,Z1965⟩,⟨(R u49 Z2590 49),(R Z6768 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R Z4916 u78 78),Z1342,Z1342⟩,⟨Z2067,Z5605,Z2067,Z2067⟩,⟨(R Z2784 u126 126),Z7016,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2996,(R Z7325 u16 16),(R u65 Z31 65)⟩,⟨(R u109 Z659 109),Z3874,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1594 u23 23) u63 63),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u107 Z2271 107),Z6034,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u84 Z181 84),(R u128 (R Z3316 u126 126) 128),Z7555,(R u84 Z181 84)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4378 u23 23) u87 87),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1847,Z5235,Z1847,Z1847⟩,⟨(R u49 Z2492 49),(R Z6454 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3500,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u84 Z1239 84),(R Z4761 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1985,(R (R Z5522 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2640,Z6812,Z2640,Z2640⟩⟩,⟨⟨Z477,Z3680,Z477,Z477⟩,⟨Z1378,(R Z4959 u22 22),Z1378,Z1378⟩,⟨Z2091,Z5644,Z2091,Z2091⟩,⟨Z2843,(R Z7063 u16 16),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u107 Z3045 107),(R Z7351 u16 16),(R u65 Z64 65)⟩,⟨Z753,Z4036,Z753,Z753⟩,⟨Z1630,(R Z5129 u78 78),Z1630,Z1630⟩,⟨(R u45 Z2308 45),Z6146,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3351,(R Z7647 u92 92),(R u65 Z221 65)⟩,⟨(R u84 Z1027 84),(R (R Z4412 u23 23) u87 87),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1874,Z5300,Z1874,Z1874⟩,⟨(R u113 Z2516 113),(R Z6550 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3553,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1283,(R (R Z4822 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2020,(R (R Z5545 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2675,Z6857,Z2675,Z2675⟩⟩,⟨⟨(R Z510 u78 78),Z3737,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1410 u92 92),Z4988,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5712,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,(R Z7133 u92 92),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3102 u92 92),(R Z7379 u16 16),(R u1 Z102 1)⟩,⟨Z820,(R Z4124 u78 78),Z820,Z820⟩,⟨Z1745,(R Z5149 u78 78),Z1745,Z1745⟩,⟨Z2329,(R Z6242 u16 16),Z2329,Z2329⟩⟩,⟨⟨(R Z271 u22 22),Z3397,Z7682,(R Z271 u22 22)⟩,⟨Z1076,Z4492,Z1076,Z1076⟩,⟨(R u45 Z1898 45),(R Z5438 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2549 113),(R Z6721 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z393,Z3606,Z393,Z393⟩,⟨Z1309,Z4856,Z1309,Z1309⟩,⟨Z2051,(R (R Z5577 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2734,(R Z6921 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z559,Z3794,Z559,Z559⟩,⟨(R Z1439 u20 20),Z5015,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2206,Z5771,Z2206,Z2206⟩,⟨(R u128 Z2886 128),(R Z7184 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z2965 62),(R Z7302 u16 16),(R u65 Z19 65)⟩,⟨(R Z615 u92 92),Z3833,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 Z1525 30),(R (R Z5089 u22 22) u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2243 43),Z5978,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z165 u20 20),(R u127 Z3252 127),Z7462,(R Z165 u20 20)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R (R Z4314 u22 22) u23 23) u87 87),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1807,(R Z5217 u22 22),Z1807,Z1807⟩,⟨(R Z2457 u16 16),Z6386,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z318,Z3462,Z7819,Z318⟩,⟨(R Z1145 u94 94),Z4684,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1969,(R Z5503 u22 22),Z1969,Z1969⟩,⟨(R u113 Z2604 113),(R Z6773 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z4923 u23 23) u87 87),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2077,Z5611,Z2077,Z2077⟩,⟨(R Z2810 u23 23),Z7024,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u43 Z3002 43),(R (R Z7333 u16 16) u92 92),(R u1 Z36 1)⟩,⟨(R Z665 u78 78),Z3898,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u127 Z1602 127),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u107 Z2275 107),Z6058,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z185,Z3320,Z7606,Z185⟩,⟨(R Z962 u23 23),(R (R Z4382 u23 23) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1856,Z5244,Z1856,Z1856⟩,⟨(R u49 Z2502 49),Z6474,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z353,Z3517,Z353,Z353⟩,⟨Z1243,(R Z4765 u78 78),Z1243,Z1243⟩,⟨Z1989,(R (R Z5529 u23 23) u87 87),Z1989,Z1989⟩,⟨(R Z2652 u20 20),Z6823,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z485,Z3688,Z485,Z485⟩,⟨Z1384,(R Z4963 u22 22),Z1384,Z1384⟩,⟨Z2095,Z5656,Z2095,Z2095⟩,⟨Z2850,Z7070,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3067,(R (R Z7357 u16 16) u92 92),(R u65 Z68 65)⟩,⟨Z767,(R Z4061 u22 22),Z767,Z767⟩,⟨(R u128 Z1660 128),(R Z5133 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2312 45),Z6174,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3359,Z7661,(R u65 Z231 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4432,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1879,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1879,Z1879⟩,⟨(R u113 Z2520 113),Z6606,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z380,Z3560,Z380,Z380⟩,⟨Z1290,Z4828,Z1290,Z1290⟩,⟨Z2029,(R (R Z5551 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u49 Z2693 49),Z6869,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3759,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1416,Z4994,Z1416,Z1416⟩,⟨Z2177,Z5728,Z2177,Z2177⟩,⟨(R u128 Z2874 128),Z7159,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R u109 Z3143 109) 127),(R Z7386 u16 16),(R u65 Z118 65)⟩,⟨(R Z824 u78 78),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1768,(R Z5153 u78 78),Z1768,Z1768⟩,⟨(R u45 Z2333 45),(R (R Z6254 u16 16) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,Z3412,(R Z7744 u92 92),Z277⟩,⟨(R Z1089 u87 87),Z4526,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),(R Z5449 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2553 113),(R Z6732 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z397,Z3613,Z397,Z397⟩,⟨(R u30 Z1314 30),Z4891,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2055,Z5588,Z2055,Z2055⟩,⟨(R u62 Z2745 62),(R Z6926 u16 16),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z586 u16 16),Z3800,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1471 30),Z5021,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2222 43),Z5780,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2911 49),Z7196,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2982,(R Z7308 u16 16),(R u65 Z23 65)⟩,⟨(R u45 Z622 45),Z3859,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R (R Z5093 u22 22) u78 78),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u43 Z2247 43),(R Z5991 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u84 Z173 84),(R u128 (R u127 Z3297 127) 128),Z7476,(R u84 Z173 84)⟩,⟨(R u84 Z921 84),(R Z4325 u22 22),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1827 107),(R (R Z5223 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u128 Z2475 128),(R Z6410 u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z330,Z3467,Z7834,Z330⟩,⟨Z1221,(R Z4736 u22 22),Z1221,Z1221⟩,⟨Z1975,(R (R Z5512 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u113 Z2614 113),(R Z6777 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z460,Z3658,Z460,Z460⟩,⟨Z1360,Z4927,Z1360,Z1360⟩,⟨Z2081,Z5617,Z2081,Z2081⟩,⟨(R u127 Z2818 127),(R Z7053 u16 16),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3028 107),(R Z7338 u16 16),(R u1 Z40 1)⟩,⟨Z724,Z4000,Z724,Z724⟩,⟨Z1610,(R Z5116 u78 78),Z1610,Z1610⟩,⟨Z2294,Z6086,Z2294,Z2294⟩⟩,⟨⟨Z194,Z3324,Z7619,Z194⟩,⟨Z982,(R (R Z4388 u23 23) u87 87),Z982,Z982⟩,⟨Z1862,Z5259,Z1862,Z1862⟩,⟨(R u113 Z2508 113),Z6502,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3524,Z359,Z359⟩,⟨(R Z1251 u87 87),(R Z4809 u22 22),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z1993,(R (R Z5535 u23 23) u87 87),Z1993,Z1993⟩,⟨(R u84 Z2664 84),(R Z6840 u92 92),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z499,Z3712,Z499,Z499⟩,⟨Z1399,(R (R Z4969 u23 23) u87 87),Z1399,Z1399⟩,⟨Z2099,Z5665,Z2099,Z2099⟩,⟨Z2859,Z7102,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z87,(R Z3077 u64 64),(R Z7370 u16 16),Z87⟩,⟨(R Z775 u111 111),(R (R Z4066 u23 23) u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1678,(R Z5139 u78 78),Z1678,Z1678⟩,⟨(R u109 Z2317 109),Z6190,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3376,Z7668,(R u65 Z239 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4452,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1884,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2524 49),Z6646,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z384,Z3581,Z384,Z384⟩,⟨Z1299,Z4835,Z1299,Z1299⟩,⟨Z2041,(R (R Z5561 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R Z6885 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3763,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1423,Z5003,Z1423,Z1423⟩,⟨Z2198,Z5747,Z2198,Z2198⟩,⟨Z2878,(R Z7173 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z3151 109),(R Z7392 u16 16),(R u65 Z128 65)⟩,⟨(R Z829 u78 78),(R Z4146 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1772,(R Z5166 u78 78),Z1772,Z1772⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6274 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z289,Z3420,(R Z7756 u92 92),Z289⟩,⟨Z1122,Z4558,Z1122,Z1122⟩,⟨Z1943,(R Z5458 u22 22),Z1943,Z1943⟩,⟨(R u113 Z2557 113),Z6742,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z401,Z3618,Z401,Z401⟩,⟨(R u30 Z1320 30),(R Z4908 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2059,Z5594,Z2059,Z2059⟩,⟨Z2764,(R Z6930 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z590 u16 16),Z3816,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1505,Z5033,Z1505,Z1505⟩,⟨(R u107 Z2226 107),Z5792,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z7246,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2992,(R Z7316 u16 16),(R u65 Z27 65)⟩,⟨(R u45 Z631 45),Z3863,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1573,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1573,Z1573⟩,⟨(R u43 Z2251 43),Z6007,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u84 Z177 84),(R u128 Z3307 128),(R Z7525 u92 92),(R u84 Z177 84)⟩,⟨Z926,(R (R Z4370 u23 23) u87 87),Z926,Z926⟩,⟨Z1838,(R (R Z5229 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u128 Z2481 128),Z6430,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z341,Z3493,Z7840,Z341⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4755 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z1981,(R (R Z5516 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2628,(R Z6796 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z471,Z3674,Z471,Z471⟩,⟨Z1367,(R Z4954 u22 22),Z1367,Z1367⟩,⟨Z2086,Z5628,Z2086,Z2086⟩,⟨(R u127 Z2830 127),(R (R Z7058 u16 16) u92 92),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R u107 Z3037 107) 127),(R (R Z7343 u16 16) u92 92),(R u1 Z44 1)⟩,⟨(R Z749 u16 16),Z4006,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1619 u87 87),(R Z5123 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2303 45),(R Z6107 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3328,Z7640,(R u1 Z201 1)⟩,⟨(R u84 Z1019 84),(R (R Z4399 u23 23) u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1867,Z5270,Z1867,Z1867⟩,⟨(R u113 Z2512 113),Z6526,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z366,Z3547,Z366,Z366⟩,⟨Z1276,(R (R Z4815 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2000,(R (R Z5539 u23 23) u87 87),Z2000,Z2000⟩,⟨Z2671,(R Z6844 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R Z506 u78 78),Z3719,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1404,(R (R Z4976 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5672,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),Z7113,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3083 128),(R Z7374 u16 16),(R u1 Z91 1)⟩,⟨Z810,Z4084,Z810,Z810⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5143 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2325 109),Z6218,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z258,Z3392,Z7675,Z258⟩,⟨(R (R Z1064 u22 22) u23 23),Z4460,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1888,(R Z5432 u22 22),Z1888,Z1888⟩,⟨(R u49 Z2529 49),Z6682,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z388,Z3598,Z388,Z388⟩,⟨Z1305,Z4850,Z1305,Z1305⟩,⟨(R Z2047 u111 111),(R (R Z5569 u23 23) u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2720 113),(R Z6917 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3769,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,Z5009,Z1432,Z1432⟩,⟨Z2202,Z5763,Z2202,Z2202⟩,⟨Z2882,(R (R Z7178 u16 16) u92 92),Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z146,(R u62 (R u30 Z3178 30) 62),Z7427,Z146⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4166 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1777,(R Z5173 u78 78),Z1777,Z1777⟩,⟨(R u109 Z2357 109),Z6298,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z296,Z3436,(R Z7761 u92 92),Z296⟩,⟨Z1128,Z4592,Z1128,Z1128⟩,⟨Z1956,(R Z5482 u22 22),Z1956,Z1956⟩,⟨(R u49 Z2576 49),(R Z6764 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z405,Z3633,Z405,Z405⟩,⟨(R u30 Z1325 30),(R Z4912 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2063,Z5600,Z2063,Z2063⟩,⟨Z2779,Z6975,Z2779,Z2779⟩⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,⟨Z1510,(R Z5060 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z5811,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R Z7293 u16 16),Z2946,Z2946⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40327 ok40327)
