import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 7600770210677578252312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 1062965523287736382) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 8781397866791225835556) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915728511141) (lf 8265069173412979130398) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 8560136001704948105224) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 8560136018197622521894) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940559) (lf 10603749406) (lf 14026940559) (lf 14026940559)) (node (lf 132504104607917) (lf 8855301946572114755638) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 6494019607249497178132) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 8781695110963702595632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959676955) (lf 7084234350616960499728) (lf 3959676955) (lf 3959676955)) (node (lf 33539064487979) (lf 13422755912) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 129754184122416) (lf 2023575) (lf 2023575)) (node (lf 17249001711) (lf 1153049060707205182) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 7379562404179991855128) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151792) (lf 97865662087176) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 8707655926492527198244) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3482023) (lf 1171595) (lf 1171595)) (node (lf 16040468647) (lf 7822284270745919422504) (lf 16040468647) (lf 16040468647)) (node (lf 8560226109437932765320) (lf 93468018163726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712141) (lf 846777896424407082) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46730922074131) (lf 878304194132918326) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094058517) (lf 900822188109135930) (lf 4094058517) (lf 4094058517)) (node (lf 132506252353737) (lf 1153025968144105492) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 1153035865762168882) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120958896783508) (lf 7084306408210998558736) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001528610987) (lf 131955220676686) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 13154844740) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 954873085387358340) (lf 7231862342004387381256) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 8560136017098110894116) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 878288798419763216) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071953479747289230) (lf 113260972589096) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12249124504285802504266) (lf 6936741461720796839950) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503521126143666995278) (lf 8707908131370195288106) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691241495) (lf 1080971125838446656) (lf 3691241495) (lf 3691241495)) (node (lf 11437512780695877238806) (lf 7600959383852160712768) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327672045589) (lf 17181212708) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159701) (lf 1062977067757174888) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 417827) (lf 100065222246416) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 14161412144) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 114361960628286) (lf 1728715) (lf 1728715)) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 94568603549726) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120453701) (lf 8560054936911655288840) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8781713118765142343716) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 864780748853870616) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333661712) (lf 8265096202707324796972) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 936862535504150670) (lf 107762072190996) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1958095) (lf 7674692308155511570480) (lf 1958095) (lf 1958095))) (node (node (lf 1261056275853246472) (lf 1597516) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9076653869361651826838) (lf 123158187999296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 103365502009386) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 8781587031169715273788) (lf 16577781943) (lf 16577781943))) (node (node (lf 10846928731713944436742) (lf 927820693310636048) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1581247) (lf 950357388916310052) (lf 1581247) (lf 1581247)) (node (lf 778271) (lf 129757942218856) (lf 778271) (lf 778271)) (lf 3473695)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 7600815246673852039192) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421873) (lf 1062977069569114216) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876131) (lf 828755800930730020) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111941) (lf 3342697) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812916909) (lf 123155906297886) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311039013061) (lf 7231979435594699227144) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 8560226090190170095654) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027202705) (lf 864783498371137576) (lf 14027202705) (lf 14027202705)) (node (lf 8855301943827363070096) (lf 12214435894) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62127843418129) (lf 8707655917696434176020) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363561) (lf 1153051258790969392) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 6346391609265000529936) (lf 1269899) (lf 1269899)) (node (lf 34638576115755) (lf 14227767372) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 12349489202) (lf 5973385289) (lf 5973385289)) (node (lf 16846348479) (lf 1153055657777070142) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 900803493458673688) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 107761266884616) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 6936777502612443775012) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 12819194023) (lf 105564391079976) (lf 12819194023) (lf 12819194023)) (node (lf 1663051) (lf 103363622961166) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 7674692304856976687146) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268876947) (lf 1008913531129298998) (lf 10268876947) (lf 10268876947)) (node (lf 7852154901) (lf 7822347331036307374138) (lf 7852154901) (lf 7852154901)) (node (lf 1080987069898670280) (lf 93469494558756) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 882808893406216252) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960982613777399822) (lf 7822176171160722800656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150620029082) (lf 131955623329876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 15973417070) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 1153052362329145452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 10201530392) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1630279) (lf 1153011673687425032) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1153024869706203172) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 878304191582781456) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 8855446054063609479208) (lf 1450033) (lf 1450033)) (node (lf 61028197556295) (lf 8707709957593427836942) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1153051258388316202) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282175639) (lf 927851487487967304) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 12349390886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443654356) (lf 140753327554668) (lf 16443654356) (lf 16443654356))) (node (node (lf 1466531) (lf 7379562399781945344016) (lf 1466531) (lf 1466531)) (node (lf 35738356244511) (lf 1507423) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 134153170223166) (lf 1663131) (lf 1663131)) (lf 3457297))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350181) (lf 837756400163045406) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 6936768480020026228744) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1153055656032239652) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600770206283894702214) (lf 10200834072) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 1080958476622889004) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 130851816718356) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 9002857881465015205936) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119307280490633) (lf 14228414548) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 1008916274136842312) (lf 101717107875993) (lf 101717107875993)) (node (lf 581655) (lf 127554758180906) (lf 581655) (lf 581655)) (node (lf 13872496543863466164312) (lf 1153049060572987452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10847144912192639614982) (lf 8265069165716397735952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819325111) (lf 950373882396278832) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457348696) (lf 130857722298476) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 94568200896536) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744817) (lf 78074452492296) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 8707628904894762926116) (lf 1892515) (lf 1892515))) (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 94569274638376) (lf 15906349229) (lf 15906349229)) (node (lf 119310502109321) (lf 1153035862943596552) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 828759099868315690) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 1008913530189774888) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 954863184614424630) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192721) (lf 9002812830075578630164) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 140749837844530) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550660251) (lf 711647911062257680) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559987) (lf 16107044940) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120967257) (lf 114361155321906) (lf 8120967257) (lf 8120967257)) (node (lf 140753999085758) (lf 1153051260133146692) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1122437) (lf 3293509) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 927825091357147160) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 134149546344456) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 846777896021753892) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611021451) (lf 3506553) (lf 11611021451) (lf 11611021451)) (node (lf 16040583339) (lf 8265042157312772997160) (lf 16040583339) (lf 16040583339)) (node (lf 5302214667) (lf 129751902421006) (lf 5302214667) (lf 5302214667)) (node (lf 1080994218402152620) (lf 1153024870108856362) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295441557) (lf 900827140340645946) (lf 14295441557) (lf 14295441557)) (node (lf 7852040213) (lf 8855392020763685584954) (lf 7852040213) (lf 7852040213)) (node (lf 8855446076609906933904) (lf 103365099356196) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1990771) (lf 140750106329148) (lf 1990771) (lf 1990771))) (node (node (lf 87421510402190) (lf 774698305845559312) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548349) (lf 16107110512) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 107764756545596) (lf 680011) (lf 680011)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 7379454321087469649950) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 7010510420318724866056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 8560172045895129923620) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 89619862323216) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 11275272232) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 90169885884436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 1153019372953288752) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282224791) (lf 13423370312) (lf 12282224791) (lf 12282224791)) (node (lf 135802505339063) (lf 12885524544) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 127554489745446) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 9002866895261339729980) (lf 2023543) (lf 2023543))) (node (node (lf 95119098552453) (lf 8855301925681393827856) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691405495) (lf 14161674320) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 129755526299716) (lf 6510321749) (lf 6510321749)) (lf 3408153))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068316686594672508964) (lf 8265006123018195828766) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 57729796874249) (lf 1153018270757289992) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 6936768496512700645414) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44533509398543) (lf 819744752982736926) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686377) (lf 7822257256844736544822) (lf 16174686377) (lf 16174686377)) (node (lf 44535523155985) (lf 6493992585651732906004) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695761) (lf 8781505959779352690736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972861642219094152) (lf 15033720928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565532897432) (lf 8855365006862502707272) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777863) (lf 17181261866) (lf 1777863) (lf 1777863)) (node (lf 2056435) (lf 1153052359107919932) (lf 2056435) (lf 2056435))) (node (node (lf 100616656707719) (lf 116557896908816) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 1098994319367241776) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 17181868148) (lf 141302345441489) (lf 141302345441489)) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 100065759117336) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197695665) (lf 90169080578056) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 828759099465662500) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3309935) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879669903) (lf 102265856147496) (lf 11879669903) (lf 11879669903)) (node (lf 128107132035209) (lf 1153051256106614792) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1153018273038991402) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 107213927415852) (lf 12013756563) (lf 12013756563)) (node (lf 1089971177395601554) (lf 12214796342) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 140749837598740) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419347153) (lf 8707718984583891894322) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1548443) (lf 711647914015047696) (lf 1548443) (lf 1548443)) (node (lf 138001394393267) (lf 116562057658446) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 134152364916786) (lf 8120901657) (lf 8120901657)) (node (lf 17248821441) (lf 8781713142954398154832) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 927825094175735832) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 6493992579054663139336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 140749837729828) (lf 16443580645) (lf 16443580645))) (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (node (lf 16040386703) (lf 1080956277062467624) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162629) (lf 6272631653468280750094) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302001836) (lf 8560172049193664806954) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 123157785346106) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 127554355527716) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1044949475108126800) (lf 16577880243) (lf 16577880243))) (node (node (lf 855771350710796430) (lf 94567664025616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 1098959680724262932) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 130854501072956) (lf 1810643) (lf 1810643)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 8855193846986918133790) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 1153012773199069192) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1153035864822644772) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892722831) (lf 878288798956634136) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446953) (lf 105564659515436) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858267791) (lf 97866467393556) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 1044936280431722544) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330573011789929414664) (lf 123156241842252) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 8855392024062220468288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 17181229094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023667) (lf 8781532987974186729532) (lf 2023667) (lf 2023667))) (node (node (lf 8412490009117514285188) (lf 7822320286348798918672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 2097235) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 129756331606096) (lf 1843421) (lf 1843421)) (lf 3522841))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234469) (lf 109961766567966) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485877768) (lf 1062950676256882696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 846777896155971622) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389090457605750792) (lf 1080953531370700830) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766697) (lf 7379562420672666271798) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192783) (lf 8560027921910960783380) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 8707800048277673082928) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 972878684850651272) (lf 16107462768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 104465416306736) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 8560226103384309628990) (lf 16846250171) (lf 16846250171))) (node (node (lf 15503515783) (lf 131951059927056) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 950373883201585212) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 6936723459416915230756) (lf 140752589652176) (lf 140752589652176)) (lf 3457321))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 8264852997332330070040) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028272) (lf 1071972722542493758) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 1153012775078117412) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432581) (lf 3178857) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686309) (lf 927828392710619166) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035271) (lf 8707709954294892953608) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 8707709970787567370278) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697059465) (lf 13087522846) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751733905) (lf 105565330604086) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388905489) (lf 8707628896098669903892) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363565) (lf 1153049059767681072) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3959644171) (lf 7822104113566684741648) (lf 3959644171) (lf 3959644171)) (node (lf 33539064487963) (lf 1008919572671742028) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108004269683425430) (lf 130853695766576) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17249001663) (lf 8781713133058793504830) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 864774696439644184) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231119024) (lf 12349145096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 9002803831672416895012) (lf 7315726437) (lf 7315726437))) (node (node (lf 1269899) (lf 3506545) (lf 1269899) (lf 1269899)) (node (lf 12819243151) (lf 8265006128515753967656) (lf 12819243151) (lf 12819243151)) (node (lf 8560262138234951729288) (lf 96766553096206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 1062950678538584106) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1677893637) (lf 900827140072210486) (lf 1677893637) (lf 1677893637)) (node (lf 7852236851) (lf 109963645616186) (lf 7852236851) (lf 7852236851)) (node (lf 123709085524113) (lf 1153035863748902932) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 1153051258925187122) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 7379454313390888255504) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 13825409102) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 13960151120) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 1153051262549065832) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 1008889887468552216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1026930679425286276) (lf 8560027915313891016712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 8707709969688055742500) (lf 15906676901) (lf 15906676901))) (node (node (lf 43431850270731) (lf 756694357259911184) (lf 43431850270731) (lf 43431850270731)) (node (lf 1071961176731369614) (lf 8265096200508301541416) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12249124504285802504260) (lf 8707628892800135020558) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1648379043718709326) (lf 1153049059365027882) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 10268893331) (lf 12886237248) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544503480342) (lf 7822320312737077985344) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 64327135043605) (lf 93469628776486) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 1099005864776204392) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351843) (lf 7379535378184181071888) (lf 1351843) (lf 1351843)) (node (lf 105565801365676) (lf 14161428530) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056403) (lf 127556100358206) (lf 2056403) (lf 2056403)) (lf 3375377))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 6863008537417445982238) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259987013) (lf 8707628889501600137224) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 9003074047650059616292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 107212584878104) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124835161333628944) (lf 8855392013067104190508) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1071971074416656526) (lf 114359142055956) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1974385) (lf 8560136023695180660784) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 13826023502) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 104465013653546) (lf 680007) (lf 680007)) (node (lf 13872496543863466164312) (lf 1153035866433257532) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10847144912192706764834) (lf 1008885487811264528) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575583) (lf 950362886474530852) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 130857453863016) (lf 1843297) (lf 1843297)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 1071984268823871592) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925351) (lf 6936741473815424745508) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250925) (lf 1080950780041494558) (lf 15906250925) (lf 15906250925)) (node (lf 128107132035269) (lf 7674701293364533772296) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 1153035864956862502) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559497) (lf 900827139132686376) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 8265069186607118663734) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 9002803822876323872788) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 1153052358302613552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1532059) (lf 6715326490739862650896) (lf 1532059) (lf 1532059)) (node (lf 67624193450027) (lf 1080987063388209228) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901717) (lf 103366038880306) (lf 8120901717) (lf 8120901717)) (node (lf 140754267586798) (lf 1153035866970128452) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 7822320290746845429784) (lf 97318121808009) (lf 97318121808009)) (node (lf 614467) (lf 114358336749576) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 8707664933691781955620) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 11476983951) (lf 900812289551695912) (lf 11476983951) (lf 11476983951)) (node (lf 5302231115) (lf 104463134605326) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 8560136020396645777450) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108257235091) (lf 107214598504502) (lf 117108257235091) (lf 117108257235091)) (node (lf 4093943829) (lf 927843785873408058) (lf 4093943829) (lf 4093943829)) (node (lf 1008921229322158224) (lf 96768029491236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445818464107209818288) (lf 1044938479991849020) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10551960982613777367054) (lf 8264898028930557345808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150619963546) (lf 14228062292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 16376070260) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 1153055660864077932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 10994736873683535806474) (lf 6715371534432717832222) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302198343) (lf 6272640657369000624136) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 8560145024297365651492) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593089371192508422) (lf 1008913528579162128) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416605737) (lf 1008898683561574440) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465414) (lf 1153024868229808142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090831) (lf 6936777509209513541680) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 1080973874818842696) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669491) (lf 927847081589702720) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 103365233573926) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134706416615636) (lf 140753864425588) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1351717) (lf 7600923328666862616592) (lf 1351717) (lf 1351717)) (node (lf 35738356211743) (lf 14161510460) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 17181425726) (lf 2056347) (lf 2056347)) (lf 3522833))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 102265185058846) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 7231916385199915925512) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 6936741474914936373286) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 10939990040) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 131952938975276) (lf 16174686381) (lf 16174686381)) (node (lf 44535523156041) (lf 134150351650836) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 1153024870511509552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428007061) (lf 14228676692) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288604825) (lf 1080973869248512072) (lf 106115288604825) (lf 106115288604825)) (node (lf 974871) (lf 129753781469226) (lf 974871) (lf 974871)) (node (lf 1693419988264484952) (lf 8781713131959281877052) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282306727) (lf 8855364976076177129488) (lf 12282306727) (lf 12282306727)) (node (lf 12819325087) (lf 1044951123838697520) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348688) (lf 134156257230956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 10920940892388331929608) (lf 819738700165857304) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115557171377) (lf 6936615357632695353352) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 9002776810074652622884) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 6936768498711723900970) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 1080971124227833896) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 116560447045686) (lf 133602945163411) (lf 133602945163411)) (node (lf 101553901283135817486237712) (lf 1153019371074240532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347177) (lf 8707709977384637136946) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627475) (lf 7600770206279531741200) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 983116) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288921) (lf 127555295051826) (lf 6510288921) (lf 6510288921)) (node (lf 137455464202430) (lf 8707908152260916215888) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 1008889885857775640) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 17180983304) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1044936279626416164) (lf 7852564517) (lf 7852564517))) (node (node (lf 1417355) (lf 3539321) (lf 1417355) (lf 1417355)) (node (lf 16040419471) (lf 109962437656616) (lf 16040419471) (lf 16040419471)) (node (lf 15772278987) (lf 130851414065166) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152620) (lf 8707718980185845383210) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235077) (lf 102265521111098) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387172460931465236) (lf 954865383637680186) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1080987069898621072) (lf 104464611000356) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577896691) (lf 1062953978012991550) (lf 16577896691) (lf 16577896691))) (node (node (lf 104464276209814) (lf 7822194185559232315408) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362575931) (lf 14161182740) (lf 4362575931) (lf 4362575931)) (node (lf 679963) (lf 114361826410556) (lf 679963) (lf 679963)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 756691603917439006) (lf 15772000427) (lf 15772000427)) (node (lf 13893181639) (lf 8560036922513145774088) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 1153029267752779812) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 107212048367632) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446957) (lf 7822239236948668891180) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858300615) (lf 91269397528596) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 846777896827060272) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 113262784528460) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 8265069192104676802624) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 129753513033766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147507) (lf 1153025970828460092) (lf 8121147507) (lf 8121147507))) (node (node (lf 125905692598437) (lf 105562780467216) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 15570985064) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 134153572876356) (lf 6510321741) (lf 6510321741)) (lf 3424537))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865974057410596) (lf 105563719991326) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 99135754527527676485877828) (lf 9002812823478508863496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 7674638259462424887334) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398537) (lf 878301993499017246) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460881) (lf 8264979114614571089974) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 6567779561946705330196) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 7674728336952530599984) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850667668) (lf 15033983072) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717040758936) (lf 113263120072776) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023641) (lf 97868346441776) (lf 2023641) (lf 2023641)) (node (lf 2056427) (lf 1153055657642852412) (lf 2056427) (lf 2056427))) (node (node (lf 127005875314855) (lf 8855446040869469945872) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564855) (lf 140751649767472) (lf 1564855) (lf 1564855)) (node (lf 1153045214430691536) (lf 6272640672762163413028) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3227943)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 7822257240352062128152) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194305118384) (lf 91268592222216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 6936768495413189017636) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3342703) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468651) (lf 7379562412976084877352) (lf 16040468651) (lf 16040468651)) (node (lf 128107668906121) (lf 81373390077966) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 6936777505910978658346) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 105565599039546) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353743) (lf 8560136008302017871892) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347121) (lf 9002866889763781591090) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1548437) (lf 86871082516496) (lf 1548437) (lf 1548437)) (node (lf 138001394393259) (lf 8855446074954330406990) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272277) (lf 17181327410) (lf 15101272277) (lf 15101272277)) (node (lf 141303419248833) (lf 1153051260938453072) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (node (lf 128105521160329) (lf 113259898847256) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377215173) (lf 828752500516749320) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 7010609514903689986084) (lf 15638241477) (lf 15638241477))) (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (node (lf 16040583311) (lf 11274911784) (lf 16040583311) (lf 16040583311)) (node (lf 100344827939109294114947140) (lf 6936714440123032567822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 8560226092389193351210) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 13087752250) (lf 2080579607) (lf 2080579607)) (node (lf 11437260579116744491030) (lf 1080966173204283450) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1990867) (lf 129753378816036) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 1062963873617641552) (lf 16846315699) (lf 16846315699))) (node (node (lf 303139) (lf 6863008529720864587792) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 14161313828) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810635) (lf 134153036005436) (lf 1810635) (lf 1810635)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 756691606870229022) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 6936741458422261956616) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 8707908128071660404772) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 819744752580083736) (lf 10671480971) (lf 10671480971)) (node (lf 62125695639569) (lf 109962706092076) (lf 62125695639569) (lf 62125695639569)) (node (lf 131405666967695) (lf 12349243412) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958123) (lf 1062950678941237296) (lf 1958123) (lf 1958123))) (node (node (lf 1261056275853262868) (lf 123158389325900) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076653869361651925158) (lf 116561118134336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778329) (lf 96768432144426) (lf 778329) (lf 778329)) (node (lf 16577880247) (lf 1153029269363392572) (lf 16577880247) (lf 16577880247))) (node (node (lf 1026913085091496068) (lf 8265042144118633463824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691372703) (lf 2097363) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 130855843250256) (lf 1810645) (lf 1810645)) (lf 3359007))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 927828389892030494) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 140749837500424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 1044936279760633894) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1225023082331250696) (lf 1080971123556745246) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 97318390276241) (lf 864791189114060854) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412305) (lf 8707601874500905631764) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 8781587024572645507120) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 8855446071655795523656) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 107763951239216) (lf 1728663) (lf 1728663)) (node (lf 17249034487) (lf 1153035866567475262) (lf 17249034487) (lf 17249034487))) (node (node (lf 8486322021408760414342) (lf 9664659472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356260913) (lf 1098994320172548156) (lf 35738356260913) (lf 35738356260913)) (node (lf 140752589619408) (lf 7010510435711887654948) (lf 140752589619408) (lf 140752589619408)) (lf 3162411))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 86871619387416) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223011888) (lf 1062965524495695952) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990885) (lf 6494019616045590200356) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325701) (lf 3211625) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 113260301500446) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 8781496930589865377800) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 1153024869840420902) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456905) (lf 878301994170105896) (lf 11879456905) (lf 11879456905)) (node (lf 132503030800529) (lf 900819989085880374) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192781) (lf 1153014973027663892) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 8781713125362212110384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 83572547584016) (lf 1302683) (lf 1302683)) (node (lf 67624059232307) (lf 1080977167783411788) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777753) (lf 134152230699056) (lf 1777753) (lf 1777753)) (node (lf 17248936127) (lf 1153051259730493502) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 864774699392434200) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620096901296) (lf 103363220307976) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 1153018272636338212) (lf 7852597349) (lf 7852597349))) (node (node (lf 1400971) (lf 3252619) (lf 1400971) (lf 1400971)) (node (lf 16040583345) (lf 8855301938875533361192) (lf 16040583345) (lf 16040583345)) (node (lf 8560262142083443769480) (lf 97866064740366) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429734148749317144620) (lf 140749837778986) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5704458261) (lf 107214598144054) (lf 5704458261) (lf 5704458261)) (node (lf 3422855189) (lf 102262635069498) (lf 3422855189) (lf 3422855189)) (node (lf 132505178546321) (lf 1153055654958497812) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419117745) (lf 1153055656971763762) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10551960965571011592206) (lf 756683907336044560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7010609527555859234970) (lf 8855446078252865290324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564270233) (lf 15570763880) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 1153052362060709992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670170696942895236) (lf 8707601867903835865096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8781496945983028166692) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 878301992559493136) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176731336846) (lf 8855392010868080934952) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1695823) (lf 6936768483318561112078) (lf 1695823) (lf 1695823)) (node (lf 1648379043718676558) (lf 8781713122063677227050) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091763) (lf 8265042170506912530496) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 96768163708966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 140753059119208) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368227) (lf 7822257235954015617040) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1507411) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 129755123646526) (lf 1728667) (lf 1728667)) (lf 3408145))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403964965) (lf 7084369466302363254814) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 1153014972222357512) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1153051257985663012) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 1008913529116033048) (lf 13892706439) (lf 13892706439)) (node (lf 11879686313) (lf 116559775957036) (lf 11879686313) (lf 11879686313)) (node (lf 1071971074416623758) (lf 127553281785876) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856946281) (lf 8707709976285125509168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462601) (lf 1008922877850550356) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719529) (lf 12885884992) (lf 106115288719529) (lf 106115288719529)) (node (lf 778311) (lf 107763548586026) (lf 778311) (lf 778311)) (node (lf 1693419988264583272) (lf 8707908141265799938108) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10847144904496058220550) (lf 1080943082922934288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819325111) (lf 1098994318561935396) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 134155988795496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 756688308335345688) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389105) (lf 1071986467847127148) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 7674611236765148987428) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3195245) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 131951999451166) (lf 12684992677) (lf 12684992677)) (node (lf 114912455598217) (lf 8560145008904202862600) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 8781695105466144456742) (lf 7449960491) (lf 7449960491))) (node (node (lf 936845489248256136) (lf 92369916100648) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3959873587) (lf 113261912113206) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 828760197903564820) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 846777896961278002) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671579283) (lf 6862900443329807499280) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 15033172044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 104465550524466) (lf 5973385241) (lf 5973385241)) (node (lf 140754267586750) (lf 8707908145663846449220) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289445) (lf 900803496411463704) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 127552476479496) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9002812838871671652388) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 7600959370658021179432) (lf 16040419495) (lf 16040419495)) (node (lf 7181279307) (lf 114358739402766) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823917) (lf 8707709972986590625834) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408787) (lf 12215148598) (lf 14295408787) (lf 14295408787)) (node (lf 7852236837) (lf 113262180548666) (lf 7852236837) (lf 7852236837)) (node (lf 1080978823360086160) (lf 97867541135396) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464106941382832) (lf 1062952878501363772) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86441664369572064459407374) (lf 8855193839290336739344) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 131956428636256) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 2097336) (lf 761883) (lf 761883)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3408207) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 6862945487022662680606) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6912860231) (lf 6494001586253917896712) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 1153025969217847332) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 1080953530431176720) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055115281) (lf 123156577386536) (lf 26941055115281) (lf 26941055115281)) (node (lf 100948774286038799349235726) (lf 1153049057485979662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194343) (lf 8707664940288851722288) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 109964249989192) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 1008911876090331200) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 104464745218086) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416615636) (lf 8560145037491505184828) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3020234789) (lf 7822284257551779889168) (lf 3020234789) (lf 3020234789)) (node (lf 34638576148511) (lf 14161526846) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126020867216195738) (lf 114362363281476) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3195157))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477755949) (lf 864777994974527518) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120437257) (lf 7674638242969750470664) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 8560054953404329705510) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854089) (lf 13087473688) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460905) (lf 11543707692) (lf 12953460905) (lf 12953460905)) (node (lf 53331750412365) (lf 17181081620) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 8560145030894435418160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428007049) (lf 1080987068958376032) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495894168) (lf 13422395464) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038938879508502) (lf 130853293113386) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693419988130267224) (lf 9003074060844199149628) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11342766215) (lf 113259361976336) (lf 11342766215) (lf 11342766215)) (node (lf 1564859) (lf 1062965522348212272) (lf 1564859) (lf 1564859)) (node (lf 1585320401457315920) (lf 17181802604) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331913224) (lf 8855256894083166552088) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 141300197728441) (lf 81372987424776) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 1153014974101405732) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879669927) (lf 7379535391378320605224) (lf 11879669927) (lf 11879669927)) (node (lf 128107668971721) (lf 8781695088973470040072) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 8707655929791062081578) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 107213658980392) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 123157516910646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573321) (lf 846777894948012052) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 9002857882564526833714) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 8264852992934283558928) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 8265096221399022469198) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 129754318340146) (lf 8120901705) (lf 8120901705)) (node (lf 17248952545) (lf 8781695128555888640080) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 83570937397272) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 6125057697579801018376) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1062950678135930916) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 12819161231) (lf 927833887450169384) (lf 12819161231) (lf 12819161231)) (node (lf 13893197963) (lf 134149948997646) (lf 13893197963) (lf 13893197963)) (node (lf 131957302050988) (lf 1153025969620500522) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14295408773) (lf 12482723875) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460931350548) (lf 116560715481146) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 696403) (lf 107763145932836) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 1098982775032021054) (lf 16846332147) (lf 16846332147))) (node (node (lf 104464276209806) (lf 8855211853688846254096) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738222026797) (lf 950349691261059092) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 127555966140476) (lf 614427) (lf 614427)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 12550758539) (lf 7600815249972386922526) (lf 12550758539) (lf 12550758539)) (node (lf 15503794375) (lf 8707610875103090622472) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 8560226089090658467876) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671497359) (lf 10939924496) (lf 10671497359) (lf 10671497359)) (node (lf 62125695672337) (lf 100067101294636) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405666967755) (lf 93468420816916) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974511) (lf 855785096081817648) (lf 1974511) (lf 1974511))) (node (node (lf 1253401) (lf 116559171977292) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 927847084408291392) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 130853024677926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147495) (lf 7674728343549600366652) (lf 8121147495) (lf 8121147495))) (node (node (lf 774711505958748292) (lf 900799095412162576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691405471) (lf 15839420524) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 17181474884) (lf 6241820749) (lf 6241820749)) (lf 3473689))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686315) (lf 8855337962174994251806) (lf 11879686315) (lf 11879686315)) (node (lf 99135164195684672269221896) (lf 846777894142705672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404841) (lf 8560081975002093977638) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1225023080250851336) (lf 864780749256523806) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16174817457) (lf 837769594302578742) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 828752501322055700) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 8560172052492199690288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969822186296669536392) (lf 131952335061104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495894168) (lf 8265096218100487585864) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777815) (lf 12349472816) (lf 1777815) (lf 1777815)) (node (lf 2056379) (lf 7674728344649111994430) (lf 2056379) (lf 2056379))) (node (node (lf 12282290311) (lf 123154966773776) (lf 12282290311) (lf 12282290311)) (node (lf 12819292319) (lf 1062965522482430002) (lf 12819292319) (lf 12819292319)) (node (lf 123709823844560) (lf 6494001601647080685604) (lf 123709823844560) (lf 123709823844560)) (lf 3260711)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 101716705222823) (lf 837753101628162072) (lf 101716705222823) (lf 101716705222823)) (node (lf 9445602264933595545776) (lf 93467615510536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1597603) (lf 7674638258362913259556) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 12819243175) (lf 864783492532666408) (lf 12819243175) (lf 12819243175)) (node (lf 8560262142083443769540) (lf 90169483231246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 8707664936990316838954) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7822320309438543102010) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 9002857866071852417044) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 1153025970157371442) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1810581) (lf 6715371526736136437776) (lf 1810581) (lf 1810581)) (node (lf 105015911276715) (lf 123159127523406) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 12617973820) (lf 14564368585) (lf 14564368585)) (node (lf 141303352131776) (lf 1153052360450097232) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 8265096191712208519192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111478853765) (lf 6936714436824497684488) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 7231970443788607258660) (lf 15638241445) (lf 15638241445))) (node (node (lf 94567664795780) (lf 878285499884830736) (lf 94567664795780) (lf 94567664795780)) (node (lf 855780697633505422) (lf 7822347321140702724136) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12249052440094493458500) (lf 8707601871202370748430) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856929871) (lf 8707800044979138199594) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3691192343) (lf 105564055633984) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578662) (lf 131953878499386) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 130852890460196) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1098992670636671056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 7379517363785671557136) (lf 319523) (lf 319523)) (node (lf 12953559227) (lf 14161330214) (lf 12953559227) (lf 12953559227)) (node (lf 2056413) (lf 17181409340) (lf 2056413) (lf 2056413)) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 92369580261406) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 7231889363602151653384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 8781695104366632828964) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 837759151089598488) (lf 113810124955787) (lf 113810124955787)) (node (lf 62126769446929) (lf 11543347244) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405532717199) (lf 103364025614356) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 1098979475960266800) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573011789929414664) (lf 131954482479180) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 8855446067257749012544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 97867943788586) (lf 729159) (lf 729159)) (node (lf 2023655) (lf 8560226102284798001212) (lf 2023655) (lf 2023655))) (node (node (lf 1026915284114751620) (lf 8855337954478412857360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 2097247) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 134154378182736) (lf 794719) (lf 794719)) (lf 3408159))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992683) (lf 10603823134) (lf 12684992683) (lf 12684992683)) (node (lf 114912455614661) (lf 7231970428395444469768) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 1062950678270148646) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956873) (lf 10603487262) (lf 9731956873) (lf 9731956873)) (node (lf 132503030833321) (lf 7600923349557583544374) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434513) (lf 9002749779680795328532) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488242360368) (lf 1153035865627951152) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080595987) (lf 1335416) (lf 2080595987) (lf 2080595987)) (node (lf 34638710399019) (lf 123158724870216) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 114361021104176) (lf 2023623) (lf 2023623)) (node (lf 17249034479) (lf 8707908142365311565886) (lf 17249034479) (lf 17249034479))) (node (node (lf 1384489) (lf 7084261376612771282968) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 950373883335802942) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 7674593222366639472676) (lf 876647) (lf 876647)) (lf 3195179))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 7084306412609045069848) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691421881) (lf 140751650029648) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876163) (lf 6567806592340562624548) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 3309929) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685025453) (lf 116558836432926) (lf 12685025453) (lf 12685025453)) (node (lf 128106595147913) (lf 1153024867827154952) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992018976014504) (lf 8560145025396877279270) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14026940553) (lf 837761900606865448) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 109963377180726) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395921) (lf 6567833605142233874452) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107185) (lf 9003074054247129382960) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269907) (lf 6198817656675055681552) (lf 1269907) (lf 1269907)) (node (lf 67624059232299) (lf 13825065036) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288981) (lf 17181311024) (lf 6510288981) (lf 6510288981)) (node (lf 16846348527) (lf 1153052359242137662) (lf 16846348527) (lf 16846348527)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 105563317338136) (lf 128104447402121) (lf 128104447402121)) (node (lf 1597507) (lf 104462731952136) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 828760198977306660) (lf 7047258181) (lf 7047258181))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 16040468623) (lf 864783495485456424) (lf 16040468623) (lf 16040468623)) (node (lf 8560262142083443753096) (lf 12349194254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 7231970447087142141994) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10182981044251920580612) (lf 954870335600754742) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7852154917) (lf 12482871354) (lf 7852154917) (lf 7852154917)) (node (lf 132506252353681) (lf 91270471270436) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014896) (lf 855787295641944124) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10551960982613777399830) (lf 7600815242275805528080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029098) (lf 123159530176596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778333) (lf 15839199340) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 1153055660595642472) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 8781388844198808289288) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 9002857874867945439268) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 837759150552727568) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176328683662) (lf 116559507521576) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028331806735) (lf 7674692289463813898254) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648378493627318350) (lf 9003074050948594499626) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10268893319) (lf 109964249628744) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957927) (lf 8855337980866691924032) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 97867675353126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443654372) (lf 1099008063799459948) (lf 16443654372) (lf 16443654372))) (node (node (lf 1400995) (lf 102264245534736) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 1728696) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 130854635290686) (lf 2056395) (lf 2056395)) (lf 3440913))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723179) (lf 100066161770526) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874311) (lf 828759097586614280) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 1153052357497307172) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892837519) (lf 1080971123154092056) (lf 13892837519) (lf 13892837519)) (node (lf 12953460909) (lf 123156845821996) (lf 12953460909) (lf 12953460909)) (node (lf 1071970524325265550) (lf 129752305074196) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856946257) (lf 8781496952580097933360) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094446217) (lf 116561319755860) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 927851479636213832) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 114360618450986) (lf 974919) (lf 974919)) (node (lf 1693419988264583256) (lf 8781695117560772362300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88859811120682653817520134) (lf 9664299024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309471) (lf 950362887279837232) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 17181769832) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 92369177608216) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744825) (lf 1099008065611399276) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 8560054952304818077732) (lf 1892547) (lf 1892547))) (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218149) (lf 10604183582) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906181) (lf 8560226073697495678984) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 6567833617236861780010) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 1008898686447255592) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 8855392018564662329398) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843385361) (lf 6936777493816350752788) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 1098979476094484530) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671579275) (lf 7379409277394614468624) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 131949449314380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 107764085456946) (lf 6510288969) (lf 6510288969)) (node (lf 140754267521214) (lf 1153049061109858372) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 109961363914776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 129751499767816) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1153019372147982372) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187979) (lf 3473785) (lf 1187979) (lf 1187979)) (node (lf 12819193999) (lf 7822320299542938452008) (lf 12819193999) (lf 12819193999)) (node (lf 5167996939) (lf 127552879132686) (lf 5167996939) (lf 5167996939)) (node (lf 131957302051044) (lf 8781496949281563050026) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268876933) (lf 13087719478) (lf 10268876933) (lf 10268876933)) (node (lf 7852236821) (lf 8265096210403906191418) (lf 7852236821) (lf 7852236821)) (node (lf 1080987069898670224) (lf 12349374500) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818463007429755056) (lf 1098981675520393276) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 105014032031887) (lf 92368640737296) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227823600260169882) (lf 15033368672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778315) (lf 104466221613116) (lf 778315) (lf 778315)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3440975) (lf 9597689991) (lf 9597689991)) (node (lf 12550774955) (lf 7084306415907579953182) (lf 12550774955) (lf 12550774955)) (node (lf 5302181895) (lf 6936723444023752441864) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 7674728330355460833316) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 1080971122617221136) (lf 9731956875) (lf 9731956875)) (node (lf 62125695672361) (lf 131952670539816) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465358) (lf 1153051256509267982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 9002812845468741419056) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546503) (lf 13423108168) (lf 10671546503) (lf 10671546503)) (node (lf 105015777091735) (lf 105561169952832) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206549) (lf 114360350015526) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443539668) (lf 8707718990081450033212) (lf 16443539668) (lf 16443539668))) (node (node (lf 88255274378863047984037892) (lf 8265006115321614434320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11732417495893935570974) (lf 13959323728) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1810525) (lf 127556503011396) (lf 1810525) (lf 1810525)) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 7600923336363444011038) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 8560081958509419560968) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 828759099599880230) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 837769591349788726) (lf 11879653521) (lf 11879653521)) (node (lf 62127843434573) (lf 6272631656766815633428) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 8707718983484380266544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828746454143238280) (lf 123158389522528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532897448) (lf 8265069196502723313736) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777875) (lf 134151828045866) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 1153051259596275772) (lf 2056315) (lf 2056315))) (node (node (lf 15503532199) (lf 8855391997673941401616) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 1071972721602969648) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474257) (lf 17181818990) (lf 141302345474257) (lf 141302345474257)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 819738703118647320) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728433) (lf 6936642379230459625480) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925283) (lf 6567833613938326896676) (lf 1925283) (lf 1925283))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819243179) (lf 8855274917277769089064) (lf 12819243179) (lf 12819243179)) (node (lf 119311039013001) (lf 1153049057083326472) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846282987) (lf 9002803834970951778346) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322978) (lf 131953610063926) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 1098979474081218580) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 1153024870645727282) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269909) (lf 8855148803294062952464) (lf 1269909) (lf 1269909)) (node (lf 103916399648923) (lf 8855392031758801862734) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 130853829984306) (lf 5973286937) (lf 5973286937)) (node (lf 17248952513) (lf 1153049061915164752) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 128105521225897) (lf 10201169944) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 6272631650169745866760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1098979475154960420) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611021445) (lf 3219847) (lf 11611021445) (lf 11611021445)) (node (lf 16040583335) (lf 1008898681950797864) (lf 16040583335) (lf 16040583335)) (node (lf 1053955576127045770) (lf 17181032462) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307833233580) (lf 7674728333653995716650) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 954846693886673028) (lf 12483584058) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 1008908579166224442) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 114360215797796) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 140750240546878) (lf 16443662515) (lf 16443662515))) (node (node (lf 104464276177038) (lf 774698308798349328) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094124077) (lf 1062965520469164052) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608356753915930) (lf 129754989428796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 15772115115) (lf 8264898036627138740254) (lf 15772115115) (lf 15772115115)) (node (lf 13490512007) (lf 8781397851398063046664) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 8707800041680603316260) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 102266124582956) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858300559) (lf 96766955749396) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 936849889374634032) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261021641035644936) (lf 116561319460940) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135801968418983) (lf 113262583201856) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 134151559610406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 8560172059089269456956) (lf 8121147447) (lf 8121147447))) (node (node (lf 1026915284316102818) (lf 7600959357463881646096) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575611) (lf 16376291444) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 127557308317776) (lf 15101305045) (lf 15101305045)) (lf 3490073))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460059301) (lf 900806794946347038) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527523827993837576) (lf 1044936277747367944) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388489) (lf 1153018272770555942) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225023082331250702) (lf 1008913529518686238) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 16174686353) (lf 102266795671606) (lf 16174686353) (lf 16174686353)) (node (lf 44535523123217) (lf 6936714443421567451156) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129454063665) (lf 8560226095687728234544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972878684850667656) (lf 131954482544752) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532782744) (lf 8855392028460266979400) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728711) (lf 103365904662576) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 8560172060188781084734) (lf 16846315707) (lf 16846315707))) (node (node (lf 15503646887) (lf 1080943083460100112) (lf 15503646887) (lf 15503646887)) (node (lf 1564831) (lf 134154580066420) (lf 1564831) (lf 1564831)) (node (lf 140752589652184) (lf 828753601907441700) (lf 140752589652184) (lf 140752589652184)) (lf 3326247)))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 102264782405656) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231151800) (lf 96766150443016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 8560081973902582349860) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 11879637135) (lf 7600923341861002149928) (lf 11879637135) (lf 11879637135)) (node (lf 7969930299079227113608) (lf 91268994875406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 1153019372550635562) (lf 1941613) (lf 1941613))) (node (node (lf 1677893651) (lf 837769597188259894) (lf 1677893651) (lf 1677893651)) (node (lf 4094058533) (lf 8855337977568157040698) (lf 4094058533) (lf 4094058533)) (node (lf 132505178595473) (lf 1153024868632461332) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 8560226096787239862322) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1810621) (lf 6862945479326081286160) (lf 1810621) (lf 1810621)) (node (lf 105015911211163) (lf 1080977168320561230) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 12752191550) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 1153055658985029712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 8855392002071987912728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026937276696404162) (lf 7010501413119470108680) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 7674692301558441803812) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 734173610343907344) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369638) (lf 8265069178910537269288) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12249124497688531386436) (lf 1153011674090078222) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1648379043718709350) (lf 1153035865225297962) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 2080563219) (lf 1080969474624847936) (lf 2080563219) (lf 2080563219)) (node (lf 11437512784544503578646) (lf 12483231802) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 134151425392676) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 140751448506448) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 7822239221555506102288) (lf 352291) (lf 352291)) (node (lf 12685107373) (lf 14161362986) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 107764890763326) (lf 1810587) (lf 1810587)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 8855211861385427648542) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646665) (lf 7674611221371986198536) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1153049058962374692) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 878304192119652376) (lf 13892706443) (lf 13892706443)) (node (lf 11216124835161333661736) (lf 113261241024556) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1071971074416656582) (lf 104463537258516) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1958119) (lf 140749837828144) (lf 1958119) (lf 1958119))) (node (node (lf 1261056275853262856) (lf 1335372) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9076626847213796245654) (lf 1008911877701107776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974937) (lf 12349423658) (lf 974937) (lf 974937)) (node (lf 2023607) (lf 8707800054874742849596) (lf 2023607) (lf 2023607))) (node (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 950356289404665892) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 17181573200) (lf 778319) (lf 778319)) (lf 3440927))) (node (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218155) (lf 7822347315643144585246) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 7674692286165279014920) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461608) (lf 7231970444888118886438) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879456911) (lf 10940039198) (lf 11879456911) (lf 11879456911)) (node (lf 106114751766673) (lf 7822284278442500816950) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 1153011674492731412) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 8707908134668730171440) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080595979) (lf 1597560) (lf 2080595979) (lf 2080595979)) (node (lf 67624193466427) (lf 131954818023496) (lf 67624193466427) (lf 67624193466427)) (node (lf 1630359) (lf 127555160834096) (lf 1630359) (lf 1630359)) (node (lf 17249034431) (lf 8781695118660283990078) (lf 17249034431) (lf 17249034431))) (node (node (lf 26940786663461) (lf 7379409281792660979736) (lf 26940786663461) (lf 26940786663461)) (node (lf 175926223028284) (lf 1044951124778221630) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p32992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409a88fc521223b16842f9511b863e34ba854c5d10e8642a288cc2dd1ae9209e4148826a22f20743e783ff02b60ec485e48519142214288ac06b02bd444e3ab8fcea223149c2fc510f8b2a19a43b550b79ffe42da1e8c3d1221b0ef420d43db830a0f6a85bc3e507520eac18890b6a21714340358c2aa213028c011510782a20fc47e0510581b6008a881c51f09c944062b384789fa70f547e950cd903a209445d887b0fb621e486681a68fcb20a43f250ff865a38ba409c8ad102543f60ad90fb90ea43e645687d2a1ef17642ab50f581b603840968022a12f425c0d350f3903a209445d887b0fb621e40d385ad0bd143c61f58fd2a1230fac84850ef8da6137a876c3e30366172c3c650e9827a0f3487450eb87c63f02864d0c90fb543a62c985dd0302435c0d350bf8ee61dc430f473d8a761dc439e47e38fc642fc20050e78eea0fbc3c950e581ae13822abc5370aad438e0a090aaa1c318dc35850df82a23f0286ec5370aa5436e43d8878a1b3045418a50d7874e056a86ac13b2155434e1fb809b8daa1e4204cc0990012026a868c7750785433e35d86fca19b15842f446cd8db61b7c30f46c98d921b3430f50cb82ee028402790b0a19322ec43843db87b605440d95009829e40220c7c18f019a06c2863c5d90341429e2c68535214d43167e190c387fe430643c90bf90f6209285ec11d034142ee0c88fd30752052c0a88318a17304c40d050b784ae187a85ac3e702a23f4a859c5930bd142c60978129004542be22984a4a15b3fcc2a450ab8bc20f240c081a69073216c45c8838a15314d42c385491fe63f0a853c54902b6429642d88b90fa1428e1f6878ca14305140b9509f818e03e284ec87b0fc5426e3b3909990f221ec458509787fe42563ed88bb10390d760a4875f06b9424e1e58d9ea12305147e941cf805e073a847c59d0bb61552846c59902bd422e330865f0b0542263ba90878ebe1e32829c1c50cc2414a842c8b1210721ec3eb50818c6e19fa83fc6390cfd11fe31d847f0d0541f60e380a504fa096283dc1bb0712099482150798d2a029413f8258a0ef18fc35b505b83921ce41ab905b03f5088638b86370cb6088433f488f8392223a83ac68d20e141ce02b8582a0e3027c125506f8ff61f9a836c1c90e6e0c62835c1c90e760c62418c86f106141a63f787e6a0cf07243028318a0cb18fc3a3506384ea0962830c4570045417e2148543087141760e480150631416e00a831c9f631a347d850598c7240e282bc6e30cfd41562ce8582a0a7017c0fd4ffb80823fea828c68f0d6106560ca81930045413e38186b0a09b18f40ee504b9176229a403c7ff0f4a40623cfc79f000d1e863d0800685c7201c1714fb383863eca824c15f0f631ec43ec41db838618f40ed50478c8641160e181da911b016c2c14447885a111a16fc6a505be411444641d5838600ec14681d4a08b22dc40441d78386075a447c11520491eae3d5888e8fdf22d43f747f38386010c32481da8f4b1e943f950438d160922820c6af207f1a4434985cca07b0b7c403c7ef116a201a81dc15306c140e639b87468ffb22dc3fe50378e361ac281ac18b075140ce3239031838640c20eec1c303b940c601d81dca05f10b402186490885078e0de81e2a05b070c31e81d68ff722d43fd502b802a115c09b85a5094940a62ce90278bb6155a417c8a5105d409639b831aa04708a4810c1c303a9407e0e180430c9207623f5c8a50fd5407634e80ad04b1406e2eb859b0be91ae614886b58d6a180c35c5019837e01340f24d1b8f86277645d87da93af1cdc3a549d593ae346c4ea850109d627aa4ebd01913aa277427789d6a03340645b584f116e1406628484fd16cd405e0e4818703160c6a68dc50f0a0613dc5c249d593c2279427a89d499f3346c67c832f1c81305e1968331182d346e19683311a354056024865103c9404e05685cca02318e43a24a8b8ed629de2018a75915622b441047af9516294453b866b14e91eb645788b10f5a1ebc41e87d708f215a40ae500f915e4036450883ca017168429185f4a01303448014a8b9516296c3348a58951719b43378a8a8d0f1c7c342c6870c021a12803c5370b36160a802c20703fe310a801c185036111fe247847f0b05400680086f70dea3d02800ced90de23b6a7ffc7790eee187a7fec18d0372129e0c780228943129c2b884a09ff710b42a88645088d3fe60e1864903b91a5e34c86970b993fde0c3818900453fd62d281769fe721cc7f8c8b910b53fbe25584bc9fdb12d42734feb9a6a08a46bd4fe98b061dec2e647898b061e242e648538f5e214a7f3c5151fcb114c2724fe388a614542704fe18eea1e3a7efc75f0eea1e4c15983aa9fbb1dd439d831a9fb7057c1d3c7db11761f3a0bcc69d0b9905be0bc857502dd0e961d385cb07493f66327868d0d8106360a5818d03713f5e31c867c9fab0ecc1ff4fd3832206ca7e8c3c71f9f0c3419f4fcd8afa15cc7e5c09109453f2618683b306653f1e2cc87669f7f0f2c7df4fc58dd61b9c7b245a782e205cc045836e8ab714d42ad85a70a913f0e2ee85870ba217a27e0c18503653efe0a081a69f7b174c28384bc9f77177428885930bd93ee62e985dd0a0e17962c985e48147028c7dbc0a70b993ed630b86031f6700fc0ee4fb1837e0df41244faf822a0c627d6c1bb039d) (ReplayFast.packedGroup 6 0x15248538ff10ad644ba8f3c5d90be9479625584cca3c716d426651e18c523eb28efc5e710e63fc483151dd8bce3fcc2a44385870a16da3d3c7a70bfd476e2348860a3b318ec22151b783d60d8281dc1f12075469e8db8762a14721b485191a708661cfc2ac517182be43e48b851b78ace11ca8d3c6690ed945c643a85eca1e72774866c8710bd9428e41d886d0cd211cc2b3876aa0e312ac26550638e861522821c041088540ae8528546a02b009409080730f421ed2802c45309393fe601980370aa922ee0a988b980aa160a45bc5d70be522d60a68022915b177c8db412b8b3e04aa455c5dd21e522962ee90cc8f5b165c3d648a1801240aa44dc5a5234d225e01d8ff891230cbc85148898a2e45c20b0c2cb02c1073e31a81ce9103071c831487f837a41c243dc205200921be1049014905306fc82141a98bc206a20f0c1bd03c117b62ee85ec83cb06f40f241e9837a07a2125c1bf049509260df8248849b06fc1264437885210da21cc4290871152e29a854a899b177c26645498a6a15222a2c5350a8917ae2ee85ea835b17840d641a58bc206920d5c5e1035513462ef84d08997177c26544cf8bbe133a407c829101d20d643d88348f4722943d147b7914a1eda433c8b710cd1e8645b87a0905b22dc41647cd916e1f323f4c8b70fd1211645088448f9322843e447f991421fe2431c8ad10c521b645688aa90cb22e4432484191722102406c8b91019201645c88048b6f22ec2db48179176205a40dc81b113521ae40d88889067206c419445190de11423dfc86f0f7d1ee643787b89033225c40c479f916a1e7a434c8b5112117fe44085fe90cf21fc2ff45b790d616da432c86d0b6d15b6434856c90c721942b6483590ce15b23d4c8630ad9114641a8450800f1ea400347a38f46001a8ebc65103cf06f40f351d58c721d1a8e9c141034f17840d351d18b26179e2ee85e6a39f006c18d51cd8e6e045c1a48318a39706148e4c1450365464e3ab8fc69f7f17847df51878b4a464a8acc517230d43660e490d8a11f14dc847505b8cbe416a83ac1bf20e940960e490249fbb07247ee443f885a10fa222c42d0889046e29e811a83b3070c0ec41fb838a07ea2acc5370ab1155629b8554896f10c425b4441885a1102221c42d08851176217845c84b3071c12c431b83920c6a18ec1c906390c660e48318862b072418a431783920c5a7d7c1c91f5d0f9e1f391588e7b1d6439e5079838e41e280ec1c72039471e05a80af238b008c858814302e144462ec9110a38717648e0c5a10a4217d28dfc15107e206e28dec5d1214d46ee09d91b9824a056a8dbc1a50b6a13328dac015026d17962c985dd02be43ec2f251b38b263f0c8d8d04910f946be06a819107d606d28d6c031012546ae306867ea30b04948c251a98bb6068409a812d234511de3378476a34702bc01150b388a6160a851c3311c6121e61048df8825705cc0bb812b2275211e43d8846907b1dd485147d7907211ca3e9c5dd216621e443a887b115a22c43e991828aa744f43b644778a6e01bc2cc91a30ad6159c0af87d50fae228443d883d116211dc3b684330e7e154a068c8a10ace20f423c40cd819a034401151838b3201bc33791828bd317742f451a78a4a02340b8857f094946963ab8766a34714dc2cc866f23421dac2b488af1162228443d883d0fae11dc0ab8433023a15528d0c59900de19bc8cfc15f210a1daa8cec5e10276069a8cdca7507f9466608e8156a32f04742ab47db8ac21f6a41dc8ad1075465687d8156a307460c0af5193828a02340b851878dae461a8c8d0990ed5463e29e8582a1cb114c28c90e4a31b1d5c3b5508787ea421a8c5c3f7036546264258836a30f039c7f245478a6a151a8b7d16f080946163a190a6a28b17848a247db8bc2100c40e8821117622b43ed88ab034e460e2b5876a9f1f10d47c75181889611e28bfc6ff115622b444e47a7800e21bc3d3517d8276056a8bdc1ff1ae945e60468525021945de034815ea2eb05bc8b9c17102920dba8b8c45321dd45962bf817098af40343ea4c47a2ca22ba3e5c8290f9526d664a8c470406315a425c8bb1095058616c82d71369055e0b0856102ad1f663ec85df099e20a442a516f82b645b687c8820a2d719bc2ca806d089613dc23c516990fa459e4138404a2cb1bf444fc8a1113d458e6e583fb1b79458628b8fe4a2bf04f41a0820902bd425e2f09096a2bb0f2409d909587fe4254855515b8dc23f9a7efc3e903223f7c8ac51358b3244d28acc15122af06440dc50898ebe0fa4844515585720ddc1b05089a112454e3ba91238f261b543ce509ba2461d9a1adc5911f861d0c84d435986b216041ad5101a2021d8a8a8c131229f05242cf8172a29b16f42df83a8a297034c086514987d242228a3c81d1fa945160d39143a12a100a8a0c08d1fe944fe3cd9110a27b3fc4454513b810601dc01151398e861d9a89bc185036240240668103216205c2814c537205144d60ad90851f8d44ce1f0841aa26300c405e504ba0960cfa408c8bb1021216e42d88b9225f22a43b350cb8bb206140a285a31f82400c2fb840b081e432c0d050b98bb642e2896c6db224944ae1f08dcaa15b14d42e88fc30e8642b2894c7672097412c40851278896218645d88610ad944963ac875d0c3d448e197815aa243430420150278a6e)) (q (ReplayFast.packedGroup 6 0x435e5d5836b18e6435c85652d7a5ae06b286bc8090bb2485452481250b1a2cfc86b8a8ea6033444199831507624bfe0c381a0a15b0d9458c8365215a2c4a404c5d9030a068420a8808a42b062c1de81a0a37b337418f8cd0a15b1d0c639836b06ca1d2450c8f1b824a33aa639cc7306ca0dac9998f1b1626156c08e90ad16293c6e1b593330ab64c5c3a483652616436408e92151e362e9c59a90e914813c6e1b591bd16721d0c18683cd07c23c6a8dec5d102821d0c2a48859102246f492a8a1ea42b2a1c54492ff140946d60768cb498e71e641b585d90bee1614976931726661d248da83652616436408e9339242a31cc9808a1f14324bac9975301a6022c4c58389c10e864c0a980d33b166a2de498089f0a6771d5c09d85e10e8611949978b2298e7299c5358a79140a266c543830d00d61d0c63953398f320c0c0cd933787c2108286bc181079a050486b91d2a66b096415987730f254c5e1b59316a6670dac1b2930b023a2cfc58c8a4926662ebc8748a8f262f4c5c875533386ca2c649858b3f061a43642ec87990bee15cc2ba90ed151e0f341f08d8ca66319ec29284a0a65f0c346cc532d8aea17da995c25d04d609a4756532984c6099477251b5801246d2965c03f147b191c0ee47698016006c09b455b8b2228f2232c53508ca216442f8ff110c21ec4454815d08d21da22a5c13b21ae4672232c5350ab6152c232815d0f9e1ec443088b325951196232846f10c2229c3b44a3d8b16166451e53278baa1522241c4950906160a992c6590cae160a89ec5d5227a1522991c84109814c06035830d18414be613182691d3143fe97c930121fe3c5a980c323064e392297cce6925f23dca97dd2fb26014bfe09e874323794bee97d832325fd4c86321828f03b94c7e2e89246a63b04f4889531ba1fa3ee298cc13d02b54c066dd93011b314c5e0a592f0a62b056c87d85e8a627162c988c7430baa491a987c4350a8d4c363b390990bcd4c2e1b583bd07ae4b8c08a92f0a613166443690f90ed615ac0ad53078eea4b8c3c687398e723eba982c7371f5d4c0e0358c30a6030c7c69f52ff865a34b297dd2fb1b154bf628d85f8a5f70c9c69852f9863e3c9297bc5d90bed4bd61e992f3849e0eaa978c039026d4bbe21a8dd2a5db16842fb52eb8e862902404c5f7080e15d40d947fd8ffa2022974c5110bd54b9e1e5814111560ffa972c09106d205247fa52e383164aaa958d2b10bd14b8621e8135211d4b3e967849ca5bf002c04a44bb8b1212ea003c833000d4b7616486faa5b71b5c39652d98ebe026a96bd22709a14b561eb86d50f1d4b4e19f88110f9d4b4602991aca59f00dc22352cd88621732965c4630ed14b263cb92c787ae4b1636a8fe0883b0ef417a83d308394b0e2e885e6a19343247e152c187c21b843c852bf8b0206e295ec06b0cd2485a95dc1f500454ae67e192b7879a4ad60c0887113ba474a959c64320614ac684c9192a3df1b8456f503ba07607ac8f752af8dc20b12956c5ff106210da955c77507514aa603492831162420c0af525b818e496c26752a784ae0eaa952c0c701e94a8e06381a4a5430f7485f878c8dbb20cc3f646d98dba1b6430f529f8c82110a94ec6b51b6d4a6e05e929101454a660639208a52f151489e8762a52b21b43b54835906a22c2930d26103494a4e3f288b2a5231cd43a3528f90da1d9a946c7750f254a2e2be84a4a51305240bb5287865a34ba942c07d028e05c2941c66b0ed94a06046816ea4ff12ac2db527d8ae616040b8527b807a110293cc58102e549de2259070a3f717442c384ff086a47ea93ac1b924e7036c0708022a4e33fdc0d0526f889648b2880c06d0cde4402881c6d722054026045816e831f05140c790092161433e05f80ed219e139a936c649088d49ae3ab835aa4d3051480152678b0205da932c85110ed498e1b78176a4c315a4266525f89da41c22a9c5530a9149761e6818123a547160a391c4a4b716d40d25259878a1e3292bc6bb0f2549561e69112a26f051489b525380a608fa928c4330e7e4372927c57d09cd49361fa81b2a49714dc2aa9249807a486a3ecc13b018e1f640ad524790b61522922c03d0885490e39d8faea48343e4908523f814202f291ec581036548ee2d085f4a473112c0639211107611e291bc433023a155291ac5970e7e1564219920fa41e11d20f9c1f30ec2198a919c379078548c63af83f50f2548be09d922d818e22b2915c3f724531dd43c6522790a21f82906c593241948967f887430a89488e0ad92218ad61d9a90fc665094548762da84bca14b42940ab521b814602f245bc59b116d1b2e25986cb09bd486629a84a50942112421987a91fe2151290bd20b210a463290ac0330129484e3068744907320e42a252118fbe213c456520f8ad2057a8cbc73f232d137634b84dd096d483609291dea41704f40af520988961332903c0370881481631f86b0a407176480548b582a622d2900c0d909c547fe06c810ca3fb1b5c2714ff39fe6151225dc4350a8e12ec422885ca3bf17448ef51f3a012040405780b523e547ee2a38ff123f321cc2f347d78baa10d43eb8546a3ef132c37c885390a6228a7ebc6391fae47d63068746a3e7400c8f8c14b004547be45a8360a3db164c2f651eb8aea400a8f4c64508851d3e89e85448e931d3c3028748a25f) (ReplayFast.packedGroup 6 0x3f62170c7fd05c10e16023807287070e0c1c253c78032187a9ddc04927754f1604f824aa7871a3412553c18dda4efe3278670a77b01349ddc65303c94ee605080e8a76f013432881e4a76b17ac2f685a90aba1332961c58725854ece5518a9f09da2a729d8c1e5275f19c49d6c86b0fed41be837824a9dbb168c2fb433d9c6e3d0c1068edc86770cf42b5833a98cf08341078c66a75709749d4c0271f5909ee321827b0d6d4e9e246902e906701cc41987ba9a1b4e9c686832b1c4d4e9e190831f19e94e961ef90d6a747112c27984cc92ab255c4aa8022a743039c1f34b7185e6106a5b4cb7116d613cc5c246cf8d9e2e34282850116f92d9e2828b6689eb13bc27a8b6896cf13e42858b6696e313b427f8b70a73f1a3c35746cf8a0a142c5b644598d9e116426f52a589e24a929cec57f090e05c29cdc58f0bd94e6609885db0b3e15542ab8645016a02bc221808d238a05c279dd0c30bd13ce601b863b0926110a76bcf3b1dae1bcc79c53979bd2360c3798de2a3f304c42aa4df5860e1082626c45f0cf930e627f91f8986b30e41068207042230d261ccc39041e080c6264c399bea30e29cacc2d1aa2080469c53939a5a351c1018d92a7233da476182631cbd4e3e3809080922b199400c8011085a244c48a8093094619a44854eb587023ad28eec58723b94e363e5887c9cc700ec810480f8ab60dca19ac85f101e0cd2709ce131cc60984711538b864e34929c4c3891ae13b461328ce69beb08246fa4ecd8b2219ac8c885e89d1f08ac8104e2b9da238bc1358f229c0f381c7478ecd04ba38aa747c26104ca385a703ce9d1d1e09ac70353879e1e34341988e26a70b190c0eb53838bae166c2fb53818082008a9bfc5910bd1434e2b990d2a6fb0f149a9537b8aea43aa9bcc5d30bcd03361f180cca6ef174c28285e6a6eb03b465b5373817e04e40d853718b26143403585ed21f6482a003c00708714dbe0e281c304814db601f80430aa94dae2ed90dca32f21b487c9196a6d306f40e08340a6cf4c8c4395365823a4d8e2ed92148da319d4368872c90a31f8442887df0bc24d8a23dc5990cd201ac0af8c5708f54d8e063844b10c616c426653618dc23f829afc59902b54d762cc92bca32f16648c9919702b54d6e39b9064a20b052c9908fc1030a06d409a814f22094d663a386450aa94d5e2de85bf07554d560f78662a6a71b543c8878f0ae61d742de85550aae191485f5351896a008a9a7c59d09494d362338860a6970f8c2105349807200f42aa40cd82960332921c3ab24860e929a3c63704814d167fb91a8819b0334253c14b036e06d40a784a6a68744943c840cf819e034c01153218bb63f040a581850aea053c0da8555014200f401152db80764c827c4c3cd1f1144b63c6912d0f1d17fe28b92da88a3225c120404b8b6212ac25688610bfe012c22853418b2617a299dc605062d4c5643587eca3f310d42e88fef108247e2897cd731aee0e046ad50c9832206d2405c5750afe128a404d0c923a51ef641687bc8ab74c5499d836b1012156c40593410e861744092912ea6834cec405931506d620242ad8365268228642e887430eae1d9c45890db0bce1e5c5238505146d4d0698a880b0e921d0c6f853318c261d2a97ac08f2661202e98a836510160f5c1f18b13150e2ca459a51bda5ea46f419283211a614bd666c8d8b065634b2639c2b30371202e1b28b13262a202c20a83bd166a2ca41868a8702960c546cd480b86ca0dac639933b262a20242ad8a41162604f43ab880b150e2ca459a818b242a1dd417692f50b9e10845728b890f2e426c5d486b50d4636da405c96912d606147e0814b036a06840a780a10b9e202c01184190f2e02d405d909b1aee2ea44f882d515c9426e2f4887510da43e484d531597560dac524933b0ba2161c1b28125163204f498a51a3816a468a99dc80926762eba99fc6dd086d3b2e12e8eca835b0f340a092550302205484e81aca6774cec1b5880914894cee4048c7326762e9a0a5c14b1f814cee3a1933aa67b06140d0533b824a1d2467553399672495458a533394320c3450f532f80e64c5e3dc8886a61713b4980c4ab099d2ca692a8b2924b948f612783a4a3e3171c3c7419383260c62876c14f23e1435e06a81b4a15b162c2ca8a2a97730f4c2104a1b8f32286a598c3c52225286e40585f70ae615d48764835906a1daa405c5bf0b7a0f8c91e83e30f1920261b2836b18e642b486b8a1b1662162c3ab88090bb248543a1830d2616049409e8749177234449808465062a202c0c388110342444c20a83cd25da29e2985c7430b161d5c51b85d5261610d442dc85b0a8949560a09254a61717643cc92ed145d2cc62ec92150e922cc278dc7991be12cc63a18f1b143d286e8568c730bb248541b28a1b166a176489f8809242a0c3459881a1030e02e418a86b515ca2ea45c483b70d463c4a598c5d9227e105420383c10bf217dc28e856f16620c5c18a86130e76006c981c187096e1732598c6b5061a2a1c5728ba917120f343518f18943731cc4048a870f3242b40a090d70eae31cc2ec921525da286c9818b1c9653427440a4a1b8bb217dc2c285f909d242b40a090d718e648541b5930b14362714035920b0f9e2774425926f16524bf495e8b30a61742b40a090d70eae4c0e1868181079a0cfc40a909d23a5))) (q (q (ReplayFast.packedGroup 6 0x51662cc815f0ed6018c3328242a8af174c9a054558ba645f4a29d0fb2681450e09891c5215f3fe40b8493985a60b74449cead1371219e16984028ff31d0ca1147dba4ae15ac8c246c78b42145485746a1a28606aa319c18107921f6ca24421582c20b4454842139532142409d859900d219ac954940f11461f3c3ea85670eaa1d4c4ee884b0ff2227c9178213042a1bfc37e81bd0c661a84363893910ce224aa28c4ab018e069491384cca2ff45fc3b5544f85b20b4c548544d87664572a25c3b905a21012a24c18107924512a23cead0ebe0fcc3c982bf058a511c12880e5288a155c2aa86452521511e3af83f30f260afc162877104a203a400a815306360d8a8c2c5d523095116096813500454c8e2019145103e16b42da9322874f0f2409d93d9074e42328cfc5990ed5228e2cc919e908f142435184c30dfe211c4515443838e029401152f18cea19e485f4f4f8daa0fcc1624f198a0214244e44eb3a5e2068274ace2126523a52756c3ed0eea330a0d6ca7316ae274c5818b1b018e06b2664c74316b5303617281eb116a094415e4c0997da30243768c0c9987062c1df92f2997b332465e826319853a7674e8eb31e320e047a74e9da8863ab41bd8e9ca8870e241be8f12a883096430181dca87f10bc29c8582a607006c29e9302a87b1a8c37d536f8c12184433e936e8e9f162c3a75433a8663c0c38a8f08a8671c7c38c8efea38b3e542cf91e9282d3c1e2ba91c49d8f034c0fa94329d2f15cc2c0875f0b4d384e7098e9704d609747634e979e0e099474b4335866a4c9aa1dc6030c161a0aa1cc143023550de2b7857b02e549e62b99278a7a34f440fd5435828e01828b9c5a5011a45cc94051ff85ee147c8ff435f839207141af51658ae24592a19c45700c147ee04691fb27fd50c6252849f285f18ec223542d8bb6167ca0d5153809e00c404b483d87da454c41e542b8b4a05c40b9809106dd3c8675f8f2107023d8a89cc58b227150a62d28f95026212340b849e98a12141427789e8a84f14d42ea8864a6034c0442986fc907320e423947658eca157c3b6542596fe508458b54238baa162ca114c478e86162c16c866b188e4a0aa11c669086a1d3e3a7876ca2531d5c89492549e9b0f241d98f4d07860ba477654218eae216a8dbc14901160da40bb4fed87e61d7c0a48369236d23ce06f8fec91e323c44798022a83f0f241e589baa83b051c03f8170a8373e54a0b86452692110aa0cc255049e02f242dc5950baa10d43a1885aa82f04c4813532d836a06dc2df932ca663180c9984fe58dae3f92a0ac3b505a60ff2a09c75f0eb20c62988c5a10a2a17d292bc599024a4c4241bc44b095614d42ea843508e620dc42585b709961dbc92b54118a3a4c3c2b885f4a61f036437084e4a01f155c9f4873f08661db48078472a00314742fa85710aea13842e481b0829f17549874113829e044c0114ed7a0023b5a99ac0a92669503e2cc9176a81b166494152178b32485a055c5bb01551f5e2c487d6a7a307149e84b6996ce2da227ac4f909e947762e891dc84f71a5413d53ab84164eaa9cec57127394ca612e9328a81716648c653ed8b32482a9c7c5d927d94b4610f92d0a49b19549c74e8f806a3a3a856c5992159073e0a8924c837706ec0e753e98b364fa2a04c7e303514d4627284e308b64d42a03c6850a66375a82ac53720a9501629b85db09bb1734055c0ab09b939d621686190c0e176c73a53a389564e8aa01cd9f07f635d286bc18521ad4e960c293a4a7fb3d1c796832d1c6925361e093fc867b02e419e894d201150061e9841a867b10b47ca91fb12fe181c30a86b70c321d348fc833d060e3d1c9f5c91d12c21a8c4bd433d922e181c00881dd067947ee30786070d0630d433f51f98e8625aa4a6c11d085a3e544b5894d0ba225bc4b9494d929a25fc3a185491fe221cc4b7897327d613a49fc895123f625824b7c7991db925362c3858b0b1225bc4a691c318a5477e1de818b07ae4aaa7cac5db23f138062cd85d721b9314e216842f0c1e181c2d08523093a127c047867e936b314c4da8209041e3802746c42d0c32181c2cf8e758e8e43724b3c5890b2a259a72ecf931dee1ba47ca4dff8b22477a64ac5cb0341314e64a8e8d0402397261ac52527f121ee61a8e7510f637fc1058c52a7ff10b421785a509454ff617f8424873f0e7c2e653fb9db63a8c1358e909db709741328edaa7e74f9c2104ecb9d9638a27e5c5a5085a10bc33d8fca92a714e421789498ebe4fca4a3c94709da13fc4a4494792a613cc4a351f98b3e47e29b3c5d309da12ac9b392c2908b211443b53f9885a10bc04685a5093d39d661a8c6f1c3e080473a53f7845a40b29fac5db0aa94fce0a48582a7e333641938cd0a7df077417c90449103029444053ed8a3a17e29f5c5870bcd401628b9004a7d3175c2aa4edd8bb23b72879d0f303554f9e1e99078a7cb002400980bca7c700f49f0c641088d4f7e0e481c7075921be0de886ea5a3041496853dd9156100a9edc1c704b2185401141e1a0d207829ecc181233930e62ca8c38a79b18f4119803503b1089e11393cca78f094c12893d1278e07ea9ebc65b27a54f5632e81faa7a71c4c84053d18c1e07e401153cf8cb607ea95dc25125754f3632d93cb80a607ea9e4c68b0495467e09d919e8d4f1a2435347fd898e) (ReplayFast.packedGroup 6 0x1d246d554c385da1092a60c18b0eea0eaaa5fc4d70b9952f6176841a9e4704b4a56906d1ede3c8c18f8e6501724b2aa5dc0b90d693cf6370928c93b71b8c29989db1e7952e631c91f50cfd52de30586aea96b30cc9bad3751b0d44d609d9134a96717640cb80a30b9a02f428e84b6a963180c3098746a95f031c26654ada5aa4192a55c04f01250a1614286b4829b0d641b0814d063552a69ab9214a94f00c4a52c275290d276e28089daa9471914a50c03d088d527e1de83d716e1527609d92a2a9371d7c3c8549985161ad24edc50913b5525e80e80a5292b1734a49c77304b152460f582bca60f18fc3208558a5ab181430986aea5931d7c3c9877303d641f415f4b758b1616545ba47ad8cde1eb2259c4b3019a4b549648337260d4b2625992d525920474a468b29143d523e2769378a91b0504a2b90fb26bd4b2652280cd25925232983c3bd0f2e0f5c983548da5aa12cc08e814126be1f3c4ee9489a4ba2ce2a2ac64303b94b5625992d528aa522450c548b877a1e5c1eb8df4a9131cac0665487814a02f2a2ac591023a5152a42c6472089520e2098daca6b3420c8be44b389662a249ac84b3019a4b24a3b451f8a3e138aa32c5db20525192a40c63f0e8951fe7588e9904d23852a3ed0f9281d51ee22d84e6a8ef2ca459c537d8bb617329acc4b325ab03343958b14a403147c36b9200a58f112ca2852bb849e0afa92cc5db23e74d6481351878cde175421a874e8eb71b5c27245b181ca008a259c0cd0eb616c450287570b22174c09e84b324ae49648c385e710e2204447f890314d62a1c889879726f9461e27f8a7889671d5c8c380b924ae12cc8c9873f20522a1a259c525060e164445890db26f213b425951878b2247cc814873f230d16c63ad80cd0b6216442e985e9259221c44089255143d494e3ab92528b634aec2c8945710ea43e49f6886d28161d5c0a0887110e621044ee85d30bba4b1c27f85b0a58f49743cb92c716454aeea2b887510da464c39f83372052203c2c8945710ea43e48be886d232621c44ee925d25760ef496a52bb8f2e0cbc79845ff8bb61562259ca850f2e1b4c44484b30bfd4ac62e985e8a30f174c958475b8eb6461c0665259a6c62a1a8c3c72b14cd1d6e066875b24b2286495d88eb11da0f748c35353852602f25d0cba104894aee5178a4113df16442e989eea4b3033439592588b6311a423788610b6212f292cd45710e2277495d85db242a1e5c57b892f125a4df49ec475ba4b2281492c8a670eb60f743cb875f0f222a1c369920d09da2a128f9ca8723e6266a92cc72b24b14b6645a90b2a5ab1f6c59a5259a57640a4847936308762864a2b887113ba2bdc3a3929127b21e5c3ac9258a57728643ed8b12a54304943a193268eb740a4847842d08761d1c3ad861b0c1a1e5c9504fe58a2e3f92929c5910ecd47ce283920ca30f1e5c9a950e5838e0a4a355c6ab0c3d2e869298094972f16f43cb92d496bb0f6420d4941858a4aec161472b87ba1e5c96c44b38cee1cac25986b6927f1e5c99b418f87ae48a2066cba1019a28fc49f8b5d12822e5c08e8131031e2d64a3b89d0972f16442e991cb028a2e5c2f3887510da0fd45808757285644e4a168b58972f13fc2838b47230e274251fc14521d528560c79186819b2e845b180cd175a25ec4bc8a15147e2ea409a83e3022528fe50a8185147e2ea45bf8a4712f625e42ed932109fe4dc40d0840b080e27e48f98f3e942b16442e98b7f13df1d0c7f940cd975a164450a89ef023a28fc5d48a4712f625e49708b0f019a27e2587c13d263527be50a89ef0e7e40a45d44a158e8627ba089c18502263f024f7c5910ba60f6ca3d89ef161e047450a87570ece22c486d93790a0e4e944fc4113836a02840894a1587b62854598c5910bd221d443690f924452c3e2c89215147e1d5c3b388a71022291c4bd897917522cf409e8b31264128fe1ed8b1693df16442dd85db147e2c3c8c988b121b64de47dc84ed13de43945cb547b8a7e0f6c3a4880f1b552e865d08b62a8f34b948b95421a8422d1aa3bc5071bfd51d62838ddca8df1d7c1ee814906ce05bc0b985a528dd51ce0988f950bb6167ca0b8e8d217200f432291c50e8e507430d8ff6a8e310d47c5546f8062106c1b08105043e014c04b4ff389fe10d47f985e6a8db0e941a382bea8d71b843c985c728d3138c27384530a65519e3be82c4a2bf173434b915ea0271dd480983aaa2bf1b8425b4ae38fb62b8a5d0cbad151a2e84523915f06ce45445d48149175a16442e985e910e63fc43a193270a8a047421a81730b4a2dfa8afc5d3162e1d5c2c885e910e2277492e8b3d077a062c85c835b17512e865d6859112f225ec09d945710e221d44ee881110da43e48af8b170fb645f40af8ba9023a4d8c59e818127b206941e2875f174227e417994670d720f0405780b515d622d4a348365082a2b3c0ea81cd1a8151a66ba8da706c209ac0f581d51a5d519e031897912f6517405a8365268a2b3c0a98ec700de2dfa5d0c0bf0276503c0638acf174207ac17692aea2bf04ec2c887572326502c92e93ed22fa1cfc3328625167a018c08e83bd07ae4b8c185915f06822b3c0ef865110de1fdc176886b28b20904338855b08be176ca32d02f0ab1518e04685a5283a471aa30c73f28bf167ca0b545d87b22dc2a2dc4572861)) (q (ReplayFast.packedGroup 6 0x39d4a5887472522186c39992e125b206247fb9327916a534a96cd2e10b3a176c29b85cd01464b6425b52ed9e5e0cac71b4d0d9a1a38c478683251a293d0e5228b39289a2d824b7c6070c321d1a426ce7526923fda17fc2ff12de21325bbcf430cde2dda936c7431751495684581faa44b181c307867ea27f1804a5b504b8c0e183c33e4ee5886212d48584c798e922ea45cbc7431b550d7e0c485c502920d7ca1f88bb2161260e3048611038a070c33e823e909b3b944c1884d05fe0fe45cb80cd174e31e42c58743023a4c9c7f888a925062b341b594c2972f21343a48ee505fe2e9c2c587431e960d9c58a91a50eae229c9898811023a495459c8b9724293e262c592469dcb21345d3858b13060bfc1fc87430f2e033463c811d264e21647f8881111524a0c566836b05da2d74a00933898f321345d3897112e6260c17f946f162a1d5c7c4913928c6229c45789f51022227c284925516720f5c63c836b159a19ac16d8ee50dfd3e265d3885b90b62df27a4c321209531e620d816f294e52a24c1c84d05fe0ef43a4898318f20d9c2038ba716722c543a18f8898f3260c4268749174e282e3a18f4a93071054426874907820fe45d38ae70e861e5c0668f6d0d463d1a426c2ff28e6260c17f8f950b3e505c32281311099260e17f894d9f2a167ca0b86450bb63a343a3861b273121362ed83c12522492a423c5db1d1a4e6241bca0b00da260a17fc2ff18f2253442686e30bb229042c585d50f3217e42fb92ed09d215cc517818f0cd210d450f8181106e28ec9c78985108e28441e0927b227e1a147a4513f8ab60be4212484785aa211a41bc5e107c220da89ec6a315b525364a6884d0dc617643cc92ed227a0264342913ea27b156c6d64f8f808649b24a6c2f3109a25343cc93369e9319a47c74dcf8cd210d46e7494d8dc6480c4a686850b320f043cc8f490ff244f45594f49958e2b9433582cf1e05253690186e30ab61e64212894d1eda48943fc8f4915b548967a48ae4a27f535ca6a94d913bd2136a66913f0bb2291c52089850f36470c97e858b0baa17e45178a3b09d210d425580c708961334912884ca27f176489f8a46a9b301a461954d7935e2acc0358c32a99b5334a65855b0bb21e64976809929ae2b3c34294d516fd535e395880ea9ab19bc0378c96a99b532c2ad85d9227e480c5d48acf16fe175421a866f0e861d3aa65c7991b5944f63a18125227a4a0aa03c6030c1619fa9f7c03f20894af635186fea35312643424f13830e0c7267cc03f28a931e617f8a4517731f6c5d342ffa99e0bfa421c59b0336409a261c115063512ce71c8ea504c63cc2181c5db0ab240a4983924485ff0fe40d184b30dc6130c39f85db10860bfc20c841305e627d42848ddf1b7a14cc2ce92e121ba10ec19693ef1a810bfe371873f0bb60bfc4fa85091b5a368c20b85331b3a1674970832d21ba34bc21d93ee85ff1b8c17f83030d6a2b9c56686a30cd631e2421ca45027616641fc81a30966130c39f85db29962ee44fa850919f20d9458a8b29257a2ce45be859d21ba465c2198843097e3b963518ead15cd33e64fa86e3159a19ac16d8069280e35fc6be8499183d2ee6a65897112e6176c29b8cf9077a062c8d480af1772103c3ba83ab0b9a1a7425b80d90dc24a34162875f03da0dca67cd4cb07f2068c25984c31672533405a8cf91dca02e437186b520420d9486c8f129dcb02e459c86e30bb614dc35a8ae70d460edc7218ee52656065ca4b4cf98e7e176c2ac902928ca110c5be863b0cd233e2a66c6e3078210542038f6d15ce1a8c7c28f09079a0b3ca6654cb87f2068c25986e322660f047b694ca9e931a8c7a444c38986533e3cc9382a81b3d047eb8e00a487166c87b91e927d13c8e2468ff908851eb60cb85cc8d9f191492244c3a9aa130c08e83f9034612cc522859902761b3c4fa92a9226a2b343ab836516291b3ea6a87ad09860fe40d184b30dc602e435a8ae70d461b3c20c8dec8d9f1b8c05c86b512e225cc1de8135268a291408e86cf06e6490c2078f231f55490e00985db03160ef429b92430eea173434e84b701a607b495747ad89860fe40d184b329aa066c08e813512e625c45228b39299e4d14367903b16291b3e1b2875f02a62b34a69940d16fa1b3c3d654d5898604d41fc81a30966066ca6a94d7148a27d42cc813b25520bb456654d7833644caa6ac3f9034612cc899830305fe408437194bb159a2b9c0e686a31c69534e22b9054a9a309a473249db863e38da261c5db242a276c1fc81a30966130ca67ca45167227d42cc813b16524aa4a66cb1506ca2b327b6c3c10d69130e4ed83f9034612cc2ed80b9098653340d080af030e2ce457386a3076e3db47b794b1204a103c12c8e9c9e272ce45738b150d460edc1868f12a99b02e420a8ae71c9b1a8c6f644c381720fe40d184b30dc61ad225fc4bf0b52130a690cd2106563932949c1ed058140ee8c9929324b9276e1fc81a30966276ca66897312e2291459c89f50b3204ec59492a9162a2b341ee875f29922b9c05980bb207553361fc81a3096602e4a65cae729931a8c6d349db8dc61ad405c86e3295a40a44ed47ad80de1eb28ecc66b155d3d0624591d89cfb07d41b14c799e821a142ce90dd0fe610ec2498e350cfe31e4100865b1cf94d669ac88b0a98f166409d92a8a98b) (q (ReplayFast.packedGroup 6 0x4704901877502761d7c1f487930d763ab436d86e10d6a50445f4884313992fa63ed89f0908716840c585d90a6e39d42e684b7003a02b478c83af023a4d7c80d8da70faa13a41a48347113e4b7442146fb8bb2470490189f88667132c0ad83330df60dc4a6e94c88df703ac3ba818b0bb21d7c1f491490f261e5435d8c050a120b745f483b1077e1014411889f23ee44f437d4be98eea0eac34d86e104aa0a6c29689d5096e17345f48bfd07f62fe2602d1490f2a1dd43af83e90f2603ac370852d13aa406c93687491bb90cce265815b06663014a74c37129bb3ab437186b51b4e4a563518f4915a9301619986e302b61dd4265818b0bb21d7c1f48793252a4b8c1d5830f0d36537475686e104aa1ad4a08852d13aa12dc60285cca9bb062c2ec80b929ba3aca94ac77507d21d7c3c986e302760ec41df86b5252a1b8429689d528223762a6cc3490b05504635189b8a52b1dd41f4875f0f261aec0c585990bb2504436d92950fb61be65728b9916f21a8c33485010df14a562ec8537016a50142e69243096e0474056935f252a43e4a27882108090cce0ad84cb06660dc4a64d4b307da424c58b54b38f2a4b161f692c495c7166c87b433382b61dd40c585d90ebe0fa48a487930f2a0ccc1d5869b1d5a1b8412a829b0d6a12dc2e685370e922b8c9368bfb97f62fc41368c0e8667056c8a487950eea0efc199926d29ba27e2199d1490f2a0ec44fc877507d21d7c3c991490f2a1b6c3708333259f1f6c5d44333831604ec2ec8537016a173492184b7023a02b49af83af0fa20c2c4068332a0c316842298515093d3d1e21790609e3314dc0c585d920524fa4a5891f50876187c94887370b9a0ebc12a84b696870b4c1dc840490870d8c1cc83950b9a0af405582be8997132c0ad88430e9233245a183711b552d0e0c585d907d24b8c1878eb2909303dc3e588488997056c42184cb0bb247044e68b6306e217648e08ead15b21ad4a6449cd8bb2062c3ba85370b9a10c497093df0b421d7c1f484b50f26404c1d5869b096d132e26586e302b6210c09d8f471e3233244e687db16853c6678c813b13a611ec5a44f478dc61dd40c585d90172068456c86b5016a1a8ca59874919923acc7a3811506e20fa497144cb8996056c3a48cc929b21e548a483711e95132e96784caa9cf17642cd93492485210e0ad83bf10861dd490185d90fb62d6ca23c53725c2486a421c84302b60efca7394471992132e5a484cb13a5511e5a489d32846511aa73c77529ce537466454e78eea2d24a118b5b29bb02d4a59d4b32035393635a8e4d15b1210e2ec884323822d8a57cc73f20523322421c15b259e274c09d88430fb61d5c57c944789962d6a57ccb4715f24b663ca9148a59f530c5b14843a59e1cfc4218cc8a59f16643b388b12106057c0358b48a4a3145422985a1259e1b1a4e6c9cd2846272237cc4ab0df11db611b8376842721b441d876d24a211ca0adc15b289a24ec49b813b0b3217640d18f490fb62bdc59a875f0a6e166ca6e89c707e6514459e82dd0a12084c23d81eb16464b8425a8b2d09564b649af87d921f21aec410944b15ae0b94a2352d9823a4b62a6ec7db166a166c49d8937027616642ec920329862c8c80d8b3d258e11dc274851d0cd22a64596844b201e047409681352612503442792111bc241c405f86a30d76537456b54e593be0b745bf54e39042100aa70c75f07e61e4aa6fc75f07e6026aa6dc0b3116951463ca809aa5fb1b5c394529d8a121a8c2604b599a3603da451c0bf01ed034645180d10fa92d0e5a194db16b149be3ca92fc8be707ac1788f4e85f721943ee415b827616642ec929d163625144a1818116521f6c5818b5b0a6e166c17d89d309962d2497091c116c6142425a8b57018e51440d285670fbe43e4436815b0ece047439f90f6896b1d7c2ec90b308a614540a988b50be63fdc25a85cd0efa137a265c13b0b3201ac281815f08f61f3c5b189dd10961e5493788b70a362d5a17dc7db16b6166c2cc85d92406530c5a4901b16c64b1c23b84e90a3a19a45548b5705f612ac225900f023a04d4984940d109e37846bf86e90995537617d83f3128111ee23d94db08661cfc70054db8b3201ac334815f210a1d92a6cc7db16b1535e28e901aa58f52b486e902700824a7a94ec13b0bb22b6458d81810fb62d6c94e86a316c61e54a6188b7223e274c274851b16924b1c5ab529d96362b641db83c3253a0f0c3ca88b71e623dbc382837129ab1d7c1f98790a99b097472454b3a486166c29b85d92966180ca58924521b9530e3ca9110a2ff19a48bf54738cd618ca579c3c915e54b4e1658404a26b02bc05a88b4a247448c3c64f43948a51cca618f429e930f2c09d941707fe1d5c09d8f49065e0c8c969935e9e931d5c09d91931e9244d2a61c13b28de3ab458a83cb282e0ffc1dc8ae6a96f3ab456c54a9904e529e1dc83fca8e70bfc8448f42a8df0bfc5b054178eae166440e8821102221b487c833f23260ca40ad529583d60bbc15e51f78cd2140437e46f98df247dc44e856725295006255884b0b6e158c8384f4385fe3d0a579c3cb15e5147e369851ea5931d7c17886d525921e4c64ac5bd19294ce6304861b0e8d05363af86d503d61e4c3b8814c83e300540f88153204a0d8a99bc03b290947d630091f4a5b3167484790290876) (ReplayFast.packedGroup 6 0x1d0c23982571dba17640d6853f0e921e542d185f509d20c2c2d3885913be46dc3438699156521663af858b0b4617d427485e120164b9498889af13da311c94184ab0d7622a41f994e1251a1dbc4e38181284d0c2e2d189f90a4646dc5bf9187159d06b629f82ff061633240d645a78baa10d433485a68df70fb43c9433589561bea0d6c335061603ac12b84731dba1e542ea858b0bb20bfc0d18b631606508c3ab8b490ece4c444548b57035a2104255929d296d21261df81a0866b0bfc29f825708e63b741858cc90e921d7c0a487950b4617642fa8dab06d20cd234cc66b1bc90cd65eb8b631552508c3358b4909063792185c743066a0c2c34c909315ed1a66239830b066a095c76e87950baa14fc2d185d90bea0bfc0c587750e9236ac5eb836f0b9a12a458b8699284614545834699962e2c3416e80c71b0a21241728ad4866b1d0c29f825708e63b743a4875f02921e542d185d90bea36ac5eb83690b060cd434c86871bca2164337866921262a5a42cd093152a19ac58f4699889217542c585a30bea13a4988848502e204742a4924710b215ac4ee884b215648b4596433597ae1d7c0c5877507d21734946869909a6028c25b425788e64b1c12b833528de11cc597875707960c2c53b942d10b929de7568b7d0b2a29dc168942d15c10c2e1e5830a965f50f458a4af38b1617542a2425788e64b1c12b943090bb424c597430b82821d5c2c585d5248e21743b3425788e64b1c5d28af3172a0cd4a37847305fe3ab458a825705a22b847ca8131205220f421d87590e8d095e0a083cb0eae0fb43ba818b08062074410881110da0cfc3b2830b0cca0ebc0e3825712e620f48928acd174e10ec7e64ba5a8de0cd47568ba505a22b9a5d2c58b172a51bc7998b1495e72e5419a946f05ae2e945798403103a2774a448b14974b11cc5d2873f28be2e9c3a18ba583fa0bfc5ca836f08e6169419a946f07da3ab45d283cb16292e9616b81fd01d64bbc79b8f351daa4a3439983090afa1c9439087490e8e10ec24e4b9588e650f439f945f172a1d0c9914b9588e650f439f945f25ba0cd4a3782d7288e2cbc8fb8633017e031c3358b95259e45845d254478e8650f696e9431a8de424c59c540d89564a72991cfed15854c0633580c726014bbe16b8403264620842b0855d25dd4c8e16b840314ee20842b5856725df21b48d387650cd64b3a602cc050b994b763af82ff10794b3e36a86e117354b1e39f945f2279469e06384ab234d4a660a080c703554a0613c94869e4b19ac0664d258e1a217e3af83e92519217645388b31022209c19f832107fd216e16c9472866b0cd44fa474f8c8210fa2d3c59510b90cd6a37847305fe169c08e81310e9e0cd4692885a866b44f45d3858b0baa1524989885f1fe21d5c41388a90eca2c549728b39159a0f241d983fd041a0cd2692d3130ea220f242dc4730b4e04c45d3474f88e6169c097813108821d2489e8ba725de2df22d3c47305fe3a5c3a785a5011a4a044a6917328f2226c2d3913d0e921e740a18d25107a0c547928321064a3dcc73483c30462074c0e8844710151d3e239942d227a2e9c42d8b15251e2df42ea84350e9e2b3242dc75710b54a5e229851928614a561f28cc2913745cc33d889aa51f0da4804474f8cde1d3a8adc5db0b3e450a89ec743174d2a2e1e58a8aa12706041e483b31086158484b4f438956031c37d4843879206041d98fd5212e210c4104be98b164a5a239c2ff08e63d0a3ebc44b0fad12d60f5824088e7056c1998473130a44f452382dd096a29042ea8be9147612ac063884914220b748fb8ead143d2126284884925392fa64c282dd0a12424c50f87750dc23ab4a708a1114321a8c5f4509385ba18cc8fb8669017e456c51744b58666056c239913d096a17644c28a470b3628ec8498a2f25c2031c29b82dd23ee287c3ba8ead243547de0c083c907665022849c5090b2a112c26586690426213a25ac59b0a6e0ccc0ad8473130a44f452382dd11d623b484992e1096a28641e5814108064514a24881f0b5a16d450f88411d5a4a7450850938666056c2398985227a291c16e8a2f0cd218cc50f87750dc253841f68a1906e2424a8e0c2930d3e130289ec15b227a52cc50f51a78356489c37d513d96522864807c75f07e65142239c15b240628bca618a470a0219a4807873f0b2a0ccc2ec92eb0b36535c7008a3b0866112c2398213201a208442788af20e2443c35d8757143253843ba8a1f079244f242ec54510ba3fc480688a9234d403e0ad9203145e530c52385010cd2165419985d928461d9452088a71166166ca6b901b1096209c9638a3b089641c480786bb026a50348e083c507920f2c50f8a190ebe4a328e0d13d143e02e41f68a110d463df289ed41501722842809c66b0ec93cce3ab83cb14ef29dc3b34c058eea404c5fec3ab0d3b1a7425b4bf985ba10125f4c3cb02824c8a4e6c3711b39210e2b5928e8df713c426644cb8a0612ac94c4333944e056e0ad84cb108653a426586fb10860b7409d833302b61dd40c585d90ebe0fa43c986bb1d5a1b6c370930317d210141d889cd1d652fa6284881d10462774425889f24b650f456f48438bb20ccc8e0920302b61dd47569447259d1bee0ad84cb06661bec2ec91c12406210c1b88ead07da4a5435a8f3307962702421c6fb0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x16442f4887d104e095c37c89ed035a095c37c85910e861f6c4218a1e8df31be453bc5d30b2217a443a886d10e220441fc85e3211229da37cc74907f211cc1b88b9688e70fe417fc5e32111095e3a481ad0ba616442f4887d104e0fe42f1825705fe1e746f8874313d90bfe12b8749035a174c2c885e910ea21b4438881105fe29dc0d685d30b2217a443e87cb10ea21b44398ff10e861524239811d09d2145c29286f888e706b42e985910bd221cc7f883f90a9211cc08e889a85ff095c3a481ad0ba616442f4887d104e0bfc4f6cb350d430f247ea42ff835a174c35087430b2217a44398ff10a922f5c08e82fe8d4306b42e985910bd221cc7f883f90d421d0c23949b385ae100a239c59128ea210c4e342578e9206b42e985910bd221d4436887110220fe42f182570f3a37c48a4874314ed095e0d685d30b2217a443a886d10e2204412b847314ee149428b84e9035a174c2c885e910fa1f2c43a886d10e63fc4831811d0df30fe4a15857f0b4a1be44d980910cf6128c219874315e526ce1fc836f02de018c95280fb05ae2b02239cd2522910bfe0a485a502e212142c1875106b5095e3a481ad0ba616442f4887510da21c4408825714ee06b42e985910bd221cc7f883f920c6047444d89b284af095c0d683f905fe11cc0ce947888e74b943a485d30b2217a443e882708e627c4563850728ea0b5c671832f08090bfe0a482570b7216943a481ad0ba616442f488731fe20fe417f86a18d4251e24dfc4ed23c90bfe2e985910bd221d44368743227251d46ee875109da42cc4f64257831606b42e985910bd221d443688731fe221c440882ff0a4a095c4df8a8b034127161e59298937f06b42e985910bd221f441383b1077e21744df85d30b2217a443e882710ea21b437c944b15a9095e17f85250a2e13a40d685d30b2217a443e87cb25ca095c08e89c513e22b1c5cc80c705ae03da4e2cdff0359095e0a482ff0a4a062c2d281ad0ba616442f4887d104e095a17fc1ad0ba616442f4887510da21cc7f8887110220bfc4e28a8b823a418c53bc591162618ce3ab83cb02820cfc319885c938b0bfc0c58749035a174c2c885e910fa209c1fc81a111360ec41df885d136626fe569944b137d26ce2e985910bd221d443686f90e8651d242ec59125cd1be64e0875722710bfe2d281ad25ca1be417f812f08e6023494b80b920422b1c5cc8ae509da073469b4473a5ca1d242e985910bd221f441389f1158e141ca3a847305ae1fcc202832d1a6d1be60d685d30b2217a44398ff105fe1a8608e906288e7141c16b8da31bbe35f40b3872109410bfe9728149031616940d685d30b2217a443e882707f245cc12bc1a102e20ec41df8087017a521c20283ff01420f1416486d5058506b623982570b4606b42ec941b0b4604c47ca85d90bea43dc3228f23085a14dc97085a302e2051c2ec89b2835b0bfc1af81ad16b518ce191876686bf095c2ec84730b4618cca0d863306be06b423982570b4617642fa84e90d421be405c8ae505a61a8c5bc8a7716251be642e81ad17511a86319885d06be06b45d486a105ba1be44e24a778eae16548bf46a196f22c4c2ca86690eae2a2a319c63308e6095c2d185d90bea0244350853725c23e5409890f728523a3421d928513674a443a3861b1fee3edc78346a184ae1764988900b06be21740d68ba913661a8416e89c5937e2ca44e249b3835a095c42e85d920160d7c5d486f926221a8237cc2dd05a63ab44d946a196262e644f883cb0282031c350463386be21740d6847304ae168c2ec85f51dba0bfc1b786330d0e1be453b8a971b4929de3a48ac524da2dda37ccf95238a04c401b816e8c670bfc1af836f08e6095c2d185d90bea402c3198f95026212340b7463385fe0d7c1b7885d035a31e456382d90cd635d42d386331669169e756830886bf095c2ec84730b46052453b9143035a0d7c2d391b713e1169e1af82570bb211cc2d1814914ee450c0d685f50b4e14744f845a794ee11cc12b8edd0b4617642fa868705fe21740a49143035a14b42d386f917512a5e33491d88df32de45638b350cd20b641f98f4c8b4f1d7c1f480b9251a1aec5d48b790b2a1be21afc47304ae3b7442e875f14ee05242d185d90bea03ac29685a706d22f1c0b981770b0604a41af84d30b9a1dfc7ee835c8b4f095c2ec84730b46052453b914310ba06b42d3847304ae168c2ec85f514ee2174075852d152b1d7c1f48f3c94ef11cc12b85a30bb217d40a49429201606b44f8847304ae168c2ec85f5029250a4972885d035a29dc2d3cac7166a169c5d44a7788e6095c42e875f0b4617642fa814928524b9498881ad09d20fa494686bb158e2e645d482d72601217623982570f2a3b7242cc4ab16ad1a667fb90c68b4f0b74a39430b8796050435041ad85fe14fc12b84731dba0c2c66481ad0f2a168c2ec85f509d21a644e985230b4e5084580469985fe14fc12b84731dba0c2c66481ad0f2a168c2ec85f509d2274c29191b70d32169e2d38b488d332d1c8c38aa486171d0c23982570b4617642fa84e90d32169c18581ad0baa162c42c8523160e1d5c1e580b90ece2b6c45982d3295121662c589c10eae0f2c0a092470ece229c4598811104e0cfc8898321138e24e41fe469984ae11cc2d185d90bea3b743ca81ad061627e429194248617) (ReplayFast.packedGroup 6 0x154e0e481c70749118601f94848667095c3b18b5b08c22d8c1998b491c9a2d42199c2570aa62c0c3b18b5b0666289c37c900b0b9e33245e746f984ae154c58187570ec62d6c1ad8b6088c3095c5f482570aa62c0c3ab81410ec62d6c2c585350bc2174437c8b49199246942308769269a229a44dc0d922051be612b855316061d5c3b18b5b0b160ccc5138cc91136047498f455384ae1d8c5ad8333144e22845a885d50df22d8c2a98b491c9b3324a1146f98b461be2450c33304ae289c3b18b5b16c217444508b630f3a154c5a486690a161d246648dff1f4e047494786848aa705245ad858b011a169497281711552332408e866b0aa522865ad88a1169227bc5a848a196b617440a4858b1286251404685a50a4a05c4664811d0a923fc445487650cca22848e34be9835a2d423b1c33304ae289c4a1884688c3162c29a876317d2229c458886121b611842f34bcf811a148c2c585350b4617840a0875724321d9c3328bce88eb112c27584749a4b178c0d64bcf97d2229c21988610892127a57cc3ed1fc12166161883580b207ea3edc6410c7e43722dbc15d18ae4602234c8550fca0692199c25702aa11a45b0833316a1147e2cc883488d3095c2f18b5108d22d8c3ce80b91c9911a612b8b5128ae21d487c886d10e2166409d81550bc2147c5819193281652349f68757023a0dc45e2886108d22be45a4451f84ae2d4428f8b1b28ae21d487c813b2292062c5a885991a4a1dd41f4875f0f261f6c387815f16b6018ca02810c8a3f515c43a90f910da21c44ee88730ba6178c09d82570bc249749ec818116060f140d2875f017e448c3b785c70a3e1e745ec87910b6e1b8442c451f8ba60bdc28f8b7716ae2aa427684ab230621945a48525179d3cce29284a49e47083c6a04f198ebe0fa4364928c9dab182c3584e7d8d62384a63cc13b1fb606925ebc05b20e52e96390879c972f0f2c0a09144972b08dc6e14b7783d63d3a5accb5903512dae3038022968f1d7c1f99122965f1dd43504b1f823a4c2210ac827080105860b08215289e26b2580d16d08092bce3f181a695c349bc369851b0b7616f426f857d0f152b4e2759276959f1b34a704a9783d61d7c1f98360951719bc3b24a7785ae101241ac7571069257e8cd876488ef11dc5b5866f157111de335866915550c2e11781d484af0c2c4af82570e7e1d0c5c4945f08ed257e185825721262c9a239d2e1264e5112185c30b04ae11cc54b895e90a71d5c0a0885292bf2e342c88b090eae0f2c0a0885d0646214e19f881521b6427442944738616095c23987510ebe2e342c88767114e22c44ee90db0bd216b47df8b0888e70c2c239489da34a229c45889dd21b6214e7df85ad0bd11da62c8930c8dfb4524692879c8d431b54a70430b84ae0c2c37e8b2708ee06041e4909316520ecc350873f0e862c2484b882117121d7c0a4856b10da406c7009007221e11f45b646fd8616095c5938b9121261e543a19383171111de593944d146d0c2e23b85a314ee095c1858b890e92162c3a18bd70bb217d427487690a4614544f38939170e031c37e8f3316111da62748dab1be22db43348de515161d9434382311612229c4598d3f0eae0f2c0a08811104e0ffc18f833e8617168c29b901b09d250b4291851513ce2e1c16e80c70dfa0c2c58446fd87d21d7c0a492e5251a160c55d86bb089219ac37e885309a111ee11b868488ef29dc3ba8257146e04ec2cc8f4916120fa43af928d0d7611dc5b6847b17121d243a18125214e2f5c67585cf03161da498887d98b9a1a5c25b447b92be258429b901b0bae13a4291851513ce2e1c78c818b023a173425487d888ef3d2458485990cd211dc5c48743024a4d643b244778cd204ec80d859b0bae11dc2748abb08f6084c4f3889d0a3a1bf45c382c905a6112c9088add017e093ca484a7784ae52cc5c849eda0260b64421d167116518ce3af8e7c86bf158491042ff880a084c410425785fe095c56789ed06be16442e985e910e221d443e881110da209c31986a115ee271c421840305ba0b5c59e8a9907e629da421c75f0bb6174c2f4887d104e21d487c88430b962b4c20283b1034242e408e917d143d2b4e1e282dd05ae2cf454c8a77829a0da49648a1f023a29da567c2ff04ae0fe44f6835f0b22174c2f4887110ea21f44ee881110da43e441386330d422bdc3af8acf02f6172c421919d129a287a421c3f910852b3e2ed893b126e4e6450f917d023a068405c83c294ef04ec98d49ed8bc60d7a3e9c13b034917966c38c3304163502239c3f910790bfe1af85d30b2217a4438881110ea21b4319887d104e43e42f1825707f2176c23989ed285a101416482ff160e0dc450c84ff1b5a04ec3e985e526be20f46d1879d1526018c08e85730e3e091481785548c67164431949ed84ae16741af85d30b2217a443e882710ea43e443685e307f211cc42e840521123ab441e8ad50afa1d4416882cb0ed627045498665011e12941698525162d11ce2ed818b07620ee40d090b9023a45f47568a10842719a42ca886d0426159c887425784ae11cc59a8181079206b42e988a513d9210e1e2912284af0d7c2c584730e86210c4f78257164511ce2398a7706bd2a5e1fc908888e70d7c1ad89ef0eae11cc12b8b06951736ac6ee8de506d21a1a37cc5270f2a17ea12bc1ad0ba6)) (q (ReplayFast.packedGroup 6 0x38b4723949129d23344669907b29e3088467345138dce144a83dc801069a337c3178bb30cb653b414a82a119aa33a4132907b10061eac5d994ef08fe338c67084b90d4d200614f8c9b1766196ca768227279e305414a82a1008a335467494ef04ca338c07784c7100153a667e8e47292253a4a75865b0c7219fc39083251a81144e2638512a9df1c8c2418684a9db15d41a98f14a9d70c941948d3e9dab53246d7837b07123582687cd131a810a2614486370e2e3b5468754e999fa52441928d26a68b4d1482254c986f60e046b14e4799fa391ca48c63d0076411278ad05303f601742c14e4799ae34ac6a28cfd1c8e0d1c1928d729c8f335c32d81fb06e616bc341863906623612716ccfd0ae616047168355299205c41b94e2d99fa334c6a28d110cae19fc31e86391a4e34761988d569a231c846ac4d0f8e2e420267ec237044a3512249c4932921002e009800b012d33de6bb81ff1a9533ce6798f151a1e0cb418f8d1099e733cc67b8e47065238a267bc321065e38b2679ccf319ee0c8c67e4d0f9e2a343c1938d1c9e2b0cc419583251e295376009800b01250d461a8823b081a0dba353c6e70d4d53261aa8226a96f05b424d80989003027c83a80cb0f7e2002a54c7f71006092e0f28005049510266de8dcb0812361aa48c63b0d0544562cb9114a91b43646c4548982a2039c0db54758a7e10d493d8c28a14b42940a744e18a3a1382a39c3f123954e2609893629c5f372c9c48d9a9a3334641928f109a3f08041058e769a2733b41928d9a99ff347c6898cff064238ba689c32b063e344a68fce491a3e0c9478b546f990e11bc7ad5447803e004405e401d803a003c05e4fa98dda1bcc7d443bb87a60eea9c6c7f3208a18f425153598a0e49fc914d38d01ed42be9ac8d2e98e70fbc0c892291fc216046394b6b83862dac82241338b3e04cc857543d8e6e0c5aa18c6230ca211c43788670a85b189c4378437105a1fc299ac635105a4cd2602cd3104ba35822b0c775180911e62b0856908f13c3e988868493b73c3c4ed8f2ea48f05bc0bb812f0af6051c923542797a21732a12c18524cd508e2c885eca8430d9c8a850a1a3964cf420390a0a83b1a5434883aaa7bf00d40ed53c79c3238cc1038df699eb33d41948e36836b06140da53599aea08346d2534d9a7e33442a18d3487770b9c1dd841aa4ff174c28385eaa003177c2e9927e8ac714dc29d874c8993158c26488648b7f1d7c3c944e181ae40042dd85bf09c215fc0d844cf86ce4502234c4fb0b5221c42678468a68b003400483190c1a07ea99ac12508714c9e006800b072a09dc12c861306354c8e6d68d75082e367268acd151a2e0cb467a5181827a505c1ff50cd879206042c883a7233a49844ee80f3219906a60c083c903512b3e85f8ace8b53212c4ee918088d317ac2f685a908d1489e27d91e310e2489a407c80f06e102ae2e480aa8a8b161c2a24b758b222dd20a7c589029d454e07e91528b5f1694a0e404b8b5e012a84dc59321354c7e0e293c688cb165c23250cf81de433a925c5db249524562178914a553166495451018b2a4402911c5992445214627b8850a60302d49a250bb8b164c7a2a9c5532175493e9278790a44f031c27d93010bda16b42d4855d0352489ca5744698ac211a2267c5ad0bd511a60638469099d4c3e37092dc89a3031c27d93010bd60f14438879313ba212c35d84d0842b085443e530d89f6478a984c50d27354c0627d85eb23c621c2977c58f25cd43f687e85eca5bb0fb49464aaf8042004409b49a9935201ac5574fb38c7a3eca0acd0fb02b14b3e29e853b06314b362c992e68f4f1f3c87c89dd10ea4d042d6919c8d7b1af43d351e39096277406381ab035215a48f152c9827606aa831c59120c54b1e86085eca31b0f948c690b6a57b09a472c529990ea43e49475297a8761ca237cc5190df1254e2d28952a50300ec940528f8b2245f2941c73f28be332293bc3cb080549be2cf9258a4cf14e496652618276512292fc7431731496e28885eca48f3fdc2e6522d939213ec5a052218a1a13cc4e55219876e2c6a802c6070c321d2a456d00516ae031c27d88ac8da71b4c3ce48bb9176025a8fbc7432349418e2e89062a3cb04ec9af51dd8e862c4a2a2c5d10a8945c62a18b12a147167424e4b1f8cf612722d8c50d00d645c2285c5910cd23efc2858875163e428a06fc0df0b6147661378e38a31b07dc16244d189a246328e2c671086e20b4442518d89f6496a8c0c0c72301461e16a92bc8db31b6427351858ebe51aa8c0d25b09a315a4268517fa66a0afa8b3c12523b9452e25580c724c1451627d8b2ca28719cc250512982764612545c743258642645454c8f991e39541008e88a2470bbc8a551098af6051c88451038bce426480950f78ae6499a859c3811ad1429e335918ca13b17440928743166141ce0c593dea017420c08e815c9fb709946b04fcd9a8207fc6ac4fbf8a1617b27dbc3711b3d3d362a5917d0b5a514a7a4c81b0fed3cf62aa91e90aad3cde225939b10e2212c92f4f35835a2ada763c03f204139360a083cb03552fa62c58743225128a60d68a28979f0dc46d64ac98dde368a4afc20527752286a2782cb1591227616c866b12bd18ce0a9863290a7511481447638b220f2c973889d0646214a37cc453261d173e03d81531d8d) (q (ReplayFast.packedGroup 6 0x1e643ca85a30bb2391c26a81612406147435a84b728361d247e2825b09b202d40808107015e066c5fd869702c605dc74994971c260b0410c902082c7058c35c8bf089b302d40d0810721a22fc40b844b7816a061c0c58189096e135e0c481870046051c89d819702e1135647c89750666233225bc25b0032181c30a8e8d200a49e49ed81dd1cf90b5648c825711dd05864fb809184ae265a03fc16115b201f455282d5134101f616682cf13a1017e7239263211e49e4048807d00be135403f80a7096e185c85844d58142040434c407f80be02440cb9263211e3b742ec938d24f21dfc3be82c322be0294858405f80fa02440cb8129025e168c931908f24f23b742ec8e47028e01fc26a8bc11fd21734269805f28cd135602d932880ff051c00985c109aa1a7426982c300b20afa03ec091032e168c76e879900fe176472384d9028e01f422d817706d22f047f484d72212018226cc5a324c6423c723851d0a2a02440cd8197025204bc93c8edd0f3233243ca807f0bb213649b790b11dca028405286d902c61b841618bc109a51b6692386b98efe26a226cc19b02ce390c4c189a921621e143bf80a109ce15dc05140918b46498c84792791dba1e643ca874900fe176472386fb02e205cc0428091011608bc11d84d9247e1ae490386b5017a00743258189014e068486880a30aee14ec36c46b98f2a14b234cd00101d113662d186fb02e601fc0b882230476022c0488085250a498c84792791dba1e547e285d91c8e14b434c84d709b6136435c85c5030e160ca218783057d1ae60d08fe90d722fac5f786e517d921260c588488d331bec03f85a302e202440458e471dba1e542969263211e05cc1118085250a49e495787850582457c13e86988df7498c84792791dba1e642ec86fb0b961dcc3bf87750efa068483e93c50786059405980bb1e0e071415f46fb828605242c0857b00fe498c84792791dba1e643ca87490bb2391ca1480bb297e068477686fb078552fe01d818b03320c5467954298286168c94285d928863d8430481c30c2e50a44c1816526dd50a62bd85d90146391c9018515017a1abc5f881990525498e2ec8e470b463e5473a813128be4d2492c86cf0c361cd49319428a78b01fc76e87990f2a168c0cd816f250a05cc04280910286260c931802301664342269c7850f061dfc2c180a30b9a134c25b869d0c2e008c02f805b05814e365e085cca4f347e44bf50c783ba4bea847c7491b093bc65478eef8e862a1a776c77d014613542e640879dda3bc43728eee80ff3b743cc807f010d2fc62bd92671ec2028c2e68617096d021e1b78d7480ff3b743cc85a300fe45d40978087204204a40e18bf1271a02cc7a34bf19dba1e642d1807f22ea04bc043902102521e5472380b316d602e4296845b17822522043c5a31dba1e6403f917503363b742d1807f0f3245d409887491b0a35dc1968d2a80ff3b743cc85a30bb2391c9e2811d24f2480c2428087091a423c3a4807f218e0754a5f894917e20cc45ef54bf83aa1d2408e942b06de15ec0a194bf062a3f74a74c3bf243501fe2d193c5023a391c93c848d211e1d24043807f090a3b743cc85c50312062c0c38b6b12920dbc18a94bf823a4e1c1928cf4a913051c45c5403835a11da9e7c3291ae549e67238edd0b4600c40839153012e051c02a8053178249e42c153c599ae059c6ba532997823fa2976c3f71f8149e63c18781058949b64fd874313e133266648b64a4c717647b0515f838a071c1604e9387da062c3ba885f058a0b0c9338e93038a0954858910983da014c9314fc5a4da2ec245dc14928524544098939902660da445d81709ec3050c88446978efa457a26ac69709aa12da749c3ed058a4a3493c927d04460dba721c167012201f44c18ee50a59262612b8988835f06bca5f4e0b9c163f147ae86e51ebd382e7b08f670de23daa68acd1526564ca47494d159c36390c1308e0a9123345444892ec9c4f0cb4713539d8646276a786ce31064e3c3296bc8911e5d0d761ee875f06ba3f743c652cf889613dc06392d68b5313f42d452c7844a4f3a140c2811d1d4afe1ca831aa55b00e408951d386ce0f42852c5050bd542562c081b509ba1e4a83dc3b3212940061fb91ca9c8f168c8f34e2d87e2522268ec14700fe3fd2688cf6f1c9209947584cfd8b264b1c1ff4cd9a57e1e4a3f1c7e323a52ef609290a4945713b49bc900110e1276621492ac9353500c6ce483787a60962403c80710fd20066ce8cdb065e36aa3dec7bd135201bc03489d88f7b20dc515474b8d164f12110c4b908da10da022ccfd1c5a391ca48907b100201143a582a104420a7c32d87bd193a34b469e94ed29de0d1c69b9053044e0dbc26386e709ca306417a82f301de27aa3dec2210cb60cc41958bbd06ee0dbc0a483471b3218e43de8682977b104c17a91bd051236ea3a5c8010e96351a414c7fb10511d2e688874a8bf7168c2fd47bd8b4a4e742c1474ba922349c5de8d1d05131a1431c91cd0e6e19fc992859d0e9501164009491008a349c6a982890656352a23fc25b0d6508865e18347259d011614f865b044234ec6ca8bd5196200ac1a394ed044e4f3ca77847f185e0a541508015008a37646e88d6b1bd241b423680ef0c6a027c2638deb01961ef482f4801a922334466c8cd3068e2004a78507b99fa) (ReplayFast.packedGroup 6 0x4ec2093d13704d609946ad869f1e0e104c0e581271fea096c1cc82370f9a0c243da810908da359a3dac0270c5e0c2407580ff02121ed46508d670402088425c8d43105e0a8442b85131ad91f363908d70873309941cc8e928f6b03ac07f81091942359c023883304410e6634f826b04ca356c7838413024e0e643718d710e921e740cd93e887331a7c7c4812704ca09ac6ad862f03963fd4237820f004e3c1c0cd8ed1073208746a1865100923b94338439988260ddc7ca8748824f09941358d5b0c5e1a7c5ea8f0704b60e640938155033e357c20987b51ade19143b68f890f9a0dc41bb8337043a350c328804923ae1fdc435867122cb117c92247cd8c8a00f43788d6702124a6a3dac69f1e0e066c1988ed08733066c8b2412784ca1a7c7838e7d04ca00f4013826b1ab61a7c5ea8f0704b60c9419891371aba35bc2098399033e049c0518047194203fc05e412788260e648e681c9007a10b4031819f01461b3ca5180bd08be14fc07f80750f6a1f34093810f20da468c7a3834700c10e661cc83c2a2cb083c1008d69008a357a7facff51a6944e6697913784ca357a884c25b20654286416886b086e1a8c33850959a5234ec1338d30a11f0c946ae4bd5977e09945ea4ff59ba209946b24ed19da233527edc5431ba93e266b482651bc13c1e783826f1fb53c1e6b582631b6d3b964428887266a1ee403a4eb7846a059c1bb4e939ade0cb41988d611cfb066c66a47b38f66390e3f7886e9b8f08a46af4c5fa9621ada602c6130d6d22ee62f825b1b8e390c74988bb033e066473e903f0d6d22ee45d825f180939f60cf8e7c9d272f0412e8bba9cfb066c73e8cd704ba334273ec63f1cfa36141988d2a9cfb096c35a819b260e190431f825d269a27c473e8c1900623a4a73ec0f31cf93a4e12d819b260e190431f825d269a27c435a80bd014232740788e7d9a6e1c646a04e439b8e096c62f8bbf1ab634a41348d610336067c0cc8cd5207e1adc31f83311add371e96d8c5f84b6317c6e38bd51ad6097c12e8db71a76066c0cf803b19ce486c05e8a3d003637ac72183291b29371e12d826d04d609846948d61177e00ec0cd819f017a486c00d8a3d1c86371c6ae4e4387321cec18d4dc799aa0ca46b74c5f84b6356c6c08bc104ca099c6958d770076067c05e921b0036066c66b803b18be40c451e86051b0a0c6c9e74c5f8336335c01d8399147a35cc1948d8481a304ec2cc86690a1e01ac068911488f311e488a4c47827a505a605c13d232d152e1e481810a951b7631a84390dba06ea5fdc03101292fc6876858297db04c42cf8174979b209c2014b7780c63fd2574c5db0262167c8504a5f8dd21bcc60549f7a1e20fbc3ba909493a345b40ab49b7a3e2493a4c4c2d701f1260e8cc923492f3117c21a850324f637324bac14520060a8c8e5454b824a152a48cc63f0d5d23e687c94e291df160c243817686b307240e2835891a306443ba83ef0755092e329868d049521fe3f787fb203217f443f48cd9d6e11bc62f48bb9ab635dc1318d2a8d730fdc07387930b8e172c273857f037112de93982af029506be0f58b770daa45fa0a7d1950bd1017e2d180dd1dba1e540a784b7035e017c16485d91c8e1ae48008a8e8d7325f44bf86b9167e0ecc1e481810fc62c643af83f31b922f3445d87488d732e4c5d887751d5a1ad436c8aed0e9210063518dea829f037425b81af00be3b743cc87950e7e517c7e2814f2122169c7788ead17261ad457683ed1fda1a8c58c83cb1b89053e39f945f0d7206bc06e873f28be2cfc1d984b724da017c1648e47119a0f240c0851508022bcc40f81411fe22e4c5c08bab1632053c21a8fed07e60cc46df87f31a65233646683b3167d233659f83c9030250240638ba2917f37143728dc6900f0ecc53546fb8ca21a2c40340dd8d3203748008a7c8db304c4925469984ae06ba2a4c1412891037693180dc89a714ec18d40dd9c8e134c28a8edd0bc606b43ca85a30bb2152406e8a79150e1fe4546454992f2253c3fc896889a73b742f181ad096e06bc3cc87951c8e14b42698549066e1d5ca15869920022a1a34cc11d0d321ae68008ef08d3317547c445499dba178c0d687950a922c5c8838a8c8a93178c0d68549150e441c58945498b463b743ca81af096e134c723852d0bc606b42ea90010e86162c2748a670ebe4b9452e83f3188e404c35d88a90f263fc42e185490b060474242916489a7178c0d681450292299c0a285e3035a17645468a870eae051409c85d513362a1425593132272047445388a9102221047e8929d14d6212453044b79c8e042402f41b18d0a08dc11c816e80bf017c0d7cedd0f32178c800816396ca2d440d68a7281bb06148e58145036203743c1877f035e038ca1f853d2162008c018817081a72d941998a7280bf058c069805f0172246a02fc0d300be12dc16e88d104ae400445f40d3a002017c06984b70bc6134a26cc989136d134e16e84d509a5135e12b898a89ab266c0d689e689a70b744fd44b7a0023b743ca82d59762095c54640d382c63b743ca85a30bb2391c25b80d301721352069c5a30bb23b743cc805f02c6391c25b80b905aa513c8db808b238e002400a814701a6442426b80610aee3bb426982c489ab2ba412b8a5e896f06148e591370efe499a0b1d00100be0b44169825b1dba)))) (q (q (ReplayFast.packedGroup 6 0x218e8e18aea90a3286c5308add0bc606b457645b390a2218c2d992a293b3031c27b844b0276490488a4887a6da28f241cc1c5038608fa3e0c589086a13ac225883882f305e41d747899b12446c6ce4723811a450468e816f02864e02247c759062d0f7e73d820d1cdd0e66693820d1aa10d461058d26849b14f429b85c51d6500ce0198136847304f488a421d863e35ca10dc593027a45da0d8c3df2209049e0929062824301a40c08c78814f16342a5407580d62ef2022c6370e021ac2012c391062d002e012800b2271009600580751b8e3682005c075004a098413381270d3e096c00590951b6235dc114901e8017002c81881d50c923faa005c0450c462eec6958d35007a086c0908d37017a067c0cc819b014e0284005888703fa0874693865110de1fdc43581b108be19c43728d411dda34f20d8c44123d22b8c79e85330a5615c438884e6801734dc60c848d0015048610d803d1776048460c82350f9a06c4693805325a2025c0b68481043f160c1aa9254836308d42098385193a0c24378804d0ca206c40f487f710361ff410f8d3c836308d4209833706dd0486378862308e206c464e8121053e349c11682a71a7908b632786711c86220a090c209024106c603180bf013e011c07781b08437188c075810501fe042460c8c9d1a6e027c02386f10363086c69e84c71fb206c4065421b98323274238821b0542349a10fc70f1a81086e32882090ce24eb480c4045843608b469c80451a6906c640d87c0808b34ac20982370d16011410f8308808b34ac2098237073234dc03180eb01fe327404f804703621b8c3858d3d098e032c3e0881b0d82194c0cd8044836308e411b8413033606c424791748473104c3b6422d8e46225c6bd4075804a0984093825b045a01d411c8351049a1c8c7688d7e8e4708a40ea424d805218b43458d2b1a72104c11b83991a6e088441587fb043e0c2407f8c9d013e48cc12643998e4604241844351a27201d46d2828184b63b4211cc075045a0094130825b04720a0460f93f718590a0612d93cd050235fa11cc1271832049c03a8d3904b6009411682611a5608e408283510f120c221a8c075024e34e401282611a56087e3908d408437086c5dd8d2b183234e42098235006204143e694b706120e1410f8099012e014c1a89488843f104c75b839880eb08b40128261024e096c03a845f08de11ac10f800b8016086e0ea8229045e307a005cd2b1832086c11a8031001602f245dc59f21b9087e10f91388f731c943ce421f80ea11bc116802504c235d41408c22843704140848c2a80eb08b40128261024e01d410d81d51a55086e03a822d03aa08b40128127043e349c316868b054234f4372864f0f72066c10d8433087214fc3a4934c910f104c18487251a811ee641588690d7d1e2620b8d40843f049c10f8c190e63082473e421f843e1944093802500ea1994116825b1a5e04142098385193a0c2401887cd03be2eec316868b033e06640cd8cd10e6212e405e8d37014e002c3888497090a1e241634731809a027c0ef8429037e276421b873110561fbc3cf901903d2043c0889393066e0c621c2c031020a48fa10fc127045a086e01688ba80eb08b4012812700ea00a401688bb043609841158cd4843709847478c1e80eb0094130812700ea194482f80750ca23fd409380750ca2193c8114075804a09840938ee520be3b947fa812700ea3b9464e8121853e349a03ac1fd1f1208b43168429004a09840df8127013e40648268883110a221c41687b90872086c10f804700ea1e7c0908385042e22ee0cd8cd0870b066c669421b83fa009413081271a56351445d821b01d60e1460f504d83fa18b433886e5209a417e6958d45043235d2826cff52047349c1508d3c9feb08a410b8d48843f087c60d82171831087e10f822b1a4d3e2631687f121421fda772c1fd1cfa0094130812719aa3a3c115823522713a3e695822f1ae9335660c8c1f0452308a116c02504c2099c093869f212a35dc66a81fd045608b410b8c251b6a352c73ec65108de00a4316942d10de1a8c9d74cd58d3e049c6a190949063096c81041e78e4a0c22012c12704b634a46af80251ac200ec13690231ab500966af8e8f1aca20c40938d2904b644240f3822f045230740128e7c83cf35bc316845f2042075c006803f006a181431e8cd5183a35a4749882b0fde079a749c02d20bd3a3e0938d291b8f096c44b4831824e34a44188dc7024e34a46a1c25b1cc5079e1948d5d06320cdc1a38d430092194410481e69063049c694825b007640846ad826d1ac2066c0938d291d1e307466a8025205e3592012c25b024e34a401d8d5b147a35bc31580251062221c7498d5e9da318f48184e9383fa08641188d431ad2194423786f30ce10096012825b024e34a401d8a3d1ade18ac82f846f209a35a2747c1271a522f541178d5e97ab096c419c03520411ed612d8e8e824f1a7c7838bd504d618bc1328d5b024e30740188105226e104c11a87cd0f6a025c04c805502ce05b42c18ed1064a0dbc1a58d5c86a31c2c1a847b58062356c082825b0f6a02f23e6c05102ca024a3dac45f1ab608d4082825b1e0e104c18486e317aa004c05094dd194205940b3816d1da20e647c481cb1a8649541a3908e87331c2c24380450b06077c1a8c351058d072e1018651009a) (ReplayFast.packedGroup 6 0x1ab435544d19036200a266c22f290911a660e8c2107023092231c44b086a12ac23a918909990f7609e935f21f64dfa1c5c4eb089614d42ea84350f5221047f7437fa67641120d8cc3d040a37e20d5c13d00d6165c0d3c8f902bd063e03586690a1e443c45788b1201a420c23c40d781ae2bb40c78ad507e6437c50a40d7831e2b540d38ad715da31e40d58ad901ae284486683331371069e0d58ad901ae28442c985e3031e2b541f28aed034e435c9d089b915be13ec2f6887d0362209c1d8840505ba2cbc57541b181ae063c56a85e315da3f7c0d341ab8bc6063c56a80d707b606ac56b81a715d906ae06b8a11031e2b541ed8a610b26177448e891b06f206041ee81ab15b606c43cb8aeb08c616fc35d84690dc22b7c27c85ed10e227749ec85cf0db62b742e9940106fe0e2c05791a304b24c0c0cf8d6088d31aec4dc846923dd118e0c78ad507b629840d8879715d6060406b8a110276178c2e3877d08c626e47dd887113ba069495180bf28d22b7a231c18f15aa0f6c53081b10efa172c2e185bd01ae2844428818f15aa0f741ed8a6103020de406b8a11027621c44ee81a5017e0bcca4b82c28363063c56a83dd0ebe060406b8a110b262f643c6876f25822b7c5158adc8357063c56a83dd0ebe0f6c530818101ae284409d85930bc61cac5758fbf10e221d44ee886d21f2069405f81ab13724a8ca358ade83572bb40c78ad501ae284448e891b23062a441b29135152d063e57680d71422063c5738593035629840d38ad7030249741e6903b21d21f7c4ee87a710121cfc08e886d10e24fb45729029281617b42388ada831f06ac53080d7142204f40c784d915da0ccc3ab91a1152206c42ad94ca83632bb40d58a61031e533c199418f95da06ac53080d71652063c56b41ab81ae06ac573833703620dc45088aed0b321d5c09e84d908c62f245e284d109c2229c8938ade836306ac50d8ae68357035c508891d1236164c0d58ad9274a26e40d88ae515ba049458741ab87f2035c50885e30f6226c40d58aed188e46047ea83b115ae234463988630f3926c63d883f901ae284409e81850b26178c48e891b078a0f1c56b90d7137216c456d8aed107a0d6c2b985810eb22b940dc925925c243d23d8c75715d91b6609e87572816476c9f6451f8a6a147a2b6c3f721ad119e3ca8ae088c7035c5088aed0b321d5c4dc813d09b244549ae806b0f622bac90b84670db215b42258adf0a36118a36cc79517b1119e3ca8bdc88c7406c22f846708c630ac9038dcc89a32bb43ab859523ee443c5728aeb0a4e406a06ec13d1f9d035e06b900114c1035e36c80dd15ce3f0c43a886d0b0e035c56a91f715d9035e4d880d7152a2b5a06bc6d901ba2b9c7e180d715b20f241d990c281af037457380d71372134456e49b182921b6406e8ae701ae26e47e1887d0f9621d441d887115be13ec98680c713622b5c1e48ad91fda0d9c3958a9115da2bac8b582db15b62ddc07c49b181ae26e406e8ae715be11a435d885e8db326c456b80d715ca167c3ba86d89363037457380d7137226c45308add24fe21c442589dd0a0e2b945748adb0b3e14dc0c0925d22962b5456f8453129126c657280d713612ba606b89b901ba2b9c984945f0e7e21d441d886d01ba2b9c2c78ae915da517c39f8131234a453c56a4ae995da035c4dc80dd15ce14342c79101234a2a441b48ad49363176c098859f15d24cf486886d881af2bb406b8adb01ba2b9c48d89b113de2b7206bcc39023a035c56c85a5011a335456a80dd15ce246c4238ae515da34763a18757217533561b392889873247448d946281af035c1fc91af14c20ccc57640dd81ba2bb25dec5a30f364bda50acc3914c1069e5308ae7034e0ccc50a948b15ba141457541a7977a28420c7c1a71422063c5738bbda13a2ef4572418f95b21e640c7857325ed069e5088a6107f2069c2f18c39835a2b725dec9b914c2284461c81a7177a13620d3cad9027626e42cc8ae70b621dd40d38b4707962b5261cc9b914c2533c5738c390a0e2b7261cd4cf142a2b9a5dec0d129662baa50aca110b3217b443a90f9241a4a3c9b28ae481af017c573891b123a211c5728bbd14c2051450a80d715b62b7c56e8c3915d92ef656b891d12360f249cc83b3218a2b924d8c84715c9218e4318adf22b22b6c27f8adc90c713b456e41ab827a164c2f68cfd10e221d440890f9067e0c8498c40d781ae400a0d3cadb027626e443189dd034e06ac9ec817b017e031c56b8adf07da1b842298fe71fc245842738ae70f3a16ec2c987a722fa0ef485e486390e213645738851a8ae2b72268d42115ca2bb44f78adb24fe21c44ee85070ba6169426890eb14c2214456a8367284205cc572811d1bfe2bb2428c87510da21c44ee925d15ae4e245728aed0b0e47da268c5810292051456a8a6124ba2b5c3ba92dd09a247ba26cc05f15b62844431885109b1150615382a50369137605f83c50369136690186e30d6a13744d8941115b213648838bbc89bb16842ec931115ba137456c8adf0a822b548838a6102b62bb22a0c4ab05ba17642fa84e90806207c410884115da43e4436813d232e464c9af8ae50a82150c25e44dd8bb22b7456c85e3078a2bb40d68a61030a441c0da81b315aa15ec2c083c715ae1dd426e928c98f3441c5304bbd86e2369a51ed06910dd)) (q (ReplayFast.packedGroup 6 0x508c43889dd115e235a1f1c38312e50e2e1c586690cde244a1c5c94b0cd6242a1c1c34f01ba26e41bc80110c320084303831b200a2abc93c8d9919d653ac6d5855b20890d3e07c80dd085a183c3038f95069e0e0c19e836b0cfe47ec802838b0bc649e4a018de4871710b47ca80dd07060cf41b591fb06ce0d3c07c896312e625ac5f48b17120a248c27c8a8a870703e40d18963003e0064074842d1f2a401493c88d706bb031c65a434f81f203744b1802107060d3c3cb835c869f0d3c2168f9524f2235c2c8842d1f2a30d41c58927124a248c2e88ff28717177c3ab814112c225ac1c5895086bb0d9c1ae4383803203e40d1801f01d603a44b180c7085a3e54802927919690d3e5de897281f3240c1a780dd01f20bd41ed90eb07c61e5c2ba84231cea203a1a7c0dd069e286c481434f920603741ed80f9069e0f8c73a83830ab652f430c86070e8a0de4010831d00220f040ee8aaf0f510e0e303860f0cfe03741c183e321d60d3c1bc80210c320f6c18e83f9085a004400c84270126202c29889d508ee3de47c98f1f06f64fac1e08f5c88ef11dc7928914884f4e9406e43838c2a181c357434fa6f6037207cca3f01bb0e0c29c897f01f2251406e842701d612c40d1854b12a60d3a2a5c1ad12ba0b7434c926111c512c62a580dc884f03741c1853912fe03e42588427220e23da213cc53220e230206ec3830a7225fc07c894512c6037421384b1835a256c62988d6884f109c5948b16884f031c0d489dd103a0b7493b892e81bb24bc1c1853912fe25143ab83c7084e23ec4b681850bb240044738599027a445c40880dc884f251407c897f0a720e0c21383c70ed60b74410886d21f212c44b985a125ee40042ec94250c2a181c3be877f0d5e367c6bc88bf172a0dd2258c42d085e23dc2d0805f11b2502c3f093ec884f235c6298972870714e44bf894512c6164435583831012109c80085ed10e221f441384b10db223ec460876b85ba100a258c9dd0792497498688c4884f20244aa892e87071aac4bf8591128a14e407c896301d61dac1c19423291e13e44ae438388be0e0c50a896a8707109c476892f0ba214d443e882710ea43e44368871102216442ef8757078e502c09e93ed26322184862840326d20cfc108844f070612c480a476b8b2210b47ca808d0bfa4ffc33288cb10ea21b43b2876b0e861d5c49348cba6f24b0c4ab46d98022008400f8019078a0f1c8e588f08d5703e44a986ab11da25fc2c8894512c614e440485ed10e2277486a86d8901313ec27c88ce8db314e44bd897f0b2225144b184f90bda21f441386d911820b741d984048db305444bf8591128a258c27c85ed10fa209c2f1853907e206dc3ce88d729360b7415382b3080610141be8e988d571aac4bf454ba20e240a29cc0f90a7210bc36c88d311da202407c897f0db2152c0a8842f0ebe415484e896a901325144bf825712051aae8838ad48a9703e44888808869f03e41a7859d12ca2514472897f0b32152c47b434f928a232c4b1801f00321d7c355943f11ee03a41e480c7194e0d3c65549118db2254c07c48d38b4a252236cc0f9128a1b6440491c31f9630d4494891111960b5c800854911ed20264b9920310111b664bf80f9128a258c36c892f11a6255427d88d692ab0f1c3ab85910bda21c443a881110da43e48d288ed027a4c64194833e925716749b548d38eae16442168011004210bc00f80190a4a234c410882510da436c3b58fc3291e1994851895491a70f1c7ea46d992fe03e44a28963085a3e547e58c350db2234c41290db1f86508c27d89f091a70f1c20188d705ae245a36cc42d1f2a0044010801f0032249c48288c50ba213ec16b85eb10fa209c36c89b3079223c2404c42d002210bc00c85a11362148451547e180c6487a36cd1cb078a2f3228fc3c7101113ce0d6895a81f325fc30c860701f213cc3ce851f12f61d1482589510cd249e47d3451f92f625fc2ed851f1d1a23b228fc5db12e6142c4a840f992a213cc4a280f90a3e2b544bf451f8bb2509406a86d881f3258c225805f2096177c0088019012a03e488389b907ee3f0409c88ed0fc2234c46789f1118a19a428f47e180d630b461383c7162e19a449546d9a00606d42ba877f25ed03e602f89631372259c476890311ae43543f087c9027606041e484f700d6031c96783a7247203e4376897689e713cc4a894c313721b6247cc79512391b66008801900be025421688d712d623e4614843512c113ce4a8897312c2258c279897f0b1e523c438884b274602fc43a90f910da177c56a900324d215d40a88e750b1e23b449786d90a6a25aa56ac333120513ce4b9896112c614ac2c7948f10e2212c25584f30896004400c88d7295e240c800809511f230aa54ac151036d06be1f9875f05e206ba548ceb11dd609847b74a618c0e00448634a2b8126127a090c599024128562ce8e7494234fa49658e009373166c73a49b1885a10bc2d08521163d247686992f69237161c7f948f991da01ac4a848b19b5e53246c648af830252723d4c7a9270e0c9c67a48a793b6389c7864863863a33ca16cc2d907f9214645283fe9013060440447b18eea17640c592668f534e1c68b83251c6d1b1611993de8d873c1c84a46ab82a250fa2fec4e927f2251a2f3c5c30b05173e91485e689c31b0c2fe86c489b3) (q (ReplayFast.packedGroup 6 0x30f2580c1c9038633ca0a7c593029d2b865708f1095db0cc47674aeb976a2f841948be495d30dac8044ae7816a02342d291c7108e516a572cdf1066233b2570ce39064e3d2a171c2e3276d2b7e36482be95bb2b7456f826304d2356a56fcd2b04be34a256ecd311ac209746bb4adba8fe2b6ca668eea95b74be412f8e2489bf10bc21884df00412b6668a8ad915b6097c1368e1095b738841338e0495b33454995826f1d292b5e118902c95ab029412c46c98dae00843644a6194c233c2545cfcd1b0d276e54589da9573002c6d344a7a4e6129a4edc9db1c3125968108ec712c92a5e0058aaf152e3602557c00b1ad52a5e12e8d3a942b285499381dc910f221c86e4a8ba7f638241308e3494c327541308cfa9457346471c4a158c0618148e7825893d7099468449db9db63a424eacd031a0209ac67744bb895612ea4dbcde11ba211ac6ec49b38c02484a36fc6df0eba4b724d8cd491b4a080c69749899832080c60d49678a2248a47dd47338ee21ccc3c9478988c21e244bb888f13111e264b384619b3a36243c483210646336c2308daa934b0e9483583aa93133674697832b19b525de6ce92871b5525b64b689ad0a0a26924b6c5110a0e2ae24b3c929100240940069484925300fc2618605208922c64588ed512520df46ae45f98bb217e24b2c08302dd258e76c820b1c6511de23b92c292bb1dd41d7495b8dce1bbc6c049579a4e34cc19c8d2c90a306041e4885092ab05441f8927492a738048218ae292972c040af4947882a361a4a0c597107643e490748c587de231249dc93b01e203cc608493b983e03bc651478d8f261c3c3c649318c52083c7d6492f8ee21dcc366934292572244261851292533b546c549259ea6249478b4927838a071c15f492587123ac2478c8f1189d248e1b28a96924318ec31c90dc923716442c38baa922b2a342878a7892272c5c28889c0922315cc96044cf8292133a485c59d23e523c64788e80920b166c8f949038b3e47ca47dc643268d23de40b881c91e3083c6fc44d38a7a134a473c5d10ed11a1e24c86868e9f14dc2bb856f27c21d3c01b84a491cb1c149cf41e38ca6078a0edc23103b5238e38c86ae91bf00dc9f048d98c52080c328867091a7117c04c403382ce00ca45ec46f117914ee29d85372021233e02380ed00e5232e38c8532844303bc25c82209193194c9de88a79e921b0242bc53726f9144e2898f0d13b5144e9ce88a68743117c94f439f87420e7a110c22108da20bc42b8512918b064495548c1817e06da45fc46f087115962c094ec8993159426448bd805250b2430c02b266916c62cb85b0829b2cbc0a641e1805e0782405c59926311f062ea87c08dbb00bc36e407d859601f2110c62d044120262e9891a8e9709843a540458d1e0112012c345004918c63188e928fc31ccc8ea463387e618ca055c5c10155133601a84cc8d3b0a0c9fb442b851e4e12056c0ad0d39012e215804a8f63457c8c6479ba2be25022dbc5970b6d05361f9814c8eff164c98d477d8b262c3a3a2c3e528d91cae28491868db3164c7a644bb8baa12ea35cc59322f901e603c91228d670b745cb84030b5a209486d92e886c307dc1b046ab8462521234cc5db088d078631a933f03750016002800303c23eb21cbc03d27c64d3c94f4119872e0464812460f9bda1b946f345fd864a0ca473445fb8bf617f470e82071ca917f610181ff1ded17ee7448e73041a37f21efc3df0bf64f1a1efc3df1bed17ee0ff82031db117de2e6857b0365177e27689ea8a9718bc9d44539a8761c9a298d397026f04dc37486ed1bc104de6c086e51afd044e0c2803f0386052c0d991c90aea04dc08985db0c0e10b4933929121b914a66f78ddf0dce37b2279c60523550e2e878858121cd0d7637086b8867b0fdc37080e7136e1ae43bd8cd8804314a419e8539004225fc1ae838b26c639d408e859d128e258447685d3253247421c5c97f06ba0cf44b191f912d6258447684ed22cd0d76298802109e625fa19ec53112e614e49c4897f0a620d7419e855b23f62dd48fc85fd119621d4436876529160e2a1aec5390042068c4bf8963003e006407488d70c32181c9c4874523f20d72298c7b10a7114a64a2802104ae25fa0ecc5a125ed0086010893b03b21ec44b941d9920614a451f80210a96076446f893107b624849b893a511910f563ab813d10c107667e985751cea0f5486491af216a152c00c8011012a178c4bf89630c1e181c2ef82ed05ea0a7c1738683122e0e2c298880903b2323a2efc80f2219152e2a5897f142a47e22a5ca1511da25ac4bf83db1f8621d44369193125d14e6010893a8a530084481893b0bc6258c216842f12c213b487885750b0248ac873879d0d761c343848f37093a2542258c00b1b0111de43e87cb01e9109e38d8dde87c71e746e543838f36149c2fd434f9b120c9469740f980d22622010c02112fd03762ec85f70ae60f84a28402181f20d3c1bc80210c320c7406e8615003e1e5c6cd8383078a0dec7178dbd078209621c1d12b01b90d3e07c872b01b903e64bd80f907c60e0c4b184f901ba10b430a8607069e14a4357842707824fac4b78deb125649e2213c3790c32008418d896f017229821a7c6150c0e02e435993eb1bb103e64b183e309f203e41c1834f0346007c00c80e90a5e32b406388bd09f2) (ReplayFast.packedGroup 6 0x27dc42183c7143d215e2cc85e3035a04ec8ae89e7164e0b74068877507da45bc5b681251712215c81492590e6e1ccc4ae86e101593b6654681ad172138be51b81ad140911e6334806b0a1e11e2512ca2513352de68568e2f05a21014410886d21f23b6476d80d123ca04945bc4edb9de22a1c09292229db32a348dd8ba89c5f266c4f889f9027604947174ed58b323b548ae8a8d1de22a1c4cd812505ba45bc2b587669dab2cf453589c7166a04ec16e812522dd3b4660f8d7b08de35fa767cddd1b0a03cc6184eaf8336539a512c98522ba271a4feca2513f93aae2ec8fc10aea17d2741c5d923d617d2738c5990276252a63fc45f0d052d9e9f98ada968b141c4d14b0f801a00e45874b4198fa2d9a1aac60116810d4e1a9835493e7177c4f944ed89da2d325a0c60b0d6d13b65a284ff09da2d023fec0290ff92dee278850716a52da613f8cf689d72da45bd8b8b09d62e6a08bc11706292d9e7ae8c7f08de3d5227acb6709e9387601a90448027004c96f4e1b801a0c5267bc0a522612d165a284eb16a5186667b8d30836318640d88e709c0b141c54e44d189a21b02663c05302ca0d9c0b692549173331c70d8c69041e3b8a441c883117231a22dcc4d10b7121fe132887e998b1a2470e48b9998a3b821d1c3a31aed152e2a593151c0914ce22f853290ff21fc3f3854a8d9b014445c461983623b3c70d442f8c3210c4366842e9c633a8479682651c61391672282651d5d31f67418f5708e231f2741c46b08da320271fceab1ec9320e61e8c8304ca316a660ce3f1ebd23c666088f09cd739ac7414eab9c8209947554cc19da2080c1048c3c997732ec1328cc09da3390464082011d013aa61008d189c7f3aa41328e3e9cd737e41328e6a9d9f08046344cc581de331274ad0ed20053a3e6988ca91b6a072c6a54c13a1da06e2441c88318fe03c460943a39d1e32a218ec3a30e760c72749c0a9111b03a4749888c8f1715e42e1878a88c7031c2314e9380ae03a2748c0f31b65092e3fd824a92bf40f44af4e8f81da3092746c26b1ec9087e0298031020e087a663ccc7187a08447204cc7841a082c64041b18362082c0ff8c4e972b13144f2c45f0a592366698826b1b6d233e32786531d0110be2178b948887117c22147cd88de1f32453d3152781220e07980ed198d20b632988a7277508b60e38fff2925032e02380ef01950796238822c800300040f244378ca219c444188850fde20b40f28001086d011612d804485c71bdc17147e9841a18a432888d9110622143f787e903ca00047d647cd8052189c467931727810d561aa8582843f1f3404b8485092e087a2efc5df13c93a2632886711cfb21aca544e7b8dca4efa739d06f037539be12d9454978b096c35a49ff8c8249124c0c98113fd2dbe22f852a95e716348dd4451811e4bd433d8450945b096c05e4a29806252aa06ac0d507ee4cb2184c25b06112886a378f6889eb13d45b78501170526065148a2c80db2604510806d140d2b2e79a8aca94c314945734a4383022bca512ca23035a2892519cb8d035a2eba501cbad178a2e324f5ca33140606b45214915922a266a4eaca6113aa09744f54c05801636da2c4c7db0b1120ce1028e02807f20cc810803f02dd1d863028c0486c31d841b04e69a5d62922721cb630d462d426c6c59f1b1a155a54dc66d1859272654d89a100de272254dc06b00d22a6a71bc4191b7938ce20784111da538be169916e9c4f4bc433c86c90f2538860468f329c3b194c0f28f490d7d19f612d825d256634c2241c4830cf929d60f78ade85b3429c53a82d89087466c8d2476790861d9a708c6530d81251e26f9350917f104c4a34221805208823fec627117d16e637587fc849b16e412645658af61592702c20928610ebe3ba83ae9263009c4984dff807a3d024bcc53f12f123be2d288ee9bfb117ca3a422d841208b2391c42d0e45056e0aa815a9bef133ca3c43d58b320f520e5c6290395317e31f8c5e896f071c25b4dcb91aa129a4e6c3f9139936867a384a49b1b1cdc4814d19898e232268bc68307bd345605f83349423225c508492f87ee24ba4fbc19113ed34268a4869710bd33662558cd89a072c641e58a8e9a0342fc3c94cfb885e10c45ca492f925e44b2579c3c915e533d6240809682f33ffc0bc861e99df01a461146b387961aca42cc24f10b13366275920883270e940c983aa99ab430c93f4c7989da31e49854c8f8a6e1f6c8204c79a4ca17aa639c1c5038e0af22c4d03f0d61118e2c484eb08c5033e01080ce8cab19541604177828e01dc0bb43eb83220fac9794c398d462e4a42cc85925752f3617e8bcc986b1d7c3ba83e90f1930a68b18d86894f0fdc0a5c35d02960084253435d87ee0d740738581036d304666e8db10a8636ea318cdb119ba18c46dd4be597ca439a3c8c79d0f212f961f7858122ad0ebe1f78191075d2f866a28d7f0412307a5eed49105251b3637080210d991f8e1e587e2839f421c2e581ce979b1ab433c872e979319aca07856b233d20fe824883e978b1a8c06b4bbd8b8e17241d442f985f244ca47bc3c707660c3447b83fc976b4adc92d48f791ee0e3210ac21525d12e56273802096ef013c5fd421585ba08524a9c2dd22d124862eb859b1fae24844a94b758b3652b43ed8952963f185c304904e961f0c64679487990f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf04a67874901ba1ad4081806f02c2058c5d88c391f55058e06e8013003207642fc85e3299e286c274810300de06b4543899b14f22a34547938f0cd204943eb8a8482c3533c76e926d1cd2533c7e286a3271e17e427481d902c22e045d582131745058650d94cf1a4a3bc2037c10300dd042e48892f680df0064a678b8901ba004c2fc84e925ee15d450d81d91dba2e4c5c88a7d146e2db44f381250e86178409d8669271e11945c387570b6e2c2403789231575040e00c80dd002617e497b857303b203ac960852c81bb006400980dc81ab19a43e040a7835a28e203ac6e129a900660098edd0206006403a80a7240605845c08a8f17260efc5d540a780ea178c0b180750026040c3a482571de237c203ac0130206035400cc10b16ca01d408580131dba11d405384010031029e5478a49167e029c5d5410b80ea042c3a480131dba178c19f81cf22920dc423141cf80263b742f183b1039d11d600981d8867f2d445138a7322522d6a0e7ced51c5d01d600981cf03b23b744fd8b8114922e4c03a8baa839f004c0e7810b1dba0dc43aa80131dba0cfa085c5d900263b74233911f0216006408580131dba403c1b887490026178c231c4630026282c5c444638e9206b47788f4a80332e044fd801900d62922200c3ed26c10d0e0ef875106850ff62cb883f08e90efe2cb83be8787513453d43bf8baa049421a902b2375084e09284ba82bb33b47ed8df080cb38045718433023a019423a411f889616542f081410eae16cc908410b80264bdc0c285752315040e009938281a745245e7406598ae055a009c01300ca1e6408f85e300be27f44708031094d004e3ca80650bb21e6408f806316c62d44009920316921404085859b29ae3fe480d8f3d16ae040c08e8b6501a619a480181390b6d042e5a88b6324062d245ad87f916c9004e032879916a205542ec811f00c6178c5b28163220e004c58185a10eae17d4246925716b64fd4700811d0e7e042a055c8af1a362452032c0ab00ca017c0ae4161880229220aeca0504ae2922085c13d0b32057484291a480cb15b403240ab821602ac08f87990f2a01941d881612406018c5478b81027651342cb8b3f077e035c169894a8217047c03288fd078a055433340ab823e1e643ca80650762058490185d9066602ac53c86690786166ca6b8b75203624845428a7d09d2042c2258213026e213c83843c38e923bc44f68dab1bca08ec52e416197620ccc54680ab80c623f41e283ff104243e4846813901fa400a032c05f00ca26141d8811f00c6017c055816100ca27ec4cd8a25127239c2032c0ab00be178c03282ff9c5e2922032c16105ba02ac08f806307622fe4410882321f21f240ab811d024a01945478bab289a24542cd9259167e2e8c3ac930e80cb0ec40b0811f00c602ac16e8bf9104243e441d805f0f2a39c423c806514f105863ca80ab02c2017c3ca8a470f2a02ac08f806307622a345d8944d1ce22cf41688123877e035a055c05f07fa048c4c2811f0bb2017c00983fd02461e6405583c3220e018c4e089c713f604f41e382ff0b32444c363900b1029048e3cc85d901560f0c02f910706e2048a1fec05f0f2a291c1fe8bb080332a3c4fd8b8117262e8c2318baa8027004c00c8bfa80272fec0098009002e013c74a491589fa427a480d3d5058523f60da81031d55215e0638a64823f215c883805f0f32047c58186bd06e20f0c58d830d0eaa3abca4686c690af1e6408f85e302c5210ea758d99066234b23b3cc1f1afe083c69545898a6e16223b2c9db01ad1d5666494c48ea70acc864472b826a129a363d2e12036166c4dc853715c649649f480b326721d6423e8bf08d7b176405545a987da257208fc05f0bb216a405585a9023e441c59f8b19078e199e1fc910707ee3eda2fbc25b078516a62fb811f0cce2a3ca268b3f077e035c5a1881d1042208c87c889f0b5227ec9018b810b2e46ec8be8bab023a02d492145a9951e04ec88a8b810b522e8c36386650e562e4a2d4ca8f09fa16a48f186bb10be340a333c795176117de08f8a488b17166495044018bc615b4717411f8f2a047c2b6833e815706143ba83ef071617dc05581b4867f0fe408f910706e20ec419f83fd0bb20bfc75783f90bb214dc4fb83c307fa4b840918dca85ff0fe48838371178e27dc1fc83c30e920dc46d5926d02470b741438d74823f0ec419f83fd07f2047c901833314fa29e43fc8eaf150d047e1d8833f07fa019408f83bf01ae3abc5bc411f8bb2178c5128ed50b160b742cd8a79122a0bfa032c3b1067e0ff42ec85a1262217d4200853725c201943ba94e880cb13a42d085990bb2178c51282dd080a2074410884b10da43e4605858b120223f453e8a8514ce1d7c421873f0ece1d941af92230ace1d543a98667211a048c08f833520e2019406186bc90871684571936b023a11f48b78139200d162e0d6915d164d10061d8833f07fa1d2476a83bf01ae1ad42c58a7d1dde10022c5c9390316166409d8857023a45ba1fec5d90bc62e4476c9107162e1d5c09e9257175214dc4fb8b3d078e3f444089146867f178c5238e2f067e15b44c2433fa20e28643ab83f906e228dc2ec82dd0a12162c29b89f7143e4ccc1e383fd104e166c40e882110aa2044109833f145e04e42b493112006345451d458b8e924bac5208bf70b16) (ReplayFast.packedGroup 6 0x25847c88505086a3e6c28c895093ef0f0405594468a37008428d89f685d30ba406b4aaf88d6323254dc26f1c4912c62588c0495233ab406b4a3f9c2e388c1948cf0901f203c5488e9904ce3c22514cd89144b36741918daa94370c042f54a0b92e6141c4b049f78dae137a33ec00b1b6e358433e8d76871b1644186c3c702160c3440e8825102e436c1c685e89307062c85c496f878e1daa49fc0ed01e643ca489c37104850cee01c84a6838306f40e0833a86871b5441e83ed06860b12025c04b1f79236643a90f9117f04f48dc48bba0665192422c8451f7922a608a92fa86c30f941b090b69143161c2e885e910ea43e457947538792050483d438d8b5a16ac1c6421380d64c24286821287df0fbc3a94887903a209442590db27691ae616486b90db5203e548825f04da3b223f4c4810922160a3edcd110fb639941338e148fb7098c1378ec88f9b04c499e47698ed23bdc77f86e71e011da63b486f10dd63c123b4c7cd1df11b6e72e86ef0dea3e8235cc6ed0dee3e62276c7e909d916be1338cb8896312c412f8aae8b130c9c69744099a82102412e8d7088e71064239855d8aba09a41378d808abb34ac1368d3a89ab35d41088c2288e723643d840198b121f6c2e580190d610f8656c80a504b2524c36d94e087b7225c44340d98e862b42067c0d9019d0f0630e842e877f167c3f9936d290a22ea1ddc0bb29b50cfe1af940e85f3178c02f82fe819b033485c40ab81560f0417c833f078202ac3c443658de23b8a19fc0ab07750c062e985d117110b9e092814e822715740af40ab878202ac180893e819b04c497085ae815702ac17383c1147e4d2c1e080ab07b6203c2ed80bb030a0684059824d081e3f0408985750afe160473a8c8f21ca2fc2055cead077e0d9c1b280cd067e17645478b3f1762292456880b913f601a416d80ab17464c445c080990d0a2a6a19fc0cd077e0d941b38a8f175e2ec45248ad10276048405c89fa8243164c03491b11f75033605c80cd299e0efc06683650e92048456387431e3504861df80cd07c21764756847309aa04845438a8d1dde404c4548ff10b1629f2090c3650276048406386b90cd60b6c954833f1e1e497a35cc7491f8a3c6a26acb3514d62cf43a194c688e7178c26a43e186ce178c71740cd8ed20f841df836507823ab41fc80cd034b228454440cd819a266c5468a5d1f7622fc43a856b28f9033609d80b30d7206940668b90834b04ec0c085db0a1611cc7dd887110ea277487c919d034a4a8ca0783c5017e461456044738bb6235c46a89df25c21d7c45a847329a649c235cc9c715321ae459e476987c20efc1b28367130a283c4758a4711da19ac16d833f01661d7c27986850b3a11cc92c43e1877e0d941b3874907c21da44fa913d15122eb4a638acc8ed31da4473d09d150d1da609d909d13e22b1c5d486b9a81e43ec7dd43e1930a283c97589f7148d0efe05c83bf1632239ca6783bf151e3ab43b483bf14922ebc59f89fb24ba27744388fb917250efe05c88e7299e0efc5338ead0ed20efc58b8a1911ce176c09d89c1162a2bdc7dd818110e221d44ee90f907c2069445786b9017e2c3408e87c128d50efe47394cf077e2a241df8ead28ed0efe48988e70bb625bc4cd8a8d1f764d7443a83bf14f125be2ed8ead1652271c59e8fbb26ba21d41df8b2292271da47568a45140a16444c28a47176a287a473c80f0ed30f043b4945f1f2a42e4098933912de191405d92450b5f16bc7fb476980be1da218ad0d925fe0c523b4c8e701721da2473cead16722ebc58a8a8917d22e9a3b4c36b13061da458c8a8f123627ec5da8bb08ed3239c8ee891315262c4c2e8876891cf1d5c594899b1dde2a34543851111cd260e7568983167d27de16d8df1083236124c1cead15ee0dac75687571532271c45f8b3c92bf4ce4580494b9b661bdc6da437f9c360dfa47eceb51e3922fe2c8866b2322496a3b4c7690eae23f458b47678ece22fc60c82111a7124e6669820719c920ce4a589391a3e20ca4a5c939189207fc62c493998e2347c712411f818e047a491ca33151124865658a56922301a407a4905a8a61ae247ec59123ba440a470c207183522fe3b3820d041630b219fc33f1bcd22860d68b8c91370c64289487f8b2604ec8d8934082b3164c09d8159268110be01080d9085d20fe2f38792885f181c2174815860e1092333c6671e611fe62a18fee8fd3488491647b1917e1ec23ebc03516d51f363728efa8f8315cc3ac91f28207141c08141ef83de0ab468047b19c6e35da3a9c38b0ea623423cdc36b198d079637581e488a308144af421f8446087a182c30508a11e6612e87e88ef3096c45044f5840221fa275c4f509d51b1e10887cc8cd3188c73d4667881638ca2ebc5a51c41173e009879c835f2cbc0d745b781fa28a2089c40f022516ce67d87b08b2b33ec3cd452da7f22b9a25dc5d318f111e60098d7688eb175c482446581ce008493944638ef24a9a1dfc59d18150cfe20c8d7e8427250443a41d9a3fe480444d80d90dae022c80e90530581073e27d8b4a82c70a8c15d872882c301ac4c1410b878e0ffa081c5d30b9d03761fa8a9481ab1b541c5406f801637b200cc68f0b7d004e00c83c101ae01bc081801901ba533c00981d91dba05840858163148e28ec5178a4101aa29220b1c0130032)) (q (ReplayFast.packedGroup 6 0x138a160c2c11c823a3477142c1858209a41378efe8583396c1368e1e82df00840fe80ab1cc61ad411e412b83fa02ac01f812b083600840fe80ab02de08f405288370c06182c33f861c82df02ac01086b4825700840fe80ab12ca0ce2010c1fd060e0084267836707a204ac1ec8423058250ec384819b20fa05bc8a982c2858302ac010836703fa0c1c01f90ae83b302ac731409b821a4f2c11383550e51008604d830700420f4c3cb842082d3477458c412b860e07f4055803f0255026e1de802182d2076420a80ab080e0c1c0fe819b004249f404d4021802208cca31810700420c5c302860d0c261a0c35b872e83b307f40558e6303fa1e5c18384210156035c56d81d9055e45e20ecc0ab01ae2b6c05293e704b20ac429c4169860e07f4055803f025607f40ec90530582175c1838169033605bca1b807722a6105c48042c1815607f401f822702de066c16041d9815607f401f830707be07642b782c102d2105c2118709057d0b0618381fd02572dc4095881483b302ac0fe803f03b20c1c1ef8233081650ec055845d22a62b5418382c1057a1c040b4823c88bb00440bb91c6881714948bc808d093e028439141d9860e0f7c05585710afe15f42bb865902ee23bc0ec845c82d3004411980ab07a607640cf819b015e05bc89d8021062e184c39d93028257102ca2e8169011a04ac3048611038a345a0b4c40b02d2185430d871f0c3b0aa41ef461b855e04320b4c7130e320f7c15a810c825700440468077081602ac083861b003614f40a1812b02d2185441b869b252d05a638983df03f6495430689b307a605a418b87a88c37004403b913b014a08f4389835503f60f7a127c24f01ad185605586c301ad181e22f868087cf0ee4554418d831a0f9c83645fd99b636ac1988d2e869f0d3c66d45df8c7e275a2d4c79d1fc1158e00890ed1f8110261e280ab01ae10246a082631ae110c621880ab01ae002c19c80ab0ac6180c8184563877a41f228dc3291b5510c67b68ded082a3db46d3441781560ef42174339877a105c19c84131eda02ac55c80d6882f02ac06b83391eda2a5a19cc33909a602ac21743399eda10c428d8563082e0ce22b1c0ab0ec9146e05580d708262a5a218c43120fa180c0558563085d10c605584310a3515ae54686a314f9146e0cd8aeb085d10c605580d71eda10c426f8415033638ac2fe938a89bf066c3d444318826105c570442fa03a02940cc819f292910462178411086213c427d8b8a886327cc217c9e9085e13e427e89e2885f27a44f0842d8a222e0a208cb9b0bbe141c5c242e580163762119c23305ca250a1c4c5931e750cee0c5842e85cb186c208893705ca23ac19d84df0316071c0e483c512b90cee0cd833a85cb0cec0cd82e5071225a484e897c87130e2447f813b05ca08cc99c897d20520ccc4a785b111a90e262088389126d1046172841111d6513421688fe8823055428d88ff082210c430d84de8a37186c1e4843109bf49bc19d83b105ca43144b4443185ca04740988969215225f219dc61b038618240e4833b12be24dc26f88ff289a10c447544df92be047417282330386072499c897d0a260d6449683711a3a04c44b4443182621d3497d442f838e07242d4442d8766164c1868359125910461e383592002236a206cd411b360c9c6f843d792a6496a1e0c145026250ac8ad43af86b2247a1c4c1c703920eba172c2e512e10d663af81c503920fd40a8836286771dd483942e58026186c0e1860903921d1c97d429385ca035a11ec29315b2035a119c233047a102c20b80ab038e071419d8b1f057d0cee119823d082a105c05580d7038e070c4ed4339833628aa11ec23d0156186c30b86090e8e1adc11980ab01ae071c0e181c91c0e384c194819b13a908f6a4182338156035c0e381c906720e941c48617038618241ac8233047a0cec4928e2904ca40dc74e4389876e24da19cc0ab01ae186c0e381c303920e2456c8339081e4194289433981560ce406b43898156035c208833986720edc1eb893686b302ac06b8617038e070c30486b715b10ce605580d7038e070c7248eb115b609742068666846708cc0e381c9074a02ac06b81c3001e071400b82f305da231c48381cd1c7637e419c891f06b20d9c46e809300d230f2119c1c703920e9405580d703863a6c7148233039a0bb4483433b847a02ac06b83b707123c9c20c8f52847b02ac06b83b7038e07247508419124908ce0e181c91d9502ce05980d682c30cec05e415f9986035a05ec5d900264cf205cc0b901ad022e00882f301562ba404590b103da02f2010c01100ee020c7fb8020817b090c7d9823c804350e48d1401f8b2604ec1e587a702bd00464bf8011085a0f044b088d71f2a39d42ed89b911da16744b98a0b1f7225442d888750ad621b441d90f902c23f1a008c01f004200448254021817a181c010925112a2007c4b0842d12fe25ac6e7897a803f146c05e40118c0e185435780bd0026008421680110862007c62990610a2a3f8c92884df054e0acc912823326a502f64fb894512e627dc008801f12d622243ce897b085e18746c386b105ca02f2358c97312c222244bd891b26ee21d4436897f122e49e4809461d81721ac2217c61d05ba10bc46b488992c225ac4b98021086222244a8927910111ac64bd86150c0e1ac4010842d27d6) (q (ReplayFast.packedGroup 6 0x2c1a7839509a610ba123ce430ad6034e1a180d306f20fe42fb81810792004c1d883f3168e1dbc1ff881d13ba205c0d4838f017e091c1f186d505d60b0a138c27304e2091c005455f833617f2069c0d30d060d0e1a182571631034e1a18af70abe034c2c789c707f2004c7f68b47153216f43b88753104a436c7e18b350fc704c4481458f87f2163a3a9c3b114ed157e009855e81a70d0c29680d30ea61a0c12b8b108ea71d4c45087e28ea72404341c3f90ea5034e29680d3165e1a0a069c0d312030d0c0098b148d07034c1a18013162a004c1fc879d2291135e341812281a71f8c1fc80131202135c3ce80d289af1dd41fc83330686068c48b86a109ad245e2ed812307f204ec2c9801307620b448b7811d0f8220f2480c34307f2004c3ba8b4716311f8e1fc82570686285c3a9c01321111be61d892d28bd740fc320861e8b1f0ccc59f455f84ae2cda296c257167d0d0e1d883430246157c42e87530a5a4b3450e452d8ea60ec42af8343024605041e5823325ce431484b83ff0b1e16b441290db0bd613a429683cb0282425c2d683ff104a436c2f589c70a0e2c9a296c8470a5a2c722afc141079641ec1a1812300262ce21a1c7e302820f2c1fc80130762157c17b85f707fe20744ee88111c9a02fc1a1455f8df2157c1e583f900260fb41f1455f8fc60ec4480885d02820f2c119855f05a64b3452190c5143a211c599455f8762240442e8141173e2cec92e87df13ba204c4388fd1171e157ca4746f98fc60ec448086f925de0ec4480885d17011f8e1d8890110ba0f2c1fc80131236529c3f1881d0b5a27744088e4d122e085498685f7123e2e7c3ce8400923f02fc0a0833700260d0c1f682f106de367a48dc2d1122f0ec4480885d13f524060098a328ed31a5430f46db8236008a338d46113e1109639f945f1de109663118651041219c20c8c2590322175a1b5c0ab06d6109235cc7690d721bcc36d48ef8c7a1ca212dc62708d6193c8e241e784b6079a476c25b15a910be12d842e91bb096c50a409b84b6026a3b0c25b20a10f8612d87608777096c1f040d78776035a00cc25b0031236e91e80d6807f096c01f40ab8156035a1aac25b06a9235e12d923e91ab096c9f248bb84b633da45ac25b14050c1612d8304845b096c116485990b2035a1f5c3eb01ad225e5ee80d691132f3406b485384b62b5a424c25b21c101fe12d807e89b3136406b483b84b63b1a41bc25b18bd205612d9076870b096c1c247fd84b649220d7c25b035d1ebe8e080d68f5b096c81847a79092035a3cdc25b106d1e5e12d90d08ecb096ca49401d84b600723a6c25b24091d1e12d94868e77096ca4b45958b2a035a1efc3df01ad1c8e12d94408e03096c9e646b784b640b235ad31f01ad1ac612d93848d5b096c965468384b6492a340c25b203d199e12d901c8cb3096c7da428f851e035a0e8c1d101ad077612d81dc85230a4406b428d851a035a13cc27901ad09f613e80d685070a0c06b4287850e035a145c28b01ad09fe13f80d6817702ec06b427784ee035a13ac27501ad094e12980d684a3094406b41d784b6075a17ec2fd01ad0bae17580d68c3f096c35b425984b609620e9c1d301ad187635680d6816302c406b40b7816e035a267c4cf02e5119623285fa8c374a5406b453f80be1e72285c3b307190f6e1948e06876f2efc1db825f04ba2f8a1dbcbe704c62f7a1b5c231045e08642ad836b04b6225c6da8c250a7e36c43fe882b0fde21bc6a5436b84520dac2ad861b04b628441db8b3f0bb60f6c2ce8a1f16722c8c3cb850b1679186e12d88bb04b633e47da8ad5101d092e3f7824a8abb06743d643618aba36dc698826b1aed00460088360819b004406643bb80220eea06fc01101bd18560088ace83df00440f7422d802208b22fdc0111d29175e0088c128b470044713456f802224ba0bcc01102f114e6008895489b3004426c44f3802243b225bc011096d13ae0088852899f00447b0445d80223c62211c0112559102e00892f0880f0044a2243df802230321ecc01111690656008819487a30044990438380224c021b3c01121610ce60089124860f004485f42f380223fda160c0111ffd05de0088ffc8117004430f40238022008a010c02106d6022a010c17700422b420bbc02102ee022c1b38a9282ef004411981770156035c18382f30026168c90192f7219602d404586850f5e1ad420c902105810bce01082f315990c1e01082f3159605dc05580d70026168c90192f7016a022c34286b508324084a0182c085e71d5c1ad8233108e0084563417780220e0c010894d046629845668abb15662b1c4f78ad0825f0e4c4ed408b80220c1c094823323460ce41838131293e02ac0bb856f0e92065c0ce808b25b640fc35b86051255022e19c82f3083605dc2b88077028e0c1c119812f0252022c30a80cf05520182045c2330156022c01f433983360c1e119884701562ba401f87490bf9022e057808a80430bcc010416f841e34ba095c12b1cb6098c760412b84de099c70740839e8a38e41078c7a8043020c0108430810700440fe80210256020ca03868509e602ac0b7823306ce029412c94631f5e477a041c1fd0156020c05a9020810700440b7812b046600840fe80a50ece01dc046808302ce041c8a9913b0a7a1e6c2fd8e471fee13ac0d085bb0dc2) (ReplayFast.packedGroup 6 0xbdc17a82f105920c949ac8a528f2f034c3cb896092d7164c2c88a0c92c30bc452e479792c20bd417581850372160436a87970f252586069896107ee034c17883ed07e629341868a4a92c30bc42c883f714b5257e1c282c6925f1b543cb94e106dd21e643c820f0406313a3c7c0a5052e1e3c7f0876481b300ec06c485790ae2bf2454c3b3143d1a6e34d868f0479204e4d18a51018e2ab23efc9fb130a22a449790d50fbe204c1e3931c925f266c47780bc91532704883899b289a26123dec04f00451ee61148d430505144e29b8f8e883b10643dc440f8166008a204cbb7181e0ca45fa42239122045428940d983ba02aa04dc4a127c60e5c22b8382804325f496d80ab0042066c5b38021081203640ce819703364b6c055840f083a1a544a780fd020e25ac381861f058a18fc111809b068e4bea06cc021033602ac06c84211b7a4f9c4af40d981b2008401c819b25b6258434a823301562f1430f87190c7e043445480ce81b300840cd803901561d1c33e4021925e41e41de869525b602ac1f0861f0c7e27244e78409125e41e41de86950156187c31f83030ab6190431b8bc507c20d549f381c725b6453421087030e32008446a80d9058a0d1c0fd40d98156071c2ad83bd229a008425082ab10f627848e989d113ae305c06c87bc93c302ac00d831893af30649a687bc93a334fc6c282691b750dce2838acc804302d4010810d019e0c3c1b949cf881224bc83c83bd0d2a02ac30f863f0606156c5e2835527ce22ec07e92151bea453438182c513970d1c9e549c98342405c679492f8156272496d892f15b9272620489c925b610540f349c9881202ac181855b08562b72204c0ab178a2724204841913964f9c20d49cb8812107696d89608813102420e907888134b6c4e48408883f194c12144098812107a4e4c92f25b6157a4b0c419139202ac33ec9610cf927264dc8415125e157a4dcc419152e02aa4b9c9731b6925c605286c28b1f1bac2c7496d92da2eb455b8509135510664be84189087359c6d982631a6d10664b884188af734dc6ec826f1b6515de2bd85770a7a210a4d9c5710aea01823d8cd2f1b4e09bc6ce441988320b240558d2f0f6209bc6d345af997a32ec13785ae84cf33044d9826704de38324d9cebd04c6395a4c9cc3704ce31122d7c5af197925fe6b782631a7d25f617a949892f718fc4bb49739ad2098c2158d3892e30bb40ec496b978a02aa4b4cec51ed6098c7304423884602f2095c12b1c7d259634a86430c3d258e34a879a8037006c0068a2c92c312c44afc95f04d2097c96d8d2892bf356c13192db1a55257641881d7001a419a407c80f15b5255e06f8e928187030c69d4955983a098c60c495387b2463c011480fa5b6203a4a8cdbd1bda09bc6a047c18eb23ebc3e0494f834200e43a3447f8d2a11fa4a6c5d3214925164e88402928723548d6425b8dd6096a217c42f04f9047e27b811e85c7081c171493b80762c3a3d8c7b1264524de0108e96917f163445f4653838a194a46ec8dd04ed1f362ed87cc925f20dc148479b8f3602aa39cc34b0e7124b60e48737011501962cb80649257081c744491da2222474492c5e313ce266c0d689fa923f0ee417548c985d607ac4648adf09b2074c11e491ba5b62ae248bc6090386185c30f8ad8920312dc2fd48ef8466108a46cc20318a12326306860105e229d23fac7f518d5210e0308022904b1c6c2fc4819877201b64e4806c902f38c440b8e0904de3a8a40bc26304ce38d2402c93b1afa32b40768c2a8ffb35f46c084b91af51e8634a87a08fef09a472847f584d231023f8c2691c9d1e8631b861e8e77136404586790e5107ce33a81f28df3306c60f81ff18311b0632188ee8d07077473788ee8ca7028402c80228b1f00a412d4589832a0eb22b5c22f17a90c361d9830c879f194473e411782a2045a1c7c3070f25091e1238748864f15343a44325871e261a0d9ca3f0366341c1938d0a83670c945764119a39a1cdc08c802503650e6e42193f119d50e3e06989a083d3258c0f4820f1c310d0e6d585891b1109ce46c91d084e30d1c1a282be848f04c41bb422194ba034c55441e98422258a0f3cae51a8106f672c8f9f0662348a088c33925b9032611193ca809b004c06480d3009a144427c8992819303245a984fd139d032628884f91395013602684fd07f101360098a8101a62d4a005c04d01fe09cc209828700160a5c0da82f7048d030e69e8d35193a30641108d36809b0a1c005838f04e6104c14a829906121b8c14b829b03aa0ec4164819f0686163c1bc839b072a15ac3fe81e71a4e34cc6688d3d04e234b469a8957193a06f408886890ca62014214802d009a207c0f487f10fea1fdc3d0881910361b0406480c3079e1be44c341e7871e0754143800b04e6104c2c78395033e06641cd856b0b9a0a5414c83090dc60a6c0e681e7064a334c6748c9b0d12232426280ac83cf0734005829505320c243718ca51b2e351c3448d191b22079c689458f83aa10bc269856b97762ecc1928bc284e70e3c0ea8272871f0bb41c743f98026265406989ce87c71d244818f950e6a1ff21c7c28700160a5c052829b0332067c143801307c60e3c1a7803b0e460bc42d443e3850e0e54269873a871f08d414d828705e2004c3cb85bf0f2249f41b8434385320a5c0da4273850e)))) (q (q (ReplayFast.packedGroup 6 0xdbc33d823b2002517c1ef8ecf01720fe44e989f101a6263c4c889ef133109c6009879d0e122e9413843df884a034c66442718246134c21782708777004c3ce8709024608cc1dd837706e20d1420583628777416409180130f3a1c241dd828d0bf90eee86c81151fba53821c2c73924f90dd619c879286c71e4c2df848e864f1c4c21842f188321db215ec72108f509ce001879c848f17442c38273144d02a61dc8b62803b17dc1ca8a968033066c119824705e20dd43a48371026a04b43af83f303d6007400c8011057e0af40f886e1019e4ee200cc233064e091c1ba82f106e21d2429b8135025a007405483f30a9e066c1c280cf06c61ab400c83bb032e0294684438584660c9c12382f106e21d2429b8135025a00743af89570e8e0d8e0f583f30ebe2a441ef888f06c502a60f583f30ebe17cc36a80df019e02a21bac2470e9204d4001829329621d3411482ef033625c451643259b6236e46128db51aee1b1c65442f78a5e10446ef42f587b20d8a178c7491ff63e52175c003061109be5ff8c030dca3002133c1c3038e08f2111d4190e8a26920f2cbfd0b9902a644680a9057d06f646c89688013176c0048135018505d606f947b00450336a2f8f95019a1b3a061c84d0341020e11984a680070c94001407186ea3672036c0df128d00760c2853880230fb4a60400b8076235a001c2eb001601b42598071000605d400e814900221c7438b845900160bdc17582f10036030c5f693e30942020c79f826f12c20ee463e40c38c3e0f84a5890ff0636405c1a2941c80e3000c0ba801d00221c74383871700da116400582f705d60bd417886090c4218fc32088d5272243fc0618223068e0284038836707ce06f46438f7103ca3a12061c4a101063cfc1f38a2104dd000e0ba800b05ea0bc4001401182ea002c17a82f10022000e00186050c7e099a008c1750186002c4bd8385003a08cc0cb82f10292030c00580110f110e160ba801d0292030c018800b05ee0bac11988910c7e343446a801b05e6004481240c385d60e140ba870700da00740058167018646f4111c345068e0b1a061c1750e0e002c17b82eb0006181431f8af9018505d6036897c8187006c431406d88b2029403680c3014a0a5414c829b038e007417a82f10006180c44092dd0ae616042be943506ce0dbc0ba40c3852a0a5c14d82f704460baa036c2eb05ea2d1c61a8764803b002c17580c312a2002c06182f508b20bdc6de82eb05e21c5c383871d003a0a6483c84d10e8e062c01e894f094216ec27183b900d9134617b8b68803b0bc417582f70016116406187170e3a13446de801d11aa250c4aa84e109421d3c01e82f30d3217aa270c2f705d60bd4178881889a3210c4b98dbd0c82250c4aa84a108e23c8c13740c385ea030c17882eb00161c6c1bb88168187030c01e82f72949030e17b80c3294a0bac00584b38e361b0a061c039018509be5588b451555030e175800b0e3613840d085bb0d860a6414a82f105d60bdc005870f0e4a1c6c39084b300c61b8c27180c307ee06d2061c4a10af6030c1378813195109be268826f136d13862e5871b00160bac0c586c311da180c350800289670bac005871b08b212cc39087250af61b0c4b082950f2e26c2259c7210e36002c17b82eb05e21b8c3618299052a12cc04c845f123e3a3a268c26f1962354c0e58de089673064612826f185d098e641899304de098c631445985d6116400582f505e21b54807879506ea1e3c40b871d1049116672387251db90c961788d4305d5099e1b78110844722ec4af41118446226a065c4c709a101c69c88879064a098c4d140038966000c14b82eb05e2075c00586c280071f6c38782eb05ee2724392801d00e20ce400185cb0f1901c617582f711aa00744ba82f10c161dcc0fd878d0afa1b2c9dc82c7014a22ec1b3927c8007002c3ed870f05d60bdc4e48725003a044446a89750e420bc40eb84b302aa0bd437188ed0672099c095878d0b8e0c1c22c93b90b5e0b1c82989e709da131c270889511321edc3df89e9190611c402380ef0196000c03849e98062025c2d2849d2172111a4f3ce4713ce4862088c3ed0316118c08849e7876a271c59684fb1671204e4788c7d102508261048df293c700f43a347db89660bac17881d700161f6c4e482f505ee27847ca836f0e923cc48ec93fc93c300f4a5249cf9ede3da47ad8e850e62321a259c2f505e20dbc38d800b05d60bc40eb89cf0965275e1dc92189393002c17a82f106ea272438d8f3105d60bc417a837503ae27244e7871b1d4a098c71c49cf8ed20baa4e4c2f105d6002c0eb87b0935f26bc736820118c126be10782031895268e761820f18c9236646c8e870402323246cc20f11b12686107820318a925f600587db05d525a64b48e4a92d7082469349699bf6082461f496185ee0bd417881cd134113b6722896880db13b403645ed8a0e03ec3e4887724fd01b604c806d18550b9e2e882e6864b397c7018209189107367028aa280170bc40ea82f505d6002c0e682f1125e34ba005c2f500160bc4554400b8bda0bac19281cd0336002c69d871b1a811e5e17a82f106ed17b617881d4864b004c19282f115990c963cb82a3064a472c17b82f1135e0bc43cb832501ce02fc17582c926b2512c860896112d617b24b0c4fb15690c963cb80bf01a6) (ReplayFast.packedGroup 6 0x746b8836d287a08d409181cb84ba361a08cc00d0616066c687404d806202843de402b857a0c2c0cd800d00560464687402b80560dbc0b2816d061600c40cd800d1a82343c5ed834706961b346ac8583012e117c2438453090a379c9dc8ddf196e01340e5402b857a0c2c0cd801d001a07f411a823b06d235c46c38de719da3504687802b04ba4784a1e82910fce0de44148dec857b00340cd830b03cd09f62dc907484ef0b843a541d5845e38720dbc2b3056206da02ac3b11f4a3e8c3748f02803b09f40cd81d500aa00742fb41d5a21201542fb8395062d01561de907d2962180c3d68327057900760cd83d104ee371c1ca81d505024b6c1c5801d0ad6086402a43d1801a0e5420643b19f523c2437286f31e150e4630486170d5e099a1b2c57325150d8e1dc8b5a869302cc20380c2862f00346874313801a36b2009c0131a650c267cd8f970de63bf2178c2f119163dd42378f7885e30bc464484711eed0bc62368aae8447071c48b42219aa609b46a241d78aba2eec5e08269179506ce04a879c8333302452f8beb0dca2fba0bccbbd0ccd04be30181d681b3036437a836481b33d743798ee0819f0c8c6c2409588320034055812f012a00841b0803b014a033c20d879b0c060772067c03b0156036432394650ab620c204ac4190156003404a86ad033102560bc812f08320034067809525b64bea067c0a50366106c0cb8039038e02ac1b08dc710761c8c2ad821926d604b420389b30566033c11141b38156258c3cd865906c105e620c80ab001a05e40ccc02106c105e60978419015600342b580ab014a106c3cd860300620772097c0ab0832003433e4095a5b6008404a40d3a02e068408a8eb2812b003405584730832003411e8095073a106a04ac419001a08f405588ed0c262d7418b400d8336003420a809525b617f49ad834e812b003420a8419015602542fe834f152e1cdc95f853d082d0256884838b05e22ae2043c087012a1bcc3748f7e812b05e47be400d801a066c04a80d322120e2c178891a81a70a340064095801a0884146405580aa33946698c150e62338202ac39100aa0ca46ab8309186101566108d470e62363a00ecd9519ce0ca46f5400d83360032009ccdf06623722006c01d0366067c05c80d301760ec402a800d002617f45d0873712161d22009c013052206cc0cc819f016602e406980bb0246134c02a800d06e20d241a3834b068a09041e08095002a3f742df86d3025d0256009879d09a606cc02a8233001a008c04a83130fd2192c36483630e52171c24284971fd10f0639b874903e247cc2ce80948763007402a8233069e0dc405d80b30332035c08d8633004500760d9819b003a08862fb8055002642241b840d383aa06cc069800d076242bc11043b180aa0dda00ec5fd069e4d6c00e438da72a26d437289a11a7506ce00185ce829b164c87e41338d1624aa069c0d300aa441c1b8411796f62d32069c0d301ab08cc395823307ee0f42069c0d301aa173a069c5f70e92034c0cd81b281a7045c9764055a002004c02a80d3151201541ed80130f3a034c1198a8f029a2a1c0998a6724a622cc413884701a60ec44cd838d2896048c53541338026034c3ce814d150e04c42ed8132829b034c547926b14ce0f044cd8fc310fa209c3a98a5d06d205321e0c19b151e37dc53c89ef14f901561ef805528e60f0202ac1310bb6240c3b8859f16ca08cc539833300aa2c0c59484d716350f7e5b2928300262d843ce800d07be51cc539833313a62d6c7e188731fe21514219887510da21c442589dd0e9237945b2835f06b61d542b38369155219bc5a485a511590f7e0098b6116b62d949358b0287b71cfca2f83de8267240c3b88b4680ab052429b81310bb63e548a8859f108e2524099836902e2015467a43bb98ee319c61d41e3a0d2078a1c9c59306190e466f283291b250e2e6c4851b19b50c9e269842e86131cc46e942f1872a2372138c04908de00a43d9807282f31bb47c1412f8332067c05987d8801b00340978179051a066c1a7417985e2004c138817925220c245a3837086130bc43a4859f1f2a04c400982710f3a3ce48ba867b0d9d0bc600682bd025e0a3215ec19b073506ce14687a882f3066c31c863d001a0e6a097c12f02f20a04006819b0f5209c400983270f3904be140819f033609c4119801323aa14ec3a483910bee1e7441b870910be1ccc0978371108e0f8a0bcc281033609c400687a902f20c2411b82bd22e60bc20bcc281001a066c3d4819f033209c4119801303660e4c34f826b15d60eec3ce873d0e1211741c581788777066c217845907b627521c9c281001a066c3d4819f033209c411980130bee1e7439e87090e2611741c5840902f30dbc1b8867528be05e41ef83931c250e4613883ba864f19e4497427181560a0419383bd082a003426f94b120fa26e2006c00d077a134c217800d064e106420a80ab0502276a006d059002609c41fc8431072a0e445d2879d0e3e1c24389885f251a15cc3ac94131f5e003492c868313b6384c1b8893724d90fe613880eb07f20c2442990590b9e1c2438985f7072a0e4442f838b1c264a341b883df033e1f0222cc42f1c250c263908237061110c62fb827087f309c414090590abd0eee0098ba484e309c482c828d0abd09c682c83bb00261e7438f8ba504e2)) (q (ReplayFast.packedGroup 6 0xbb41b54179812a0bb41dd4005800a05e23c6c0051681075e00281d68f1300144a540d9800a0362111c00504450e460028390869300141a440d3800a034a004c0050011026e002809a8edb00144e74267800a099a088c00502211da600288f08ecb00144e841e5800a079234dc0050d35030e00280c28eab001481a4011800a0042038c00500e115ee002857a84c700141314753800a1ec23a6c005110504ae002812a8e9700144a74745800a23222c4c0050b110dae002836a8e7b001451043eb800a0faa399c00514511cae002912e8e4300144c1471f800a2892387c0050f991b4e00294c0862b001418a46d1800a236a30cc0050c31118e00284628d9f001449d46cb800a22e21d1c0050745158600285608d8f001474846c3800a233a358c00518091abe0028c108d5b00144e64193800a064a341c005112d18c600286308cfb00144bb4461800a118233ac0050f1119be00288c48ccf00144584469800a11a2126c0050499196600287ae8ca300144684647800a200231fc0051c1518ce00292d68b6700142d9462f800a26a2313c0051d6517de0028f208bcb00149ab45cf800a46f21c1c0050705173600292e28aa700142a945b9800a42e22d7c0051d01163e0028f508b030014794455f800a3d6a2adc0051d4d15660028db08a9f001473f4545800a3d6229cc0051dcd146e0028c8489db00147b344e1800a36e226fc0051c91135e0028e3c89a70014698423d800a08f2268c00519b9130e0028dae896700145e543ab800a0eaa1d4c005075112c60028c80891f00147714487800a3caa23dc0051dd111ce0028f2e88bb00146dd4459800a352a21bc0051cf110c60028c4e885f00146bb4421800a309220dc0051b3910660028c68875b00141d643a5800a0e9220bc0051ac110560028c5a88270014654440d800a3b4a204c00518e90fe60028f2687df00147b143e3800a3cc21efc005190d0f6e0028f7287a3001466543c1800a3baa1dec0051ea50eee002842084d709ac14043b7800a203a1d8ca5d00d22812097c12f11d90e561368a9a863300146d94303800a210a110c4c303d3001497d415d800a19f2080c0051b79000632887eb0f4a00048f0401b800a0e2c0f4801b15b600840ae911102021cb418c82b10dae2a2c0028c2927650406002815d03d2006c56d8021045a0edc080883307ce08820aec00515b641e40f4801b00422da43a38833007a00e41ca863f060633cc1ce83b102ba2a821d8c00518510e56002876915b50e2e00287a115b50c6600283951ec507a6002801b15b641e434a81c7014a00840f486370cb6022c1c583110e6e0dbc1d8889083d3001456d82ab055a1cb411683b7063207a21dbc9ff0a4a278a18cc00515b60ab4396822d05560c6476f801b00421a7ca198bf31c4a087c638820f07cd0c661348e531892397c73386c7197d006e0028adb076e1c5400d8241045b041c45d401b800a2b6c34a822d03d6187c302831903ba006a1dbc00515b6029434a822d07621b441db82ad0e5a08941468890876f001456d876911f6077445d43b1807228b40ee861e845b00141164395a57a3bf21c5c0050d6208b687f822d19fd0b8e07882e286cb23e449241b1800a06c20d0c00503410d860028c94819b001406643278cf2102c1ba4325800a39aa18bc36728710c4e51e8930861708a4175828285c309e415f42bd8c4e10da148c6b704f10a3631c892c850f40bc7c7836520a90a060028db684e300141f7422d800a1ab411683b7102a1a4412ec6930ab908b634a88148443001438c87050e2a041c0f4cf5b1dd6332c7b48f710d8e321a0eec00303ba180c05c92c511d9079e09180b883bb001440780b880f300146da4073800a00ec41881fd1b8e0a0488492db038619f405280731b6a36c46db81dd1b6601e425c802303ce15ac4008a25022a362a0f3c0051b6603ac0868c2505660aac138858f1aa907760028db11b6a03ac0808107064a309415682711a9501ce002803b03ba19f4052872325b644240f38605106207f46e38281038603ac0f48d7b1afe36041108101020e328c60f8ed1008e00a439880731a8a1eec156886b0cd2360a110c07900460c8c1978d730442335a0f4c0050076077433e80a50e464b6c88481e70c0a20c40fe8dc70502070c1368dd11bc207a403c802306460cbc6ca8ce704430c3c7d741e984da03ac0808107196230bc13886c704420ab46f441e7800a36ec6f5826d1b09072e00284b0833f001431c822d125a0ea20cdc00515b905be0028950824700141b0402b800a1b0a012c1e9077500766d2816f18450036284850717590016015819b033e0a340cf8287001a3504012801d001a00146b84025801a361a002c313033e072c1488123004a00346198d0f0bca50f419b83471ab237b431793ab0fce1fec00293c8839700340cd81e6833f17dc091c19b001a33b40918749023a00340cf92db03cd048e08e8123001a176c0e585591b8e079a0e5c123003a003441b806e833f048c006801d00dd046615c8d58805702ac00e800d00de4b6c0158dac804b00346d6830b004a02ac015c413005500960128105061602e4015c01d001a35c40e58d40804b00ac15e811905c20ddc1a5819f001a0c2c6a0801d1ae21cdc0128031033608d46c3825d02460f02170c00d061600ac15e81191a82) (q (ReplayFast.packedGroup 6 0x1c6038873f033e27c4a2f82d986ee106a0cfc74300e102463e6899b033e27041f9883709860f244e3407d86ca08cc18889f880e301c480083e308e501c623987cd012201c403e82ed05b227b44cb876307962eb444083f880fb11cc04880710f9a01f416cc9ed162d01f602f847300e21f3403e8bad132a0f2c44e407d88e601c43e6859110ba265c33582d9078a0f1c03e898c88e71f3403889ad012226744618473130e1f7c800835d135626144d384f9232642648f64473933a1d8c1e589ab00be220417683f8812301c43e6809100be441c4c28473135a261c8ae899f1522169c1698377081911ce048805f07c701c41bb84732972121c33589f8812301c41f9875f0f2202440c28151200220f48df409180e21f341f189ed01210f8e23d807106ee06cc1f1447b8f9a095ca398986833f266c3b189f480e3067c1b7847300e21d242ed83bf026236341a7407180e2067e0cf837708f60de433a447b965e271a0cfc7cd28e6067c59782571319067e3e6947307e61a842de87710fc61d242c783c9133501f60c586df152200442d3846300fa0954247819f08f51f7e440842286232204211805f0f9a266c18887df138d0c4602f89850f9a27ec3ba85cd11062704188888723ca43e44108b431125221e08e812508ea27c2441c7cd0796311c433815e9103017c4c287cd07ee266ca2683ed138d16862d0808290f344740414863877245ba185c00325f90086010830a84e7008413942478042091a054c0210151215e01089d68033008400c41cd80420732429c02110ad01c601080708a7f008429f45a9804216a203fc02100fd0f9e01083e6909b00844fe48438042390a41ec02122a91e460108790906f0084844483380423ada03ec02100f91bf601086fc905300845a3415b8042056a2d3c0210b4d2096010883c86df00841b7481980422a8a40bc02111e92056010890885d70084175481380422c0a407c021153920060108b4a8ff7008453647eb80422d3a3f4c02115f51f6e0108b4c8fb3008449e47cd8042274a3e0c02116a91efe0108a9e8f7b008453747bb80422bf23d9c02116a51ebe0108afe8f4300845ab479d80422d8a3cbc02116b51d960108b648e3700845a8470780422a92367c021149d177e0108aa08b9f008455345bf80422aa22a9c0211445138e0108a2689a30084503437780420dda1f0c02114e10e760108a6487170084539437180422d7a02ec02116350146010805100ba051c489436380420dc21a4d395041e25aa114c713071507760d085cf030e062c81241d78bb60d220b4c5db033a4b6c2e785df0193032422e84d306621342064c0c91a7e0cbc66840c9865a0cac67540138042176c2ec85bb002603240b4869f178a1c1c38e871b09c604041dc836316c22d449b38b5682d3008400985db0bb205a4998910900560a6c4768003052e16a20b4c19d0c8e004c0b48003004217643ce816e82d308a46a140c98026032407f800a8193032400982990055032601080130bb62f141f092db05321c6ca408101033a4f8c1b1897f065a4d32009c0210bb616f42dd815d00e60f8496d80c929021d9415782b303ae41e42a9801319923bc41e585bf02d101ce0ae812300e64a02064c15d0bb616f45e2869507c24b6c30f8355290207a433e9079073a1b3c0ee87030e320b14086834701911b3e05283e1178a28b435086ce8f1f000c5e2473d811a020a2b1c4a101050e6e6f38ddf08d637520c9c7750d420fb41278192867b1cf438c878c81070e6c59187a10106158c47c8b7d030a1e3c11983b3145e0e4c36a83f7067a15b45839231152a2dcc4ef8771017e2ddc27d8887080a06bc16b8ab28ac7158c53c478f8ac6400453c45638f1e1e821cdc5630736020a2b1d4b30107020c5bf439b8f421e5c5c043338176158a10ac0b30176259c05f839a81070ccc1388b23066608545be8039817a00e404147ada2da202a2d5d12123d908563d087af0f5a0f1c4ef85ab076608522d5c7a10dc61ebca7287ad0b5a16ac47b47af8ada0cce1998a788f5b1ecc583433380421ecc3dd87ad137a0ccc58247ad8f421eb43b18b808f5b2df402f81a313021ef43d680210f421eec37183330f5e270a3decb7d00be068c4c087a107962a441698403188e2e023ddc1a30f761ef45be805f13011ef63d086b30f661e8412b8b048f771e843d98b810f761dac6238b068f771e843d983cb160d1ede62392768f671e845c08257220e29e23d8c59107660f5a3d7d4e524c11eb63d0944d16411ea61dc82808f4300845a4479b823a06823cbc18b0f2e46bc4ef879b067a2dca3cdc79716fa13eca118a910daa21f41688be50f96228a3cbc25714f11e3e12b8b8085c302ec20741af80061d7c0f581af0b460b8425a46db80421e740804669830a48c4a0280dc8baf05042c993dc87771c4c38a83ba8abf1c645e244df83163c4a1e9c34720ba07ea1ddc55f07be11b41f743b79bd635bc6c28d57026637921cdc1850bad0e5617986da847f08fc0e7c2ad0479006e1db89650035045e01081170a0e073a1b6ca41150e435459a436b80422d82176c02106d909ae997866882f3017c51b40ab8aba0e6a04ac01b03b1008604a8179015600840b741d983b20bb413584de85db0e54a6841d987820e54784417982f207620e5c42b039505e60bc83d3012a) (ReplayFast.packedGroup 6 0xbc661891b51b090a5e2d2808284d7361c6ef86f71bcd06760cd86170c16184c11e84d90c0609ac0cb819d052e0bc4135819d0c2e182c309823d033602e40cb80bb0166136434886930d3605d4208852f284d0bc611e86930d2209ac02f824d0ab909ae135816904790a5e29e904084d7066c05986170c16184c11e84d904d61a4c34d81a1030e137c17881b3052d0bc6135805f06c60d3a14bc0bb017205d417b426b8c26182c30186170c2909966ec8ddb0dd235f20dbc4f3036d098e0d981d8842f062c1d641ef992611b47c641e785e2158a099c3c7079a1b3a024c049050104ae15481ee80573bcc2378ef6804310bc210821100f1002e13181e7001600ac34e8311021200841758217026604ac1404263801600ac0f3869d0622042401084088257121c2c08731086d00ae005802b0542002c015829b02561c2c35886370ec104ae005802b03ce0c443888bc503ce002c015829b0502098c09583250e62135c132855a805700ac0058295066500ae0158333084209ac5e2800b020209cc135800b03ce0c4408482970502040403885ef00be17c41828a4700d6020c251874b0afa172c3c9430583ce1a8c182426b8016079c188810905d607f4189802f0ed900ae005802b05d608dc204800b00560ccc1758237053209ac0e5875284d709ac038402b8056002a199c13309a60a0413284168627079c005871d0e2e0c42182c55900f222f422c42f580061b6a135c31901de104a0f3c03d03ce1d1c09986b083cf002c001803d03ce110408092030365079e005810920361b6a015c2ef005504ce3c7800b80e604cc9f1853713fe00f45e2822303ce002c1cb87130cf61adc04a400b80e604cc4ff85250015079e320869908ae0bcc2f541b18946020a099c073036252ec0d88073067a020c292914302664bd418893d3012906c60d8807300162f1403941cb8e2a2f12005c719001506c60388319084203cc217413386224bd435b411b80be291a005c07107820f7c04a80ed00160f42024c3e30a721bcc276402f823601243928525005e04cc120404982361c9438c80490246134c22c8421062601e2024c11b00921484099c083205e108403c846f0ab1012608d87250e320a0438686e3250206c422f813308b20124270415984c20562099c419086212c420a862304c204ca0d8c083205e14ac1998365098a1a24361882d08321054708881b04c252a2024c0491989046e001811b062200bc120902f060a02e20acc6231255046e001831100e21d3401e80a102b24b6c0e186490e5240bc7c7859d094a36842bf8457030e04b408d84eb0e6e1b220acc00300e21d3412080270e5203fe159823c81330264210409b994a0c8c65a409998420c8c618408d855e0bd203fc3770685011e0b38376804f00bc229842b00e210bc269808d0746011c21086c7004e1c6403f827f082e026403c862923c21f9c3f687ef10d221ac43784590572138437693c1172a3f6204cc02f08a610bc038808d08421b1c38c807f04fe105c05d80470856134c7a0855903761f9c92693d709c2092c22c408d805e114c2178071011a1c4c04c841301e246a418c40998e2600c429f94aa811b026c017808d010602641fc805f1195026e017808d0ab210ac26980790c52114c217825b08be026c36e81bb0fda21ac9e084e10d1e1c0c07f89190d5d03fe38184b3005e065c0ce8eed063248ec4b6409b88a62da4082408d80f200c421584d308a610bc03889ff11be2da422f848d082e0c643c4879901e2116420981c5019a52aa017c02b0172026c08281c70362048c1dd802b0172026c08280ff038e06c409184d3085e096c0838789063215b407e80630ab20fe40419203011a01ec0ac8383005e1c1a0d8c0b9016a20c2082c1cb0335026e01580b90136066c21586b0813700ac07f80b9016a026c41881e68137071c05c855f0622026c4ff40ff81721adc0cd81230e2618dc23f4047885606c49eb86ca8057042418c80ff0826041421080b9000600ac34e84d329760a04358829b052a138422c86890dce3aa2015c0b9020a108407f8413008e042418c80eb062201e434094bb08e200ac26982810536083c013826b09c1114e175828a84b7134c106807882b3023403d842b0202041407e810700c602e42b6920305a60b2c18c84d30336071c1c193e30ab200bc52c8779148e2284562402f805e18d4209845f0e061c4c7f284e100f24f04263825b110a282452a8abf157a1754430815887f30c642ac846b00f10eee4ff88df00f60e0a19ec3bb067906260c48013802606820c4c1890076062c39143e38dd21b9424743658a36151423784ec866710c42a7846f0b5d0c46250878d010509c62378082836b047443140818102020a038c7cd00e227ea0d7c4530105036e36a81ae80fb176c138407180e201f44fa40918e921172038c5e300e2441c41b80910766271a038c0db0bc601c40da818b0b9a004c0d0819f822a504c412407181b60f141f6819f00e243144f885db04661ab4138c1310b3e4a1406141b5836a036c0cf84c3283e26341e3898a836b036c1389001033e1ab206dc36507ee06d406d8311001e0cca188c36507ee06d45488311029612dc0e4866686cb2a441b2941f0ec626ec1d99093218a19c4356436595222634285898a8623231c4dd84a70ec626320cfc3b5138d))))) (q (q (q (ReplayFast.packedGroup 6 0xb402e801302a22bd402584671656069c4ec8795123900b60098089023600b4009415182a22cfa0bfc1af091a43ba0add00f011105460098151164e29ac0d6815b0ba6241408e836110510546593801306b20fd42118b390b26037405f849b00ba040c0bf80890d420d641fa84231672017424d80130b26037405f8103256205fc044850710fa1f2c07c8871109605443af85c30ee21dcc36a8e2d165a26fc66c84490b062a6417e840b03e60c1c39d81d308aa12d20bfc49b00ba0b740bf41a78bb21e541e8887883231d7c4a9417f89360cdc1d783f508462ce410a8012806f00dc22041378b4204da0b8c3df203504ae19c812a82bb21b487c8bc88027287c009805f1671004e50f801302e102be094836705c20294086815c802708cc06681910e920174009817f015e03243238b3f0f720da43a18d8505ae2a620c8c0630bc601740258af50026095c5778a630a0e49a438780bf08ee2bc20b8c5e3143e01740258af702e205fe11980cd166905c659380af029205fc404829702e105fe3a18b3e815f047405741318262176c1df81dc82f706bc3ad40afa1522cfa03bc8570015004e11980b9015e02d442b800b00ee0d9c17980128097012c59c8b3524d62cfa025c17b1672012c50f813d167e1d5c84d85d3164d05f614b84a102e1012e025817d0e1e287c0258b3902fa126c09e85b1086e176c59f8c0b10ea47b41ae914482fb29ac0be8b39259a217450e417b866e05ea0bec337009605ee11981310b3e176c03e85b900120dbc2e584ce80972ce40258b350b0e4b9c535404b967205ec59a8b3909363f0c43a90f910da21cc42088710b0e14d42ee8935143e0d7409e91b30b624c645968b3f28161d5c1ea91a50c4a11343a0854300962c9a0bdc49b23960f148628cd51711036e06d808881df000c0444067891a06bc248402d87960b74201881d13ba4b2406288110382208487c881f1082311c5cb817f02fa16d42d681ab005a45f44a2858d00ce03bc5928007898212f43168429000d00b65928509098212f43168429005a1e7c41588bf087104860d784e48237022409083cb023617640c8811d034202e40bd82d3172d06462ec818d22fa43e44108867017106362c28597026f0f7c2fa411b9672022408d80b90b2604f4169849902420f1c1da81a700c6002a090c49b14d5046e044851105ba1acc7dd85ab10e60f1c420811b14d60d745968b270ba6503208dc337027a022409082dd0a2216ac1e38fbb10fa1f2c1e286b30bc6046c52682931aea35f407b84a3017e1b8416282c31b0607b4963827f026d046e044851105ba16ac1e38fbb10fa1f2c1e2813d0242085407b8907017e0a4c63940eb81ce46fa044c0eb07ee03ac883808882070b44081408981122cf43ce80eb2396291c58b811b07262eb2054c083285e123a044c11b175a03ac8e58a470b2606143ce82d50cde1944127846304aa16a416890b505662c5c0c8813d0b62022443183b9031a0bb44ae863281130224054800a8237046c26c80eb017a17640c284d702aa189c08a873301d6441c1b144d98e92135e11980eb0b3602f416a879d08460f1408e84d7016604b4004846489af0b441dc800b00c6251216ac49b01d70b543ce409781d6025a25bc0eb13c912c60758b6e894f03ac299409381d6024a252c0eb1459128e075852e81d303ac07442eb81d6234a086c0eb05d501c60868070890f121c038408f811e01c203dc07b00e1128639e807085d30ba4038449f8a3a01c2084c10900e112762938070820f041c03842ef85de01c207ec0fd00e102d605a8070816302c403840b7816e01c2057c0af00e101de03b8070893715b4038436d86da1e5a0c8c1c703210d961b2807886870d0c18c41b7838e06da0acc6f302b112661e585d68693018c1a44317830e0c5a028c15300a1083e107854a84ef098413b4497844a0dba061c5db018500061018000870b000c7a7412f825e09e2007c38521ed0026007800888bf04244f0409788be025a21fc45f087d111622f84448883117c220449588be1a12041c4a50105124624e8082891f127c041443d887a020a246c5170105122e24580828913123404144878a32020a242c48501051206240808288fb11f4041447f8cf6020a047c08f01050226044808288f719cc041443b8876020a239c677010511c624d808288df1254041445d8932020a22bc4890105115624b808288a71244041407b80f6020a21bc59d010510c622b8082884311540414419847646a2095c1c5025510564238070803f0f2c09d859327ba007c49f80b9817201c2208c6d3042e0fa47d7440983fa040420d822f043208c4017433d867a32421f1c6e303650f7e041852300e10f46290808287830ecc428435386a60bb206cc0d90501033e6b980cf085d0d2e1a594d887772334235847118b90eb675d8eb908da3182015c4a101060eb41dd802b18d90eee235847118d50eb625083ad01050d3e250808300160eec1a783c108da31bc1348c4287831fdc77a43bb8942020c00583bb078211c43f8802a87831fd400543bb88d611bc61543ad9dee31bc2368ef4870709a469a43659a7209a46bf434f9caa09a477b43439a6e09a46be433d9f2e11bc7c54271894209c2199c51501050c96129819c862743e44a0923702ad0c1612b8a3885ef34ac60c80ed1939) (ReplayFast.packedGroup 6 0x7f40588031000a18dc04b8035020a2f046ba84191afa03f4238867f0cae4c9403d86cd02ca024a03dc4a100f611c43089325013a0bb207ec0050c6e02c404b808903fa00d404f850f0c0e03f432a40cb959236a2058cc1f012e022416d81fd006a041405c409783fa027c0028097292202c204bc097000a00d40fe81050e261a0a05bc85f0025025e04f8097151500d604f800503fa00d414880b18df202be0578201040a34aa057c09f06a2351201ac09f000a07f40578035016211c406580b71a91032e00280b108e202bc01a81fd019602de0b682eb017102c6057809f0c3207f405880cb016e34ac195837702ce335a05bc1fd000a02dc05780b10d0e00d40ff8d37025e022438987091a7634f434491e71e7234d431684b90d4e222c4348e11098a131c64e80fd05ae045a097c6ef0dea34f49268d3a819745ec69740b7815e027c54540b1815e027c6a48d270c3207f41bb81670656334a057c00503fa0a4204fc005004207f4a4840978d8a0012010c021012e35d204ec03102920f6404980b0812f008421780050cb607f404b8035055235e404f8347055a07ec42c801520b60c743c94097800a196c0fe823d0c6e025c4e58347106a011438a867e812f00140c7834d092d00860028021012e02bc0228227013a0d1c1a6818e813b001432d802103fa067404e80b6815f001401081fd0cb60ad441a818f033a0d1c04ec28d0cf9025e0028021047a07f432d8715210101164028070806b0014091869504522122010c0050556008404b8123008a027401a8226812f093c010c02103fa19d2010c1fd000a0aac32d82a90042025c1a382ad03f6005418e809d049e416c3c9409d800a048c16681cb00e1025e00282a90cb6071404b8755058218dc091824e812f008415481fd055641e409180b905ee0e8c105809d184d00d6127818b0b6618dc091402183fa0294002865b038a014c4e5803100460c5c1bb400583fa025c01a80210ece02bc1cc81c500a6001411e812300620294011853d0235001601a8021015e0e643b3809703fa001408280cb041a2eec08dc03100a6071405c82e105e6024c0b3943902da05941a39254819700840fe81050ece00d4057839900a6071412d809717a635a410f8dd70196063c09b837d05c2004c08a85e50f4d032e1a682b72796378c15a864d0d1a1bbc65780cb20e902be10381ff1a710016002827e813f093c04ec01306f604ba002c0210ece00d412d809703fa0b2c16682cf04d20aac1568107011234dc64e8d3d0552131c00283551395001600291fd0f410086057809d013e00d404b81fd04f20082057c1fd10760624082409d812e00d404f80af099a046c04e81610646364a0b0c2070646351a04fc035012e07f406780af099a027c08dcd57040e3792067c347019e4d1204fc1fd012e00d401d90450c02027c06780af815e084447040cf8c0a18041e940af9aa20814616409f806a025c0fe8047139624e4197809d88b2081c03c4035812e07f42178d7f178202745f08d45040634ac26680351b0a18940578bd50fe6075482386051b02033c6ad809f0d160de412488030f561aa435287fd0cda0cbc242845519ae0d2c7d740cf9b0a10bc1278929065e335a057c0971afe02745f08d45040634ac26680ce813f10bc009837f06fa0d146bc409d812e07f404e834706dd027604e8cd7085e0c846b9409d812e07f404e876702ce0bb40fe8097013a34ac217834704390276217883b013a0d1c1a68d731af21b4408d409da7de18043f9905327960bb4768816b0361025e6ba81fd215e10ac6d38da5040e1bcc26a8d49012e027415c82b7055a329c31782771abd02760838150812f42bc0fe8da509aa00d41038d4900a62f1c6d386f30c46106c1368093012e0a5c04f86010c1a19748458da90292050c34493d10d6a02746af93c310061eac352409f83fa369485784d5040e352402980350126025c14b81fb029205cc13380ae804302dc0c7809f00260f9482981c50042014c9e5865f00621624176816502da179a0a8c6b90355008601087670076521404c82111b260c8c6f240b7831e027c00983e5092e118204fc18f06f2027c1a68460813f063c15a81610026027c20983811941027e0b0818f056e0414009872b038211a40768211041602dc038809f1ad234a40a88d5e813f0e0404f841b00f2138426993c30cb637fc31e93ef0d561ffc63f882f0c6107060098227038242cc03c41c1802608340e08d5f0702106a0e0c227056e041400981c1070212cc270821f04fa0c620e0cd29177e35b4215821f0dda06ae394808882c3063c08280130e56357415a81611949063e333817d874a004a0b0cbc302c23084029822727aa364c6cb827d1b22087c6c4416181da08441058d891b2634b40a8c65b0c7a4fbc2b282ed18fe05f2097c2ab038a05440298031025e41e4052802302460c5c04980b882a332946b98c2101da04bc83c8123017104de6e18d33041a35e208dc37b002503e6013810080bb176409b404b8b260b5c8f685ab10ea21f41e290f90f9645dc07c81391181004e02e852d002500b61b1862e8027054457b801300ba00b4025875714d6126c47c808905ba063c2d085d9017a17d408e84e910161f5487c87c9104203dc26e8402805b054402e893315ea012c016816114d100b602e815115ea)) (q (ReplayFast.packedGroup 6 0x5fa02bc29706ed009e02680050066141c2788abf001a025c01380bb006201bc02b804f809e05ea037c0150e122484071894680cf019c026803300de11fc044800d0a2244643ed4097921e141c486406780ce01be0138d7480af10c400a8d7f006601142b18c1f0ca6015c1cb8d45050e36041078d2a80cf02ec03380150102107c0224067812e20e40338f8f086e075a033c097051e019c76b808880cf025c41c82e1051e05440268031006601bc03381170f0a18ba037c4370e92191c38f806e812f025c697409988a6075ca514097817620e4122808105e60b8404b827f047e054204bc23d083605a40d0831f00df04546c44031806601bc6c3809d004e033c07980f1186632dc01880cb1bce09ac04c808904fe0a3c444872d1ae2350404b87990231032e6c380f3019630ca07cc5030a1a1f6a067c06f013a02e2065c23b1b5901be03780b180065262037c0b10006022403780b8816303bc2fc80330a2213f42848b8301621b8429440b1851617e401980b101121444065406f8a520a6c03740cb978a22d46f640b18006027601a8d86812f110c1cd40339bbe008e04b8023000a00cc69b83190656338c4198da2812f008c0fe80cb006634dc05883191856025c1008d4f0cb641fc04e40238046359c18c80d9019e35f46e080f9054a376a07cc0331a6e02c46e68023060606ec3f38d6704960a746a740d9878a0df4069c6d30025033e0658089019e375c3768ddb0066008c164823d019606cc29f92d50f0a406c2ec80d3031d033e0198023059208f40658637036644fc626804c819700cc69b80b11b9a008c1818d670dc6000c002823d03761f9c43480cb1bae377c3818ddb0d1a193c35f40cb8066008c001823d0e26377a058c0331a6e0c64196832b1bba3fec671409d865a3772019c023006602741728427050902761418032812f375c61582711b9900ce6be8035051e35f40138dd90066008c6b3868b012e35f401a802703a20c640228c2b05760ae46e08d4f06fa09243ff87a51b4621bc0ed8dd6812f35f401a802703a20a3c0a881db1b4500ce1178da2804702746be803504fe09e40138023038e0c9415982af012e054419380888047027405281c717a20c646be8045006a00c413c8d37065a0c7c1958ddd1b22338c6d181150e72008c019854d0d99027614d8ddb04ea1e3c6ec857b0d3a375c37280ee813309ac3978088808f11fc044403580e6009c01a92db0336048c0528695178a187c23f8641069e00c4252808e806b009c02380350336048c34a8bc50c3e19e404c403580e6011c13d86430076110c04e825f006902766b2846b08da35a43808c1c808f0c641a1826d04be376413d8d66806b0fe4380800a804f00d4023819b02461a5430f8035008e0d0c09180270c6e0266320836507f211ac1c14047800a02e40138099013a0b740448047156e1e542fc4047800a02e40138099013a140c023409d9032203c80d89790bbd026600280b9004e026440a880f12f2177c06682eb2216134204cc0b9004e1434023ca910195009e01a8005009a009c02380b301760264133823d013a0224058824f0026032c0798901019e248427d8507156a0784529817b07920abc69940cf809a240449084fb0a0e2ad4529830b02f60f2423d82af184e124c6df40cb80260ecc18c40b1800a013440c8035004e011c407927f10fa1f2c0e6809d0112026411e8267017602cc0588cad01ea0acc6ed82ab08a2353a058c0bf0bf61b3c063817b0f7d027601a8099047a001402380bb0166009c02682dd012e073415981b7195a1b3c06386e10f7d02660028047006a009c026869f04fe026404482dd1032203c0e6894d0ba634dc6b388731082196425f84ad095e39ca04cc00501f2011c05d80b3006a009c30e809927c61a6404e8013015f0ecc2df409d886e14dc0c587a70b7208cc203855103d210c433e834b05d90266026809901370dcc55d40999a6e377c6e687130e0606ec31a8dd7114e376a023c035004e0014026834305a20732013c0050172048c5e2809507ce009a01ac42b006a369c01a8005008e026405c86b70d0209b41fc40999b461bd4281850d09ee022455b84671569011e01a804729223692026c5d90b4217d2023c005085619943798151008e013405c81050d020ab413685590632116425c82bc809b10ac3328151006a013408282ad04da0acc168831908b20b8c209404d84f2357a023c42b0cca054401a826100f6352405980b900760ae402280530fae024c99b81290c8d00d6215803b290a00d406794910fe620c482280b904f21814310804d0132011c03c845907f2105c03dc68b02b1011e0029017008e06842ec807a813337946e98ddd0de611ac1db407b865e2aec566850719c5011e0028faf008e0d140f383fb0b7d01361408deb136e0cbc2b1804719cd00d601d9485085600d41408deb0646365201ac03b290a013401a8ddd0646364201ac26d016602e40e180f301e2026401a809a809b5244002842b0076070c259807901b20c643f9883107f20c442ac80b90166046c25c80f1006a0af464f4035809a16dc0278316800b00140fe8035020a1a0c03d80af03fa10aa04bc26512b6360c37a8de880f7001401a807b047a1b14058407b812e00140fe8495012e01ec058800501120b6c250810703fa49341bb80ca80f7) (q (ReplayFast.packedGroup 6 0x71c04082c5010e1e4c41f85c301ae3c52043c57920b61dec055408184a2071c15483f30f0615dc088858300ce0bb2024c07d00c200240108051049e00f49f080130916123404486e1015e012203fcd79184e03b4655407d84ea0142030c05104ea0024244848b002a022c12080b90102128c044845700420144128824f087a01fc00981c708fa09fc03082af01ce0394043813303222a4a030c0090916005422b848901720144128843d00fe071c04084a3011601f42ed824108fa0182045c009017202042448051055606cca5a4081801210ec02880210172122c23e848908ae005403f808104fe093c1298003004e004c0e3808b05520dd2045c00301150206001827f004e093c009808101520aa4045c241005f02bc017408184a6071c155808101161d7433140a98006094c0e382c50152022c0fc81d68153071c040c60d060d01fe14d82b30152016638694b480a3014400a80b90152000c382823c80a301fc01080b909d210cc02c82c90526000c04080bf00a2036407b87c50f92210443b8a1b156e295c5618b590baa487206cc0b900b2000c251808101ca002422b823303ad0206119800908fa005405c80590006128c27385c90b7623cc149848908ae020406c94a100c301847fd81a080c3155ca2f840700c2054c176867c81b3002423e80b900b2000c25184e70952008414984e9086610ec5668abb108a286a040c00900b2000c044807f09160a74040864103663e047c386e51f090206004847d0172016400184a309ce171c2e4829d075616ec22b94a1031e075c0fa831480b3016400a823d0c820c9405c80090912238ca5a40598466002400a8457047a4f8c05c81d701ca128c38c80150172002422b823d0c824f8c245807f00b20ad40eb80e509461b8c6b88d591bce35043cc8d8680b3028411e8325057e249c02c840711c634841de407f802a01fc0408325047a1904471810081030bd403fc0150102036403f823c81b3020405c800301531b84251408181b20f14040800301120024245828b1ad235ac3728d6c81030054192823d05860afc49380b30c824f8c02c840711c638541958d0480ff19044724055935e30dc1048e0e80a3039c251402180aa014400a8003004101ee19682f080ab00242458489002a06cc6f38f2318650146004848b002a1224020d39506922622004c0b9002a010403d80510012459430e80a8801300242588041002a015405991650c0a182401e86d700fa176c11081a080fb17240c3817480f7000c020c4a7001301043208443087e166c004404180820156322916480830104028c03d088101062cd90270082110c3028051025a005422f80550eea104202ac05f06360a4c03f4051807a11049c18795007a11042cd84430c8a409c9c181970a6e37fc2ec811b0111010e37284e0802b1fcc0fe80430c92110c147827905060144371847f002a1cbc9d38027017252d415c80551ae237b46f3807b1ab101567848f031d3231c473b82590d160f3a00ac7f30c92010c2218051050609e47c78437038601540d380150e1a4a4c0eb4015850610dc0e180b9002a075a02ac7f30c92010c221805108fe0a0c7c7843700fa144c0e18055274e075c02c824317ae1d7c1b1405588fe10dc0e181d708620204041405180a206cc02a411b9dda14c202ac0510236022414180b9051e015409b812f025104de08c8308825f136c251412980a2046c04480b9051e04bc09b812902324e9c7cd41378de61bd47cb8ccd274e03b464b412f80a2022414180b902323bf49d3937518e104a666780ed1931014632480430886013432487f300863e3c221828f0506022408d8437038611f49c181d700a2401c3c0853082371924021844309160a0c00bc0170171046628485111719045e056818b073e158203ec7f3038601f47c74115891a0222082c3e9002503fe392808881e703cc2b140fd87a20222079c3bb0759024e029809281e3095400940cf819e05f2074c4fd0a222c2a071c19f01bf1dd41d4404f809e158a067c8fd06fa0dec74f400d8112003427e842c819716842cd844481773fb43f440a9849e08f204ec3ed002502665488012812f119c0444077849e004a037c5f50066143c2d0406d856208f201ac035085d01a6002806905d1019e0a3814305c1015e2108082809f143c19e404586f201da018c8a909c5009e02a87270111005601980170a06143427b8b830a1e022405d80150dae01b200bc0bb009a009c0188045002e015a018c02700ce013400280330112003428889590fb600c416e823b045e35fc69586eb0de207846c18d811af619049cf40458466009c03380bb016600c4170822f008a11fc02782f300de04540d085db0e920322037c395080e1d240f4404f8aea15fc2484045845e0b8404c80c9022a07a2018c0bb009a019c013805701660114018847f0ac6013c2b881af03ae03a49f181630295013e2b1804f072e086407f8150806301340d9803080af00cc00a84310102011402c804f08fe022428884fd001a037c5c1404f8106158c12084371f1d009e033804d017600140198097004e2adc28884fb01122ad402b8015009e037c022404f809a2adc27d8ab50a22013c0444057835e02ec02b402780660014026809700ce02ec28384f1001a2afc0d7802700af0bcc02b81d70152024c0b381a10b76) (ReplayFast.packedGroup 6 0x1aec3c580710b364fd4032811d0e7e3f2401a4071828a2a1a012c0fd0896006c2f1800d018e00947a181ad13b221543f281a91c9a017c0438a16804b006c07e805f001a01c4012815b142501c607e89d90019006e07e805f028a025c006801b0ff620044ec85528037025c03885e3028a006a038c145001a03f403884cb071501c607e805f028a178c42a87cb00e22134006806b254901c60a2838a80b729dc0064035822e015c030930502c90096225811f079605048d38a34801b00940c5800c804b03bc006810701720ee401a400d817203bc0478025001a01ca012c0ef012a023c0c8807306aa014c0128071069e02d49f1874f0c820e5c1d084370c3e0c1c02d825d0185023e047816900aa17e2047c10701de05f4047836b031e1c6a039c0ef00e504060808d8704be09b46b8827b1bd906560d6838a81a70414069419382960f820c8c2230171063e27f803280371ef40d687c0801b09ec00d8dc700a60094006418b8172061e1dc800a82971f6c0d68370819f01040a58759019d05fe077817d800a16fa028c3b9085d004e0288012822f045c009403186f200c20bdc6e3094d05de37184b682eb1b8c25141738dc63132071c0e30025037e06f8012811311cc044416d881202220b5c1a7011105a624e808882cb085c00941638dc6098a0b0d0910025057e35e801282b30de41b64095812a02220a9c6e30db5006e00d80888297004c0c9808882931b8c1c840118022004a0a3c6c10111051647c808882871d14044413387d6004a097c6e3178904ae3d380128253186c00941218676004a08dc72100250446200801281e7158400940e98dc6210a073c6e3090503962d1808881b32f9400940d7906e004a067d2dd0025032e1bc88068157004c59780888153004c96280888127537c044408b8be60222043c08925b2004a041c6fd0025020604494b3002501fe1bc81f080fb1b8ca56407b870a022203cc825002501b60af801280c3452400940598eee004a02bc775002501563ca808880a71c6404440438e1a0222020c6d5011100be30e8088804b1c4c044401d8316004a006c00b0056097c079400386f2201c1c54001800200f4004800320361102001c00100120132000c017000602241748119002e09cc00b801d05320a8c00680030526002400a8c071cb20fbc7458f9d1ef6033c75f8fb10ffe00047cb8f3f05120cb47cf401d805e007400b800301120ba4004850f0a1213f4288812117050076017800d002e000c044829305d20b24004850f0242017c00e82c7078a3a0c04e808909fa1e8427e8ac1004a280442d8a38804b100c40e882113ba057486a8a82803b09d400b400d803a005c14f800900060224174802f0a1e048402f800c803b00740128013002e0a7c004800301120ba4017850f02420a7401e82930082010c00680890cfe143c27e850903ea071404985a10012020c2bf81770f420f0c5184043804a004c00b829f0012000c04482e9005e143c09084fd0a12190431d863f07662002020c0930112143c0049053001a01042d0863b01050106004800d0112143c065867f010500760128013002e0a7c004800301120ba4017850f02420a740e2803d05260b240fc865f03ee0104049801d0b421e42020c041028a05da020c0890a2213f402f87b3150215240744025802e0024001808905d200bc2878295053a071401e8293004a196c33081f90cbe014c0ca809308a60eac03385e6804b005c14e8295074a0024001808905d200bc28781c5007a0a4c020804300a618ec0124053810615cc96e40438a1e07142189053061e103a020c3a5038a014c049845309024f2c0ca814906ae179c1d5402f801200ca00ec65b00ad005e004801d22ca005a012c2c102bd008619c838e803b190431d815080130024245802107a2022402c80250a620a4c0128021003a016400483d10112122c5488013015e010a012c02100c217bc00e80b300b20024199848b08fa122422b8015008200940178293054e0a6c2a0818f007a07242bb806d00aa004c0c587a703ca1e1c3bb85e701ae3eba036cd631b8a370c6a686fb19550156099869715260124179402f802a0164012804100420074059800907be122c23e848908ae099c11e8241007a108c12782b3002615dc03f8133152601240c84025854a01b200ec0590012122c2448015003a0094009804110f60a9401740418542073a017c87b0ed206f414d837d00a9009600e800900b2122c2448015049e08f41508040803b002401083d1011201642458489002a0e340fe802100b200bc00483d10112122c23e848908ae005400e819906a6009200ec02100b200241e8808909160a7414a801d0b8617141378bbf0756004c1be84b2803b005401e81c5005e0024245847d0912115c00e80490166064200ec1fd05da0072030c00908ae4bdc01040598042190400a93e304fe0a2c9c1819d11c501460c585608093054c3af8582808701e40218280805f017c010402786d61e5c12388128043014413f807d002a0024244848b00a2012415582410566093c0098021004e00bc0d9404980a20024244801500fa122c02482530482016405c864505ee01ec1d14059838e04aa024c07d0172002424480490946016400a800908ae122423e805100fa018401e93e1088e18043028645009202b42458027049e)))) (q (q (ReplayFast.packedGroup 6 0x1dc448880f500c6036c2df40118002001c2c9800d001600d42f4887113ba00cc08a8011012602a41ce88af0f7500460068033022a00040058011017e214c045817e80230034019805301fe010c0088017024600ec05084a4802f001c01981150b26002c01a85e910e22774067800b000e00341c588af0f410046002800b196232d42098ca3196618ac344826d05bd0006003800d0b26002c01a85e910ea43e410d833710da21c44ee8041002e00441fb88ef004600040168025005e009c3258020804f0cdc003800b02aa006ca328026805f00bc029856e804b010400080ef004a05441478020805b002c0038665008e502c2e74021808203bc0038155064a17f41ba833900420bb43b880e508424d52012c02f0112051c3254023806600441fb88ef06ba03bc011809500a6048a011c0070b26002c01a85e910ea21b4439884128ca1d9438d87970f420f743fc9192802303bc0038593001600d42f4887113ba006c01981150046497402b80a9002201e404c8053015a15e4091855d0311008e005838a802f0104077800b0242249c92e83f7102d002e00b80230016176c1d983b90255005e00b800702aa0b62011c017001a008c168810d00a1008e0058233025a04d40598465023a005c0778005000e006c0068a5d01362b3409d814c802f008c012802d0062000c00b4031804a033a016c0d500150096077800d0772009200bc16d09a6106c07781fd000e05540208363002e138419b81eb0ab211640f181ba804b0b442174023800e513400d81a31246001c00d800b0bb600740d0811d0db20f14071400b804a002c58c9107005a00340058b930a0e001c2c983010bd221c44ee8a8f006604ec8558022805b002c00d8bae804b001c005800d00362ebc5d58b93024a1df2005c00700b2002c84e8b888017001c2cc800d00b20c042f4887510da21cc4208871109627740058507005a01840128fef00622c4c5338543245e159c7e34031800e0034005806110ea21b443889dd2326150c4e28a86804b00342838025006604540058a850ec62c32012c0070b32003418085e910ea21b4005802506be16c2016c059001a141c003804b0b320c042f4887521f221b443888110016055402a8b13158e04f43ab877d23260ca4077834103be0d8ca2c400b801608cc0188007001a061c02c909d007e2e24283804b005a2b1a02cc0070036016201fc3b3000e08cc018859900360c042f4909d071221f41e2882700b620a4563877101b5002e00580070b3200340aa801b034a0c042f4887110e621f44ee8ff1104e1d24093944b0192056413c80d280170474003801b00160694180890511cd002e005811d000e006c03088ef078a0164003800d00c200c42cc8301029e17a41ee806b10e221cc43e803f16122c4c4258ff1104e011c3bf8547080615a421980ed066a158c08a8b0c80c3001c00d81a506020f744828a668063001c00d803100b32ee45c640318062061403180070b320034180814f0bd221c443a884b10da43e484693ed027215a41af805517122c4c283832f19fa0f140dc80bf01d60cd45cc4055a13a001a01fc007001a2a4c5848507009500c603180070b32006c49183010bd221fc4398a7d150e3fc42c54025800e003403590f9128208e48b88156801f141c38d400b87e223ba003c00f09c6003c012800b001a010451b8a490b22001c06780d9017e040a003c025001a28dc93f887d0f9621cc42088711096002c1ae8a3b095629242c885070ba623a44758185003600c48df8829017e03843b784bb066a336408182e10ace113c264810f1fde03d40c1802906b6001a018c025001a28dc93f887d104e2864018810a806f0fd433488ef0ee24962012c01b148a003e800800b804a003c01b800b07660ee404c400b8466033400584250121002e007805506020f040078055001a1d2404c82d10772002c02c8167085e19f4115803e80b3002c064856b0f6a103202ac233019900de00d8922801f006c00781928047006c041400f8716003c04c80ef00461f6406680051712203c95c80ba8047008c006400f801a003c38d8023a4fe21c44ee925d10263fb40bf400f801a03bc00d801d004601e404e801101be03c4002800f101e02142524023801a141c00e801b015201e404e801101be008c116800e806b174c38d402d820a01dc09480590285009601280ef0156027401684e2804b003401280350a0e28da01ac01b13d50096019801b13d6138c50280ef001a00141e49227060a04549cd887113ba438c0d480bf141e022c50c401b80be006c524805f028a178c00d8a05035a05e200dc0350036009400689d9009900d60a28a7d0036009400684f10065009600d8145012e0034012803514f605ac281806b00aa22dc6488a7f006e51c201ac0971746009404b85e3001a06b40b5880100d60e9c040402580be051404b85e31402029c518401b8036051404b8a850036178c01281ad012e2e8a012c01b012e2e1a00dc145004a29f4012805f028a281401a80fd001a01ac00d84e90bb201842cd83131042213ca258cd915a6002405f86bb27ea04d40968065076602da032c40507fe0b241e2859480c300d4012801b028a015403087491de2032c1ed4035804a0514533805501fa0034035801b004a176404b8239027a1f3c3e883fd10962034219843515a6) (ReplayFast.packedGroup 6 0x17400380630042016400787c31096044c002400f80221f3c4ee800f0131001e00b801b00220a4c00c8007003f004c2f18a5d004a2b4200cc2f90025001e008801300ba0064010800700d233bc60c80fb00161f1c61890f90662055a00dc0390025005e008801300ba008400b80988033004404c8019002601740108017802e11e200cc0110505004e00080190025004600f806100220a0200cc01900362e72002cf430009003e86a800e804f37f40024025835a0012011c4350009008601d800e803f00d4002401b805e001200cc025000900461dc800e801b10140074001801a121c19980010036003c01d8d86800302c400683330022006c00086e11bdd00461ae800f001a11740c3801f052600341998923000a003c0d7800d090e11bc332803b06664d642f685d3008221dc44f803f0b820084439884109523ef401484290b8e13a4008801f04ea0a0c20e80771a822f646b884f50032356414e806c8043003c002803b0bda174c47f8a5d0762019c2c1875100862a3a00fc01f001a121c22e8333003652d200fc00f000a0034243803b066602fc9ac8922803b0a4c175400d801e001400680b900c200d43d44019800a003c0df80350bc206041c3801910ca031406087dd279242ac3ff813f0f45006600785e1030206a41c382fa802f0ecc007c0170bc60064007801b0221005e0028765035a005a00cc0050eca005c0d6801d002e0064409401d800a1d9400b8d25001e006c03a401787160d74007c005002e003c2f181950ec9005e01c800f801e126c0c9801d10260e2c00d8019002e0262007c00f00090076002801d02960094009c0790036004c019401da20e0e2a00cc005079a4ad4038401780c201546f64015800a00b40428032801f008c03c40058e36003c24d8a7d000a00540bc8b8c802b04ec007944d003a00542ec80b90342063401b81b4802b2e34002c00514fa178ca268019259a0ee400f4005801e005c00a85e314fa001400cc0d71611001600a8b09079217440c088a5009a003c51b82e907e63fb42618005015d005600a800f14fa147c00bcb89146e08cc20a4015813200dc53e8a370796050408d8b890b0e22aca53401381720424030810102dd002e0058639002608dc8fa8020802701cc005863900961d248fa87e10a76176c010807d046210dc11e9349014a004c02f836307b2014c80d401380361d24005863923ea01f421b85db004208c49a48013009608f40528225047640e43f08073006252d404683628027002c31c804b0e9247d4010807d046205c403d80b88017002c02882ef0e92004c80d80130096002c00d802b099a442400a80268027002c00b8013003600ac88480b88027002c1198749082a0d8c2ed853700a2127c2cd93830f021e1400c801300fe030a00bc04b008d002e00c803d00961d242ed800b221201ec022801d0341002e3a4804b007a006c0288017011208d4027864520724a440058056802f0214004801680af022413a85f702c900f62ec874908ea14dc2cd85550e6a028c01e85f480a30ddc0988748806308cc0668748805702e403081d8804f00ac0288563004e00c40f74045821a08d4022403d801200f42524051867a158a007c05b001e020451b839300a2164c02b806514fa0ee4099408180b6003c0408b890e1e014453e408180b6161c02d800f061a01440b08a7c80b72e340408a7d00be003c05e815f146e2e4c08e87ad00b5020600783cb0076017c51b87b7172501e60408032801f003c5848a3700be2e345c9807900be035a000c60f0001022609b8000810f0574000408582f60002041c177000102060ba800080df01bc000404f809e000203ec173000101ee0b1800080f31ec4000407782a60002039c149000101c64a6800080cb0f5c0004061825e000202dc96f0001016648a800080ab03a4000405381ce0002028c6b300010136a0a8000809701f400040478a620002021cecd000101069748000807f433c000403b85ba000201bc2d3000100d6351800080631bd4000402f89de0002016c5010001009e37b8000804b141400040238a120002010d0570001006e1f1800080231bfc000400f9726000400782dd000e004405e8185023a23bc1e2876b1042208c87c87c926be4dcc07b40118002003c2ec800d02aa0b745848a7d01a24984199801d020a0934079400f801a2c24000817517262e340078e2d14f9003e8668082801b001c019400b82320002003c0010a12144428784e9009a2e32000c00100161c6a000c01100420034003927f10ea43e4436887113ba006c00785070066000439f800b07161d9419f85bf010606043e980bf0115005e21b93f480230084006927f10ea21b4000873f0016001c3b291931025003e0058021001a003c008800700420034000873f001647b443a886d00461fac1af92530b62005c3f44023800e008400885db030a000439f85d300461e6c598402380161d92010c01b00160daa00bc437006d00463a480018016006c1b58011000e0034000806b0016164c01a85e910ea43e490582e7029e084c3d7811d086617fa008c0ef000e0034000806b0036002c07c8593006a17a443e87cb002201ec045809f0b7d004600680bf01e90006005800d001e002c000881301de010400883f7124e001c2c9800d001600d42f4887d0f96006c06e8829017e)) (q (ReplayFast.packedGroup 2 0xc2ec80b900de0024010805f0002008c013801d1af5001e00280030bc62a1c0128baa800b00e4001c003002202e2001c0150003006c0008005003d000600c800100262a3c008809900ba0084043882100060032002c0010026004404c805d00420a4c00184788003004c2f18001004a2e8c00c813b0026) (q (ReplayFast.packedGroup 1 0x1417f8001017201ac00185d9016601bc04180090466003400385370b364fa49b58407025a002c22d804920da003c1498460801f002c0108d74801b) (ReplayFast.packedGroup 0 0x44001805f0bc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32992 : (runProg 6 (evenMask 217) (s32992,get4 s32992 0) p32992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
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
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z4930,Z992,Z992⟩,⟨(R (R Z1649 u16 16) u64 64),Z6614,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z7408,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z177,Z3773,Z177,Z177⟩,⟨Z1132,Z5293,Z1132,Z1132⟩,⟨Z1867,Z6851,Z1867,Z1867⟩,⟨Z2677,Z7534,Z2677,Z2677⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4247 u62 62) u126 126),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1242,Z5668,Z1242,Z1242⟩,⟨Z2061,Z7215,Z2061,Z2061⟩,⟨Z2867,Z7679,Z2867,Z2867⟩⟩,⟨⟨(R u45 Z634 45),Z4741,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1471,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2240 107),(R (R Z7339 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u127 Z3242 127),(R Z7811 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z5012,Z1022,Z1022⟩,⟨(R Z1675 u80 80),(R (R Z6768 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2522,Z7430,Z2522,Z2522⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3830,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1181 87),Z5376,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1886,(R (R Z7055 u16 16) u80 80),Z1886,Z1886⟩,⟨Z2737,(R Z7588 u28 28),Z2737,Z2737⟩⟩,⟨⟨Z463,Z4472,Z463,Z463⟩,⟨(R u26 Z1313 26),(R Z5722 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2092,(R Z7271 u64 64),Z2092,Z2092⟩,⟨Z2884,(R Z7722 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4789,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1507,(R (R Z5848 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3319,Z7843,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z5045 u62 62) u126 126),Z1038,Z1038⟩,⟨(R Z1779 u102 102),Z6786,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2554 113),Z7456,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,Z3984,Z302,Z302⟩,⟨(R u87 Z1197 87),(R (R Z5401 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1967 u6 6),Z7098,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2810 u23 23),Z7623,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),Z4576,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1384 u28 28),Z5754,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2174,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2174,Z2174⟩,⟨Z2949,(R Z7759 u28 28),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4847 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1559 78),(R (R Z6246 u16 16) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2322 109),(R (R Z7371 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3390⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨Z1099,(R (R Z5220 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1838,Z6813,Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z7483,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4082,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1225 u23 23),Z5494,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R Z2044 u111 111),(R (R Z7181 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 (R u87 Z2833 87) 127),Z7654,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4644 u62 62) u102 102) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1411,(R (R Z5781 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2214 43),(R (R Z7323 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),Z7784,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4876 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z6306,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7388 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,Z4945,Z999,Z999⟩,⟨Z1653,Z6674,Z1653,Z1653⟩,⟨(R u113 Z2510 113),(R Z7413 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z183,Z3800,Z183,Z183⟩,⟨Z1136,(R (R Z5305 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1874,Z6856,Z1874,Z1874⟩,⟨(R u49 Z2682 49),Z7552,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z395 70),Z4274,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1253,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1253,Z1253⟩,⟨Z2065,Z7234,Z2065,Z2065⟩,⟨Z2871,(R Z7684 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4769,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1477,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 Z3250 127),(R Z7817 u64 64),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,(R Z5021 u102 102),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6772 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z7435,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1185 87),(R (R Z5380 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1890,(R (R Z7059 u16 16) u80 80),Z1890,Z1890⟩,⟨(R Z2759 u62 62),Z7599,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4496,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1317 26),Z5732,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2096 u102 102),(R (R Z7294 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2889,(R Z7734 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R Z748 u16 16),Z4793,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1515,(R (R Z5858 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2299 45),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R Z7850 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),(R (R (R Z5054 u62 62) u124 124) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1784,(R Z6792 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z7460 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z4008,Z315,Z315⟩,⟨Z1201,Z5408,Z1201,Z1201⟩,⟨Z2008,Z7141,Z2008,Z2008⟩,⟨(R u127 Z2815 127),(R Z7629 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z548 107),Z4596,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1389,(R (R Z5759 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2178,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2178,Z2178⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7765 u28 28) u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4859,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1575,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R (R Z7375 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3395⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,⟨Z1106,(R Z5265 u124 124),Z1106,Z1106⟩,⟨Z1847,Z6820,Z1847,Z1847⟩,⟨Z2645,(R Z7488 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z348,(R (R Z4113 u62 62) u126 126),Z348,Z348⟩,⟨(R u87 Z1230 87),(R Z5503 u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2049,(R (R Z7185 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2844,Z7658,Z2844,Z2844⟩⟩,⟨⟨Z606,(R (R Z4686 u62 62) u126 126),Z606,Z606⟩,⟨Z1447,(R Z5791 u102 102),Z1447,Z1447⟩,⟨(R u43 Z2223 43),(R (R Z7327 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3076 u28 28),(R Z7790 u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z962 u23 23),Z4884,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u127 Z1611 127),Z6470,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7392 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R (R Z4964 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1660,(R (R Z6732 u16 16) u80 80),Z1660,Z1660⟩,⟨(R u113 Z2514 113),Z7419,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z187,Z3818,Z187,Z187⟩,⟨(R u70 Z1141 70),(R (R Z5325 u62 62) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1878,(R Z6873 u64 64),Z1878,Z1878⟩,⟨(R u113 Z2712 113),(R Z7568 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4296,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,(R Z5695 u124 124),Z1293,Z1293⟩,⟨Z2069,Z7246,Z2069,Z2069⟩,⟨Z2876,(R (R Z7696 u28 28) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u109 Z660 109),(R Z4776 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1493,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1493,Z1493⟩,⟨(R u43 Z2248 43),(R (R Z7347 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7829 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3639,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1030,(R Z5029 u102 102),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6777 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7444 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z276 70),Z3863,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1189 87),Z5385,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z1905 45),(R (R Z7064 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2782 u126 126),(R Z7604 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4520,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1327 26),Z5739,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2100,(R (R Z7298 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2893,(R (R Z7740 u28 28) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4805 u102 102),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1519,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2306 45),(R (R Z7363 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1071 87),Z5199,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1807,Z6798,Z1807,Z1807⟩,⟨(R u49 Z2579 49),Z7469,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,(R Z4038 u124 124),Z331,Z331⟩,⟨Z1215,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1215,Z1215⟩,⟨Z2021,(R (R Z7173 u16 16) u80 80),Z2021,Z2021⟩,⟨(R u87 Z2820 87),(R Z7642 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4616 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1393,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1393,Z1393⟩,⟨Z2201,(R (R Z7315 u16 16) u80 80),Z2201,Z2201⟩,⟨Z2999,Z7774,Z2999,Z2999⟩⟩,⟨⟨Z921,Z4864,Z921,Z921⟩,⟨Z1599,(R (R Z6270 u16 16) u80 80),Z1599,Z1599⟩,⟨(R u45 Z2330 45),(R (R Z7379 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3433⟩⟩,⟨⟨⟨Z163,Z3758,Z163,Z163⟩,⟨(R Z1116 u6 6),Z5272,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1856,(R Z6828 u64 64),Z1856,Z1856⟩,⟨Z2651,Z7503,Z2651,Z2651⟩⟩,⟨⟨Z363,Z4206,Z363,Z363⟩,⟨(R u87 Z1234 87),Z5657,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2053,Z7190,Z2053,Z2053⟩,⟨Z2852,Z7664,Z2852,Z2852⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4702 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5798,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7795 u64 64),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z970,(R (R Z4892 u62 62) u126 126),Z970,Z970⟩,⟨(R u87 Z1615 87),Z6486,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2478,Z2478⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1017,(R (R Z5000 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1669,(R (R Z6764 u16 16) u80 80),Z1669,Z1669⟩,⟨(R u113 Z2518 113),(R Z7424 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3824,Z192,Z192⟩,⟨(R u87 Z1177 87),(R (R Z5371 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1882,(R Z6880 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R Z7577 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4360 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5705 u62 62) u124 124) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,(R (R Z7256 u28 28) u64 64),Z2082,Z2082⟩,⟨Z2880,Z7708,Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4781 u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1499,(R (R Z5841 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2252 43),(R (R Z7351 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u127 Z3300 127),Z7837,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,(R Z5039 u124 124),Z1034,Z1034⟩,⟨Z1755,Z6781,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3875,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1193 87),(R Z5393 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1955,Z7069,Z1955,Z1955⟩,⟨(R (R Z2786 u102 102) u126 126),Z7613,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4547 u62 62) u126 126),Z512,Z512⟩,⟨Z1371,(R (R Z5745 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7302 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7754 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4811 u62 62) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u26 Z1530 26),Z6227,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2314 109),(R (R Z7367 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,Z5204,Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R Z6805 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z7478 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4056,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1219,(R (R Z5471 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2029,(R (R Z7177 u16 16) u80 80),Z2029,Z2029⟩,⟨(R u127 Z2827 127),(R Z7647 u28 28),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4630 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1407,Z5775,Z1407,Z1407⟩,⟨Z2206,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2206,Z2206⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7779,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z932,Z4870,Z932,Z932⟩,⟨(R u87 Z1603 87),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7384 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3439⟩⟩,⟨⟨⟨Z173,Z3762,Z173,Z173⟩,⟨(R u70 Z1127 70),(R (R Z5283 u62 62) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1862,(R Z6844 u28 28),Z1862,Z1862⟩,⟨Z2667,(R Z7522 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R Z378 u16 16),Z4238,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1238,Z5663,Z1238,Z1238⟩,⟨Z2057,Z7197,Z2057,Z2057⟩,⟨(R Z2861 u64 64),Z7674,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4714 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1466,(R (R Z5805 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2233 107),(R (R Z7335 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),Z7803,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4899 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1625,Z6578,Z1625,Z1625⟩,⟨(R (R Z2485 u80 80) u111 111),Z7402,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,Z4932,Z993,Z993⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6618,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7410 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z178,Z3793,Z178,Z178⟩,⟨(R u70 Z1133 70),(R Z5295 u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1869,Z6852,Z1869,Z1869⟩,⟨(R Z2678 u124 124),Z7535,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z386,(R (R Z4248 u62 62) u126 126),Z386,Z386⟩,⟨Z1244,(R (R Z5670 u62 62) u126 126),Z1244,Z1244⟩,⟨Z2062,Z7223,Z2062,Z2062⟩,⟨Z2868,(R Z7681 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z638 45),Z4745,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1472,(R Z5818 u102 102),Z1472,Z1472⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7340 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 Z3244 127),Z7812,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5013 u102 102),Z1023,Z1023⟩,⟨(R Z1676 u80 80),(R (R (R Z6769 u16 16) u28 28) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2523 49),Z7432,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3831,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1182 87),Z5377,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1887,(R (R Z7056 u16 16) u80 80),Z1887,Z1887⟩,⟨Z2750,(R Z7593 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u26 Z473 26),Z4480,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1314 26),(R (R Z5723 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2093,(R Z7282 u64 64),Z2093,Z2093⟩,⟨Z2885,(R Z7729 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z724,Z4790,Z724,Z724⟩,⟨Z1510,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3321,(R Z7845 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1040,(R Z5048 u124 124),Z1040,Z1040⟩,⟨(R Z1780 u102 102),Z6788,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2555 113),Z7457,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z304,Z3986,Z304,Z304⟩,⟨(R u87 Z1198 87),Z5403,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1969 u6 6),Z7103,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7626 u64 64),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4582 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1385 u28 28),Z5755,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2175,(R (R Z7307 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u26 Z2962 26),(R Z7761 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4850,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z6250 u16 16) u80 80),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2323 109),(R (R Z7372 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3392⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1100,Z5247,Z1100,Z1100⟩,⟨Z1840,Z6814,Z1840,Z1840⟩,⟨Z2626,Z7484,Z2626,Z2626⟩⟩,⟨⟨Z344,(R Z4092 u102 102),Z344,Z344⟩,⟨(R Z1226 u23 23),Z5495,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R Z2046 u111 111),(R (R Z7182 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2840,Z7655,Z2840,Z2840⟩⟩,⟨⟨Z594,(R (R Z4668 u62 62) u126 126),Z594,Z594⟩,⟨Z1412,(R (R Z5784 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2216 43),(R (R Z7324 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3073 u64 64),(R Z7786 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4878 u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u127 Z1608 127),Z6314,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2435,(R (R Z7389 u16 16) u80 80),Z2435,Z2435⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1655,Z6678,Z1655,Z1655⟩,⟨(R u113 Z2511 113),Z7414,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3810,Z184,Z184⟩,⟨(R u70 Z1137 70),(R Z5307 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1875,Z6857,Z1875,Z1875⟩,⟨(R u49 Z2688 49),(R Z7556 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z398,Z4280,Z398,Z398⟩,⟨Z1254,Z5688,Z1254,Z1254⟩,⟨Z2066,Z7236,Z2066,Z2066⟩,⟨Z2873,(R Z7686 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4772,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1481,(R Z5828 u102 102),Z1481,Z1481⟩,⟨(R u43 Z2245 43),(R (R Z7344 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7822 u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,Z5023,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6773 u16 16) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),Z7440,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1186 87),(R Z5382 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z1892 45),(R (R Z7060 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,Z7600,Z2764,Z2764⟩⟩,⟨⟨Z489,(R Z4504 u124 124),Z489,Z489⟩,⟨(R u26 Z1324 26),(R Z5735 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2097 u102 102),(R (R Z7295 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2890,(R Z7736 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R Z749 u16 16),Z4794,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1516,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2300 45),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,(R Z7851 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1065 u23 23),Z5196,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z1789 43),Z6793,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,Z7463,Z2574,Z2574⟩⟩,⟨⟨(R Z323 u23 23),Z4032,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R Z5409 u124 124),Z1212,Z1212⟩,⟨Z2017,(R Z7144 u64 64),Z2017,Z2017⟩,⟨Z2816,Z7634,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z551 107),Z4608,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1390,(R Z5761 u102 102),Z1390,Z1390⟩,⟨Z2179,(R (R Z7311 u16 16) u80 80),Z2179,Z2179⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7768 u28 28) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z883,Z4861,Z883,Z883⟩,⟨Z1578,(R (R Z6258 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3399⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z1108,(R (R Z5266 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1849,Z6822,Z1849,Z1849⟩,⟨Z2646,Z7492,Z2646,Z2646⟩⟩,⟨⟨Z353,(R (R Z4114 u62 62) u126 126),Z353,Z353⟩,⟨(R u87 Z1231 87),(R (R Z5504 u62 62) u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2050,(R (R Z7186 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2846,(R Z7659 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z607,(R (R Z4688 u62 62) u126 126),Z607,Z607⟩,⟨Z1456,(R Z5792 u102 102),Z1456,Z1456⟩,⟨(R u43 Z2224 43),(R (R Z7328 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7791,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z4885,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1612 87),Z6474,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7393 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1014 u28 28),(R Z4994 u102 102),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1662,Z6739,Z1662,Z1662⟩,⟨(R u113 Z2515 113),Z7421,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3820,Z188,Z188⟩,⟨Z1143,(R (R Z5361 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1879,Z6874,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z7569,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4300,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,(R (R Z5696 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2072,(R Z7247 u64 64),Z2072,Z2072⟩,⟨Z2877,Z7701,Z2877,Z2877⟩⟩,⟨⟨(R u109 Z663 109),Z4777,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1494,(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),Z1494,Z1494⟩,⟨(R u43 Z2249 43),(R (R Z7348 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7833,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R Z5031 u102 102),Z1031,Z1031⟩,⟨Z1731,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z7448 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3864,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1190 87),(R (R Z5388 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1930 109),(R (R Z7065 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u102 102),Z7608,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z500,(R Z4542 u124 124),Z500,Z500⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5740 u124 124),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R Z2101 u102 102),(R (R Z7299 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u113 Z2921 113),(R Z7744 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4807,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u26 Z1520 26),(R (R Z6170 u16 16) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2308 45),(R (R Z7364 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1072 87),(R Z5200 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1815 107),Z6801,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z7473 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4040 u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1216,Z5448,Z1216,Z1216⟩,⟨Z2023,(R (R Z7174 u16 16) u80 80),Z2023,Z2023⟩,⟨(R u127 Z2821 127),(R Z7643 u28 28),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4624 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1394,Z5769,Z1394,Z1394⟩,⟨Z2202,(R (R Z7316 u16 16) u80 80),Z2202,Z2202⟩,⟨(R u43 Z3002 43),(R Z7775 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z922,(R (R Z4866 u62 62) u126 126),Z922,Z922⟩,⟨(R u87 Z1600 87),(R (R Z6274 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),(R (R Z7381 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3434⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨(R Z1121 u6 6),(R (R Z5275 u62 62) u126 126),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1858,Z6837,Z1858,Z1858⟩,⟨Z2660,Z7506,Z2660,Z2660⟩⟩,⟨⟨Z372,Z4208,Z372,Z372⟩,⟨(R u87 Z1235 87),Z5658,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2054,Z7191,Z2054,Z2054⟩,⟨Z2853,Z7667,Z2853,Z2853⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4704 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5800 u62 62) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z7332 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7796 u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z971,Z4894,Z971,Z971⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z6490 u64 64),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R Z2482 u111 111),Z7398,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5006,Z1018,Z1018⟩,⟨(R Z1672 u80 80),(R (R Z6765 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2519 113),Z7425,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3825,Z193,Z193⟩,⟨(R u87 Z1178 87),Z5373,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1883,(R (R Z7037 u16 16) u80 80),Z1883,Z1883⟩,⟨(R u113 Z2720 113),Z7579,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,(R (R Z4362 u62 62) u126 126),Z455,Z455⟩,⟨(R Z1305 u90 90),(R (R Z5715 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2083,Z7260,Z2083,Z2083⟩,⟨Z2881,Z7710,Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4782 u62 62) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1501,Z5843,Z1501,Z1501⟩,⟨(R u107 Z2269 107),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3310,(R Z7839 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,(R (R Z5040 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1771,(R Z6783 u28 28),Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z7453,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3881,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1194 87),(R (R (R Z5395 u62 62) u102 102) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1964,Z7073,Z1964,Z1964⟩,⟨Z2787,Z7618,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4548 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1381 u28 28),(R Z5747 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7303 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7755 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4838,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1547,(R (R Z6234 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u109 Z2315 109),(R (R Z7368 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R Z5205 u124 124),Z1095,Z1095⟩,⟨(R u107 Z1828 107),Z6809,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z7479,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4074,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1220,(R (R Z5479 u62 62) u126 126),Z1220,Z1220⟩,⟨Z2032,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2032,Z2032⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7648 u28 28),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4632 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1408,(R (R Z5777 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2211 43),(R (R Z7320 u16 16) u80 80),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3041 107),(R Z7781 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z933 u90 90),Z4871,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1604,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7385 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3460⟩⟩,⟨⟨⟨Z174,Z3763,Z174,Z174⟩,⟨Z1128,(R Z5285 u102 102),Z1128,Z1128⟩,⟨Z1863,(R (R Z6847 u28 28) u64 64),Z1863,Z1863⟩,⟨Z2673,(R Z7526 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4240,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1239,(R Z5664 u102 102),Z1239,Z1239⟩,⟨Z2058,Z7198,Z2058,Z2058⟩,⟨(R Z2864 u64 64),Z7675,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4716 u62 62) u126 126),Z618,Z618⟩,⟨Z1467,Z5807,Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R (R Z7336 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 Z3238 127),(R Z7807 u64 64),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨Z986,(R (R (R Z4901 u62 62) u124 124) u126 126),Z986,Z986⟩,⟨Z1627,Z6594,Z1627,Z1627⟩,⟨(R (R Z2486 u80 80) u111 111),Z7403,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R (R Z4935 u62 62) u126 126),Z995,Z995⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6658,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z7411,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z181,Z3794,Z181,Z181⟩,⟨Z1134,(R (R Z5296 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1870,Z6853,Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R Z7538 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u70 Z391 70),Z4268,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1246,(R Z5677 u124 124),Z1246,Z1246⟩,⟨Z2063,(R Z7226 u64 64),Z2063,Z2063⟩,⟨Z2869,Z7682,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4749 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1473,(R Z5819 u102 102),Z1473,Z1473⟩,⟨Z2242,(R (R Z7341 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u127 Z3246 127),(R Z7814 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,(R Z5018 u124 124),Z1024,Z1024⟩,⟨(R Z1677 u80 80),(R (R Z6770 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2524 49),(R Z7433 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3854,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1183 87),Z5378,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1888,(R (R Z7057 u16 16) u80 80),Z1888,Z1888⟩,⟨(R Z2756 u62 62),(R (R Z7596 u28 28) u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4484 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1315 26),(R (R Z5729 u102 102) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2094,(R Z7292 u64 64),Z2094,Z2094⟩,⟨Z2886,(R Z7732 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R Z746 u16 16),(R Z4791 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1513,Z5853,Z1513,Z1513⟩,⟨(R u107 Z2277 107),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3322,(R Z7847 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨Z1041,(R (R Z5049 u62 62) u126 126),Z1041,Z1041⟩,⟨Z1781,Z6789,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z7458,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z4004,Z305,Z305⟩,⟨(R u87 Z1199 87),Z5404,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1996,Z7109,Z1996,Z1996⟩,⟨(R (R Z2812 u23 23) u63 63),Z7627,(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4584 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1387,Z5756,Z1387,Z1387⟩,⟨Z2176,(R (R Z7308 u16 16) u80 80),Z2176,Z2176⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7762 u28 28) u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4853,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R (R Z7373 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3393⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,⟨Z1102,Z5248,Z1102,Z1102⟩,⟨Z1841,(R Z6817 u64 64),Z1841,Z1841⟩,⟨Z2628,(R Z7485 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z4104,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1228 87),(R (R Z5497 u62 62) u126 126),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2047 u111 111),(R (R Z7183 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2841,Z7656,Z2841,Z2841⟩⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨Z1444,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1444,Z1444⟩,⟨(R u43 Z2219 43),(R (R Z7325 u16 16) u80 80),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7787,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4879 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1609 87),Z6342,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2456 u64 64),(R (R Z7390 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z4949 u124 124),Z1002,Z1002⟩,⟨Z1656,Z6690,Z1656,Z1656⟩,⟨(R u113 Z2512 113),Z7417,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3811,Z185,Z185⟩,⟨(R u70 Z1138 70),(R (R Z5308 u62 62) u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1876,Z6858,Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7558,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4282 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1255 26),(R (R Z5691 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2067,(R Z7238 u28 28),Z2067,Z2067⟩,⟨Z2874,(R Z7688 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z657 109),Z4773,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1489,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1489,Z1489⟩,⟨(R u43 Z2246 43),(R (R Z7345 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7823,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,(R Z5026 u124 124),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6774 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7442,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1187 87),Z5383,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z1898 45),(R (R Z7062 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2773,Z7601,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4506 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1325 26),(R (R Z5736 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2098 u102 102),(R (R Z7296 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2891,(R Z7737 u28 28),Z2891,Z2891⟩⟩,⟨⟨Z750,Z4795,Z750,Z750⟩,⟨Z1517,(R (R Z5864 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1068 u23 23),Z5197,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1801 43),Z6794,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2575,(R Z7467 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z328,Z4034,Z328,Z328⟩,⟨Z1213,(R (R Z5410 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2018,(R Z7166 u64 64),Z2018,Z2018⟩,⟨(R u127 Z2818 127),Z7639,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4612 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1391,(R Z5763 u102 102),Z1391,Z1391⟩,⟨Z2197,(R (R Z7312 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R Z2997 u90 90) u126 126),Z7771,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4862,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1584,(R (R Z6262 u16 16) u80 80),Z1584,Z1584⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7377 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3413⟩⟩,⟨⟨⟨Z160,Z3735,Z160,Z160⟩,⟨Z1110,(R Z5269 u102 102),Z1110,Z1110⟩,⟨Z1850,Z6823,Z1850,Z1850⟩,⟨Z2647,Z7496,Z2647,Z2647⟩⟩,⟨⟨Z359,(R (R Z4116 u62 62) u126 126),Z359,Z359⟩,⟨(R u87 Z1232 87),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2051,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2051,Z2051⟩,⟨Z2847,Z7662,Z2847,Z2847⟩⟩,⟨⟨Z611,Z4696,Z611,Z611⟩,⟨(R Z1460 u90 90),(R (R (R Z5794 u62 62) u102 102) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2225 43),(R (R Z7329 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7792,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4887 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z6478,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1015 u28 28),Z4998,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1664,(R (R Z6748 u16 16) u80 80),Z1664,Z1664⟩,⟨(R u113 Z2516 113),(R Z7422 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3821,Z189,Z189⟩,⟨(R u87 Z1175 87),Z5364,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1880,Z6875,Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z7574,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1301 u90 90),(R (R Z5700 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2080,(R Z7248 u28 28),Z2080,Z2080⟩,⟨Z2878,Z7703,Z2878,Z2878⟩⟩,⟨⟨(R u109 Z664 109),Z4779,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1497,Z5838,Z1497,Z1497⟩,⟨(R u43 Z2250 43),(R (R Z7349 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u127 Z3298 127),Z7834,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5033 u102 102) u124 124),Z1032,Z1032⟩,⟨Z1742,Z6779,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z7449 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3866,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1191 87),(R Z5390 u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z1931 109),(R (R Z7066 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7611 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4545 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z5741 u62 62) u126 126),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7300 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7746 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4809,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1521,Z6174,Z1521,Z1521⟩,⟨(R u45 Z2310 45),(R (R Z7365 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1082 87),Z5201,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1818 107),Z6802,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z7474,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4042 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1217,(R (R Z5452 u62 62) u126 126),Z1217,Z1217⟩,⟨Z2025,(R (R Z7175 u16 16) u80 80),Z2025,Z2025⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7644 u28 28),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨Z565,(R Z4626 u102 102),Z565,Z565⟩,⟨Z1395,(R Z5771 u124 124),Z1395,Z1395⟩,⟨Z2203,(R (R Z7317 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u43 Z3007 43),Z7776,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4868 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1601,(R (R Z6278 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3436⟩⟩,⟨⟨⟨Z165,Z3760,Z165,Z165⟩,⟨(R u70 Z1124 70),Z5281,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1859,(R Z6839 u28 28),Z1859,Z1859⟩,⟨Z2661,Z7507,Z2661,Z2661⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4214,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1236 87),(R Z5660 u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2055,(R Z7192 u28 28),Z2055,Z2055⟩,⟨Z2856,Z7668,Z2856,Z2856⟩⟩,⟨⟨Z615,(R Z4710 u124 124),Z615,Z615⟩,⟨(R Z1464 u124 124),Z5802,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2230 107),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7797,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4896 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u127 Z1617 127),Z6518,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7399,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1020,(R Z5009 u124 124),Z1020,Z1020⟩,⟨Z1673,(R (R Z6766 u16 16) u80 80),Z1673,Z1673⟩,⟨(R u113 Z2520 113),Z7428,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z194,Z3828,Z194,Z194⟩,⟨(R u87 Z1179 87),(R Z5374 u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1884,(R (R Z7053 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z7584,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,(R (R Z4364 u62 62) u126 126),Z459,Z459⟩,⟨Z1306,Z5719,Z1306,Z1306⟩,⟨Z2084,Z7263,Z2084,Z2084⟩,⟨Z2882,(R Z7711 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4787,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1503,(R (R Z5845 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7841 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1036,Z5042,Z1036,Z1036⟩,⟨Z1772,Z6784,Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z7454,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3976,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1195 87),Z5397,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1965 u6 6),Z7078,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2790,Z7619,Z2790,Z2790⟩⟩,⟨⟨(R u43 Z522 43),(R Z4558 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1382 u28 28),(R (R Z5748 u62 62) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7304 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7757 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4840,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u78 Z1548 78),(R (R Z6238 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2316 109),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R (R Z5206 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1833,Z6811,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z7480,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z4078,Z341,Z341⟩,⟨Z1221,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1221,Z1221⟩,⟨Z2038,(R (R Z7179 u16 16) u80 80),Z2038,Z2038⟩,⟨(R u127 Z2830 127),(R Z7650 u28 28),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4636 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1409,Z5779,Z1409,Z1409⟩,⟨(R u43 Z2212 43),(R (R Z7321 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7782,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z934 u90 90),Z4872,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u127 Z1605 127),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7386 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3462⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨(R u70 Z1129 70),(R (R (R Z5290 u62 62) u102 102) u126 126),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1864,Z6849,Z1864,Z1864⟩,⟨(R Z2675 u124 124),(R Z7527 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4245 u62 62) u126 126),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1240,Z5665,Z1240,Z1240⟩,⟨Z2059,Z7200,Z2059,Z2059⟩,⟨(R Z2865 u64 64),(R Z7677 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1468,(R (R Z5809 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2238 107),(R (R Z7337 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 Z3239 127),Z7808,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z989,Z4927,Z989,Z989⟩,⟨(R (R Z1647 u28 28) u64 64),Z6606,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2495 49),Z7405,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,Z4942,Z996,Z996⟩,⟨Z1652,(R Z6670 u64 64),Z1652,Z1652⟩,⟨(R u113 Z2509 113),Z7412,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z182,Z3799,Z182,Z182⟩,⟨(R u70 Z1135 70),(R (R Z5301 u62 62) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1873,(R Z6855 u64 64),Z1873,Z1873⟩,⟨(R Z2680 u124 124),Z7541,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u70 Z392 70),Z4270,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1247,(R (R Z5678 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2064,Z7227,Z2064,Z2064⟩,⟨Z2870,Z7683,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4768,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1475,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1475,Z1475⟩,⟨(R u43 Z2243 43),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 Z3248 127),(R Z7816 u64 64),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R Z5019 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1678,(R (R Z6771 u16 16) u80 80),Z1678,Z1678⟩,⟨(R u49 Z2525 49),(R Z7434 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3858,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1184 87),(R Z5379 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1889,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1889,Z1889⟩,⟨Z2757,Z7598,Z2757,Z2757⟩⟩,⟨⟨(R Z481 u14 14),Z4492,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1316 26),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2095,(R (R Z7293 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2888,(R Z7733 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z747 u16 16),Z4792,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1514,(R (R Z5855 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 Z2297 45),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R Z7848 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5052 u62 62) u126 126),Z1042,Z1042⟩,⟨(R Z1782 u102 102),Z6790,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2557 113),Z7459,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z4006,Z309,Z309⟩,⟨(R u87 Z1200 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2006,Z7139,Z2006,Z2006⟩,⟨(R (R Z2813 u23 23) u63 63),Z7628,(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4592 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1388,Z5757,Z1388,Z1388⟩,⟨Z2177,(R (R Z7309 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7764 u28 28),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4857 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R (R Z7374 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3394⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,⟨Z1104,(R (R Z5256 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1843,(R Z6819 u28 28),Z1843,Z1843⟩,⟨Z2639,(R Z7487 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u87 Z346 87),Z4108,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1229 87),(R (R Z5501 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2048 u111 111),(R (R Z7184 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2843,Z7657,Z2843,Z2843⟩⟩,⟨⟨Z605,(R Z4684 u124 124),Z605,Z605⟩,⟨Z1445,(R Z5789 u102 102),Z1445,Z1445⟩,⟨(R u43 Z2222 43),(R (R Z7326 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7788,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z960,(R (R (R Z4881 u62 62) u102 102) u126 126),Z960,Z960⟩,⟨Z1610,Z6458,Z1610,Z1610⟩,⟨(R Z2457 u16 16),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4950 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1658,Z6694,Z1658,Z1658⟩,⟨(R u113 Z2513 113),Z7418,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z186,Z3817,Z186,Z186⟩,⟨(R u70 Z1140 70),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1877,Z6869,Z1877,Z1877⟩,⟨(R u113 Z2708 113),Z7567,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4294,Z406,Z406⟩,⟨Z1292,Z5694,Z1292,Z1292⟩,⟨Z2068,Z7239,Z2068,Z2068⟩,⟨Z2875,(R Z7695 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u109 Z659 109),Z4775,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1490,(R (R Z5832 u102 102) u124 124),Z1490,Z1490⟩,⟨(R u43 Z2247 43),(R (R Z7346 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7826 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,(R (R Z5027 u62 62) u126 126),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6775 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7443 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3862,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1188 87),Z5384,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z1899 45),(R (R Z7063 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7602,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4508 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1326 26),Z5738,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2099 u102 102),(R (R (R Z7297 u16 16) u28 28) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2892,(R Z7739 u28 28),Z2892,Z2892⟩⟩,⟨⟨Z764,(R (R Z4797 u62 62) u126 126),Z764,Z764⟩,⟨Z1518,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2303 45),(R (R Z7362 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1070 87),Z5198,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1802 43),Z6797,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),Z7468,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4036,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1214,(R (R Z5413 u62 62) u126 126),Z1214,Z1214⟩,⟨Z2020,(R Z7169 u64 64),Z2020,Z2020⟩,⟨Z2819,Z7641,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4614 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1392,(R (R Z5765 u102 102) u124 124),Z1392,Z1392⟩,⟨Z2200,(R (R Z7314 u16 16) u80 80),Z2200,Z2200⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7772,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z906,Z4863,Z906,Z906⟩,⟨(R Z1593 u23 23),(R (R Z6269 u16 16) u80 80),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨Z2329,(R (R Z7378 u16 16) u80 80),Z2329,Z2329⟩,Z3432⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨Z1113,Z5270,Z1113,Z1113⟩,⟨Z1853,Z6824,Z1853,Z1853⟩,⟨Z2648,(R Z7502 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z360,Z4196,Z360,Z360⟩,⟨(R u87 Z1233 87),(R Z5655 u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2052,Z7189,Z2052,Z2052⟩,⟨Z2850,Z7663,Z2850,Z2850⟩⟩,⟨⟨(R Z612 u80 80),(R Z4700 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5797,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R (R Z7330 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,(R Z7793 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z969 87),Z4890,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u127 Z1614 127),Z6482,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2475,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2475,Z2475⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,(R Z4999 u124 124),Z1016,Z1016⟩,⟨Z1666,Z6755,Z1666,Z1666⟩,⟨(R u113 Z2517 113),Z7423,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,⟨(R u87 Z1176 87),Z5369,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1881,(R Z6877 u64 64),Z1881,Z1881⟩,⟨(R u113 Z2718 113),Z7576,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4308 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1302 u90 90),(R (R Z5703 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(R Z7255 u28 28),Z2081,Z2081⟩,⟨Z2879,(R Z7704 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4780,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1498,Z5839,Z1498,Z1498⟩,⟨(R u43 Z2251 43),(R (R Z7350 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u127 Z3299 127),(R Z7836 u64 64),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1033,(R (R (R Z5034 u62 62) u102 102) u126 126),Z1033,Z1033⟩,⟨Z1754,Z6780,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z7451 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3868,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u87 Z1192 87),(R Z5392 u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1939 u102 102),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7612,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4546 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1360,(R Z5744 u124 124),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7301 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4810 u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u26 Z1524 26),Z6218,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2312 45),(R (R Z7366 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1083 87),Z5203,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1819 107),Z6803,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z7475,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z335,(R (R Z4044 u62 62) u126 126),Z335,Z335⟩,⟨Z1218,(R (R Z5462 u62 62) u126 126),Z1218,Z1218⟩,⟨Z2026,(R (R Z7176 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u87 Z2823 87),(R Z7646 u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4628 u102 102),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1401,(R (R Z5772 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2204,(R (R Z7318 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u43 Z3009 43),Z7777,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z931 u90 90),Z4869,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u127 Z1602 127),(R (R Z6286 u16 16) u80 80),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2356 109),(R (R Z7383 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3437⟩⟩,⟨⟨⟨Z172,Z3761,Z172,Z172⟩,⟨Z1126,(R Z5282 u124 124),Z1126,Z1126⟩,⟨Z1861,(R Z6843 u28 28),Z1861,Z1861⟩,⟨Z2666,(R Z7511 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4236,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1237 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2056,Z7193,Z2056,Z2056⟩,⟨Z2859,Z7673,Z2859,Z2859⟩⟩,⟨⟨(R Z616 u80 80),(R Z4712 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5803,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2232 107),(R (R Z7334 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),Z7798,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4898 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z6562 u28 28),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7401 u28 28),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,(R (R Z5010 u62 62) u126 126),Z1021,Z1021⟩,⟨(R Z1674 u80 80),(R (R Z6767 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2521 113),Z7429,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),Z5375,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1885,(R (R Z7054 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2734,(R Z7587 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u26 Z462 26),Z4470,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1312 26),Z5721,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2085,(R Z7264 u64 64),Z2085,Z2085⟩,⟨Z2883,Z7718,Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4788,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1506,(R Z5847 u124 124),Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3317,(R Z7842 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,Z5043,Z1037,Z1037⟩,⟨(R Z1778 u102 102),Z6785,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2553 113),Z7455,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3982,Z300,Z300⟩,⟨(R u87 Z1196 87),Z5398,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1966 u6 6),(R Z7081 u64 64),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7622 u64 64),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u43 Z525 43),Z4574,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1383 u28 28),(R (R (R Z5750 u62 62) u124 124) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2155,(R (R Z7305 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2946,(R (R Z7758 u28 28) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4843,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1553 78),(R (R Z6242 u16 16) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2317 109),(R (R Z7370 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,Z5218,Z1097,Z1097⟩,⟨Z1837,Z6812,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7482 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4080,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1223 u23 23),(R (R Z5492 u62 62) u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2043 u111 111),(R (R Z7180 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 (R u87 Z2831 87) 127),(R (R Z7651 u28 28) u64 64),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4642 u62 62) u102 102) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1410,(R Z5780 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2213 43),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7783,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z936,(R (R Z4874 u62 62) u126 126),Z936,Z936⟩,⟨(R u87 Z1606 87),Z6302,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨Z176,Z3767,Z176,Z176⟩,⟨(R u70 Z1131 70),Z5292,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1866,Z6850,Z1866,Z1866⟩,⟨(R Z2676 u124 124),Z7532,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u70 Z382 70),(R (R Z4246 u62 62) u126 126),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1241,Z5666,Z1241,Z1241⟩,⟨Z2060,(R Z7201 u64 64),Z2060,Z2060⟩,⟨(R Z2866 u64 64),Z7678,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1470,(R (R Z5812 u62 62) u126 126),Z1470,Z1470⟩,⟨(R u107 Z2239 107),(R (R Z7338 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 Z3241 127),Z7809,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z990,Z4928,Z990,Z990⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6610,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z7406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32992 ok32992)
