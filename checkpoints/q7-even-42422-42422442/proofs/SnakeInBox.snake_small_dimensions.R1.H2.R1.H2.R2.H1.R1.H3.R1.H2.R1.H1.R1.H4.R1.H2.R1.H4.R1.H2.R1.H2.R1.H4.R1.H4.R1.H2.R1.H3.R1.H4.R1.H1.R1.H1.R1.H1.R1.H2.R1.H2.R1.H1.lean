import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 7674692312553558081592) (lf 57349)) (node (lf 31339370061833) (lf 139651063988336) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620231151800) (lf 139649654702126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 6936804508817045258248) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 3228009) (lf 8781713142954398154832) (lf 92919001325701)) (node (lf 129754989961380) (lf 8265042148516679974936) (lf 129754989961380) (lf 129754989961380)) (node (lf 44535388921925) (lf 13825065036) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574767) (lf 1062953972912341004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876933) (lf 954870333990141982) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669491) (lf 7822284265248361283614) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 1008908579166224442) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950943320) (lf 9002776810074652622884) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 999903581552459926) (lf 15033983072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685107373) (lf 927833889731887144) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956932425629850) (lf 116556286525524) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249059008) (lf 8781496949281563050026) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 8781713129760258621496) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 8264898033328603856920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1026937276696404162) (lf 95665565302830) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642313) (lf 78068546912268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 909820593553129611) (lf 3424633) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34637770711055) (lf 9371954879332323426328) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 15033368672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 765690005200125966) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 1008898686447255592) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023607) (lf 8265096195010743402526) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 927847083871420480) (lf 1777863) (lf 1777863)) (node (lf 1144052310303654074) (lf 9445579732637779984420) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1400995) (lf 900827140340645946) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 109962706092076) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827023) (lf 103360468844592) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 1044936275599491120) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 8707908141265799938108) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 105563317338136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874311) (lf 109963377180726) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1071946878649925644) (lf 1925227) (lf 1925227))) (node (node (lf 10671480967) (lf 3408255) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664260750) (lf 774706005379743774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 100063611813942) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926083956785) (lf 8781496933888400261134) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 119309428007049) (lf 13087653934) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897448) (lf 102265856147496) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120967257) (lf 927851482454802504) (lf 8120967257) (lf 8120967257)) (node (lf 141304358985919) (lf 1062940778772693030) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88858040197222780681601030) (lf 109964249628744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117023) (lf 8264979109117012951084) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 1153029265336983620) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 1071961172301299760) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3359067) (lf 8781713133058793504830) (lf 1122313)) (node (lf 33538393350157) (lf 7600896311467144855576) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595131529) (lf 139650460008506) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 127550328537100) (lf 7315742797) (lf 7315742797))) (node (node (lf 1704072) (lf 1008895936929988632) (lf 1704072) (lf 1704072)) (node (lf 1466419) (lf 10604118046) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 864793391090106426) (lf 679955) (lf 679955)) (node (lf 134706416615636) (lf 9445579723841686962196) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 13087719478) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 7822257249148155150376) (lf 138001394393259) (lf 138001394393259)) (node (lf 680011) (lf 123152819290188) (lf 680011) (lf 680011)) (node (lf 70927023808609) (lf 8707745999584586399782) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 26940786663461) (lf 139651063988300) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592317) (lf 9371900847131911159852) (lf 4362592317) (lf 4362592317)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1099008059235991600) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 9445579743632896262200) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 86871619387416) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 819750797746552878) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 9002839845076273135624) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 3342701) (lf 9445831958406169002064) (lf 110512261243017)) (node (lf 26941189349391) (lf 1008889885857775640) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710733) (lf 983116) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485231) (lf 1062963868517138444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954846693886673028) (lf 107212987891742) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 900806791993557022) (lf 101717107859607) (lf 101717107859607)) (node (lf 729171) (lf 1144016568390189114) (lf 729171) (lf 729171)) (node (lf 113643749955258445145505848) (lf 1044925280483147812) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 4362330137) (lf 1597560) (lf 4362330137) (lf 4362330137)) (node (lf 35738356244535) (lf 954855488033030184) (lf 35738356244535) (lf 35738356244535)) (node (lf 794717) (lf 1144037459111051360) (lf 794717) (lf 794717)) (node (lf 17248813248) (lf 9445588743135569625130) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 9445804923614265196600) (lf 2483101701)) (node (lf 1400875) (lf 7379472332187444281368) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 927837188266770478) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 81367081844748) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1207006484530044932) (lf 3539321) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 96218744414351) (lf 6420223629252828135454) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 17046683768) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913457) (lf 828740400520232974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910025) (lf 92369916461096) (lf 1677910025) (lf 1677910025)) (node (lf 35737953443865) (lf 1008893185466564638) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023647) (lf 954868682172563520) (lf 2023647) (lf 2023647)) (node (lf 14020102023849557327932) (lf 8707908128071660404772) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 123156845821996) (lf 69823216672815) (lf 69823216672815)) (node (lf 106390194929471084095537232) (lf 127557509644336) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195149) (lf 1153022668266995760) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 8781713131959281877052) (lf 2617319431)) (node (lf 33538393350187) (lf 116558433779736) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259970569) (lf 123157516910646) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255266859) (lf 846767993437601804) (lf 8255266859) (lf 8255266859))) (node (node (lf 13892837519) (lf 878288798956634136) (lf 13892837519) (lf 13892837519)) (node (lf 35737416622121) (lf 7822203200455068467230) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 8265096208204882935862) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 9003056021156922195982) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972878684850667656) (lf 900827139535339566) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532782744) (lf 113260972589096) (lf 105565532782744) (lf 105565532782744)) (node (lf 8120901657) (lf 954873080219074632) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824383) (lf 6936804525309719674918) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 100617059377319) (lf 1008916280780783688) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911243935) (lf 900814488574951468) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925351) (lf 1099008059235991635) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1044942872669356080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 9445831948510564352062) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 837753101628162072) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 116561118134336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 140746078683148) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 1144003925751349272) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 7822239229252087496734) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 7822320309438543102010) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 9445795896623801139220) (lf 8523817079) (lf 8523817079))) (node (node (lf 14765211796) (lf 13087801408) (lf 14765211796) (lf 14765211796)) (node (lf 7010609527555859234970) (lf 864783494948585512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827037) (lf 139646433361996) (lf 1827037) (lf 1827037)) (node (lf 8658034801) (lf 828755793683021866) (lf 8658034801) (lf 8658034801))) (node (node (lf 31339370061863) (lf 113262784872526) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362575921) (lf 1144008871808729132) (lf 4362575921) (lf 4362575921)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 1153055653616320560) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 8707746009480191049784) (lf 1597573)) (node (lf 128105521160359) (lf 711652309108768792) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663171) (lf 837765196256067630) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 9002857859474782650376) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3408241) (lf 9003083092232709718120) (lf 2885787659)) (node (lf 61026184060967) (lf 927825093638864920) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132458639373) (lf 13825343566) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144045712696983758) (lf 1153051255569743884) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 11275624488) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 900806794946347038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680007) (lf 8265042170506912530496) (lf 680007) (lf 680007)) (node (lf 1007723) (lf 1153011673150652452) (lf 1007723) (lf 1007723))) (node (node (lf 158336117096472) (lf 900827140072210486) (lf 158336117096472) (lf 158336117096472)) (node (lf 35738356211759) (lf 92367030714408) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 14160363532) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 9003074050948594499626) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 9445588753031174275132) (lf 4630618117)) (node (lf 102816082665643) (lf 774702706844860440) (lf 102816082665643) (lf 102816082665643)) (node (lf 4899528711) (lf 1008901981559586862) (lf 4899528711) (lf 4899528711)) (node (lf 128108608430249) (lf 747687700647411724) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971407) (lf 8264898036627138740254) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 837769594302578742) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695761) (lf 1062927584633159694) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972893705) (lf 13087637548) (lf 5972893705) (lf 5972893705)) (node (lf 11511056563710617518104) (lf 1144001175227334686) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023575) (lf 105561170247744) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 9445804912619148918820) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 107215269232704) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405487) (lf 6863008545114027376684) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942040) (lf 1062950674377629752) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162383) (lf 1044938474622779440) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 9445831947411052724284) (lf 11208302727)) (node (lf 24741897609229) (lf 139648178307096) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 105565599039546) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 828755793682972684) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 10939990040) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695672361) (lf 100066161770526) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 9371954895824997842998) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 7010528441314304147476) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 33539064487979) (lf 11275272232) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 9371954905720602493000) (lf 15101272265) (lf 15101272265)) (node (lf 9445881518900173848766) (lf 9445561719338782097446) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 100617059360903) (lf 1144024267454660680) (lf 100617059360903) (lf 100617059360903)) (node (lf 140200551833775) (lf 94565516804140) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990891) (lf 846751500762972168) (lf 1990891) (lf 1990891)) (node (lf 3211553) (lf 1062963868517138480) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11342520455) (lf 3473761) (lf 9003056050843736145988) (lf 11342520455)) (node (lf 103915460059301) (lf 7600923333064909127704) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 139650862661696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833233580) (lf 1062950674377408524) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46730922074131) (lf 10940039198) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 837756397210255390) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9371846811632964010042) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 8560036937906308562980) (lf 17114783987) (lf 17114783987))) (node (node (lf 14765490324) (lf 13423370312) (lf 14765490324) (lf 14765490324)) (node (lf 9224218816401005428890) (lf 7822320299542938452008) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810587) (lf 9371900865823608832078) (lf 1810587) (lf 1810587)) (node (lf 8657969217) (lf 1098971775351783466) (lf 8657969217) (lf 8657969217))) (node (node (lf 57728185999399) (lf 1144030866671910996) (lf 57728185999399) (lf 57728185999399)) (node (lf 8657575985) (lf 105564793733166) (lf 8657575985) (lf 8657575985)) (node (lf 16443580645) (lf 828737101985349640) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 8707718984583891894322) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 8707908139066776682552) (lf 1204363)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 7600959373956556062766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 9445669789237164769288) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3506545) (lf 9445804952201567518828) (lf 11476787339)) (node (lf 34637770743847) (lf 954846691940007960) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 14227996756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712428351662) (lf 8707601871202370748430) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282175639) (lf 900812289283219496) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 86869472280606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 1008911876090331200) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 9002839860469435924516) (lf 17114816747) (lf 17114816747))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 783720901215895596) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 1062965521542905892) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 846777889042399280) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 8560226102284798001212) (lf 11074084997)) (node (lf 102816082649227) (lf 7379481339386699038744) (lf 102816082649227) (lf 102816082649227)) (node (lf 8486430125394151096454) (lf 1144009971320356910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 846766893925957644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961593105864873598982) (lf 3506557) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458745999) (lf 94568603549726) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 8265042165009354391606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722499121) (lf 8560117990604973473806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715094462613) (lf 94568939716652) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719529) (lf 8264925063722461151272) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385289) (lf 109958679593032) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711701987074490430) (lf 9445498668943998795814) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1026913085091496068) (lf 107215269527616) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691372703) (lf 819749698234925100) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 1153024867290570812) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 1153024867290284080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 8707908142365311565886) (lf 13355835527)) (node (lf 59926403964941) (lf 9371765728147973521432) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614601) (lf 116560715481146) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 1153014971685486604) (lf 16040943787) (lf 16040943787))) (node (node (lf 1163400) (lf 900809545872900120) (lf 1163400) (lf 1163400)) (node (lf 91882494649641645491191848) (lf 10603823134) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15101206729) (lf 864793388137316410) (lf 15101206729) (lf 15101206729)) (node (lf 134706416615636) (lf 1098959680723877908) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671579283) (lf 107214061633582) (lf 10671579283) (lf 10671579283)) (node (lf 94905178115550791936065562) (lf 8264961092519480180776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778333) (lf 113257751363660) (lf 778333) (lf 778333)) (node (lf 8658083953) (lf 8781496947082539794470) (lf 8658083953) (lf 8658083953))) (node (node (lf 8486285992611741450374) (lf 116561319460940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588751548590) (lf 927836089292013612) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1990819) (lf 8707529810309797806088) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 1071984262045827120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 9445831951809099235396) (lf 110512261111943)) (node (lf 1062952877763674276) (lf 9371810764144247308312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 99740291179273090748661770) (lf 123158724870216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1062952873400696844) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678253408260) (lf 900827138461597726) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638307680295) (lf 837756399626174494) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974708232082422267924) (lf 954865383100809274) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1144050111280365750) (lf 6789167521225479897124) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 4228112399) (lf 13826023502) (lf 4228112399) (lf 4228112399)) (node (lf 4094124077) (lf 1008898681950797864) (lf 4094124077) (lf 4094124077)) (node (lf 1728667) (lf 113257751642190) (lf 1728667) (lf 1728667)) (node (lf 70926620958785) (lf 8560118005998136262698) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 57727649128485) (lf 1144037461594194016) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744825) (lf 116559910174766) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 936823494652854280) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 9445804920315730313266) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 8560136028093227171896) (lf 90117)) (node (lf 57728186064937) (lf 139648916504696) (lf 57728186064937) (lf 57728186064937)) (node (lf 140750441922748) (lf 6863008546213539004462) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 7010591485112017682440) (lf 1892455) (lf 1892455))) (node (node (lf 11342651529) (lf 3309929) (lf 9003074071839315427408) (lf 11342651529)) (node (lf 1433647) (lf 900803495874592792) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 14227767372) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856700463) (lf 1098982770468175884) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295441557) (lf 1008913529518686238) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091751) (lf 8265006123018195828766) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 9371954898024021098554) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955258445950943288) (lf 828752495148138532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999903581552459918) (lf 1335408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 9371873823335123632168) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1144030862041284692) (lf 1810525) (lf 1810525)) (node (lf 141304291655872) (lf 9445579735936314867754) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1089541) (lf 3547567) (lf 9003074058645175894072) (lf 1089541)) (node (lf 8560118005452542083208) (lf 756688308335345688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 954873085387358340) (lf 1144009971320061998) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642281) (lf 846754799297871884) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1206988890263601156) (lf 3449251) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61027123585063) (lf 83570937692184) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 139653010145376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946225) (lf 6936741461720796839950) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159239) (lf 1008913530189774888) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 954849989938020382) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 927847084408291392) (lf 2023641) (lf 2023641)) (node (lf 8658002029) (lf 8707718976887310499876) (lf 8658002029) (lf 8658002029))) (node (node (lf 1466531) (lf 107214866579514) (lf 1466531) (lf 1466531)) (node (lf 69823216705583) (lf 11543347244) (lf 69823216705583) (lf 69823216705583)) (node (lf 2089183) (lf 122608163455024) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 1062950674377408560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882795696851320965) (lf 3408207) (lf 8781695117560772362300) (lf 882795696851320965)) (node (lf 8633913991695749628042) (lf 109961363914776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259986953) (lf 12214435894) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1098968476816801804) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 95668115193886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434573) (lf 1144014369366573110) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225898279995991999184976) (lf 9445579720543152078862) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 828746454143238280) (lf 819750800632234030) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532897432) (lf 105564391079976) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288921) (lf 9371873840927309676616) (lf 6510288921) (lf 6510288921)) (node (lf 141304358953199) (lf 1098969576328527910) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120685952419553314) (lf 927851485340483656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911309487) (lf 837764096207568940) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990885) (lf 1062977062656868435) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 1098982770468175920) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 9003074061943710777406) (lf 40134926082057)) (node (lf 59927477755949) (lf 7822257240352062128152) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668971721) (lf 109964048269376) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584194637) (lf 129749620228108) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 3422724115) (lf 3422724115)) (node (lf 63225878470707) (lf 10604183582) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745107) (lf 9371810782835944980538) (lf 1745107) (lf 1745107)) (node (lf 16443539668) (lf 9002866873271107174420) (lf 16443539668) (lf 16443539668))) (node (node (lf 12684845205) (lf 12483584058) (lf 12684845205) (lf 12684845205)) (node (lf 105015911211163) (lf 8264979106917989695528) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 123153356161100) (lf 1007691) (lf 1007691)) (node (lf 70927023808577) (lf 9003056034351061729318) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 31338833174565) (lf 954876383787122766) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592313) (lf 1008900882584829996) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 1153051255569743920) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 8707718987882426777656) (lf 1106053)) (node (lf 92919941079177) (lf 6862900447727854010392) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 9371765740242601426990) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 8560136001704948105224) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 8781713156148537688168) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 83570937397272) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162629) (lf 17046683724) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452495) (lf 1062977062656868364) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7600959365160463040542) (lf 135802102669479) (lf 135802102669479)) (node (lf 778329) (lf 900825483691229248) (lf 778329) (lf 778329)) (node (lf 113643749955257345633878072) (lf 1062939679261065252) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6509813785) (lf 17046986878) (lf 6509813785) (lf 6509813785)) (node (lf 35738356244527) (lf 9371900844932887904296) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 1144037459111116896) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8707800044979138199594) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 9445831945212029468728) (lf 4630585349)) (node (lf 32438747504683) (lf 774702703892070424) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 954858786031042606) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 855765297221763084) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 92369580261406) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858267791) (lf 7822257256844736544822) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926084202545) (lf 846754799298150414) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1677893641) (lf 1144021519011135528) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023593) (lf 1008893186003435550) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826967) (lf 1008911877164236864) (lf 1826967) (lf 1826967)) (node (lf 14020102023849020457020) (lf 9003056033251550101540) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 10773348921001831055364) (lf 107214866874426) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672799) (lf 11543642156) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345441489) (lf 129756532932656) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244301) (lf 855787287454646320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 9003074060844199149628) (lf 2617368583)) (node (lf 26941055131661) (lf 123155503644696) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 12214730806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 1062940778772611084) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 774708756306296856) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688745) (lf 8264925058224903012382) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395977) (lf 954863184077553718) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 9003074035555431710734) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850651272) (lf 107214061273134) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 9371900862525073948744) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099734106334) (lf 7010591501604692099110) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196615) (lf 109964249923656) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200551866543) (lf 900814490990870572) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990887) (lf 1099008059235991647) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1062957271447273520) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152083657170950) (lf 3375457) (lf 8707800059272789360708) (lf 9740205152083657170950)) (node (lf 59926403915789) (lf 9371783742546483036184) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 123158187999296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016382146554406048989228) (lf 1071954575231434764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 1144021517937393688) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 9371765731446508404766) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 8265042167208377647162) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 747687701318516772) (lf 8121147495) (lf 8121147495))) (node (node (lf 120958896783508) (lf 13422362659) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150620029098) (lf 864783495485456424) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810643) (lf 139646433427532) (lf 1810643) (lf 1810643)) (node (lf 8658034785) (lf 846770192460939306) (lf 8658034785) (lf 8658034785))) (node (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657575997) (lf 1144008871808794668) (lf 8657575997) (lf 8657575997)) (node (lf 7852564517) (lf 6936741458422261956616) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 8707691962986127622194) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 9002893914660080746552) (lf 1138823)) (node (lf 128104447402121) (lf 7822131139562495524888) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 8265006131814288850990) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9445579717244617195528) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3441009) (lf 9445804950002544263272) (lf 2885804043)) (node (lf 34637904994319) (lf 927825094175735832) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551661581) (lf 13825409102) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 1153055653616320524) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893331) (lf 13087604776) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 9371846796239801221150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974931) (lf 900825486107148352) (lf 974931) (lf 974931)) (node (lf 1007675) (lf 7010591500505180471332) (lf 1007675) (lf 1007675))) (node (node (lf 158336117375006) (lf 107214598144054) (lf 158336117375006) (lf 158336117375006)) (node (lf 69823350956087) (lf 1144006672785473576) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 129756532932620) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 9445795908718429044778) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 8707746011679214305340) (lf 2483200005)) (node (lf 96218878664843) (lf 9371720692151699734552) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893181639) (lf 1008901982096457774) (lf 13893181639) (lf 13893181639)) (node (lf 128108474212521) (lf 765702099425329164) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448981879698046982) (lf 3416479) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015105872015) (lf 756691606333358110) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 8265006136212335362102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 1071934784022118414) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5973155865) (lf 837764099630121004) (lf 5973155865) (lf 5973155865)) (node (lf 11511308769138242404392) (lf 1144001175227400222) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9076798002143725928598) (lf 1144019866925006912) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457138711704186634747998) (lf 6936741474914936373286) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 774711505958748292) (lf 954870336271843392) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691405471) (lf 7379517379178834346028) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 1098994319904112696) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293455) (lf 1062952873400696880) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 8707746012778725933118) (lf 13355786375)) (node (lf 59926403964965) (lf 7379517368183718068248) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 109963645616186) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 846770192460890124) (lf 15906726059) (lf 15906726059))) (node (node (lf 113811198828687) (lf 13087473688) (lf 113811198828687) (lf 113811198828687)) (node (lf 62126769446957) (lf 102265185058846) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 100063612108854) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 855765297221992468) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269907) (lf 1008913530592428078) (lf 1269907) (lf 1269907)) (node (lf 34638576115755) (lf 139649252048936) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 109959216758856) (lf 15101272217) (lf 15101272217)) (node (lf 9408965512754617893054) (lf 7010609516003201613862) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338427527) (lf 1144024269602144328) (lf 127005338427527) (lf 127005338427527)) (node (lf 140200551833759) (lf 94566053675052) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 855758700151930888) (lf 1925315) (lf 1925315)) (node (lf 3244321) (lf 1071971067906097200) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13490004103) (lf 3490145) (lf 8781713136357328388164) (lf 13490004103)) (node (lf 130303739125925) (lf 8265006119719660945432) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 13422395464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906717868) (lf 1071957873766367244) (lf 15906717868) (lf 15906717868))) (node (node (lf 46730922074117) (lf 13087522846) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638441930803) (lf 7600896314765679738910) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 102262098198586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 8707610890496253411364) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 1335372) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 8265042157312772997160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827019) (lf 1008919573745631310) (lf 1827019) (lf 1827019)) (node (lf 8657838145) (lf 8707664936990316838954) (lf 8657838145) (lf 8657838145))) (node (node (lf 57727112241161) (lf 123156241973344) (lf 57727112241161) (lf 57727112241161)) (node (lf 96718788228421268288241712) (lf 109962840309806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 846751500763267080) (lf 15638241477) (lf 15638241477)) (node (lf 3506477) (lf 9445588747533616136242) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 8781695115361749106744) (lf 1335435)) (node (lf 128105521160329) (lf 6715371531134182948888) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377215173) (lf 900815590502498350) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 8707908112678497615880) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624270987) (lf 3252619) (lf 9445831973799331790956) (lf 13624270987)) (node (lf 25841409253391) (lf 9371900836136794882072) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 14228062292) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 747675606690611214) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 1144001175227039774) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 105560633081920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 7010609514903689986084) (lf 17114816699) (lf 17114816699))) (node (node (lf 417827) (lf 100066497790006) (lf 417827) (lf 417827)) (node (lf 34638576148527) (lf 100067101294636) (lf 34638576148527) (lf 34638576148527)) (node (lf 1040479) (lf 1062972118612672548) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 855785088431358000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 8707800054874742849596) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 7822203197156533583896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 1144009971320422446) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 855774093314916364) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480971) (lf 3539325) (lf 10671480971) (lf 10671480971)) (node (lf 855780147877691534) (lf 6862963501421172195358) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 900819988549009462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084153425) (lf 8707691943194918322190) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 101715094462601) (lf 107213927415852) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 783718701655769128) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901717) (lf 109959216463944) (lf 8120901717) (lf 8120901717)) (node (lf 115457101795695841518534718) (lf 828753594659766310) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026915284114751620) (lf 107215269593152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200686117047) (lf 7379535393577343860780) (lf 140200686117047) (lf 140200686117047)) (node (lf 942183) (lf 1153044112770859068) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 882809985133166640) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8781695118660283990078) (lf 11208417415)) (node (lf 33538393350181) (lf 7084387477402337886232) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 123157785346106) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 101158828245004) (lf 16846250155) (lf 16846250155))) (node (node (lf 13959807112) (lf 900827138058944536) (lf 13959807112) (lf 13959807112)) (node (lf 11216124826914795126824) (lf 113260301500446) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123159329751240) (lf 7822284280641524072506) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443654372) (lf 1153002877057630228) (lf 16443654372) (lf 16443654372))) (node (node (lf 10671579275) (lf 12214255651) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559979) (lf 819747499211669544) (lf 105016045559979) (lf 105016045559979)) (node (lf 761939) (lf 1144027563506122828) (lf 761939) (lf 761939)) (node (lf 8658083937) (lf 9445579733737291612198) (lf 8658083937) (lf 8658083937))) (node (node (lf 8486322021408760414342) (lf 123158389325900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588751483038) (lf 8265096202707324796972) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1597603) (lf 6125057697579801018376) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 1099005860212703280) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10268778629) (lf 3342691) (lf 8707908152260916215888) (lf 10268778629)) (node (lf 129753983303844) (lf 900803493458673688) (lf 129753983303844) (lf 129753983303844)) (node (lf 15772278987) (lf 13422690376) (lf 15772278987) (lf 15772278987)) (node (lf 62129856929871) (lf 1071960072789655564) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10268876947) (lf 89620801486878) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 837756400163045406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 954865383637680186) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926621122617) (lf 6936741473815424745508) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 86441664369572064459407374) (lf 14228414548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 92366493548584) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1144027563506466894) (lf 2056395) (lf 2056395)) (node (lf 70926084087873) (lf 8707691958588081111082) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 31338833158153) (lf 1144037463741677664) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728441) (lf 123156980039726) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 1044909887320358920) (lf 15906676901) (lf 15906676901)) (node (lf 3309873) (lf 9445831941913494585394) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 8707709980683172020280) (lf 90119)) (node (lf 57727649128457) (lf 139651063988344) (lf 57727649128457) (lf 57727649128457)) (node (lf 140750441922744) (lf 819750794793762862) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 8560117987306438590472) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 3342697) (lf 9445795929609149972560) (lf 13490135177)) (node (lf 26941189349415) (lf 900803496411463704) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 15033172044) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 1153025966801928204) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108257235077) (lf 89620801781790) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091735) (lf 864777997390446622) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 102262635364410) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950812216) (lf 846766893926055972) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581552427150) (lf 1597552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105565801365676) (lf 8265096200508301541416) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321749) (lf 1144030862041350228) (lf 6510321749) (lf 6510321749)) (node (lf 141304291655872) (lf 8707718980185845383210) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 872488965) (lf 3195205) (lf 9445795916415010439224) (lf 872488965)) (node (lf 1044936279962468488) (lf 94568200896536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1026930679425286276) (lf 7822347324439237607470) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 1062927584632881164) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1207006482449645572) (lf 3473785) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 61026049777679) (lf 1143997876692451352) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 983152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084202601) (lf 8707628892800135020558) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6715326495144419672198) (lf 92369916395560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136297) (lf 954849990474891294) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 8265096213702441074752) (lf 1777815) (lf 1777815)) (node (lf 14020102023849557459036) (lf 9002866882067200196644) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 113261241024556) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826975) (lf 116011630624816) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 1071957873766367280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3440975) (lf 9003056046445689634876) (lf 1105927)) (node (lf 1417261) (lf 10201169944) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 113261912113206) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 1153011673150554124) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3473791) (lf 13892706439) (lf 13892706439)) (node (lf 35737416622125) (lf 7379481342685233922078) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 927841586313281590) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279995991998988336) (lf 8707745986390446866446) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 972861642219094152) (lf 878301994572759086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040758936) (lf 109962437656616) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901705) (lf 8265096218100487585864) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953151) (lf 7010564480006927826982) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88859811084653856798556166) (lf 927851487487967304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309471) (lf 837764096744439852) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 1071984262045827155) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1153025966801928240) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3440987) (lf 9445795919713545322558) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 8264979098121896673304) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013001) (lf 12885524544) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584194605) (lf 130849266073612) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 107212585173016) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 139648580960286) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728707) (lf 900822185156345914) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543))) (node (node (lf 14832607381) (lf 13087752250) (lf 14832607381) (lf 14832607381)) (node (lf 138001528610987) (lf 837761897184313384) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 1144037459110920268) (lf 614427) (lf 614427)) (node (lf 70927023743041) (lf 9445777892120896274470) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 22542605918217) (lf 113260637323342) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592305) (lf 9371954890327439704108) (lf 4362592305) (lf 4362592305)) (node (lf 7047258149) (lf 747672308155727880) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 1099009158747635760) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 9002866893062316474424) (lf 1138821)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 7379535394676855488558) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 8707709954294892953608) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3342703) (lf 9003074085033454960744) (lf 1138699)) (node (lf 34637904994343) (lf 1143997876692156440) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 116562057658446) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1071986461069115404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 1144021518340046878) (lf 2080579607) (lf 2080579607)) (node (lf 105015642742935) (lf 7822320294045380313118) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 7600959383852160712768) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 1071946878650023972) (lf 2056315) (lf 2056315))) (node (node (lf 6510092319) (lf 17047249022) (lf 6510092319) (lf 6510092319)) (node (lf 35738356244511) (lf 1008898683024703528) (lf 35738356244511) (lf 35738356244511)) (node (lf 761941) (lf 139646433427568) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 8707908131370195288106) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3408201) (lf 8707718990081450033212) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 7600833261072361553944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302198343) (lf 954858786567913518) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487591464) (lf 1062930883167813644) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43432789794827) (lf 3219847) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015105904783) (lf 7379454321087469649950) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 8264979114614571089974) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856716849) (lf 855761998687109134) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825410069) (lf 783720904101576748) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023577) (lf 9371954882630858309662) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 1008911877701107776) (lf 2023623) (lf 2023623)) (node (lf 14020074998952721350716) (lf 9003074047650059616292) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10773348923200854310916) (lf 107214866939962) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216607263) (lf 11543707692) (lf 69823216607263) (lf 69823216607263)) (node (lf 9445746397716005191888) (lf 134154579509296) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293453) (lf 882808885621522480) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9445795918614033694780) (lf 9597689991)) (node (lf 59926672416811) (lf 10201464856) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 12214796342) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 1153012772662198284) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 878296495538143256) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446959) (lf 783713204097630238) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 1008906379606097974) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846332147) (lf 9445795893325266255886) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 927848737299611694) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 123156577386536) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 1008916275210747976) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 8560118003799113007142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100616656707719) (lf 109962102505544) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866527) (lf 900814491527741484) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892547) (lf 1153051255569743955) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 1098986069003108400) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152083657170948) (lf 3408225) (lf 9445669822222513602628) (lf 9740205152083657170948)) (node (lf 59927477723149) (lf 7379562404179991855128) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560226109437932765320) (lf 12885819456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906717924) (lf 846777889042399244) (lf 15906717924) (lf 15906717924))) (node (node (lf 12013756563) (lf 878296495940796446) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 7084387480700872769566) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610133) (lf 900822187572265018) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 6789149506826970382372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14765490330) (lf 13423108168) (lf 14765490330) (lf 14765490330)) (node (lf 9224227824150620029082) (lf 900812289551695912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810635) (lf 954876378217087054) (lf 1810635) (lf 1810635)) (node (lf 8658034753) (lf 855777391849898026) (lf 8658034753) (lf 8658034753))) (node (node (lf 57727649128487) (lf 116561319690324) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362543153) (lf 100067235512366) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 7010528434717234380808) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 8707709977384637136946) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 8560226100085774745656) (lf 1204359)) (node (lf 101716168319113) (lf 711652311524687896) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 864786793483468846) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9002866866674037407752) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 3457393) (lf 9445831971600308535400) (lf 5033287691)) (node (lf 61027123601455) (lf 8265096191712208519192) (lf 61027123601455) (lf 61027123601455)) (node (lf 59929625468941) (lf 139651802185806) (lf 59929625468941) (lf 59929625468941)) (node (lf 1076488969238724782) (lf 666610813397794830) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671562903) (lf 819747502097350696) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 1008893184392658974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 900825486644019264) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 8560118002699601379364) (lf 8523833403) (lf 8523833403))) (node (node (lf 303139) (lf 954870335600754742) (lf 303139) (lf 303139)) (node (lf 35738356146207) (lf 95669054717996) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810645) (lf 116008006582286) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 9003083058147849257002) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 9002893916859104002108) (lf 4630814725)) (node (lf 102815948431499) (lf 95667712540696) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 9371954891426951331886) (lf 13490512007) (lf 13490512007)) (node (lf 128108541542600) (lf 90163174998028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961593097067773902854) (lf 3441021) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458746023) (lf 756691606870229022) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 900819986133090358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926084186193) (lf 1098956382188994574) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 84628054252196339615170568) (lf 107213927055404) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11511308769138242404376) (lf 94569274638376) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1777753) (lf 1144019866925072448) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 7010528451209908797478) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026915284316102818) (lf 1008911880586788928) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200686117051) (lf 819749695282135084) (lf 140200686117051) (lf 140200686117051)) (node (lf 843877) (lf 1153024867290472508) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 1071960072789655600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 9002893917958615629886) (lf 10134610055)) (node (lf 33538124898317) (lf 8264961083723387158552) (lf 33538124898317) (lf 33538124898317)) (node (lf 110514274869385) (lf 12482871354) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 855777391849848844) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574514024582) (lf 878301993096364056) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446953) (lf 105563719991326) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448521) (lf 1144014369366868022) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 1044916484390125588) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 95668451278894) (lf 1269899) (lf 1269899)) (node (lf 34638576050203) (lf 7084369471799921393704) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564270233) (lf 1144024264971518024) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 8560136018197622521894) (lf 2105473) (lf 2105473))) (node (node (lf 6715398561535624495238) (lf 113262784528460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551768223) (lf 1144008871808434220) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925283) (lf 1062924286097981448) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 1153035862406725680) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 9003074065242245660740) (lf 92919001325703)) (node (lf 130304812884139) (lf 864774698855563288) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663051) (lf 113263120072776) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 1098979471933243404) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1243006692703223812) (lf 878307491057238046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772796967) (lf 7822257243650597011486) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 927843785873408058) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 9445480653445977653284) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112411) (lf 1597516) (lf 4228112411) (lf 4228112411)) (node (lf 1548349) (lf 9371846801737359360040) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 1008919574282502222) (lf 1826971) (lf 1826971)) (node (lf 70926621089889) (lf 9445534699940041080874) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 31339370061861) (lf 123158389456992) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421881) (lf 11677564974) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241445) (lf 855758700152225800) (lf 15638241445) (lf 15638241445)) (node (lf 3178801) (lf 9445777898717966041138) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 9003056044246666379320) (lf 1597579)) (node (lf 828755251310133384) (lf 7084306412609045069848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117111478853765) (lf 900815591039369262) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642341) (lf 9003074032256896827400) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3375481) (lf 9445831974898843418734) (lf 11476885643)) (node (lf 61026049810471) (lf 1008889886931681304) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 139652204838996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946281) (lf 6936723447322287325198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 92369916100648) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 7822347315643144585246) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 105561169952832) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8560136017098110894116) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351843) (lf 107214598438966) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 102266124582956) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 1062940778772979750) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 882806686598234160) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 9002947960054632546364) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 100065759117336) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729259987013) (lf 102266795671606) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541313192) (lf 1044925280483049484) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 774706002426953758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 900819989085880374) (lf 1712209) (lf 1712209)) (node (lf 70926084153393) (lf 9002839848374808018958) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101715094446217) (lf 1144008874291871788) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 783718702192640040) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385241) (lf 7822347338732888768584) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985975) (lf 846767993437683750) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 106115691307167) (lf 837764093791649836) (lf 106115691307167) (lf 106115691307167)) (node (lf 106994141370981130044981282) (lf 1062953972912513086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 1044939574134423600) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 9003056047545201262654) (lf 13356032135)) (node (lf 26941055082509) (lf 7379535382582227583000) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 12483166266) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 103358119936012) (lf 15772246187) (lf 15772246187))) (node (node (lf 1704078) (lf 107212584878104) (lf 1704078) (lf 1704078)) (node (lf 11216124835161333678120) (lf 116558836432926) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 696403) (lf 8265006138411358617658) (lf 696403) (lf 696403)) (node (lf 16443654356) (lf 8707691946493453205524) (lf 16443654356) (lf 16443654356))) (node (node (lf 12550660251) (lf 12215148598) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648939) (lf 9371765736944066543656) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 1008922871206674508) (lf 761931) (lf 761931)) (node (lf 8658083905) (lf 8560145025396877279270) (lf 8658083905) (lf 8658083905))) (node (node (lf 8486322024707295297670) (lf 13087146060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371806279240076607646) (lf 954857686519414828) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8929278100447367282850) (lf 738665108900970504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 1153049056546455600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520453) (lf 3178857) (lf 8781695128555888640080) (lf 11342520453)) (node (lf 129754989961386) (lf 7600959361861928157208) (lf 129754989961386) (lf 129754989961386)) (node (lf 13893197963) (lf 13422755912) (lf 13893197963) (lf 13893197963)) (node (lf 62129856897103) (lf 1098981670956531724) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117108257235091) (lf 107212987531294) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 7379562407478526738462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 9371900854828492554298) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077753) (lf 7010528450110397169700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014031999119) (lf 14228676692) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115557187757) (lf 92367030419496) (lf 106115557187757) (lf 106115557187757)) (node (lf 1663131) (lf 1008922872817385556) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 9002839863767970807850) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57728185999397) (lf 10939727984) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624304824) (lf 11677859886) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 1062924286098276360) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 7010609525898806263864) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155659) (lf 3178809) (lf 8781496956978144444472) (lf 155659)) (node (lf 57728185999369) (lf 6346391613663047041048) (lf 57728185999369) (lf 57728185999369)) (node (lf 140750441906360) (lf 7600878309163263246382) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274535) (lf 8707691939896383438856) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490266249) (lf 3309933) (lf 9445804936808404729936) (lf 13490266249)) (node (lf 34637904994347) (lf 9371846792941266337816) (lf 34637904994347) (lf 34637904994347)) (node (lf 42336231399437) (lf 917580) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567834670) (lf 1062957271447273484) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295408773) (lf 107212987826206) (lf 14295408773) (lf 14295408773)) (node (lf 135802505339063) (lf 864777997927317534) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 1144016568390123578) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643491687329514818043960) (lf 855774093315014692) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140077751713934) (lf 1335416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 954855487496159272) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 123153356292192) (lf 6510321741) (lf 6510321741)) (node (lf 141304291655872) (lf 9002866885365735079978) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 9003083065844430651448) (lf 1409359877)) (node (lf 1044936279962452104) (lf 6862963498122637312024) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8412670170696942895236) (lf 8265069182209072152622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 738671705165299724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887797121270128132100) (lf 3506553) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015105904807) (lf 1143997876692516888) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967755) (lf 17046683760) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856913489) (lf 801718802353356814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 107213658914856) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 9371900839435329765406) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 954868681635692608) (lf 1728663) (lf 1728663)) (node (lf 14020102023849557459004) (lf 9445588739837034741796) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 10773096719422698307588) (lf 1008908582051905594) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 34638307647519) (lf 116559775957036) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 122608700391472) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 1098979471933243440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 9445777904215524180028) (lf 1006706695)) (node (lf 26941055131685) (lf 113259898847256) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 116560447045686) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 91262686642188) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745353871) (lf 3506559) (lf 11745353871) (lf 11745353871)) (node (lf 62125695688749) (lf 783713201681711134) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 927841586850152502) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991730552880) (lf 8707908115977032499214) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 972878684850667668) (lf 878307492130979886) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 11274911784) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 954873079682203720) (lf 5973286937) (lf 5973286937)) (node (lf 141304358887615) (lf 9445534697741017825318) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88859811120682653817520134) (lf 954873085252239432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 9371783753541599313964) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876131) (lf 1099005860212703315) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 936856480001851440) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143286557491204) (lf 3490139) (lf 9003083069142965534782) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 837753101091291160) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035209) (lf 113262583201856) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 134148203610124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403094675) (lf 107212585238552) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 7379517371482252951582) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 7600959380553625829434) (lf 1990867) (lf 1990867)) (node (lf 8121147507) (lf 9003074038853966594068) (lf 8121147507) (lf 8121147507))) (node (node (lf 12617728148) (lf 12886237248) (lf 12617728148) (lf 12617728148)) (node (lf 102816351084699) (lf 9371783751342576058408) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 8053981260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023611969) (lf 9445795906519405789222) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 57727112241189) (lf 113262784806990) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575929) (lf 94566053969964) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 6936723444023752441864) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 1153052355081388080) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8560172056890246201400) (lf 1204357)) (node (lf 101716168335497) (lf 7379409281792660979736) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630403) (lf 8264979110216524578862) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 8781496930589865377800) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 3375473) (lf 9445795942803289505896) (lf 1006739467)) (node (lf 26941189316623) (lf 7822347312344609701912) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 123159127523406) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773255855) (lf 1099008059235991564) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691192343) (lf 878297596123529256) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 900806794409476126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 7822320312737077985344) (lf 974937) (lf 974937)) (node (lf 1040507) (lf 1098968476816900132) (lf 1040507) (lf 1040507))) (node (node (lf 6510092313) (lf 878304194132918326) (lf 6510092313) (lf 6510092313)) (node (lf 69823350956091) (lf 1008898683561574440) (lf 69823350956091) (lf 69823350956091)) (node (lf 761933) (lf 116007603929096) (lf 761933) (lf 761933)) (node (lf 3252619) (lf 8781713122063677227050) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 9002866895261339729980) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 774702706307989528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6912811079) (lf 9371900848231422787630) (lf 6912811079) (lf 6912811079)) (node (lf 108807751488355205353373736) (lf 1071938082556772364) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43432789794823) (lf 3375485) (lf 43432789794823) (lf 43432789794823)) (node (lf 131404458746027) (lf 7822176178857304195102) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 837769593765707830) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084186217) (lf 1044913185855242254) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3825410057) (lf 11544059948) (lf 3825410057) (lf 3825410057)) (node (lf 66524279021593) (lf 86869472575518) (lf 66524279021593) (lf 66524279021593)) (node (lf 1630359) (lf 9371954901322555981888) (lf 1630359) (lf 1630359)) (node (lf 14020102020550485573692) (lf 9445795905419894161444) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 95119098552453) (lf 900827140743299136) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691405495) (lf 139649520484396) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764496) (lf 1044936275599712312) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326221) (lf 936852081955274800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 9445804925813288452156) (lf 10134560903)) (node (lf 33538124898341) (lf 10201530392) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 139650191573046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 93461709930508) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198697611) (lf 878297595049787416) (lf 113811198697611) (lf 113811198697611)) (node (lf 35737416605737) (lf 783713204634501150) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1008906380142968886) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662515) (lf 9445480644649884631060) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 954870335063883822) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 11275206696) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 1008916275747618888) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 8707691956389057855526) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875314855) (lf 109964249989192) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015642808479) (lf 927836086473424940) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892515) (lf 738665108095467528) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1044949469739221040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10268778631) (lf 3440993) (lf 8707908145663846449220) (lf 10268778631)) (node (lf 90673421238057828838834188) (lf 864774696439644184) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262138234951729288) (lf 12885884992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833233580) (lf 1044936275599491084) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1220629) (lf 878297595452440606) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7379535385880762466334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 900822188109135930) (lf 64327672045589) (lf 64327672045589)) (node (lf 8523800631) (lf 6936723459416915230756) (lf 8523800631) (lf 8523800631))) (node (node (lf 120958896783508) (lf 13422362691) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150619963546) (lf 7600959370658021179432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056413) (lf 954876378753957966) (lf 2056413) (lf 2056413)) (node (lf 8657969249) (lf 1062942977795948586) (lf 8657969249) (lf 8657969249))) (node (node (lf 31338833174537) (lf 116561319755860) (lf 31338833174537) (lf 31338833174537)) (node (lf 70922862534705) (lf 102266258800686) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 8707628889501600137224) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 9445579740334361378866) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 8707800052675719594040) (lf 1597575)) (node (lf 128105521160357) (lf 711652312061558808) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 864786794020339758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 9445588724443871952904) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 3482023) (lf 9003083094431732973676) (lf 10403045515)) (node (lf 61026184060943) (lf 954846691403137048) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 123159530176596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696787118) (lf 738668407435853838) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10268893319) (lf 900812289282998307) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 86868935409694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 927847081589702720) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 8707691955289546227748) (lf 17114816755) (lf 17114816755))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 69823350956079) (lf 6862972516317008347180) (lf 69823350956079) (lf 69823350956079)) (node (lf 794719) (lf 116009482977316) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 9445831937515448074282) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 9445615774628938547260) (lf 10000343173)) (node (lf 129205167038635) (lf 7084333434206809341976) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 95665565597742) (lf 13893165191) (lf 13893165191)) (node (lf 128108541542568) (lf 828752495148040204) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9961593105863866925062) (lf 3473789) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 9371702681051725103134) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 7600959378354602573878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186161) (lf 1152999578522746894) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84122774184073) (lf 107213927350316) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511308769138242289688) (lf 774711502937882664) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510288981) (lf 927851479636213832) (lf 6510288981) (lf 6510288981)) (node (lf 115457138711704186097745982) (lf 8560054953404329705510) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691372719) (lf 819749697698054188) (lf 106115691372719) (lf 106115691372719)) (node (lf 876645) (lf 1153037515701092412) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 1098981670956531760) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8707800055974254477374) (lf 11208351879)) (node (lf 59927477723179) (lf 819738703118647320) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035271) (lf 113262180548666) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1062942977795899404) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026924169) (lf 878304192119652376) (lf 14026924169) (lf 14026924169)) (node (lf 11215908654132681343016) (lf 109961766567966) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206735) (lf 7379562422871689527354) (lf 15101206735) (lf 15101206735)) (node (lf 8121131093) (lf 1062930883168043028) (lf 8121131093) (lf 8121131093))) (node (node (lf 1532059) (lf 107214061568046) (lf 1532059) (lf 1532059)) (node (lf 94905178124558541550600218) (lf 819747496258879528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627771322520) (lf 1144024264971583560) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8658083961) (lf 8707709970787567370278) (lf 8658083961) (lf 8658083961))) (node (node (lf 8486322024707362447522) (lf 116559171977292) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7084410014100092207262) (lf 927836088755142700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1990851) (lf 639585917098639368) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 1062977062656868400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 9445795923012080205892) (lf 110511187370119)) (node (lf 103365704237220) (lf 864774699392434200) (lf 103365704237220) (lf 103365704237220)) (node (lf 5302231115) (lf 116561655005256) (lf 5302231115) (lf 5302231115)) (node (lf 15906668716) (lf 1044938474622779404) (lf 15906668716) (lf 15906668716))) (node (node (lf 10182981044251920580612) (lf 900809546275553310) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 8264979101420431556638) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 8265096210403906191418) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 765702099828031524) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228112407) (lf 13825761358) (lf 4228112407) (lf 4228112407)) (node (lf 4362575931) (lf 954855485617045544) (lf 4362575931) (lf 4362575931)) (node (lf 1728715) (lf 9371954909019137376334) (lf 1728715) (lf 1728715)) (node (lf 70926621089857) (lf 7231952432688632627242) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 26940786647049) (lf 123158389522528) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 113261375242286) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443613413) (lf 882780298319101960) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 9445795913116475555890) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 9445777902016500924472) (lf 1597587)) (node (lf 1044936279962468516) (lf 756688305382555672) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377182341) (lf 1008901980485681198) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 9445795890026731372552) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 1008889887468552216) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 15033303136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084202605) (lf 9445480641351349747726) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546503) (lf 927833893154439208) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 927828392710619166) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 8265069192104676802624) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 8707709969688055742500) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 878307492936286266) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 105564659515436) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 103359663538224) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 936849882931986480) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 9445669817824467091516) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 102264782405656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 105565330604086) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108407095464) (lf 1062939679260966924) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 1071952929991475342) (lf 774706004842872862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 1008906378532192310) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 8707709957593427836942) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007061) (lf 11678277678) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288604825) (lf 100066832859176) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 8265069196502723313736) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985967) (lf 1044926379994775590) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 30239724216359) (lf 1144021520621748288) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117039) (lf 7600896322462261133356) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892581) (lf 1153025966802100286) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 1062953972912341040) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 9445777905315035807806) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 837753098675372056) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 12483231802) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 104457765781516) (lf 1941613) (lf 1941613))) (node (node (lf 13959807112) (lf 954870333587488792) (lf 13959807112) (lf 13959807112)) (node (lf 11216124835161333661736) (lf 123155906297886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 942163) (lf 864793390553235514) (lf 942163) (lf 942163)) (node (lf 134706416615636) (lf 8707709960891962720276) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627475) (lf 12214362166) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 7379535391378320605224) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007709) (lf 116556286296140) (lf 1007709) (lf 1007709)) (node (lf 70927023808625) (lf 9445588740936546369574) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1384489) (lf 13087211596) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 954857687056285740) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 1071986461069115440) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490004101) (lf 3211625) (lf 9445777915210640457808) (lf 13490004101)) (node (lf 1062952877763674276) (lf 7822320290746845429784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053955576127045770) (lf 139651399532616) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826572574799) (lf 1153024867290284044) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 954852741804097566) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 864777994974527518) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1008908578629353530) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621024313) (lf 8707628904894762926116) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 999886538786652302) (lf 15033720928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559227) (lf 1144006672785178664) (lf 12953559227) (lf 12953559227)) (node (lf 2056347) (lf 9371954912317672259668) (lf 2056347) (lf 2056347)) (node (lf 17249059040) (lf 8707709972986590625834) (lf 17249059040) (lf 17249059040))) (node (node (lf 57727112224777) (lf 13087211632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 11677925422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1098953083654111240) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 7231970454783723536440) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p30904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c14188c311116147868b6881aa3bf474438251dd8c421142426c58d10990c46459889e861f0c3c2988310909b1c3c37484dd0a761b5c426519da33a1c028edc1030232153c0a351d98ade15c41b651d789ba1b5c27b43c58b4a0f128a9c3c722a5475605580d8a3a70214863484d89ee213442988b310ea227c46088b90e021ccc34e8724a3a318bc44f51cfa19205a28e6c07b00de00828e5c5a502a205fc55a80bb01ae45c40a251c98dd2455a87dc4e321f5203e459880ea38f1c3c8ba47ff917e1ffa8e2c59302a2169408a8553215616c41fb816ca2ef16548bb51c38d1246fa8e0d17b1139215e45f88570a3546fe37886f50bb946f62d19193078214c43a650f989c643e28ddc37501de05aa8dcc8c5108f225c42351b78c42423a8dac6210cc641028d9c5a5079a42ba8d8c5450c421c228d7c3af235b0dfc1fe51ab82a246128d4c53f09a216a28d3c4e70b0146963078638a34700dc03791a1a19205b28cfc0cd0041467628a8450a33710ac22851998b4a4662294c5290a6246661d990aea273138c89c48039146200a3dfc8a30f7d465e331909a9033206445e51958b460f043a6857f0301464e2d183c12155464638c87170bb9463e2d1871b079a1d4a8c6c0c90969141627185048a03138c280487390ea21ca8c5c4350a654626344868d0bb9461e38983770e5146162d283b9024206028c1c15102d92ad608f8ab4a303056c05d817ea2c34584426517f8ca608fa8bec86b22f722fc45e43938b361bbc1c98734a2f305742d290af06da046c09082eaa2ef040c0b551758b361bbc1d58734a2e71bbc1c99156a2e3040407d8020a2df10cc238516d916622c2427c84f0e52228c45a516b88a645a64269167916620b28b2c8a3109d0f161e28121215d455e2cd870f0eba455c39a91639162458645988c0a2bf213445987bca2bb04540a3515b8c161d2a860d0c111611f3e43a87cea2b321cc43a88a6903322fc40c51578eba1f8638787288cef045485741a98b3e19da01ac03503511e762a685950a05185e3f088ab0f39185630b86150a65455632c8692a2a71c6c8a8c6f70e9922060cf8617110103b62e885d501da0bb28a7c8a70f8721d43e1514d8bde18da8a5c6372293172c36d51478ba21b6a8a1c60f2285451604e8580a287015c0ee4889834622228a0c7470f0144fe02a8532a27b03a4174c1a305d144ee3eb88ad101144e62c88504a26f042489ac59502d944ce2f7866ca26344543ea41ad832a06b2897c56d02d944b62fb86daa25717c436d5129886a0082893c08f014544962a68532910301740ed44ff807e13fa0b0c89b1101057e0b0815f00411ea645687a8a2470aa402b823f0b920772890c7e111561fd416b478d8f1a0022851d10b05b91ff60ce90a28f8b22ac3fe479b8f361f120dcc19d0bea06e288fc5fb223b06740dc511b8c1e18da214c40d0851446602e8532a22f015c0ec47eb8bfe06d60ce81b48f171fac3c587a70145222607490f48f2b1e54444511591561f82889c19d008218040dc47e58c1618da3c7c78f0fc921ee2de879510f512c620780590962184421c51118cda443e32786510b0144360b28580a2171f8445587f4a213048c18b51078122092c11647ed915a1fb20ddc19d001a06ea882c19d0375440e20680410c021092213c40d008218042135101833a17d40da50ff91561faa87ed0c902dd221e44387ad90d21eb287dc54d21f3165428250f78f56209e44d8826a1eb1b3c17641b3833a06ca879c19d008218040db47d991361f62878c65d013e0902877c6530ce919de2c8854b0b5d19ce33985c10ced43b60cc804b053607123e3c8bf0f8d439e305863494370cac190832d1435438e87190e6a1d71da43ab876d1a6543a60d1815302ae0bb2871d0e3211a1a7c84a50e7a1c64242872c0490c0e071259bcb370c4a2f32871d0e30d5e1a7484e50e3a12e1a9484d50e1844a08742fa8634955b147c28e883182aa1e6604f85808f2f026432982428c7f18fc5568b110c462c3a28bc8a5114e1e5c3cc88310f86114428b8134a1bf229486ec8971061436e2cf855109b216ba86cca0f142a188450b50d795ae4356571862115c12ad606090cc8c7f18fc55a8621156518fe3128627165d18f631f85bf0c79434e2cf84e30a9614ca868c1ed03c23782867c10902d143360a8817ea1970aac6d3c6590d2936966d38da50a651c7e38f86bf0d72406238fcfa10d623e8a38ec71f0e3a1772239c15b004111b6239852108d913fe20684ff0bfa10a232bc19d0c0206ea32ac6570caa1602864c15302aa0082863c55502914316436862f91662132316c62f0b6a18b2861c15b01414306459886ca17f11f425d4223833a067c11150bd8b4614cc39e858090931e6442450bb8866167c26984b4a1731c6c3a750b78b461bdc38d875305620dba85ac71b0da60bb234ccde51be207c46fd46978cb2090a1edc6990b921a5a1b5c6f707b5052e11d823f02ae196c32e85808287052c292814286bf0d7c04e824086d30dac2bf8368a1670adc0ee50b18be218d2857c15d030142b64c489870bb9429e2a483270e0915662ac8b071a5a062c53b4559a14e2cac0c48a9e8a171374285855909ed42ae0a88180a153293c637831f1899429e0c7818d142d42962ea85c1214700f40dd50a181d20baa84fc1950351) (ReplayFast.packedGroup 6 0x148c2988144a55310b445f52578b0a14dc265841524ad4a9e0628020819b033406880209047015c41152038c4e480a952c0c901bd4a8e0418142a54304548c08ab522e14a7e0418148a53b1bbc9245261a4162174930529b8c0210a294cc11521994a5e2988148a52b211c4385293822a0522948c34102914a3e8bd88410e1e19fc39985150945472e08a91caa51b104c36a85008a5b14b425d528b87a60602944c847118a1ce28b5c4150b1645ac27a5287a3be13da942d2190e494a0e2cd810f0dde20d44638732a50312748dc8732a4ff228c113527d82ae0e1293dc59302d949e62988180a4df1da438786e924dd49de1e692758e361d32939c8470f99462e02a918aa4e31a0439b526f8cfe1cca936c5630e65225e2a58896a3831c3c3748732a2eb45d48e090a6830f05740c3526b8be242c42e586d888a7114c8b4d16909e549a632c823ea4cf1c5437487610e6912be32a84af08fd48061939200a4cb10cc25a52638076108a930c6d70c42467292fc59321b50476091811ca18b4314279525da372127292dc41509ea125c41e8850a4af495c27a52598dda221292bc62f10da16a290bc58b082a485c27a5255893a1b0c929c849113149468ea849ea2cf11348b38496a49f164c8e7524d82360082925c6e924931c3c39a5247916a1ca2922c5fd08491b8e8e884f28dbb1b8c2e186dca487164c2d752418dda14f426e86d70b1a429c44e889f10ae18bc21f84f2a47f11dc24f523d8b0a1dac36b85a9218a13da91dc151247316540b4520f8e2a1cd28f7c6f70e9947b62f98424a247072418b5109839a442285bd0b70e01441e3108452a1cb196412050d18ed61b5c85346578082195a85bc515089942ce31087750e1522fe23b849c9167158c39548ad807e1092455c67f0939228e01b803b0a052286091889b80a614ca44bc5910b59047608e8020911b130c3318497093a222e420883681fb153c07e48858b12483a43cc75f23d9145e2a38516829706840a548778dde47ba426c75f10990f0e1e190b6806b17b401a48758342448a434c1eb21a1219e0f990e48333066488341c1832e0702411c19f21650b960cd82e4838b065c0e241c3832e070a117c199045d08b60cc822c882f102420b44198812106227cc4dd09f1127e2cc849e89ef137427b44f389ba13ca2d4c5970b511cd62cd873482f716740bd47378b361cda399c59b0e651cee2cd873a894b166425244a38b32128a24ec599093912862cc84a0835706540d541a7832a069a40ac8231029217e43a885e906b21d441a483390ea20ca3cfc89b0f3d1e36456878c904b22b441247b7915a1eda3ebc8ad0fad20f644b883c8fe3225c3f848599146216242ec8a31141216e459885a907322cc41c4817917e2172406c8bf101911e640b847890cb205c4464863902e2212414c81710511ece43487b28f4721a43d1480b9116202a3dcc88b0f7116f645585bc8f6322ac3d845bd90ee16f2430c8790b79159e432856690bf219c2b3485d90c2159a42dc8630acd146e42e851a90b3216c28d483590be146a3c9c8590a3511e641a847880131e4c00441c7832e071a8d4c597235148de0a89209822a060239cc59b0e71429e37690a6a2b7168c8ad51438aaa48223cec4e30f39445e0cf9142a1eb067c88b4ab58b4a2ad2866c5a521991e5e0d08796a197068c87a50bf8c26432a85cc5a3217116862d090bea16b068c85a469783421a5a210c40d08410d7e0d0835e836f06740db41db833e076a0eec19f03b908ee0d0823a8b67167c2d945af8b3e16ba2d6c59f0b5907660cf81d883af067c0eb41d5833e0752283c4e30a0d140e271850288ff104423f4423881a108a212c40d084912d62d084b48873103c21c42438342090a11ec1a1047909060d08240847f068411f44b78b4212da259c5a1096512e62d084b88977168425d47538b461d4a3a5c5a30e951d3e2d1874e85db068c17642ef83460bba175c1a305d542860d190a0830b16940c2417f8b4a05fa0c0c5a503011d362d1874c8ea3168c3a850f1834243c291ac02122e2044c0a252338b2616c62cf85510b6148c61ba816c830f16940c3522f870e42ae2d290aaa45b133c3319084a45710cc26a8470a45300540845227818e05741e481838b4a060a912d1c10e0948862d19220a447162438786e9241d488609083d32155456e37a915aa43f16540838168a43b146409a521b8a62051a07ec147029203f48e651818b4a46028fac41308d520be8fa882e907f21d441f521990a622e28b3d167107118e62fa8638a42f45a4226521581760304010520f8a821dac9075213864a1bb4382521186221ca233bc59f0ced483e4588728a41b227c380481990320fca905c8a3105d482608a80850289481e384889d117b22fc2cd88bd0e69481638a859b073e1bbc39a518d8b4a10cc26a918ca4070c94900c6ed0e1145462d283d322a113d626e84f4a3ff167c2d851fd8a321c228fdc6230c4e2f2a8fcc42d08a147de36488a123eb228c4494791801221a43c851538b46454a8f9c143028a04641a047c1a1ba1f02429c87510a547c62cf85530b61210645f8840a3db166c37491eca2ff06848bf51ef8752478a8f6c6810d8e1ce48f5d17b111d225644b8894a3d3188c38451e7879a168c33b51e58b4a19da857c5a5215d478e0df82fc9163)) (q (ReplayFast.packedGroup 6 0x18846258a4d0dda044421f536b98ee323464c934319062fe421686830ed2198c23b925494b31c2c38387690dda312a454d3070efa164c2d984d7260e1df42c991ff0a461d3438685350b6612f42d88f9709ea296407783390636100c1ba83830ce64dac2c686d709ee459445a87290ed222a45d5536b974e311c64c876926d522a664c8c9118f6321c2c6866911514dae376931718b22b7464c839d0cca4192986c4d701a93e5e98391930a4a3e5c2c9877d23fd3e5e19f930714b20f040a88183232614c408d8109007a4c3427a80ef06720c6c7cb8ba9174e2e6c3b58ffb8dda4c5a7cbc339067e296498384f502a20f040c191930a62046c084803d261a42949b3913d0dba03bc18d936107f63e5c6248c970dda4c5c3b48c9e9f2f1dac9b58c3d188e1b5c7fd906906a63e5a9b5c76b0dda4c5c62c936b018e2fe29b5c39b04563e228ded1bd0ade460a9b3c23b04820ac49b2c7190ea54c4e3ec87aa89eb0ce46268a5918be4c1c19f8a5901de1c4c64d93130b1a0f040a89193030614c408d8109007a4c345d6837909ea22e49b2856f0e9a32243aa931b8cd21caa27ad1930a620f0464d8a4f0a7a03bc439885309ea4d942b7874d19121d5420a931b18f94d965d691930236042401e81510782060c852918307f646f438c8241018e2ffc1cd822b1dfa3db412e8e54a6271c4c5278c9b15c613742c6859d029e062c65085930efa16cc2d893130ace135c644847719254c4e63e8a4f0a7a459427a841519114c361c18277050205b43cb856f05621d4a983ca59067e0ce49898a4f193631342c68ca9260e317c29e80ef240a230431784f508264c32989d30f26ca03bc19f833906364c4c374931726ce4dac2a48a48a6d70c6c07793130dd24c5c2c98c47240a230c42e93430e114da68ff83fb23054d0e86d9342a6cf0c6c07786e9262e4d9a9b2c33914b20cfc077831b0f364c949b28c3d0dda4c549b3ca5918b14d9619c833f01de4c943cd831b26261ba49b28589265a311c18d80ef06720cfc992879b26261ba49b28589265a1c4c1cf9205117a230c25e87bf1492043c09a806101c14d963748c49240a230c42e870526c71b5c64b5361a6c24d949b18f6b04ce393a9b2c24704ba096c7295363849e094472e5361a6c23c1471a82551ded4d869b08e3304c23bea9b0c24b049238e29afc0e5024948a60059228a6bb00f49abc5ff22094b965fe8c5d04562eaa852c00d0032042242ad0a504811e6e2a09356887f137421f884b10aa18bc42b879b113e04d42218706915311dc92d450b807e10a227cc0cb01bd10fe26e850b09f210fc09a87bb0f36215c45492e4887f10fc2248857113a1c1a9adc803118648128bed17d0b514d66088810f142d4d5e29d85491529115e23184570a654d5634882bea6a7161427b4d7d9532150c6be535195824d3e0c58a30a69b1d8494348bd917a16a29a5cc9f0ebe328a9a4c18b14994a1e2c29286a68f32741d58c46a68b03a4084534399324d063108c76a677105427a532ba4321f82829c669082a414a991c58d0b1e357a52cc31b06720cfc07793232656055c1bf816d0b06164c52c933b080529661d98a59267f3284527933d83162b8a52cca592673325c56e818b14912bae38792250e69296629d9339265a1ba43768a5903162baa99cc53b26714cee0ab837f02da164c995877ea6734cbc9965337897a038299ac8730b514cce3829331a2b216a252cc6e90dda2962997c6e90dda3342996c6d7250d4cae19f837f02ae0ce41da871b25f60dbc85080e90da2170c2e881090ea6003401b803d0cda0a0411f82b101b14ca636890a0a6474c8c3aa932786fe100a991c33f07660ed4990859326464c963ab876b19454c8e9918aa71666062c6c553238eb63282116c093051208b2990c157263f0dfc0b6531d84620dba986c31b149e317c6268ca91936043c2cd86ef240a137429e858d1182230c463862f0f7e216443984f5026a10ac21f806118fa4c6c98e930d02a22b8a98dc56d0b26328464485a903161304571918d19254c364398a4f263a2b8c986931aa63b062c86d8ca0a637293c64d853d0302149423584bd0b5205b4650931987f647fa98bc53b262b1b5c2c69286a627327429d86d70b1a4a1c988c6ed189d4c3e3b48757194d4c361fa816ca61747fc1fa852503014c2665493078eb23292982c6d718994c0e2bf81688fdb1fb43fb53018afe15bc0b452ff913e45b4394837502d54bf6044833d0232431a97dc15706d94be620e81070f394bae9758468917b22f443552f78dae1c1297ac60f03b94bce29c925aa5e3121c40b52ef8132008243ac09910e94bb693984a2a5d700ec21452e988221602973c75b17d54b9621e8706a5c7074401052e18dd21c1296fc1c9043d4b760e4822486db1c6c1b652db856e1a5296cc70f0dd21c94380869d0e654b5e87b8416a5ab0cbc311870aa5a71d5496552d18aa64b2a967c5f908494b3621c8532a597164c8ff52c9915e1c92963d1d10e014aee389881688a3217490588590e121144085831b25754b1641a88a6a58704448e386ef10b2230a960c059087122ee2f891492161205640a88baa57f1b3436d52bd8e361d4a95dc06102914ae608c8148a56f01d408b8144a56b158c24c52b390ba482c85b52b18562369a957c08502854ab623b8816a557) (ReplayFast.packedGroup 6 0x3cc2ca880f02da2ad4038814d02ae2b7c06c80e118b602ac06280c3097a0e740bd8c8f17f61f344238c9f0d06128423b8c8490ff127c423851a901f432489a4473a42a061692081850306047c23942fba37e1d42171c3f506ea0cfc5258ca10a920ce4624898112fe03cc1c1837f1752316c38982fb01de058c08380ff05c62b7c8558183023e02ec01042e3821e0c6c1ce814f101e0364030820f026a1eec4068357045208ac171480f829e26044bf80ab02f61f24407835704562fec43ec0bd1023030c01042fb8b2a48ec56f8c5b0e262ea41ba810f0dda26044bf839d029e0bec114835710261f3c0bd80ab02d20364388c15502a613d603e807100410bee1ce898112fe0bec27a871102563b4c1258e2a8e2337d41258dd289eb01f403891ce85f7053c1ce810f06363b441ab8f6d025620444098ded10061f3c10782fd02f602ac14782e385762fea079c33909ea002436e935901e6328464b8c490dae0b8c56f82fb07ea0e0c1bf8ba918b60e747718fc30256385410a8f2504ba3a0a17dc4f502cf059c2b8817085c7002407984f526b2328464b833918921c44651858d0dae0bec1718c84904b1c4c39442fb82a21d5417d42e3a32614c40a890a7113e45b4412870d05c60fec0b348258e4a198c64f47118b1a1b5c3ab870f214e45d444f8adf22da1c948ca8661990a19a45d440f3a6b20ce42a180f3189a326c2c2866119521bbc3ad870f03162b8c3888825117a12f464484c10996324c9528c7c904b0ce46268387073e4c9c62f471181e64d640c58ae309ea0fec7cb4661a6b203cc27a866107f63e5c99e466181e64d6427a866126791bae8c886e78e9a470c3a745658aca1282079c76b01e519860a882fa8b7b1a7425040f38b7a1b5c2c280f326b2150c19c831b03161984435886d10de45ec317916d10ba13cc85990d125b229642098ad11882313c30c80872606464a330d3590316150c2d491a9097a133c2648ad919024a9463945bd81e64d642a185890b7a16a42678c828b7b4d6407984f510da45b42c4818b15ba320c0a8816706ea0dfc04a8c5881e732649ac854306720c6c0ef858526de21b4437862f22da217436b90d10e0a13cc27b870b12b6257c37386eb01e616f420a8c428b7b178c315887d10fe16f44128711082e19843925371819203729b7d3590316150c2c285a9097a0ce436b8c4b15c2434444f862f190e13cc20a84c118f63244952c08725494dae31588630fbd4d66004833f06720c6c5278a4b149228f43cd85850dda1dac36b8705114e21cc2d48a4d099e29129a6c3b308054d0e38a88bca61705740c153038a4a14bc23752c5873a3182941cad909822b6a93cc29702f54936374934ca483056408d818085f70bec0b4519587063e5e0a881669b7f055c1bf81669ae31c14188872e985f05440b548ab84ba09ac76b487b8c5601a43d18882906b11dc25048058af61d3a3e5c11f24991e4e2668477085a22aa3c6c0c703051c1e26b8ca50cfe324a30fc6732135186e26b85b288f314ec2a28a7e887b1df421e44539ae21a0c617443f877a031c0c2443d85f647fc29185252329102e962870888130a043cb827685f715c42b783c124f20b8e1e0874c833711dc42d40f1994e188463f40958e26198c395400989ea164c981831b067e13d49859371250636fc22981df00121b742c585930b6247fc2918f9707ea05a42bf874d012a105436b853b09ba1bb4279884b0c5e227c383870501e21d5c57240f18b3a04441ce885720aa110c211803b1c29025656b8c7f0dae4dba004c4530b261b74981930b15b21b5c2c980950012291204ac5b118e500261ce814f022216742c9853b09ba1bb4454831b087e03cc078840b113a212c383861b0c3e163438984f3081210f43c98859106a203c42d87cb100a05ec17d82fd009602540cd82e300121e34920887a88170e740a781110b3a13742c9831b0f8e1ffc42b817b05f60bf4205842d085e10c40cd880d09ba22a42c68713102e0254004878d08f249063f186410c9607141ab8283051e0dd40b5815504863dc2229d30b0b2622a486d93590a7612f45698c5318ba28fc62a859d0222163436b86210ed2105492084529b7f4dc494184f50b2622a419f8c590b26436c9858add14924d0c64c859d029e0e742a487690e26480444e889f22f6481464e877d0b6612f426b8c8326d632342c783bf08ee36fc42d537582a64dce23f8580a507326c27a859325064d6698185b2a50713d42c9928326070fec0b8528389ae324c19f84f526e232942c991ff0a4616c463e88a918be1c4c25e930b15c60e740a78a4f0a7a13749ac842d250632a49b992ed01622ffc1df9302a5db4bb40bd53738cf21a0c3a883bf17fd4a0e3ac867f25054c0e981874ca6e30ce462684f526160ce49b88c46a617164c0a8816b07f64c2a9b8c4f50b2622a419c8c3d15a23e5c1fd83f523fe1b74982852302d215fc3a68c4f26df1d5c1d290689f2f164c0b848a982ae0dfc0b544f591523e5c19c84f515a20ce419f84f518924ce60c58a3c89eb0cfc27a8f9701de4ce4376831b262e4db63b4876b193d4c1e42f88b8a3ab01848ea48a9a60e1df419f859323fe14d42d984bd0b623e5c27a80ef06720c6c45483bf09ae4dac2c686d709ee18bc44f8a5921ae4db463d8c4114861da4853536d8b3a))) (q (q (ReplayFast.packedGroup 6 0x35c25d522d8ede48b29cbc04f026e4dea925c75724954e5629f84c50b51025e073809700414e4e29f91c2a723151431092b2a71f2314463884710e6127428685a8a71b19fc3c986ef25114e2e2a7807b020a05129c4c10324713c1672e8f0504d63eca9c3c2810479405601d85f308c210927cfd0171f3e1acc80a53858ca617ec1398670a707188c3108b72a70306fc1d48f4aa6ff189c59a50d58206140a6f2c89510e137765a786211689376e6ee81f903da08146ed4ddd9bba07fc0f38de49bbb43546ee4f119e22099c734537da6fa3c7473b825d1f614df69be8e6104b638f29bec26704c23c228fdc39b037e3d7259bcb3523f62cdc5f3537b806e022a77dd37b1df6394c1298e389df7096477d537b9cf23c7c1288f7e849f093c12a82671dfd093e72b824f1c7d4de60f381ed1e094dde4fb862113913c6e0c588e49e0f3c1c9bb8f2304c63c6a9bbc25b04be40b2783cf071f7e09a47d5536f8eea4cca9b4c2ab03ad3bee1358efaa6b303cc1a2533984360d12993c2651f094a0e1ce839b15853c067808f2d049a3c3a721ce431e5a0994787520f9e2239141328f2ea40343c432c835f0b013a167c48fc504963a128cfd3310e11465632c823ca1ab07cc775482397da0c9c51a47078bf606d2306c613104515962c8854b23fd110e30686f885c71cac1ba91828437086c19f8565141203cc46988d1241d086e2b2870705c6086c221876b15c5110e10d870705c6435422191918ed6262286ac70705c6086c3b5898690ff1d6c65445bd8e9e1d4437a91908887483c079421b8aca03cc19c8443081a086c4ae920f15a1086e2b2821b15c61c1c1718543088603cc43f886f10ba480430c886d107221ac420841315b2161c86a8ad7233e021c9158adb250611dc24b80d9015616f457050d58e0e0b8c10d856515c6150c43f886f10ba4354900487f8aca1c1c43f82e28437110c079821b08760544206921f241e171c212421b82a2110c20680f3243e465410d85f3084a116c070520f82a2487c55a920ea32b03cc55a9195241f11cc1fa880ea32b45d4043896c8ab71ba4907444381e6165422185010a06041c38382e30aca0cfc19c855b021646548c1935f00e2015406c52d98b0e16a2952c5c70bb21b6a92ec5c50bae1b6a90ac3c108e5465636a80ef06360dd41fa837f232a497490a86ed12c22574239525d9312261c23952158a860c6c38288a710e61f0c09a806101c212f48e1c5890b51156e07985950886140436a85650e0e0b8c19c831b0ab60dd41fa837f215646565698ae321a2370638988848ab70ce407985652386165422185010daa140c083870705c6150c2ad90a7114e21cc4ad887f95b22b843dfc587099e16a22adc989130e2b8c55a880e888715940798525088646545714443867203cc2b2852523861bb408780f30a9a149438382e30a8615948cf919511e623c42218171101e01c42ad886f10ba435c900455b8b2e036407080ab018a12f456d85a9085a156c2ae887e88871bb42ca85430b2e0c6c1ba83fb06fe2b4c2c48713110a1b5428380ef088621bc2d484cb15b1110e376810f10ba1efc90081350892110c6e08858a3874654568519f8a9a149456b9195a15605441fa9134a2eb067c0ce8220a1a32b8c3768ad09f2f00f402085029edb170434a4ed383ba1bd430987529c2b01c407045658e0e0b8c70a876b1eda3b4c19f8f97149a15942019327070628fc512839d0cca19cc8324565867e3e5c38382e3149a234c46885891c2a1dac7b681110a8203cc1c383f502e2203c0388564a16716542804f978e0e062c1714f6d8e0e0b8c19f833926713b8e332866317453b4e76983fb0e0e0b8c70a80f3067e0ce40c588d111a605c4407807111a2234c0b8880f147a3b8c1d38a351e4b030c06c4ee38b1228f408887550a82159606c80ab0186031451a8a4709921a0c2d4886b0f8e21042b2817a9da71c1c171833f2691385638382e3067e062c5274df58b2a22a2383c0f30a96164419f8339063647fc3aa877d1c2a1c1c5268ca5194e043c2a486ed0e1e3b4c57091c7075645d446186d510ba1efc40185010a0a1c2417e80ef0c3206f409a80610442436c881470786360ce4079854b0b2247fc3be8e1526321c1c65481670dda262c4c6854b0b2247fc3aa81a9097a041c86d84d7101e31fc6458c95236211dc216889d108201c49284707867203cc2a5859123fe1df470a81a91bea1c1a769c54b0b224da26fac31b067203cc2a5859123fe1df470a83f90352135c6fa4e8382ae05b26fac54b0b2247fc3aa81a91d0613646fa4ded8b1e37b2741c6ef236222748bd8e829da3158c24e4e838dde1c3c93791c70e6a25dc4bc8adb0752374c5fb4df58dde31d46fa858f18e538566268c4b189e38ac6228e150b1e310a715c4d7035138566f68c429beb152c2c891ff0eaa49bc6f688c318e621748d84ded8e1e198c2a5859123fe1d540d484bd08ee49bc460883922da37b424b4707a3fe1df43aa8ca9194a1bbc387870721b6135c3998c7d1912324c46288470f2537b694687249ba7490491d90ab02a2060c083811f233d296636d85fd0a051f362b7857106dd1106220885685c703cc17187cd02e31654083817092bf1a14216847724ba1cea4adc595230511ce92084728f9b0b8c19f8a4b06723124087898112fe) (ReplayFast.packedGroup 6 0x30c03880d8a75707b49d54f9f8e3e3e7a926c541249902562c78094a6cf02649b3528f8eb24a3a96ac54925a912be2b684aea2d714e48b552178a72485a0e9c19f03a54ea612593a8a83317c43f24df183fa37c26bec79b1af94fb63b194188c37164c30d53bd8b0a4fb21c9c70f07254da6305914ca517184c9b4430d80b60c32369c04f277911e62a48478832b04849454035832a00d2368c6d10ba2172c34a86d30ea550762cd884ca83704548cc53eb8a964faaa0cc715071e1cd29d0c33b02324e8239ac6e90e69505e8d484d110e22254364512589c644928efc6d723be13ca24ec4c5085a1272a0ac4e30b2a50362c084af813612ba3f0c6e911621f8222ac05308aa10e2446c4770b1e2232445c88b092d4fde0ae817ea7cb04540a4918123994efe20685d70b8a1654a06533588ee4e92961c7730ed626ea92ec37701293ffe8028e6d09263ffa3c6c1510f1943560a893a6a0fb0e0c13e484f81ba036404384da8ceb41f433a92a3109e0dfc2034675a0fa19d4856c383080d41f683e838307fa059c4278157076a425e0b685930efd41f62e280110b9a005c882867501064a8c10e884f235e0dfc0ee83b107f919d62e285d3081a27142eb85cd13e242b42e285d70dc219d44bac6d712f919d648985c5002244142e986751e324efc49889750cd242324f8c5cd0b8a18da4f3c5c50bae174c2e690ac909f279c077840d138a174c2eb85cd0b8a25944be83790e2616344f88755215a1b5c29d884e9b8b4cd445c49f18e2610344e2897d01de174c2eb85cd0b8a4b444c090ad13d314dc2c686d70ed6213e42784f693cf279c1c1893093cf174c00e89f113d2279c12049f18022171488289e7a812279a4f4c2771261279e00885d3003a17141c1827d0502090c88e833f01064f941fe472f8b1e1cbc49bc37502cd24d649a86630cd224da49ac9dd0cca24d24f1c37f02ae0ed41b649e18bae171437049d5918245b439249c58b2a4352094c3a524950026a04840d0bae17142ce80090eaa1df423489d30252279c4ff89dd1396280425f8477085a1ba42c785450e1e4a04342895713ae1b644f684dd0dae105496184f3133a212c1db885702ee4152094c5cd0ba6274c34885c508d218d43aa859d138a277c4e089e113aa18843748545098e19fc216926f1b8a41f446185ab2416114442c91f9025223724e2c5cd0ba61a442e28635081a198c4e2925d20e227bc4e389f113c618844f450718a96164428049e98cfe422a4e2c5d70b8a13ac36c89c493a710442e9840f0b9a135c9fb84b4938b198c2e285cd0c6a10342e98691138a105483790730c42281433f89e8938b273c4e989c50dae19fc84b49d7881a175c2e2854b0b225032234c40d081e17342e2855109b211a423580870c6d00262eb85cd0b8a159491986d90c6a0024008801f003a005c83889df13ae27043b48621236f1b5c84a50718cc641c48db89c7139e1b5ca09c769213546de331841513de1da48db5071881a41dc83786bd1f9500262e285cd0c6a175c36c840d13fe27744e589ed082a1b5c83890790c4e1bfc4938009202550461278efaa81f10342eb85c50a9e503636d8500a8171c842c054098b8a174c33652858dae4a12a03d07b1f9e1a8c83e53f781961a4c25953778d2612ea6f4d37713e921a66ed93f710d23bc40fb8de883df07bc79f5405881a103c2aa846ea8074c0c8634f1b9e3627d2a00c1a51df609a4127436386c616029ffc5a309ca103c9fac6f727e94ff69fe84c1099627129fec9d5098a270286ac54f21a94fee206840f010a155423553f99cb639c41268e50a7ef376c6fd8f0903ca3cfa9f9c76f27e54fd608c853291cf062c47353f38bba1da44fb482f898e47e441786c8a7e302fc23e84b4a7df4e6c336864f0e954fb629b85a8a50b163494284f6a7d7164428143938eba0e4a93ac3cb24e91c9e393855f0e5d48f62a0923ca75b026432c93ac97630eac1d28bb0a7d3002c00680d4a217361c3ad8d8c90cf012c8854197832e219a9f3c1a10482174c01053e5855a03629f1c46701154f86181860f03ad4f7e0fc825d16694f762d1859f0f054f6e2fa8219007206da9ecc7a30fb919c62e48670a76b092c9da53d7876e0ff2989d3130359074e2e681d300414b8e11992e2a7ab2c0420a8afc8c8b191411753d380ae07529e8c6430cd54f3e3ab8c32a79b01440ec53cb80a207529e4c04700c9192e324864b0e5b4c1c3965131a2624f0a989d31301454f1e3d680a2a78301249e053c58c8e08ba302c6a90c0a18aa9e1c04b054a4f0630481c4a0cf026434b4fe590c61fa23f6c7ed05ad3e5630990f4834f00bc0d34f878c460b2c1928fa0852b0a547e18f71053e3f9278ccf19203a07e47d34295852a419c1458f86852b0a1c14a8f94a77f080c0fe8f0e9be307e40ff8df0a77b04dc9af53bb81320aa411f53b98062105c87b80a4a76f00a484f536b8c0a4daa9dac091275d4dae2f2936b27654b6e3268613095a4b6a9d9c02f213d4ec622e9102a75f191c14582db0fdb1fb411753ab80964eaa9d6c2b1047d4eae303910b851e0b6c88581c4a7530244142822ea74f0ef43c653a5885a131424f49d793b2275c01053a38dd21d7c39953a18aa6051a186c5310e961d3430982b5061a07729cfc5cb21614e760be8404a737193433653998966)) (q (ReplayFast.packedGroup 6 0x43e2a57c6270b16105437154ad81320b0aa55c3b5080542e61da90b8a6930e0c0b3531b991a4aa463b52e387060a02943ca3f149229440a78713074a47d624288c1249532ee36b8c46845726741bc822b197537161d188bc999b132c6e2899d8e262672662d24b0e1e458c4ce4cbb902a0d5a2adc3a50ab5279616192e3058126761bc931a933719a4397485b90b6331463681152836464c4cd899d193e1bb491b8387022a43342c38ca7197613044c280c913ca4a8265dc541117a1c5462e499d993e46ac8fa8166933704548c9941b235648dc1c38ccd133626746578cd50b0e15043748715117a132c65d924da542450a662c85b18da331464f9349249a15049439493117221cc96c84cb18f54a1e0a89287226a42c2943c151226a15042c39286a69349342a085872356332c65d8595099616a49a4886ca6631ba466a5287952e351c85384cb266149362a0858718f61b5c8624cc5993e331492686d5216216542a689851306140455a946b0176037422e80d8a49b331436a90fb216133162a091ab198a4934a4092870dda1c1444f9349a2da4d22a54c0c921994d26a499182a50f46aca40899b133a332c97c8ab508e6203c1e0837524463352926c5410ada165454b8ccb214e229c43992d9098246346b64cc58a8246ac0a8934901de48f42609481250e49343768cd5198a529e1e080c903054d262a091ab2902312c3768705113e45b4a49816699db266c4ce802090b731b49a48ae1193e216c19d91db21621b7408c858f0a8233b43bf90ad23a619cca53909a99db150442d833b23b642c408c859d0b1e52a41bf9493115e22e4439885325b2132c8e98ced1a8e053c38984dd09e6120440b54a986760eec1fe54a78cd252a2a52c5f90a15216e42d8c9ea913522c98b485b8b1e1504a4494931172214c8fa80ef0206216a8fac541292622e443992d9098212f445a885d10a647d44e285950a9e50fca0785fd0db617649c4815302aa473407051f58a82163c85891f50dda484c382831b25462d3a8facccb294e33142798555010a10cc8fa54898a82163c0b380ef02060404a5292d9097a1304a448555010a11ac2198c90a7e310cc9f854a997ba43145e554a79996431465d54a590da18bc42dd1d7193112168b6862f0b1e14ec36b84f3090a216a862c4cb082a43142d45349a6922b82a51c59528f552862ff86daa93f0de48025349a692327aa4ec1570e364af4a4b836f0b02195423f868f28f6052a9b2d39b26ca19b2a4dc37f2926299ca4cc8af074a45ec92554978b461c6c3cc836ea92b19a484d549386ea0dfc1c18c5d0b1e1c4c39594918cd22eaaa47c32f169d42c636b8c98839f073c8584485890a1c92a46c10302cd522e07781668a0f440c28354899932495c63d54878daa52162a7943ea5bb0ce496e548384560d5aa40ca4d064e312aa3fc339235d51f6081945311460512a3dc157070205b2a3cc3110e05207e166838b0d060fcc3638895103d51de36b944aa8eb0cb4521547397f245ac5f951e187e6478439354718d0620d492986c4906b1a0c41a516f8aa2134c8b7546fa3ee1c22a36c2d505a62cd295ac55f256951ae07f8107004151a6380946786221c92a1dc477085a50eaa32c1a1249d518e1e882c2a63b0f2c38d931ca8c31b5c634545f8392047411982baa6ab0de404a531d82ae0e0498e4ff18b9e06842ea93549fdb05540b64f739ee63e147f8835120593dce7f68f7f069a3dca7f6c353069e3fb2a2ecf7b0dfa3e42a2dc2410b824412a2cc40f09ca14ca9bac01909d24dd2a2bc1a305da175c8d051758b8e173c31a91748dc714ec3715455a29a17bc3385453938a153c922943e9ee310dc26d4f019e023dc412f82471f213dc67f082531ee1486e291921a83a7074c0ed54518af2432429985cf0871513e63d867f18e938a670b905f03fe3c9a23ec15508fa0282713ce2d1c4e097c71443158346067c18a532784964c9a7fecffd289b0f9c1f68fb89ffb3ea41f490089f573ff41f383e307da3eaa7fed44d1f360fa47fe544d87ca0f847cc49f1810a27c4a02446b88e211ac2f98428a4eb1e2493a51698aaa05140a380890681216e26e858b10b501b62a2858f082a1b5c035d16908990006035800100d91c0e381850f0e1545ae266862122d5512e2c5853b289546ee37683210dae46eaa25c621082a1b8e371870aa577053c95d5449938a50fc9c59244a88f0464041833d02914a1629d9284a2470f4437b8119067a448aa22c11700ee0512a21c10302d1510603d806f249d50fe08190f8a8670e3c1bb9432a15f0f2485752258dae14ec37483992866492c1f392248e5f163c2a085a910da45b436b923d01de1cbaa1ec0cb24cb1354932543b8dd21c5433f9280a873130c23b86630c4220eaa1bc6f70de20baaa16c663285a1c9aa1ac6630c42133423b842d24a950ce374858b0dae455a8ddc53b1ae246ec98b54318aa2134c2d7542f8b1e10548ef537380e610d4236846f09aa14749b9542d8a8a133445a88b710ba2254a16483b8a8a163c36b8415256620ec24b542d8cc6188438583ed0d9150ae2c786d7082a461c90c84f2a853135ca1485210b5d50a6065868f0971437e28293eb0daa104c38590df0899509e09083cf2155509633f84c30d89508e26b85af0a42149425a857d02fd50862c5933aa83f) (ReplayFast.packedGroup 6 0x100a3e7c3df10b6497c3dd8129195e53b4079831b0b2603bc2c787cf28f6332c0b6865f02a60a0401e81088f9f329c552870f114d1eee1ef885b176e0e0c3dd877d080d1eee1ef885b176e0e0c2c98e8302520f7c42d94e301de163c66286d719f2360c54b814f074a04343dd924b1186231c92f920b0f9e351c0bd80ab01ba036425e84d700c235b409a86fd23f1331609492290b1e03bc1ef885b176e0e0c665865f0b260024140816d033a00f48644bb7825232bc1ef885b01de538c33991f5198a1df420083bb076a2edc9eb86d717ba2a5c334832720494f5e339902b21360c9c3348a2e998b03bc09483df10b632bca7191f50b263a0c5f44aa5954a1c3ca5b4be98b1e2fa436b8bdd19f233146c151f58ce6163c1bf9493216222e45f488530efa475c84d8f078cd22f72094ccaf07be216c083907119aa0f7c42d856502520fe42c9854b263232bc838877d1d0619cc653821b175631748798f0682530f7c42d8caf20e2041c0948cd58706497c21291030bf20a02094c3df10b615943be854b277e041c2c98cd502523a0ca408a4d291e260c5d58c5d06f2203c9eb8071025e004c972823b1bd533561ef885b0aca1df42c981291d0619cc5d58c5d0cd2527a094c37f292622bc8bd8ca702523172657ccd50db92ede5db8713195d2fa62c7859d273e332c3348be91786053c8fa4ccba73e4a146c18cf9074a27525dbcccb29322eda0e7c21d039e089aa5bca97145e526633492848f771eec3de917b0c5e492c8eb8d82a82319a4a084cd587be216c2c9854b19aa4c647419498914f04342a4858f194e1ba43828567114e19a43e18bcb166a018c09a549987be216c66a85930a964c64884810729320a042ff821b223952668a3859326ba05b40aa824126c22eaa9aac4d708fd451e2e0914699ab0f7c42d854b277e041c66a935507be216ca48c59307063a0a9aac38307be216c2c98fed22120a0483e819d0bfe05b4864911d0db6507c896c5d10485442676e912c99ab0f7c42d859319aa3a0ca4883df10b615943be858f273e33549ae867309fe1b542c9859d0e4a22bc0b6814d02aa4a1c8849480a50f40446d892f11ce144269eb823b07fa4d841c389d517d11b3636687210b824afa66ad35d07be216c2b286730efa1b542c7837506fe524c1fb8889149a22bc45a8549101a21748538cd52922152436a9109291e39c47d1870b27be3c5a884d39f22113356a4087e119a9442618781c918ba329c972814f074a0d5a3cec79d221252dc94394ea9dcf3b9c0958e1c9e0f0e947835287a50e059a9a0cdd927b604b477249d58e1e2752943c6630b2622a41c18673250e03cc98c83fb0aa2426c31e86d72682423a943c663250e1df48128ee9213604b436b8a48a50f4a1c36b8c9d174e3164a4c9354a50f198c2ce94e9250d53aea5b91090f3a53ac2c994ed02d615fc079831b11520d14a7794f18efa0eec8f754efa162538c9a4858f29224e7c2b386e9194d53b6079859307064c641fd90b10ce6154484d863d0cd22cdc84a54eba96e1e74a758166a3eb0e945f491f517b953ae1c1867321622934a4894e99dce539e0969022a9cb1bb43748b5ca9c714ec2a48a96a6631bb49984b678e261c3c5b34dd9825a04bc6ec54e1a01605e475d54df9e5207d47eb54bfa97e292aa6ed4dd1495535e7d190190d524082884c79d07be216c33191090dba03cc9a4867329ae426c36b8bdb170a536e1688fe2a9af43ec88454d585a23f5a30fc38326c6187aa5bc79d0db9526e76e94b6a2131e741ef885b0cc61b749a4867326c6408c8848ee6a73f1c4c3878d06a5931bdc3a84ecd94ca0c9c6564a558e264aec96449d593aa492a510cecd14aa0c9451050658d9e528276ec5c30ba219b2766c327065e2d626aacedd0256381a5c9c37905a23eca21bc0c5086d1e762c7879d0a9615940d4913927d6497c3be84bd09ae1b5420985fd22061b6c212939f02e200ec1ba83fb044e2e4c3318727117222d441f885d2722125c23b8a7d25aa2dba5c9c3750b1e524c45a885d1726526c5524b938a92523c3f087031aaa189c5c9479da69219cc1ef885b0cc61e7477481670cc6442481283f51fc641940bc8ecd29aa387c0958a4aa9ab035c7489085091a1afc83b9015211d44260968a4a8f3b1e7487dc3fb02cd1e760b394d521f61e7420d86db0d96176497c840d0daa0f7c42d86630b2a0dd41fb8727116a217452590a725aa31245a69109239d53561ef885b0cc64d2433985951152535c1fd8171043618f49c181b31fae4104a6a8f28a9af1dfc1ef885b269219cc52581670cc60dd41fb94d718b631e404a8621099a22dc44a86c30cf2536ca6ec3271891536e37b94d9a6021d4aa6bcedd201604ac0bc8e071d76035c7388f9f202e40542469010a577167495d4d458a7615146a254d584b62ea2a69c1191891534623b84c10d0a4e3c39c54cf8ca608f2a66c4c125b144d689a8a48a54f17ec88244838a82161c2414567a8ce1c1205fc0bf254d120e26e923d23ae4a1424191650acd532e51f899d1449532611a836ea98f17fc88e54c58026203aa61cd0319ee492ca60d16123ad52fe1978b4ca97b316c1d08bfaa9770efc20154b98b2a141e87d8506a96f17dc36c4437886e12eaa5ac5950b0152ce2c78c5b19462ea4662c3a5198952c62ca8a5994b2)))) (q (q (q (ReplayFast.packedGroup 6 0x27545108a65250a1c4c5b3832f14d529965c5832f15352886331925f08f218f422b901d250a188c5c543c3878621344ea83a514c60cbc5b043c3a4be11e41e148a58b1e04a433180f30dba21542c9840707fa1df4741858f0cc60e1c4ea80ef0cc6497c23c8457250a327242ac0ef06ea0dfc1c18727214a19cc45c8e8f10a63f843668ba704ba092c79688551f211b3629d91d687870f0c22bc6630b1e158c3898cfd19e2133492d43c38cc6163c94287251a962a6c45c88b5025e20cc42e845682eb025c3ce81290cc603bc2c781750d9a288475e870d0e2629940ab88a506fe426c3bf83f920c64bec1b7817901d23b2c08490a526b200f437b83c3050249a495e48a58b1e1e740778129012e05d43318ebd0e2629940ab870d14420c6c3398edd070622941da931d06de4bec139865301d219b4084922905d616fc2f7803703b21bdc43492bd170a369ca258b7309aa0382532c79b19ee29945b191d723a24b5275ed2850e4a2a545c288b510ba4b52452c67307061dfc75e88a5070e0ebc4ea932f262e35fa75ec77f0f36100c1c389d5298635fc389928494431b340ba879d0252198c51094bf2045288636681750f3a04a43398ebd1d9a0eec510902b0e8e409c7d386a9203a405e2f78caf22993b36339838307f93af63bf90ac82eb025c3ce81290cc603bc2c780f30d9a3af43bf8ecd0ce6408c80b912b07760ed40ba512b81e60ff280bc79b06ea1c9c45c885323ae325a766c77f01e61e6c1c183fd07760ed43a381751f4e409c3548703113e18bc8b691d70e4a1c4c67b4ebd81e6187c20346cd812e1b720bacecd02ea1c4c9428cc882eb3b341938713250a2a5204bc79d0252198c2ca8107012e152c2b2817526320fe475e90170d9a41c48258fe122263cb412d925f19aa18f459b908c8d9b041c2ca8e830d992dbe92f84d716dd1b36a6382811112531c8a3866302da055412086cca04315943be81a90b2a198c26b828102da055412094111ee62efc6f68bc6a02f086c0ba4ebd8b2a152c98c8673221241c42fc866d0ca609dc10d91129b6340340bc8ebc8ca317e4328866c989f29441938c4e9997188442e870a8d9b50447b98b9c82eb15943be81a90b3e041c2ca84e30252198c92f84d7039e05d431e86cd1d0604a433184e30b2a041c2cf85650efa497c0d484d7039e05d431e86cd0b1e36c4665908d1bda27541d2862119cd36c692f863d228e531c140816d02aa0904a088b35166e40641978a248d9b0dfc1c1816303661b347f0908d1d1e4f7c79646cda28e1b342c0847f0026026c189d37b01b105d60948107039e497c2b2877d0a964efc07f85950cc6163c0ba83fd070e27546658e830625332e83884250be603c48464313a28e0c4c9ae816d02aa09049b08bae86270a0483e8fed033a090ca0f8020839f19cc8848cd520e105d692f85650efa06a408381290cc60dd41bf838302c60fdc3938673117222d4419885d02ea41c48318425220605e42f98ecb01ae089a0bac1a909ae497c2cf859509c6451c366858108fe026c06c806108ae31fc6f68c74812f05d404b879d0252198c2c78313068a073c1c383bb13aa328a0e7c1cf2136229633983830805073e2ca9109264213fc83b8dcd0b1e316c748848714a905d60ba879d02521dfc2d1809707f20fec18d80ff020e16542718313068a1bdca4e86f70b4616542718663176e418c45281790a9a3b2c9df85012316444c4079457050217540e74bb78dee19cc76e93651fda0bb42e085c50b8e17ec0b6811d04ee15fc18c824305561d4a0bac79d09f64efc8a38129221213fc3bf85a3012e0fe41fd831b01fe041c2ca84e30cc60c4c1a286f7114a531c1408bb702ae1c6c95e949702ea50649b94bb7820e22240e7cc5b1ee606840e748a58b46198c2c793830c7a1c0c82c889f114a05e48b688951d8e1c9438687130ea619e4a0a86c302ae133467543138436025a0e7d4c50481025e3ce81290cc6025c0e794bf06265372325c3bb08090c4e856947f080a0eeca5941cfa04a44248154175a5f6525c0d18020812f1e7404b94bf03be04a43bf94dd0dee0eec331858f07be1674a3f83fd06ea0e0c0e786731d1e418c6e48fe102ea05e476593671f22092c325828701221fb20e7c77f29ba0eeca5f83fd02c651fc37b85a3020e165427184ff09f64efc444830f0626067c08e81cf010e4c0c06c912b01361c5c2c041cfa97e537463c866307fa0dd41c1872726ba22e445a81cf1066217403084578a8a1884266919c812f1e742ca81290cc62edc2a6809708ae408c28086732226106c1c182770f77194c33644578efe198c884845707fa1d1ca6b85f12295115e3dd8fa2812f15349df877f0b46041c2ca84e30cc6021c22b90230a0219cc20d83830cda0ff40b680d90baa1d148c5809688af021c3bf85a309c6198c0b99109228e3e8c3dd83fd0e8e1d141dd83bf076a4084a6b86ad202e115c9af805b00260874121907d26b92ede3bf8663176e408c7d3867307060ff43a390270d524074662c5ef0c6a32be2e4866c976f1dfc33191091f461eec1fe87471176535a3ddcdb109fe40442c7837f07064d747388f17090e097452a8bc0825304a485887ba954b0a0413b8403114f194c1df82428f9f18f484a8673292a2cda3ddc7bb02524d641ef885b195e53b43e7877d0776) (ReplayFast.packedGroup 6 0x418c43c45b18dba3b8ca7085b10b1647fc07886fd1a9627528ffc46109e241ba6a5c62101e20e9462945b1993a16c46a58c7690f3002492742138b264c848ff855325a2164c2d7877d2742084c08c833b0292018407791db097a16741fe8387076e2f6c8e790db0c461b7431e9473059621e47ed92018dae32725edcc99194e163c5ed431582aa15e408c831528b222848b851ff8aa6511a763c5cd081e174c20893768427040407d80ef0676476c08c81490b3a0e0c1fb81751c86084c0d98be91d8e11742338ee3239e188c737d4df1cdd473e5a5884d16a539be80c8e6f0926403a763c0ef17d2167431e80d716e23b8c82c81791d8d2dc6310862316e221345ba421382320524030859d25fa07241098be91dc651cc8e7905907420eb463051cf8c4203c44268c76a0c7171c2e7819f033a18d410f4ecba62e325a30fd1cf012e3b2c19d831b0b1e187c0b380ef192e312429d86ed265912162ce814f0e261212765c61f03ca0f7c42d8663239e187c64b8c5b0e26522c9424bdba49614eca60461f97b6473c36e83df10b6198c30f4e43862e0c3c37982ec97b70fdc1fd91cf0dba0e0c1bf8375012e0f7c2c7936310b605d4331872720c63f8445c817910a63b2c8ff80ef02021b347478bdb049609747c88e430132516a8ffd2af25464e0c31e908ca39f025ca46809723fe27142a7943f0bfa1b6c95f86cb239e0fd43a69200a39f27142a7943f0bfa1654a0781030286051c01d8117239d49a697c9445239f16548e7525b87f65232900c097020637d4a468383296547fe081854f23ea4be4a2289c50a9e50fc2fe81030b2a503c8e7c6db0bb2473a8fac103138a514ca46803b07f6050a8f6c103138a0cfc0a180890076514a8f4c0f3080d475e3108ecca3a3117422d8227233b010494d48a981de22a28a5c423007e059a85ac653048541762118421220600ec2f98226a043403c9318e049d9b1ba438a83a5240d3b2601e911c9d7b119c31e4e07855a1e5a6a5c62120b133f62e085c30e4133c607482ec99ab097473c4cab84ba39c25dbd35d1727440c8384b8b8d961b6c2df86f896cf07540eb805b0c292d8618088bb20e12a960bc849e94cb05541204a218a9644e492293ea914f11744518424914b1524086813490ab055411d47cf813e090a3cec4352249118682e81791d910b863298240857b06740d0827682eb0e0c33941299bb2355204bc79d012e05d4230845705c20af436b81290cc6497c31e922914922d2c63b841b26f6018c70d45b1874a0eac65545178c462dc2170c2e10ce50d662bf816c85c30b849ac83830b2604a428b816d0afe53c2170c38302521f3c85642bd914a03cc36b81290b3a3164524814f10aa1c4c331858f06ea1cac45b8895115e203436b8383174e03cc92f8c770b62188426683270d861b2465d8679058e2fe41db81c9057a0c3c11482e106b1229607981290ce60e0c42ac4070f9f1df428bc5930dae48a44ba8c5912f6327492f8c7702da1334a1d90c9191a00dc26b80e088c305d49b1809683cb101c1fe83b50efd073e20383fd07761dfa0bac0970f3a16540ba93210daa41c409481e52226041c0d483010aca1df407f866324be073c66a84d7084a16fc2e085c30d221c84176841b1e5211841fb937d1fae2cd40fa83f929ad11863318107039e06a426b859f0b2a138c810905902c605e42c08ec7013611fa20dc6231bb9079608381290cc6086c0f2430188b647b20f2c5650efa152c9df86d520e206a492f81cf09ae440c21285bf0b82171c2f98691043e089ca6b805101ae1bf44078ec707ee05e482c41758f3a165427180970daa04a433181750b46106c1bf8157076a1c6ca4b92fb06de160432e847f08c22d34a5f862328f619cc0a581e50d1e0d1418092bc88c30dfc1da821b07f9106e3ce8175012e03fc08386d50252198c28b8b4d297e188c5a6859508360d141dd86f708c22d3462d897f130216543e7880f0026048c5c98ba9050241f488e816d0b82170c874824303a3074418c47cf87060feca6d8ba888c30eec3398383176d106e2ca87cf03cb406431e854d0a02444c20d84611e2e18dc70381e50c1e3d3a3e7c673223e0e0c7f68277114e0ff228bc21b0f3a316c389814f02ea25fc4c081290cc6163c2ce85170ce62ea41bc899d115e203442a83bf01fe165427183fd0b62507ca6e87cf28d5215662d814f17f652f4a4147cf8b46072405e830f05860aec85a92008b634a1c7d18e7104ba3c5c30087fc8a2f086c2d1897f130216541c18fed080e0ff4a35874500e2038406c80c500b2015489284da82eb292c2a4879d02521dfc65186e902ea0dfc28b8b4d297e188c384889d22f6492c1c384028a2f0dfc1e1c21b080d05d665186e90efe1524a598c5b074a42b4925831b0436230c5a6885d23d1025e3ce809702ea0f0c22bc59326410f0e36e88a50b2604a433183c30efa47fc2d8909b0a461f3c9f783831fda17ec55243c38b1e03bc094866307860c6c22b859d0dd21c3c42689d5074a159c2a48a6288af0f0c18d88a5025248a433180ef24be11e49bd845701c24a1425e8b8b1536352c31192d500c6145a1e1c6dd114a164c094866301de163c42a8a212136408c3be8e830cc6163c2ce83c29443163c09486630dba2154452859301de19cc856877d1d06198c2c783fd070e)) (q (ReplayFast.packedGroup 6 0x49a23c8c0010f3e1f4a371c157271119f631386e2815f01d405780968cf71e3c3d5461d885a485a289c2d328dd13862a884d30b59137e27988510c5e437444f90b68933188c38144758cba11fa057d25f08e902b6261866308ee163c2ce814f0e26461c52a88af117222d428485110a26137c27088410c3e20fc42e8701093e19f433d84970932187405680af10c200c43c844759b3a0c0486f84751452290c23c86630b1e18842668a391476338c5249439082a1b5c41d8a2d2566158c1bd92469477298ca1c8a60947318842c7925d2856414c5474a2988ea437c6ce83010b26186c26b8781285243e451d8a7f14ba28e436b8ce3072a28a41bd94751cdd28ee33184cd225228ec53182cd19c619cc7e85129a8ee1b5c1f3942ca1f311e4331838d06ee43e453f8a390dae0b34a3a91e0a1f3163c92e88b7112a198c31084cd28561b241668a3a88eb437c6ce83010b26167c27191491c5643e451f81570e36160423a816d06ea290c0d484bd0cc6163c2a28621285a1b548388a47082643ee2169166a1f3290c2c7925d1c5615143109053148d437e1808a4ca0a710b423b84cd115e22e44208833093e47548fc4d9d86022902687c6ed285d338e2c9947a99bf1b5c5fc4cdb8a9644e266bc40f22510c060c48300976f0c9c61f43598b16188499d92170c5e145444f91b086030c041ac8b6182ae49ea1acd25f06020e045cf8c6d0cce0dd466b871b16c20c9c6318c3f0b1e188426686f7078e1d4c33c86c3112220e48b687270e561b54a30856306b241c25b0c30119ae1c6c1c08b9f18da199c0ab8c6328ee18842668c690b26167c271858112d219cc5cf921f035228845b084d7176e338c7458f29013e09447c64cd786020e045cf8c6d0cce15243c08c6318e2163c38786210dd251a42b294609997134c219855125d645ba226c85d24161c2c946844c860306241804a658dee0f443a948a5885a437a2b3c4130daa41c21acc413092d0c06180866318d90c062b3925f060251841ac812d025e31b4631916b18d10d6692f858f0a92299438988a501de0d640b34a6599b6337ca3b8cd6914b1c9494288b51a4e332c6874359a4be04342a4859306ea299439384d7285222bc45c80e101ba1f1c3e18061015622940778169029a43ec0bd4301a4be163c1ac82450a92164c2a581a9097a135c42a8301065e0c9c0978b4318a231b46318c67187e188423b842d24aa20bc8fc867d0d060b5c4158bf10ff24aec0e4878f03863672180c59324be152c42a81a909ae12f49df830106ea3fb40b3817116c2338e4b38c6d18c6319ca35862108ee10b492a90190d060d24a0f8bf08603163c53286d50a0243e46288c6d18c6319c01f80950c4211dc18088af1b864aea532c58f1ae21c9c28988b510ba1c2c532847714aa337c3108cd694cb34843108d0c90ab442428090f9007e4b3a2b3cce3229231a46288c71090a0e94460873486b32e7c1c28359065e04b40978b4312d2259c628871306f219a49428c6902e2203c33980711c190d665cf83850cd229941ac83430ce640121acc855173e19a42b386f707a22e7c5328669070a0d6433986dd28c2412a532c37918a10d66339925f0b2605c45108bb706b21d4c344816d14ca50422b3d14919c6163c2a494610ace1ba46384855a4be2e7c1c286690ce6414c42a86dd28c231a4825947706f2314a42ad25f0b2605c45108bb702da2154a0851498f021592671c70f0e26338a87dcc5107422fc2829ccdf182a053c1d0822a8f331e640a54f6386424c5a795c6ed06421c1278cc5ef0c6926762c7899c9dcb1b5c394422b8e26163c1154e6f8cd20b148f04ced8c4213343634caf898602c441a4be9898602c40bd927310692dc634b87cf02aa1602426c84710a1187e23b8841102e144445f409780ea025a2d8c0e1095a0362111c5bf2291084e08e879c812f31ac0c48a4a80eb025c30f92d10b2601d41fd8e8325a201d492d833f0636084c2c9877d17d203bc86d859d04462dc42d89477109a31fa5f4d2d121f601d22d8cc9d18ee31642a28ecc84474cc463d8545285e326203ac593264201d20e9d01d0c4e351a03ac59321b601d2044c61503b501d6968877d0112040c03a821303a6040411185930aa616bc7f6859f026e445c0b983fd07ba01bc2d84bdb8b7e32ba43ccf191e56078c7b145b1a2e2135c06b8ff083a74b443be80750112040c08082230c7a084c07d80ef0b26154c0a481171fda16c443c859d02e60ff41ee81d310d2473a43cc19d223a171491a45b18202040c07d80ef19da2f6c1d58ca68447108c31e80ef0b3a0e0c0ba81b317d22dc48e78ee31cdd02262c990db0112059a04dc3a520a50226968817507ee0e0c8fa80750c7a084c2a981430efa164c2d7859d0cea035c03d9441084602245f48b711dc63b92044c5b1130501d610985930aa64b443be859f10f2026c1118089026e445c03a810120c6468288bc5cd0bae1be4a2c4223813621e42c990db04453fc60cf8ff09a97175c2e984112815088e2a98149022e04042c9822313aa46842e385cf0c6927562e285cd0c69088e2a98149022e04042c982231fda19d491a409b810621e410985530292045c293816325a20e0c080877d0b26167c92f867501b2418c8b8809b017a160467e9105043a445c11348798aa6050c95b80810112) (ReplayFast.packedGroup 6 0x203a039cdc3012e15042c781d310b6133c2d4886d22da062ca6583830b2a05b42bf814d2692041c438889510de217443587c70cc639bc51f8a3d11a623443768111073a203c8d8817b148602ac03980d89cdf073c19c8a3f1432188c76686c90d862944165867914ca28d26e3c38706ea0ff26e1c1d31482062c04b4db380fa03626d8c059227d36be45c88732351221638986ed06f222121acc4cd06b1351e29d92f6862b1b5c18a47ff8a8a480a0dec14f02221f1c3ff880d02f60bf41ab80ab037a08a415f4d39889a224a687c23104ed2ece01481aa970f020c0a48227043a045c97a4b818ada42ea5b7c58d16bf1b5c8c3485f8b8a0082409c85f10251c2e20a870b1149295624b85670e49107620e88a31f2e010a452c4bf25510c5e0e486f707a20c5a366c58d0d99074e0c681d3190a074c0c488a50dba16745228a551906164c92f855309ba1b5c6438c730b5e188426b8c81085a2dbca238b5f18852dbe6398621168e18f416a8fda914b06a42a58591097a135c26c8a4512de29546438c8118e6040c18d862111492db62c6918696cb2d9469c862716f52d96311862116d92d7e37683210222102a52ac53b0a8a320c639891989b206a2109d2f9042651aa48bc58910ab150499946c78d8e494c2514849a49e045c86944a98b461bdc08c92bd095214ca33ec58f0e56158c24b4513912a22da226c6210a8a217422685152361137e424882083a706340e94315899a137a057c321065a28f2056c4c1247d01d6057867d0aa602b408189c50b2616bc89c86d50826074c25e8075062a510c0b3815706ea31b46288c63272222d404a43158aa6040c4e285930b5e44e42fe88a7081a4be42a98145022e0c52056c07503a602b4634441f9b86102a0e9c0ad015e19f42a985930b5e245c0e9831b0642311c4e28103123225ba0e9c9170cfa164c057855300ea074c7378513138a514c081913928862154881800b0076107c0b3822302ae18d41c2896b8442036413d82a903b9144e7378917015a02bc33e85530b2616bc25e84d714aa144ca3d8c77191a31642c785450c4225aa289cc4718ee2e9c77186ed0a8a18842894a55815a326218ac6db0bb2493a0e9c917015a02bc33e85530b2616bc03a859d068239bc31e896f09ae074c28b8daf188e31dc64686ed0222151418a41d38dba2e1c85881d292df2714a2981030076050a48cc45d0285245e33e80af0aa6511c33e8593015e154c2d784d71cde02bc33e92d10aa6164c2d7863d00ea1e0408c947d015a12f448b89190b1e323428b8c7718b215144b5d05324b9145e310851692331b7467c8b871ada42c46a38a3b0c4e163c23b88af1b8e4aea48bc6f7078e338c95e8679122e51b433186c5111e210498d49178ce61b745c390b11a8e3c1c313908c909b0cac5a5470b909a295219ec41514a902b605680af0cfa4b4403a8780815b01d4275867d015e02b4a3085530b2616bc25e84d918da137c63140ad8dae02b218ac42d081502b6275867d015e1b742a985930b5e12f419e84df062a39bc26b870b18a625bc63a896b01591c2e33184df0b16164c0ab8ce3237619cc5d982d31fc10cf618a833d0642312a19ec67d015e154c2c985af062a14ec26c833d18f650ac62e433d8b1614ec2c9815719c6312c37691bb285e19a45e543158dae1bdc33e80af0232162c29d85530b26167c5b28663067a0c6c0a3814901de0c5427b9165116a343a19ec0af0cfa154c2c985af097a2d9426f86630a761c2c737833d288e02bc33e85530b2616bc48b891916be02b45b7433d9cde2d94057867d0b2613ac36e86f70aa616bc2cf81570e360f1c95e8b81067a36cca068db0970312f4331853b0e16137c5a2470b85aa188c3854b658cfa02bc08c855316ca0c6c195814901062d3a5b2ce6f015e19f429d8553170231eca57942b288e2d925c0c6f7023214ec2a985930b5e12f41e392bd0cf231eca578415285e295428a884b10a2210486e88bf089e01840a4833d09ae2e02737d25f0cf9137e2c584150c42137a687d2310e4d295629d858b09e51c2e8fb870a82df0e040b74a2d8dee0f1c95e4a2982ae05a2458c5f90841137e2a284de90c3155408192f9288a27142068a548cfb02bc5148a390cfa218418d832129a6474a430c0af010a155403a883b10c203bc08086dd192e10cc2c793630d9a4c5c26e8c8f10961b94376847718924aec97e8c5b169a49d41e38bfb072a0b247e14861815e20ec64b853b0b1615540428145023231249b186ed193e39bc0b3467d945228e405788611a8a19f418d832106562d34951810118f21b7464b88b11892108c9b18415078e0f8c82a467d9a8a02bc51680ef0dba325c4589363262e19f437690b7189128b69b18d45015e325c516867c94c31bb46b8467d8b1631e45a684150cf928b65308c791a1e3122458cc792856316a430c54f287e218436a8c79189228b42a286ed064222c451d50df882a40d285bc3c7067a40341f28fa69cdf198c1ba8d709b3b0e040b34433886613542354a8f99ae11ba530c33d254529568649388947301d46354a29945201d451c8c6a945301d40578c6b107628a251dc58f230d28e664b9225194528a65148a2d8dc6316a514c8610a9e50fc36a8ca31892163c1bb917290c3153c2ca811928f920ee4e285950a9e040ca1f940f0bfa))) (q (q (ReplayFast.packedGroup 6 0x476e19d91da985f48dc61783f522b9496e138925aa5d307e49d952d580960a3c0e252cd80a2082c0454f1f9e063c540f68eec9e0b05440c14cd59e3e3c1412d8cd49e0b3c7c73182671e093c7e134826b04be397271ccf1f1c7238d41368f049c73098c71c4f1f9e1638fc1308f1ea58f13c464152b58c2a4b32057c3df015e42a2959c6ef05f94ab632d823ca5530454863529b8b32161c95646e18dde1d9c45e44e789c6139c37052978ec601ca946d33906854a260a8931ea50f1bdc3a952798946128428a926ca4eb454c37b82430cb61d2a934c0c9284615b42b884b50a5e05fa39cc33b23a5129639c91b90949498638d874aa4bb17c4111863aa4b70d6c11d42ed801e00341ae827104821744176525982ae44da92ac449082d158613992a688031df42004451a50215842284c158ede3052928c5890ede025a923d359068520d62618834a40f1dc490344af8afa12ba922c53726a544e629b91389a8b15046a2523f8a725082918c55528891f3e32e87ce88a3151422852258a724982909c54126dd257e25f895e901f05c440751798ffe45e2903c58f24b914b62968750a4071894a0b51ff84fa447c13b4e3984ca38e28fbc01f002204228fac5f50ff9478e118827ca3ab19948e7c70f0e5546ee64980b117fd46c63b78d309a6b1d6c69a51a78eb61dbc65351a1864621da5dbcbb7148145ce26792b4a2df13549f85107882a441a8b5c6d5290a51828b0c4e525d1452686485808c23184434a513fa14e29020b7c15702dd44e62c284f2812f1c4c33280968e3b1b5c38045dd8bba1c748d351358dee0eec3a8472f8e5e47e221bc4c7086d44a643e80d8a1f74b1c27b50f9817a45c286ec67f251222fa85bc58729a13c1e23b88709d0b040c0a14dc3897a21526dfc7151a3d36be2919296886f0b1c21b4a958bf210a2197ca41065e2d0a432c4151529017e0e6805e8fd321943f445038a0649142824d9d80ea2de268fc6e9240d333601e81b286570cac1968a18995f02f406c441d81b2038426a80d4820b1554082841c9337068c0cf8318910b0c84620487181b2038405584bd093d20ee03a8a7a902307ac9e047ff834606841b447c1807a531a397d0dd10e1113e21684bf089d1c968fc882b108245ec24f8179249501ce0e98c6500e6169c03a46e38cc61b8a382c6210dc711dc87d46c78986347a242c111074e478a241c5f90bee140221bc42d01621a0c363440b826a1f048fc436f898e10b40588f068457152419386ed081501ce0e980730e5d073e3378f00837b1bb4a4440738dc6150403981bd01de040c08080fb039e08ac2aa808508660dbc24280730dc606f4081810101f6073c11580850aaa10cc1b7837f0b12320c64684c1086d0dbe1bf81570b12150436b897512f6320c64684c10b5221ac420917b216232bc9378cdf193a0ec438d836f01b208e4408422b837a03bc0e9822b247a43e4392422b84561b8c0e7837f00e606f4081858918ee320c2658437886e0792115c6e3039e0dfc03981bd020616242a086d718ee320c26585a910de217411581e4839f01cc0de8101020603bc3718541039e1554042843309061b5c242d23d0d9a12f4317846b113e14bc8e9831b06761c143768c4309823112241c58918b2320c64684c108ee16a443588412576144492841cf80e606f408180ef03a6073c242923d09061c9663984d1190d120e2c485410b3a4314629814f0e26120a242c5890a82316463b8c830e26132c2d4886d22da1c94331885a886f0c6c19d88550dda311a0e7c073037a040c37185890a821b5c6668c5918ee320c1c1814f099616a4435886f10e21f1c42e8895045642b41fe81cf0efe42c41c38cbb077e198c31086c902222fe493c86c284571b5c19d833f19761ffc5a541bd8dc636fc37193490a8201cc0e98437255e0c6c19d833f107606f411584851336059c62a8c4306ea1c4c92c448597462e7459a8b9b090a227c909422b98b22e9c4428c46837b4abc19d831b010a4d2436b8cbb18b22e9c64186ed073a053c389837902ce267411583f507f622bc66f8e8501b20ac40de44378dc64d242c4854100e6074c6ce8dc3216e266c6398c55190e36bc21b499b933643e6267885aa16f2e8c8628ba0a0ab230c42e87009b87370c9a485411999370e4e294850a9e4e24a4691ed12de514c8fa91030bfa088ca24857f06ea0fd418d833b001601ec31d85310e9a488c0ed886916a536769a485410daa1b5ca428ccd8b1231645d38c83199a31da371c5890a8201cc0e98dc30dc6319436e946118d243146318555010a36740778101247a10cc2608c669b3b36745cf87890ce652526e1c5890a8201cc0e98dc318ca3144634848510da16a42678c6c9b871624a42854f0daa319441d944918c625bc08c84cb063630fc51cc6ed10a901ce0e980730e5f28e4642407380e6074c0c5872f1b85414e92591610d991cbe0ab837f148a216c33184cf0e5e44d26e1c18b03a62902039cdc300e629127b4c57d02d93c1e1d0868325d939be32f93f904b209947b44dc3831601cc64244378e263b8c5d1809786f21caa039c1d3012e216c26786630e5e062c5248dc3012e15042c781d310b6133c2d4886d22da062ca658383269221ac4208595020e05b42be8073063642b40e783fd0efe0efc3a38823195e234c4688a47086e) (ReplayFast.packedGroup 6 0x54c3a986f125560bbc75382f9128a250ca2046119d5a36542d1873f0caa054c0aa81630d2e3a846018e9b0c220ba47534c038b463b4c95b8b668c230d4c30846559b2a05a432a8581227a2dc42538ea71d421a541a986131d36184614c82f9180512a61ba8d9525a249a42c985530b461c6c0ab83810b0205a498f84a926663acc3a384a706e61b4485044a98b46046437b83c7145a12a429986550c214af695e90cd07ad4af608c811507ad486e1e582c3257a486c955820f06814cce75583810b26168c6ca931f1d4219cc7588e2101b2096404193cb172a0a7474d5331a4321b32996c075183d1bfe37490550ab51bee99686ff0df64112996d0510dfa411a0afc02102be532298fc15706c21e6298dc5e904d64eca981c11527ed128e33f84a324dd1cce4478515908245ec45f85150e654aa6334866317b9430629f84cb133a3f1686092d886f31c4c1bc94829f534aa47e283f51f513f167e292a987f60fdc7cd52718e1e49c28a8d1510afe065294dc5311e0a50343a952698aa6490a863c121215501de08b8077218d140e4518502a47716444518a20a4631c3c3ac8732a45704840c04dbf874636fa237c4c125b24a6c43543098e360e1215cc74705720f6a0cdc525061222020bdc17b033611bc3ba875f1a5d220644081db00b614ca898d2c3136e1db44fb41aba26206aa8e8c6ab0d821adc84049178ed6245a86ec76d03a53a1613993da9beb0d146d7c13d02cd093e77d824f04da095c7194d5d8d424f42231c4630c7934d62f58033035533d6015933300d1331e2f281aa99830714002822e970f1d748e74b7d8cc60b34a384b7b822a05249f280d702b305640bf4b7789ae49a2547d485138a17f408185950a9e050c45381a8924b168c37b88a09243153c4309448923f040c91d491d820637d207ac0e301e924567098449206d11ee23d84ba8a171aa4359909882f705ec28587650ef6362a285cd870ece3632237c19b1a661d84695419b8ec61ddc3bc8d8882f734d46964113810a155448a891f02f60cfc0cd941b06fa044c20183b101b2142c20e800b00b2045c5479017152a11ba285c00d2455044e089819b06fa05ec1fc91d928f5044e0cd837d02f60cfc19d8915010a15542859231028a044c17585c30b96174448e9113085209dc687800d1d09142e0428915123e05ec19f89f10676155485085c30b9618dc285846f086a4ce23e4c4c321b918ce5a88b4f16a650745a5446b96f62df45bb941d16fd06c6174913d01d605120cdd34902f60cfc4f8891f0272021406c8383020203ec54791ff10fa1e5a0bdc91f010a1554863811702f627c499c417b810a050c07790c70232045c297810b255205ec48f89150aaa066c5c381b1035e142c219846b260613641c1867521921f240b6861907fa1d542c1931b070e18cc5958d751ac630cc6c3932d1a0118ce9b18633164201d46ae46338a7643ec3768c488337021448a90c7022e044c6d7817b123e036407080bd09b247449818633124a06bc4c0802082f72484042891501e6431c08b811302164aa42aa891f01c213540bd819a924b087415982a9080a249413d417b8a82038425e80d90156050c07785a70ed64c6c66083830cea0404864816d07fa160c1c385a910d61f1c0bd814f247a3162660c54101560e0c33a8101219205b443e85830b5221ac420931e833703cca238ae30226042c99d85890b4e4c6c07084bd01b202ac0a183830cea04041fe887d070e4cc46608cf50336331a660cc5f0336053c6608be918114cee3aa87c89243247c042855513e2248408b933981b24d241c18101245648d26afc47709ba4c1a3e4d0ad02724d220cdc7130b2e053c97e87c90f8e21ac2d493bd0a12357c0cd8d6ea66336046828d791ace2cbc26e93bd08ee4aec4354921810a15540a28101124124a63b589289d0b021420e941b048524864f8891f122a02142aa89211d0a2a542378435070648d406c922b813247fa742c91f151f02142aa814525c641f407d80d92662026466b4921924217d42f792e292531dbc5c84921a23a24845ed92e2924b4d943bf4921810a15540a289150a16247c1c180fb01b247fc31b8099151d247e0ce81a1070609da48ec0850c6e4c0a48ac08510c2247c48c89151239247e0ce819f067e087248ec19d033e173c2e389210c6e21a248ac861033a067c2e785c7010a1554742831b067e0cec31b922b10d2247c48a8929123a249426186ed0eea161ca438854a6674f6401a519f8a82467a998d113223a17d4237532f8132090a996c14f17d14c7e56c8ac315c220d456d531b86fa0792988c227043e01440ee505f803a006c009880e9e4f1ba498847018a8218848d491590e01030621f80c1128224fc010495d92c225740668bec90bf067442f911c9c2f3f147af81ed03d6078482f8e171e4e4c6601c81b89bbb377491b51b9813208ea6eec76b1bb91ff695180830ffa08726eec3c12695106e20d8ddd0c4e31ea43fc77310fe0f0463744a3a372128a06fc115230205fc06f815923994bf60a78111073a05ea97dc04725f300940344e399c720a0470382769c7300f488f911d04fa170404c82ad0485335666a8e38a5ef08f4a568240a293196c120452b8286052408085270a56045c8a452f58b4a05448b052ed8202059a93cc84122f649e2975c77d0ac9)) (q (ReplayFast.packedGroup 6 0x29636e81df0eaa049c7338dff004a0bcc03981910fa61f443cf87a900ca001405180a5048a07ba179cc890dba37fca2381ef05e63f845ed88b11e323f347ed844918f90bce733865f09263f3421184212206002c14fc5bf0be625aa0f7ce670ce63f842498fcd0846452c01f8a290709076e95594d88087010c927414592ea2622053c02725a2154c93485a3246e04543a2945924be45d48e5406795a243445718f6315b900a67de8fc10d3a3efa013c02725a21df42d180290aa60d040a481150a4e47cc08186dd01f604049688755024e019c1ca834124be036431e81db13122d440a280a70d3105160cf887d16cd029e0538fa103e63cea053c23903dd019e7338dff014e444c88f8fcd00ce3f82053d25f053d019e01285e70926029c9dc8417000a20a43d28066814f10ec224863d1fb5017687b80a68053497c968877d0aa6009c8f9810100ba44742df911f222606e401392690aa6135c06c92c10dee04640148da51b2236a46d5849303950176968877d0aa6009c8f9875524be18f402e8163032a0bcc0148d971b1e05146d442f38aa64b443be802723e6497c02e93ff020249a426b80d900b212c421c8a2d0b9e2f6c1c29235013209ea02ed2d124be154c013811927fe1bdc3be91f30202164c93485a300ba00a40b684d701b20164a28429f8c7a3f6c7878dff028b18fc0ff807316a1017631e8d971b1e36a420d81ff16a1009e92f80268053168c9fa4027828a03bc93492d11d7a1d542a985930b4e05a40a8807b2476108c0138fc90dba3f6c27892c715ba01d464d4027a5a2154c0a280ef247601ec211926901ae009c0e587550efa164c0b481510c7e01cc0bc829f0e8e135c98091bb131200a4532805c853f397c7dd84931f7e526c7e184f11935072e5b28b511ace189469d4145a4be05140d8c5930aa6228ca294145a4be49a49688ebd0efa1d542c986dd03620e540a28ed502d2054431f806f00f601cc4c48b51249e18944e641458aa64b443be86dd036203d492f8145004e49a475e8755026e04f486681cb053e1b5c426429f9f4201cc31f41cb8efa03d41ca8ebd16a2072c11c8fa08397168c1f18239063a36a47de8611189a1d1c3a2849b124a4ad40e542398c4a31f20edc0f500e632ec31f83211f41072e18e8ae32376518c62641b1a4be0514013926925a23af43be87550aa6168c6d68fdb1db204dc09e90cd1f4e18fc0bc8fc30e8a14cc029807309ae2d4495a81f11e85051606b92688277023c13585e9262503de12c8ef681c716fc338405d8aa64b4402e81cb288101762d180170b9a51640ed87450e860b0a014d2d101c600a43a381ca804f168c968877d053e009c759868d0d1e1d0c3a38ead01b236549348553010214cc09d8ea907c604dc02e86dd1d6a03d6a308c6e81c7045c0149465033e0aea040c45900a610e202ec5930aa627149df94b1114611542ec88488053045c9274027853e0a0c968877d0aa6164c93480291d6a1b7427589c5020652c42fe86cf1d4e229c74a80e3024e375c8f98143004e077c07b87b50f7244543ed93c11d3608441048eaf198e3a5a014c29f0cf2072c968877d0aa61b54a42839500ba25d48b5808100520f448918a2d1d5a47cc1f0810101f63aac4f283848053375c36a948522d606c4754812701ea040401440f581ea0512040c553053e1b54a42805d25a21df48b581b11d5225d40e5813d2602299404041b186420f8c65d83d11d5900a633c82830682077c0148e9b057e4f043f187d703623a5c10b85611d5e1a7475841b18bd62eca014c1df042208247578e970c4200a466387dd0f46000207ac6790506049c08c8cbb06423aa409c813b06823a5490d8dd70362077c0138ea701ea1ed43dc91150fb64f0469a8e9b04123a5a02ec29f039601744c480d9026e510202ec29f0396262402e41cb833e068415f405da4d2154c9688593053e184424d8d950b46072c2bd857f0e7a1d0485e82c300ba0bca0e5c55325a21df414f8a650396051c0a2808186824adc040924e83970a7c53285530b264b443be82391b2a168c0e5858102c63aac637837718bd072e934855325a20a7c308849b1b2a168c0e58013013e0afc160874505e7497c95a41cba4d2154c968877d053e45c40e582bf0cba4d5211cc5a30796055c38d8a2d05860b048b0921b033e08e48b881cb83960144948429f8b260a7c0ab84a902d90a7e968877d0aa649a414f81190dee433417987471d660be436e838d1d6a0e54341861122d6437439fc6d715b9184626b8c92872b42c465242f9820652c42ec82f8871b1b7475a8cdf17fd0bce08c90cd1d5a266c17c86dd1d6a0bcc1c69461182d0e3666f8c11071a2b3a179c2f3072a0e2c57d86d715e90bcea3082f285f3046449042f3960e0e84670429fa5a21df495e8ead053e3aac1f0816701f6040c17486dd1d4e3ad41a6946118bd0a7e968877d257a36542a9859324d2168c3088eb305f23a6c14f857f02c6300a14fcd9516ce4af4756816901f6040c1c282e91d4e0bcc14f8ea10f9e09c42c0865b0486004c0ee86150c1e04e409b822685e71b7475a873f05e63aa432ac13d01b10be62a9859325a249a43be92bd0c223acc75682a30caa05a407d810305d21b747538eb505f21cfe65d8c088cab4b443be92bd1d5a154c2c992690c223acc151857f02c6) (q (ReplayFast.packedGroup 6 0x2ffc43f8c4d0dde127224fc3d30b121cec2529237077a506c8d58bf31882314c63e86ef18ea1d6c91b83870d0a157c276849f271d157e2608c72894b48dc2aa915d07ea059a1e9c73b0d32045486680ab246e0e1c1e98c6718d631bc252855d2286318a2aec7610a82131424f93a51082211c43588c50b52157c39a44a58d320f4c63592370e7a045486680ab07a61cec633869918d631c4910916918c61294420886b098a4e4a252d33518c90f4e08a90cd018e0f4a24fc5410dd2158c2ae88bc87a71cec34c8115219a02ac91b838707a61d4c8a1849f191e32845fd8c79190a1ba4342842d08ee129224fd237070e1a6439d875302a24e243858115219a02ac29b849f192632243da8c7c893f161429b815127121cec08a90cd01561ba43a18c8118ea132c24f47438e862fd45f987b589824cd494a92d88e8712743148c728e17320c64d8c97191a2fe437490b68cef1a6448f8c968b0713ac6478ca117f632149b18c790d0a1c2a1e9c115246e160c33b874322d20f4c48f8c9c8e87054491c8c768cef1ed42c18677022a32a43a18c7c8cef48dc39e85850cee450c63f8c732442130436b88851472310233bc73b022a32543a18c748b071ed439d8115219a02ac91b8151087614fc0b485830b2a19dc3e9873d0b5221ac436884122da1f6c24f8c8b23ce1ee23edcc93266a32223e9c4c50996320224fc49f21891ee65b78c548cef165421d8c9b191a320c26286768f6b1a6408a8151194632849109169189231e4376832102d215142c18595190a325c20a876d23bd1e962ca81030a9e30ba3a9c7670ec632823a1d22122d11cf63b5887e8e770454a5446cf8dae1ba45754699a38a17f233bc49f0eda163c6468c77085a11dc2a28699193a1c3c37492810d0a2fe43679157117a0ddc03a8c9718b22b741e486768d9f0e1c1cc923715b91a663b68027192e4b64435886d10de21048b6885d117e1a64795867918b228b4623449f8b1e1b5c6468c7708ee10b43b690dd0e7e48dc08a90cd070e02ac24f8841108e21ac462939524964d8c01392008d3328ec5b68c82893b4e54342886b108245ec936849c8ce3212c42088a48cbb46cc1e6871b253514b6402852c8c531d9c1cb90b68bfb4b442f5c0270f011766975877d248e10122ddc75525a113be430945289db0e8c34287150e75137e7898f4b03c23e6a172c4ad07b5071e2f19254800f001c00282f505ca16ec0e344b18c12191c14e8cc0895312a426684bf185112a660d84c3183111560e28fe50c510f2e8278f83053a3d6a184c58d0dae4722167c0570552075215fc76b23610a7e1bb8ad283df18bc36641db95ae105456e41cf80ea2b820d8c0ef126d04de2c78539082a13cc428916502ce20f445a83750cf904163329284814f04540bf404398de319403a8ad4804f010c01392d10efa1d542a9859324d2169c4b381ef014e4b443aa925f12ce49a426b84bd017a347468a8d230cc6163c23b842d020a34a429c841522ce1aa44464105a4be164c2a98103271224840d8816702ae045c08c91f3059e0e1205ec07315a9010e0e780430b8e06740d085d50cda09ec4974089920e43744ff4043839e009c968877d0eaa154c2c9926924be135c0f7810500860be4a3d80bd0112241c03989fe811301bc93480d700f6020c96885530b4651041e5813722e208cc05085770112168c37b83d1053d02f606c84a9018602f489191f327fe45c2021c5530b264b443aa877d004e073c92f926909ae07bc082804303b651b4041941f01b202f491a917108aa49f40b340438aa6164c96887550efa009c0e7925f24d2135c0f781050b46010c89186f727fe0f4414f80d923e6030c87c429f8232164ca3d926909ae497c2a9807b01ae01bca2083cb01f604f48b88e4304664ad42bb80a08087009c16a85530b264b443aa877d039e497c93484d703de04142d18043010601ec06b806f12260f2c927813722e208cc05085770113022415f87470575010e2a980d9018602f402191f3122645c2021c59324be4b443aa8553059e010c91a88f300e62622021d25f002204040d78043084222c414f42cfa90a514c7cb8223221222ec4b54105820a511c041830928f60b3c254cae101b202ac0398d671a0a35e46a98cd325fa11dc216927310e10c265ca82cd05f32f9c86e8abe859f0b34561807317fd041608282cd05aa2aa40398b3c820b0be4164810483df168c0a8923723961d048b041cf804e49a42a982c505a6073c91b83d512aa255c8e541cf804e0b3c16982c5048a4b443be87550b26168c0f782f9039e11540b480fb02da0c248b0887d01b2020c0824455820205a20e7c24502ae0e14976815302ae05540e783cb82aa054c1c6d1cd22510be661b90dd159907be482807313f9073e12280170b8a174ca0789e1028a4f9c88281ce83b724ec86e88ec820b2e4486e8ab2814f346c58280751a6102961ea923680cf324c3418bfe804f009c041802725a21df42a9859300ce4efc081948529624adc0b48167228e44242ec815502ae43241c28f97020a09ec45d824304420a9c15581da80cf009c93484bd25a21df43aa85530b26169c053925f09ae511c052839500ce07bc64442f389be0fca0f7cc7d1926326c23b842d2646198c20a888b10e1019e07a80731976019c19086ed15ba13c427784ed23bd) (ReplayFast.packedGroup 6 0x53345fa42fd8ed61d6c61d42c187720ef45f642878eae1b3a0eac949098a253206fc0df03aa0ef45ca41d581be0bc45ca81478b4a031c91393a7087e03f42bc815b0a4a14c444085c90c26090416040fd818e489c9d382bb0586056c87240df81fa037c59a82f1050606fc0a381d505fa0a1c1a28f4a850f2cd406f814705060bf41cd83a9175e4904178843d1e0a0324143815d0a52463c38d93ad06e61b44175428783ae2f045e18bc5177e16243768623050d068e1bf934c828f2cd406f838707820ecc0d1814705fb0c8c51241a383ae289c5e3810f2342200c461929c828f0f045d78387166a06fc06f81d70dde4814461880305fa043c51240fd81be2cd40eb88cb021e0c8c49c86ed10f224b40df80fd070e0f041d982fd127a4d6c49940fd90f224b459a80df11960c8c0d0819d033e068c0eb80fd1266051c38540fd90f224b459a80df11960c8c0d0819f034605741b980fd0ffe1c6c1fd93811279051e0a3839b0fc60fec26f48798342067c06383bd0575051e0df839b1ea23d1c79c8f5f06a20fd47ad40fd8a52067c59a81d7244e49dc1d9892d127a0ea470b40df92622cd4a0d8115087e2e540df91810476037c07e8147125e4932143c4c9233d051e0eb863d166e3cdc7b283f91eba0a1c79f40fd822a10fc17893d32531037e59a80fd022a10fc5ca81bf03ae0bc48e9863d166e037c2a9892f203e3d343bf83c103a903f61928bac81bf04548e98b370c7a10fc59a82f1029201ec9e581b3125e075ca0d82f1022a051c89e8937029201ec21f918101fa037c23992150dba03241c3877f10f21b845ca83951f0e241249bcff5203e0bd47b240df96f6037a492c5cd03ba4382489c67f0a29244600d8a24920b075c5f58be717b24e345e948ed885a131c33f8ed12745078e0f18fa0914f2f9c03a8bd0914b0cec95c488b885a12fc166868319da494c45f48858986198c3878b8710ff19fc28a88ae8f6b4c1c04a4767818e0f623a9c3d50f191cf629d86d714c11cd686e8a068dc3497c5d042e38e1e198c2c7926f118245b417141d78ece075a2ddc44f00c20f4a0ebc1d70b762faa325c6ef0752257a2ddc75917cd075e39a85bb03ae1b843aa864b17ce48cc2b2867317a61cf43a98663082a40443e99263110a3554518464b83ae1b843aa92330aca192c39e8753082a21fc3da855323e215bc445863d22b6020c94f830d21c1222e37081d70eaa48cc2b2888523e215bc2a985bb201e2cdc041929f061a0892442c7d324c6050a43fc1d70eaa48cc39e85650ea6192c20a85bb0dc221fc59a863d166e018c810487f83ae1d54919873d0aca1d4c32584150ce616ec370905d1f3a404435b8baa8c971da45e845bb975a1da437087550b7628bc193864b189516ee2dd81d685373d3475c829b1ef121c688c92b480d714e420a84bf085a01aa426c3a9073e2e5a0e3c02b038d21267a681f91e7520f607080d9095a0352402cf3d1d560a6c7b547db97521f6c51247e3837e0e6c79a83511ea51c2e0df870a8fb7062c55c47d3807e108a3dcc3bd1ba51b8637081d7975a1dac5d441d583ae4f4c0ea85cd00160612385c39b1e891b863aa86e10e164b441a247b58ed228ba3a9cbdf0ed22f7239ecbcd0ed22f2a370c73d0dc21d543a987678ed22eaa3a9c61b17b11cf639e8bac8e87457c09a473d8dc21d542b2870b166a1da45ee92331796189c39e84bd0d311cf6216806d17451b8639e8b9f0dc22ea43aa86f707761d342bf819506761dac9a8470b8e160ce439ac73d173d1c2e39a85bb0e151cf63b6877117cd1cd638587550aca491a385c73517c61db438547358ee61c2e10d8b9e8dc31b843b5875717c91b869738be28d33164c2d94677831228c2338c56501e5160e0c48ac08abf0a6c02590ed016615763d987e68a7f19a452244558c0e1152276c03b259d12963bb8072893f19c491f44438eee01d21e9c42d1e0d0f2604180d881831a641e9801b130225fc950401b8182006c8f383c907a6040c07784ed12ce25ec4b183770e2627a44c340c1803648841e4853f07a6040c077897d12d226244b085370dda0c8498a401b803603021e4c01b022a464c060c3d3131a262c950401b879212941e980fb02021a6408a90cd093e14dc221819f003606744b3896d23a60214060941b0636086c4b18987122237746ed8dbe888712941e9844312e24a82221c3c90e6215541e981150b4a021495094050bae25a4a2c91ab08850f262c184a5079212f4260855f12e64fec27643c98ece160c25283d301f6040408a90cd015648dc24f93bd10d649e434283c9127e25049268bf2893f0f4c081849e87931d9c9de886b22f60f7c1c39427079225742ae920512c915762c285370e621574066871512c5160e1e9873b0b0512961e9873b094a160e4bc89772541129629f84a48ac71d6c3b98c708a7f1cf491b44a58b124e5408a90cd015621ac4209335094a14fa2aec283284e03344ae898b0dc2259a29fc973131213b695083d2894b13141e9810301de48f424fc97d12f64a821e9c699022a0f4c8c987a5094a127c63f8ca31952327429f85891bba48048628c8a893f1cec1e984a5246e0ef434c849f0b0619da24fc11507a648dc1de9193283646ac39d8699219a02ac1c38589093e14fc2768c9318ae377479387150fa622f2276c3870aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc44f886d214e53344c941d5a322279c036897911ae07542c491ab131e1bb419388550982268a0eac06d13ce075436b89a483ab1b5420688da803723cc036801b133e24dc3b2401ba322279c4bc88d5003607544df86e90b124efc292854d135e127485789468f070f1488b41d5a44e006c9df854d0a4a23542ca840d138a23ac97a870d2322279c2a089790dd216243c181d5245e22f23c1c49d0c52270200dc8d50b4e1e0c487891b13ce1ba42eb85c50db225e400d88f9244e253a47cc62913b1006e8c889e70dae23e40c792270036233a48dc9e7121e175c2e286d90b4e23543c1919113661b5c47c9227128d243e46a898c91f325e42e985cd05061a1434d909c91eb1b5c4e348d58b4e46cc298878924ed23268c7853123651b7e36f88f48ecb063c46b4715876246b236fc18f1191189631291f880db01b44f3400980122422288c6e90a2118ee08a843e8a23150438a87611b89050600b85cd03ba00442e2833f028218ec88e8869123624ac48794e50ec21272237c46f07824822237d1850ec901b647c86df12ba3c6c4af895d11f21b7c036897912c614442a087550ba617143bf866d0316053c46e88d5073a0444389866317d211bc46783bf1b7914464bc8963099215044af875512ba23e436f814f00da50240c5877f11ba0eec389866308ee1efc237886b0a2236f44208aa492c7257c3aa895d12c21b7a4afc95d11f21b7c78d876912be258603a89da92bf25744bc86df11f23c6c3b4814f0a8250240c5871311ba198c6e6846e92bb1b7c004806c924f25743108627124d25764e586231235243636b89ec91f31b7c0368009081a2714036867506760c6c4bc8981028a25f42c2898512c213243769212919b13044ec48c5842e3b22423c43d1a951b7e036834b09ca1b7c2cf8593118a10f442348c580da1b7c4eb89790ba6175c2e685c5120e240436c87690dae11a447c89d50c4242543be8691121a19fc84846df91e601b48d5893712be1b7c1e093bf118a03cc1fe8375028a25844c088d30dda0c9c6e048c580da1b7c1e091ab118a0d1420248c580da1b7ca04895f277e0f041a5801f0bae46ac17785d3003a435412185c50bae1b64036801120fa24d40db8f7307f647dc0a294e91e02233236fc06d0b9a1b7c2e2895f0ba61a442eb93bf0db2257236fc95f277e01b48d585a512be445c2e985cd0d22175c00885c5002e03cc36f877f0cda435485681dd273a24d488288c5043a0374233863492bf01b48d5834b0022174c2e685c5002e14948c990ab0d220ef40ee895f12c6155c0798087043a1dfc856910492c714948c981510b4a13944b1495f82a21694272895f12c716546a5495f93c2257600f8011021217142e686372356174c9a4877f0cda24d4462d247028a408c871948080db01b4462846913012316462854112d21de4036897900e624dc4ae895f299a13244ee495f8a821de496c818f11b925764af894512b9257e436916d0ef216145af493fa5b24ef44ec4937818223ca188c31116bd236e2a690b291971b5c49f43118622351a462c969118a25e4036894513de27fc4fb85d30bae176c2e685c527e613249de886d22da481c4ef48c5a4be01b64c485d70bb6171403685d30b9a25e44b48789118a232c9f986d913aa236c6f491b713d5236e4bc896900da231446584c91a8a175c2ed85c50ba617349f985890b5221b48b68145230d232e4e589ff13ea27b42628779277a1b5c465886c918b1654462940f11a523160c789808457043c11547b58e26166423b87b48ecb045488b406d8b3e0d2c272859300da1d94423c1511a951d9603685a712d21d9448389ff14021d8c03a89dc8ecb01b44b4897911b6273c5028765126e2314423879313bd236e036896912f21ddc46d88f9121a131ca1d88fc91b712944b4406d92d201b44e789cb0eee009c46d89cf0a92275c4e381890dae2db447c88b524422174795899080db25a44bc842d12be275c04484c712c61294310890100da23f24b1c599121227bc4ef87130b1e481c0a78d5e92bf009c4eb859325ea004400f8109260125760c788de91d7063c4754955818e4a624a6c0730ebe26e24a2c54d277d250e36b89b292834fac9ae907086df053c1b7493f8e5245b4906493d8a6e43123b3d0ab0ece43321ffc3bf07fd093ea00824e9277058c88644f38cfe1c7224bc58f09ba105429c92bb106e212c24b872309e524e62e985d70e42164c97a4937871e1cde38a867f0e6d24ce38d892d8b3e164c0ab9160920b0cb43748d46919745b45b6488d84324c6243cc4bd27f64ff242bce371ca2094c73847e3986a0e2c68147439ef60d4c7f5471d885a1054446470b8ed250d22ddc4931cfd14a610a94c6862b1da418a451b8a72188438e43238a721d0c91f42e38fa605a2160c3bd05822fec1de82e3064630da26fc59909bd0c8e191854905c60ee41de83c1070e312c193851b0eaa0fdc61c895512ae1b3c55a880f1855146e2b28c39050e30aa171cb7707720ef41e0851b1816301c3ac8c090b260b8c602451b877a497c5ff8323077a0e1c2a483270ed2146c3878d1f0c422fca28dc3bd0782300226fc42d09ba105442b851b1056211c2dd4323877a030451a42c181820ef451a83c1077a30042a183bd05820e1c2c486ef0eb61c3c94e88bd118e12f4439937117ee) (ReplayFast.packedGroup 6 0x1bae00d86950dd61a424accd7d0f3614dc29e8a9e929f1dbc4a7427984f23bec0eb47198552036238bca970ed22a6217dc7170e32462417d49578ede2d324a9d28312a62b4217ac2f514790d4e81883531fdd254e1ce83a117d90d4e1a98f82929f133c7e28094929b198c695494b890619b24a4d4a11725251e19c92de928b41a480683fb205d0c5e19c83168be717cc2f8850088171884205473982321ce249fc1c9063124f613b936103ad06e601e81b8854b3cf41528fb4927337cc0f98fb089f3135c27c4937855a46e2409c81306ad24b669987571a6119ae22e92628c871a8c32184930cd524ae30982ab27990d6e0f6890e84e30abc138835b2329078e10f81e31669249e1fb9140857312b415c492386060acc9e941dd8c260ad40ee491b84164f323c5c78b05170a2c9e2482990521ebc0544911842e06e2487c60725a923e601d8a9483cf17940f386070c5523be034800501452046148881091db2eb436b8ba691d709dc59a48df808e01a246dc18f031a244455c42a18af215ac0b641c180960a840e048d78fce1ecc05b48d5849239e212bc8d511ae393c12b8e5c91af09b412c8f6a91ab398c7b782551f65233e73793f904963dea43cce6f1f45091e123825d04ca092c77f424790f238fc1238e5690f3093412f8e32909309741328d98908f440c3e08500908b0ca45a847d58b7e170434947c589c652d23c1c75d0ee236323bac775194a1dc463747758eda0dae3b48c6c86cb0dac1eb436386ca0d8a3b2c7651fb21abc7ef47658d3e1a947eb436d82ba0db23b1c5890a8245f42f4433d8dae0cf2386c94b0e1a255c00d89590b26275ca18894f062a2522386c9530e1a251c00d818f031a233c39d88ee8e1b254c00d870d11de1d8c26a93fb0316233a3b1c9490e1a23bc2e685c50ba6176c4ab85d727e6254c4a5840d0316233c4e2894f028a187a386c01b01920b04782419b8a62066a380c7750e01131626684c48d9f00949e444a587be1292322c54b247518ee12e92e88a171af4285461f8b0e24f20f4c24d03d117a63ab91c08b6b00e4966421184224f822bbcec7003514a64e9801a895f15dc2574475807214a204fc09f08e9169615490f50b924eea293cf2b227d102e2a3840a89cb19645b844c58a76441a251c53b21f50d6629d835888df166430f44578ed24892197c58b25e50cae195832e885304549c5847283fb165421441f1856e3e520f4c2890126191209dd1a7264a328207eca4d14a2293c5218a47085a128a003c383000e0fd417780fd0475001e00381df070607a40f1813b03e208ec009800d2302045422b41f1877a03f20f4c00703be0e0c0da41e383fa078c78f81e903e23c220fec46f109207d40fe8f3e88df3bb477582031de1078e0f081e703c503460d0924105de4f9c11d801701a206121dcc5a50b02149c0c042ef8342003400e8099030906d60da81b30b820034120415ba37208ec0ad8182835717a49db40078706001c09dc0c72371001e782838307be0b041de83b907ea0fdca67823d237208ec8ca85c10ba2003400c82ef000e44142374007800e04ec12f826b1c8e39941528e20827704ec7a08fdf054a3ac209dc25d1c960a44746400783ae04ec0038fe305224262003c5e9000e3b6c7f38eb7006606aa09dc13b1d9d001e148800688df11bc27284c503ae3bd41488f3089cb3bac78682a51d2d13161328e3105223902237cf0b1de60a3c74c445781ba4f8c06c42d783c20b5c3fc87d90f1e427c2da92d487671ec43d3413b80663d9c726813b1d3d07561589066800f07842f480071c5e39cc735803305ea04b484f913b0661001e0f0802f26361f543ee87d7222a1f143d687f705be1adc7fc9029000e028a036c3b301924c2a035c771072e49c200dc01b00d601b41bf8011003e49640b3406b83aa01b44f38979123a19d407989f112ea115c4f589db124627242c7862700d5115e036891d13ce075433a80f313e235144ba831b10f21dac49f886f10ba249c38141d588ae01b200dc06d0036279c0ea846f136e24b438d894d137d11be00d90dd13cd07564f392c300e6006a036c06d12c9006e4f381d500da11bc46b8549003626a447981510b264bd438684c5133e0cb4272819513ae263c3b689a50dda4c542c686d71a8e03bc97f44e580da11bc479801b127226a2262c8f300da006c23789a90b2605442d284e5108d11be237801b130111be0ea88f313ae0574008801f0b26433a0eac8f30b4a04540ea846f098a154c3c144c588de23cc0ea941b022a006c2d289e7136e27ec3b183c523ca266488b8387064214d42a786cf13d511be47991e703ab23cc00d806d1352009c2c985cd022a16942a994590bae1be42d78151022a16942a99459030205fc18380d72525050642288c311d9006e47985a500da006c0ea941b028226842aa815108dd050603681d52836131421d81150b4a279c4bc840d02a246ac4e291930cea11bc4d285850281131631d81d5a322279c036897903aa1d9446b89a12356263c3768327098a16248cf86211355233666a8b348ecb466429293bf07660f1492391ac83ab279c0ea894512e907564a281d513ce25e41bf876511be23742608855a91648f23b2d1ab2322279c4bc8765132a1bb41938589119a21523b2c1d513ce0dfc8d5919112f216142a0948b09ee)) (q (ReplayFast.packedGroup 6 0x3ca41339040801f24642c8805b0352135c25e85650eaa4bac2a581cd00a2003445180d9001e03c40a0867319aa02020a0c28103f609da078c59107f603c41be89e5228e09ec154824281e318f433985a501ee2cd459b87fd1bf638140fa8de0801f16442a580511146036400781cd1232016c31e81410352135c975856510d2066c1fd83f7061619cc0f180f7061e0d74078430fa75a451c97b430b8aca0fdc1fd92eb06fa432c078c30f01e1066e422819b050207ee24187ba833719cc4664051839a4a9448c8a21039a016c0a092eb00a2066c9cb808b00a62e2c869419b80a224640e6805b028206a426b92eb01e316444f2863d0aca1d542a584e30b3e451c111928d17161a44078888110d22d3c5a8841f1691014648c81cd0b224bac29481a909ae12f42b2875509c6167c028819b13ca451c11192bf25c6020418581fb08fe055c2ee419b9232073402d81410a96138c2cf808b11421bcc36d40519232073402d81410352135c25e85650eaa4bac2df85c10bee1a4402881cd0bee16fc48c859100b618f40d484d7097a15943aa92eb0a96138c2cf92e301020fe48d783af06fe0c6c0cd8b4f16a211345a9441f8cfe37b45b28a1f16ae0c9c80d41cd839a06a426b92eb0b2224644b5854b090612f42b287550b3e4b8c040932107f317042718cfd03f60c2e0aa8caf0f3203da0fdc24101ed07360d484d725d6164448c896b0b7e1704348854b0906140466d803f00b6050425e85650eaa0146045805125c6020466a80f707ee0dfc97b405b9232086c83192eb0a5217cc02d81fb044e08948818941039a0e0c40741fb80b624642c885f303f6251c0d489e50436418c975852909ae12f42b2875509c6167c8d792e30e22020407b92ad0f3102065d18bab175e14545d2405b9232152c2c8821b0be60c2c510906325d614a40d484d70aca138c2cf805b01ae07ec10f808107f21b4c78283f723050fe643886150df102062a5859106162884271859f0b86172c4b5808126222e2c29987b90da507ee48c85910436418c9758529220625041c181258e2205b202dc9190a96164410d85f3061628840a081a909ae138c2cf8227044a440c4a4894120e21b2c43880ff0706016c8c18124828347b42a58565035216449758529123210a41fc85f313ca135c3aa850702820c6c19d89d903f632a46458ca70cc6107a0fdc5f30b2227940d484bd0aca1d540fd844d0b323222226c54b0b22141c0d484bd0aca1d542288ded24de31cc22688c288a32d2464086630c4907ee5a78ca515c231ec62586270e1e15141d58d1e828324642a585910a0e15940d492eb0a5210a41fc85f313ca135c25e875501e205046438c91169e32945708c7b08ee10b431385450ffa1c920a0c91925d616442b287550352135c4f285f30a96141c078859b097a07ec6448b6518e63204374870f028219fc216845083f7246497585910aca1d540d484d713ca17cc2a5850701e212f40fd85998a2a324a0fdc91925d616442b287550352135c4f285f30a96141c078841b1bda2d2433190190cc6537a078cca9192a03c46458c7f194e2d4c331854520323ca40fa81fb105d0c2e7cb927e83370ff4434819b10e20c2c4e9441f8c4a2dd45c194e516ba2adc2a28621085a1664088841e8c4b188c7eb8e1b03ee3ca22f9c5910a9622ec2f9896a8a2b19fc387858f0cc611dc28a8837115e2952031c54700c618922c0c09f0b01141e7cb8847298e141a214c5c7254a25aa1fcc42907f22dea4f2c54b2212120c4b548eb8d061c2a42bc1a126c209dc4974845a6c223aa194c3291ef6215c1288f1686570cac527884518dd2786376919e8ec32d345a8876116a527662a7813d0a05274e36586f8939b0cfc95149c7a7a64f2c06c490f83da0a3c851890e90f70124303887a8ae315b42b880a0937f37ac7c0899f90223cca4cdcdd11cf62044724424984923e0c1308e588493092c1248e7e932b103c20884b30035235646a89951cb6098c738499584da09847d148d59f3239b4132900484bb0854203425784ae3c4412d82611c89095e73f8f2104ba3ee2126c257049a265412588d4932b09347bf82611cad09361318265049a394a4c9c28f1e6526465a6818b1555263e0d9803901b1051ea138147018e36ca4b6c1b3199a01ea07bc24701ed233e1cf83ab15a521e601c820b036506ee11e823b0b8206ea129c8cf10f103de4b6825304d603da129ce3504a6393a4c6c20d2201262e01c81b2865f11dc197425f9316097c1328dce9317378c12e8dd49303483c12f825d1d211c06376870092fb2adc559941d155d25ee01e8cf10b8644723a4c74912522e3a3a4c9290ed22e3203dc07b028515ee2bd874909751ff63fe81fb04023c223fecfa103ee3c5210ec0830ffa08742fa822492f3113445a497781923c124bac47312e7054490f4971a46247ac361496d848e3c2c7b782511cc5258e2c6870f0eba0cb437486d72422351a12cc96312da3bf412c8e3a92db09ac1298e5492c73a0479182511f090c764b18a1b06390ca642b825904d63be218ec329063a295a4b5d071115a336a4b4c6630ee21c9a1b6c3cd06d925962f38031082d258e4b18a1d1436288a4b1c96316aa0c9c5b54963863e286c5ad461780ca185c9e0495d92ba304c3b88c3092bf1f040b34305860a14ca4aec7731829) (ReplayFast.packedGroup 6 0x1c4c9428d2c8173000c08f815102e62ad4a5480c9030614bc08a8121225e499425a84bb061a02e41cd89f313ea0abc0ac831302cd02e600180c902a2060c1c38ec32952046c090811502162ad424d811f02e636d46dc84d5061a0e6c14183a30766113463c8547289a3ee416a8431017226a44d3842f16c510c655a8999132e2d64217c80f02ce036403e810881731bbc90288c310062164959842f08624b542ae80b8889b238c470880f2296198481b43b393f616ea1d1cd19136a26dc688880f22961222186c4d51d8614c4297849b1b7615ec186874b1eb6129c02587c522960e6481b82451cfe00c404780a3076602d21cdc3d9206211341cd83a31825047e86a811f237a07760ee83db209e15de2bb868110ad15de6bb86831869047e86a8ab52356054406494a71e0a15dc34284d50b76047c64f45bb93f23594407914b0b7640da342c0c9295214bc25a856d230507766b98d8907b6413c3428c30823f0b04340904f095a3b0c0bf811f03ba3d6c1478fb88737340c668839b18691fb641d8a84868f29a403a8a5e863b0c741a390088cc32a244328a808c83359403a8d8a8b7735fc20a8d508b6736745a8455980ea32121fccb1907f22c9224aca6f00ea29da244c4511a490c0e1a190088597194c3e791450485000e001830305964b4457b8399092a1c4c595934901de040c9428b2085970c0c001848925a20b2a244c30300064b4464280751b16361c68083a5012a22bc8bd929d080e0cec667430380060c0c9688ade8607000c96880731941072e8ce90370062124c3c5904c80070c0c00181cb15bd000e181800303960b2e24480751b0e0e6420183bf1f7242b4244807518660b2c10d8b50891335841cc90ad1f72100c1df8c1f0596086c5bc43998ce61984826430386060e6456f85652466452c24490371422284c20a8a0e891348cc2b2914b206e12242ac85bb209915662b2949b0e7a4142244cb1715e2320c5848b190c4a188419684638dae51e21ccc30300e60624244855886070c0c2318b028607118c16bcd1900ea34b2001c00305ae159491984630b66186c181855507322c8c59789631429155640a8b2687330e642c7865d0aaa0c2458e430396360c0c58c8309190516ce0398189091348cc2b2914b206e2a1454584151531118e91985652296118c81b807310ed118e9198565229640dc68a8d1d082a34a21eec58f239d0e6632e838f15e50c0e645830315e20e3c57f430387320e9466c42d78006072e7dc8407001e03cc9198593259616cc23190470c7e072c03a8b51040a07e40f68e131e4216d47ad40039146122433984031f7209141ef93491cfe0c0c14182d7270a17ec3c58f830cda3b24001864103be1fb216bc2831cfe3ee41228f2104ee00bc15682a71d860b5c7ad4303880e100c7dc867307ba0ce418190171c723d6c8238ec303da0a3c59c4489914641342448660892b2ca43318b1489133ee48268db51b7242b4971934920fa39fc201803d04520e1c48890470d66358467f8b29273e122424a814f10251e2e3398245270a17ec7c1939b01221e2c82748a391461562459c94d1a31228e0398ade914319943348d68902b205459948918dd21c3c465488b99c201cc576488580e6283243bd3d515fd21c63878539146228bc37486211195128624184a090af19fc613482f848a20ba423c3a92539211690c833c906f344c20a8d1a905f33549b0848321dd2086461880310ed0e8e1d183a91959207640e8bfd0cfe2fda40ec6810d0a324228ac70f0e263422287c4c30a2911fe287847f115d20565988b1b062a2c4a3f4cd310cc634723f1c26b1fc51ee66b082cd183d1e765fd82cd193d1a1e00d80c90aed191e32380490c120a740e287e90d0d1e66271879d1ee214ca3b1c5fb27351b9e26186e686231634188465d8b1e197239ec73f15c51c960ce8856863b0f7c18e47098ed61d8a312c58d0c490a1e29d82868df324dc9b3435d8e360d7231dc49312c915ce2f2863a895f15cc25746f383be385a373c77116f90c463b683108db7163439e465d8eba2212180c1270601113622687e28a371da428d46258eda2d7a2afc7571209024e049855e8c2b1ddc44545d9804e17622e8c9790129172e1968a088b370c84568459983122b5a2b3c657128105760ae865c8aab2ccc58c8885163d016e207841100b50bee17d86e68a27159c4b4450189c6120c88844f5a70e09e2270c7730ee235820dfcc1f197e06fc5bc42698cc609a2250d10f0cdd11fe8bd924888a7006c43e4451882a40da226c397071e303a0a4c0c92605045e08b806f0291056606c90c300fa13d43e5815883b7076c56c4433970213821e7c3cf2455107e99584f687f310545884389885a12fc90b437986f232c41c88c1086f30e2c1c48c0886e709247dc42a5854a3aaa0c3d277079a14c40c3435d879a05741b9430b8b960c2a187c5130d890c2e2e8869480c7131c0314269899e1b12133c6c5111e2244420916d116612820fdc555010a10ca0f1c19b07b642620e6c541129d066e0e6819b1ada1a0461241cd88a6360a0cdc6850cfe30aa078c5410ef61624389837707e6206c40e882122da2174439872b0e121ac42d44081812e20541bc405b8976006a007c9190a96164402d8507001d014602880811e3a09b471e408184d209ac73b40519d16))) (q (q (ReplayFast.packedGroup 6 0x23e42ca803b0bf2103421d8dbb1f7207e435f857326d61f743ef87d7209e1eb443187f70c9a449c05181e70c560b6c761808d01223d6c3018283009a12bc7c1819f0d2e43242ee4003800a40dc0d580b500823ee42b082491cfe00fc0d58005206e17e405a80410ac23e0c0488e131f7206b40fe819d004a103421d8003207e116c82380a30f561e7c0f480690bc2011482884ff21f9000e0d58e13016a001481b8041233a3ee40d68e7f007e15342fc81fd033a0094206843b000612f402e81a70ff6220c8238471005a1afc21a87ab0c5a43f43cf84ff25f21bec88f8049201208247ad41ad83be447a0d3ce131cfe3ee40029037016a010401281ab007e10ec001805d0ff600b43d5879f25f2012488f820d1eb500b605480a3099e023404882db1f060a0c01640b59cfe384c012803f08763c847dc825703ee02d479081a71cfd0176012805c8357001481b803f1cfe41340d5845d202a072c0d68087222506b6823904d207e1ac473f8f2104d60a045e841aba09a001481b840d007e10ec73f8e13004a06ac0ce80410c0246740fe8fb904ca06b476181dd207e116c82382050d66177c43d8f5b00ae43f4a35809904fa195a0eece131cfe00fc0029037209a06ac7dc8265035a3b0c300804103fa46740ce8025081a10ec24780a90f561e7c88e865703be09f497c8099008a51ac87e41bf848a195a0d6c005206e18040208e7f004a00fc21d91270f561e7c97d81df223906ae709802508763c841358fb903ee06ac05ac7dd00bb1eb43d188ee800b00fc73f8005016a00e47dc82d5209a077401f8005087602d473f8fb905aa41340d68467208e12f400193851f0606fc2f1809100ba121c2c380311b6a36e489382890f561e9c3c7882721fe0d6c20c822f051608b47ad93bd0c92413c1058613279a21ac15a881706aa40c20d6cfb91cfe40fc108848d00620a4c05485b70bc61e9c82390ff1d0a06b47c142d5887600d205ac0051cfe00c401f843b1e4217b47dc8257052640fc23390470ae61f743d680b4852700c424692d701510176018805d082d08469c2837283d308140b0879f0c0a01a446f904f00923b0c96d8f5a800b39fc01f8fb90876384c0028035209a00c43c541ad81224ea41178f5b05060a24307820d21ea3b0a01ac03104ca124c414863a800b39fc7dc80311e42095c0fb803519ea1f7400293c6808f00f40b3403f9cfe3ee401f8047206e440c80a8f2104ae411c01781ad0ae5077612292a6838f023c1ad804b11ad02d689381be808f011c73f8031007e3ee43c58e7f00623ee47908257016a06b63ee87ad224e3b0c0d680d7207d06b60ee80a8816b00d42b981df03c2411c7ad85ef2349011e05a903f1cfe413424985e71f720994018803f01ae02a476187ab0f4e1ebc3ec90ff0f2a07a43218f83209e06b402390470d664eac7ad820b1255011e3058046835b39fc7dc904d04ca06b479040b59cfe413424985e71f720994018803f0d720c0c054904f0f56209c31d8445208e182c5e88281008f086431c403f808e40dc16a8e131f72011c81b91031e4207dc12b840d1cfe00946db8dbb209a0a040d587dd0f5a449c0518ec3011a02447c181672296068401f859501fe21f40a540479cfe3ee47099337016a413481f80250006169c26d849b038e4e147c182490122028c3d390ff0f620a2c82784ad1d86011c14480b6838f104c73f8e13004a3ee4790825703ee17b484f87dd0f5a1e8c0518005012201a47c189150ca644cc82340b5a07e009400185a704ca179c24980a90f561e9c3d788270f3e1ec43ca81c70c86411c82784db093612b47618047011e02d405b8283051e0a4c7ad903104224024100818b0d9d0c362b68f68860702a44438d5c85af091433942d5916205c496741dd891e123482684ed206d072e2478493207e117481b41bf81ae3b0a0d1c5cb15c5008e33884068007000c5b0802283331fb450740238046000c1e280230006068c0118003033234640ab8d2d037e48dc8bb91e7070e3494697858b0e1e492c8b18ee4837f34b46598a73064e0c0a0ccc02301820c0c0acca4b063e312208fc53909bd02e66668166805b09cc8bf40238006055c1a58dbb0732091473f8fb901720a0c11891e31a1e3e0c2fd809103321fbc3d680a3004600b401280311dc2384c81b88ad294a117c0fe850081733ee405c811f1f7202e40df807502b230ca0dfc7b91a31064625692b082b30b5c1668d86823f2ca456582cd160502e67dc8003073239fc0ab9349080605b41da83af0b2a07748f489c71eb606fc05c81cb207e3c8414084d503c222c45c2845116e502e6246848f206e529482640038006054493d80b88237196c99740b98006047c05c811b02b2077406380dc82b340fc0a8815900361d4c18682d51a5635846b984bf1a9a49340b9819085ab1d4c81f82d51f720b343dc84c3184d0c362e7819f034217544a8869507950b563638d188237000c0a880b9023605661e7819503b9046e05c84db00062ad400d811f02a205643b381dd0236031c7f8816d01b20e6403f8021046615c20acc0b90006006c0a8875305aa39fc0b68fb90b2a0e640ac87b90396102216ac0b90006136c00d811f02e64a640ac819188760c740ef80871c260644097830283231e440c84159956a047c4da8cdd101e059c69280ef1166) (ReplayFast.packedGroup 6 0xfc0d5864d0396008c01f813b03c21a2c0f4804d004600fc0d581e103d212b42fd9385024a011408d41e98ec6086c10f41e78bf619b20f0c64d2265072e5ed8694835752ec09d40eb81d60ba205ac0b50d821aec7d840b59f5e1af481c408d880e08540704045845a078201fc023008a194c09d808b2172072c139803f0f2e0efc1ff87510e9e148c37a856f009a03cc9df8483035501363a4914d03c100fe02280230276022c0d0805b016a023402681e7007e0b0a046c5ef011a16f20d3c1e1034d072e97b83bf047906ae32981a1237e16f49308e06809b07dc0264045927a0114045825d049101367da86a51f610116022813b0e62072c0f481f701160f7c02681aa83973cf47b58fb51be63ec40e586a50c8d07de35586bd208506ae0f481ab03ed011649e808b008a405c011404d809a1aac7c0824b1cf502361df808c8493094449e41ab85be06ac3fc878f04923d647c09043050a065a128c0230bf608b2124d3b5133d013602682dd0ff21e3c4cd824b137d0136124804d049609420fbce5d03ee3922128cf3305223e0208dc11b1675092679e8f6b053a3ed20f0c1e11e7a4de47d842118bea446a101c6cb294107e6149860c833f067c8aa403f807e04ea0fbc251214637444088e7a83b3182c2568da6809f013c44d4125824a201205ac0b50549072e49c81ed03d6382a046c08d03cd067e309928b03b2004c8a9869682f72a743b58aa282371dbc59c408d8ed21dbc619408b81160a243b487711a59013673d8e49053a394a01ac04b08a9008e0118003006a05ec08d804d1f6607dc0cf868d077e1a3c344808d0dd5067e08d804d1f66072c357819f1f6105ee7d9811b02f601341088da30cb21c8c7db90650bfe278c12187cf013a1b7495f87c482f707743ea817b03961abc35a8fb11f5e1f94172820d1009046e0268279023609e40268fb3049205ee8aa81cb0c161abc7d8404d9f6607dc045817b0d5e1ad47d88faf2262182c02685f50c6a080c0fc82fa8407084426a8da683f30abc108408d8bfe02320fbc19d034209e20f0c1f703c207b478e41f79dde07e47aa419f8bea101c10b87e48047067c2d1803500060134108802304ae080c13585932596186c0b6851d0a46027c2bf81f70e9909ae045840702ce100c1dd83b5068a075432a4023800609ac01187748527454c0ea426b800600d40cf8211009a0a4c045826b042e080a149c407042a0364201828b876a0752144c77b057d09ae04586b7200a0fbc15f87691a59092613c8659295613d20cfc03500060844026824904ae080c0dc81cb0236067a124c249040606e401181ca8493196430585f522aa18d434882af056210cc12442578bea1f92124c40302f5080e35b86bd208107de157836309c907c63e590cc835b11642328532833f167c2c992cb0a3a3a0c0b6857f09c904960928ea3050a3a72092c2891325046e1578402806b00d4001819f02363ecc391895f1f6d046e7d9812500463ed434f811b037104967d98fb50d3e072c08dc7231f6e17fc0d694a0811707c43b687731b0d011610b8406807f0efc0f340358006067c01a8039023600fc968925f0aca080c045403f823600fc092803f008a05ec0fb81f1059225741178340824b04942034203a452059a092c1cb226a37d208dc19d042a101c08d861b0b26006c092411b842a011601f81f104060fbc27093b11ffd00d601a8003033e0114108803f023608b42e080d902ce100c04c82ad199a090c1da8ce30395046e01f811b0491069e4948b8c82374b440fb8349034d011608d8003033e0f7c0ef8211007e06742038023041203cc06c80e102ce100c0b8859520be03fc1568e83265e08ec2e99147048a079c40780bf05be011426d87f908761e7c12892f91c1a1c8c70842519cf60a44724411b800600fc10881b904a24b2c2c9852301b23a0c3a8811b0e9509460018249807e0fc40f8422f87a24b220dcc92d0eda1e0a01ac19f111a067c01a81b902cd00d60cf8217080e09240cf8217041a000c01f803524be116c11783ef03e109260cf8217080e092205ac0b51eb20a3c76042498006067c1068217220608bc1f78619007e346c6898035097a059c07781f10c361594690861d1a4d08be7008e6d11aa401c7ff8f49004a204433d80a8845b3b240b3411b855a046a108c27d049a075a01ac2170006080c2c985ad112e15448ce926b072a00d481e8e11088e40d2101c1f107de13847369005091e400201ad071072a39f48258035206908060a9810883ef2da43b68b9083e30afc69541e983d2382c0f68de683d308140f58f5483cf30c43b58c3683bb0bf49e78c3483974c9488541ada57e1bc43a541ab9bd6383c6f3828505b21fe43fa878f21fe12c20d3c1a71c16080480141a7840a080c700419f809a000a0b0c2a7080502d614882971d3902363918fb680bb10ec212404d99aa0a040eb403f8d6e1aac824403b848a06ca017c13d26f500b63098659095a075430691530d3500166f287be800739fc01f843b000a40dc0d5800308ba00ec80a903f208e00b42b08f8301223ee435f81ad06e64ebc827802f05b61fe43fa816121fe08bc2db85b90c5500be14482851d863d6c10581f0805b001481b81ab0bf239fc790802d048a09448778f82805b001481b8003202a411c2f28e7f005e00fc22e903f0356)) (q (ReplayFast.packedGroup 6 0x1df41fd875506ea026c075925f001e480436e8baf0cca1c9c45c8853193a1b340ba94e7014503ae04d809507060dfc3be83fb07ee0204030875506ea49a491b84bd151e480436e80eb0cca497c04180d70e4e15540828ebd0a2e1182082c8b508ae31fa075c6e1178e2f8422b8713116a022a04dc0950efa32a204ac08107ee023400786dd07061d542d38375013605d404a8130813702041fb808d001e497c1c1837f0eaa0dd45d6866502ea498c99191cf115e210404d408d9e0a035c046409b8cca026c6418d4919f62c942668793074a35bc26b9056813732245718c5f013631f204ac70f0a76163436b808b112222bc310917b0dc217a433286a91fc1020604a808102fa1d542d385fd0f0202a4910804281772bf458383151601025604087550b4e0dd41fb837f0efa0e0c92f800f02ea04140ae809501d6431c05d415d8b4e064c62790c702b9064e2d3923702bb155403a8c8a812b0c6c2d38193218e02540d38ee302ba37620d3ca0900ea29120c9c6dd24be169c0c981a716ee1e340468f0510460f6c0ad84bd01560a5465d832701f9069e0d38327188601d456841a788f21c3c524858d0116224445790d922f6156c1a341938636169c91b814302bb03bc09d8131990601d456e41059952329418d8131149e497c1ba8bad0cca376407780e101b212f426b81048263497c1ba9269028612f426b80ef01b20416055851526462eb4332872b115e22e49478853039503aea4092370177073c64340a9976e42a2051caa7034e2a3204bc8710dc102562a992b881234cc4393408182fa0204636925f012e02040be87550122152c9df809502a22ad491c8429017502560d484bd24be38ac27180270b26167c1ba81050cc6163c4f2809502ae0e0411e815d173e159c5838d2301d6091c1a18a2d078e19e412c817904cd025608281a9097a497c715854b0b260dd44458095115e210405180730515028e68a83d31a45024692f8097004e02042c9817d0b4e03d436e813102e6054491083431c12064c3e887a903560b8c1c29013048a00ac73a80a30152124c048902304ea3df2098c0970eaa05f404086dd01ea497c01385930b4e0dd415381050cc6163c39388b910a60a940ab838105c619cc83a8e1d10ee04c4095807509ee34a2152c88b18de1c4c92f807315fa0a9458042a7910a29da152c62108c6022a14ec2a926190a4e6d588491b250a2692f84d70871041668e807315fd03ae1c0856709c6055c2c9859f1c5608f419440e389c6128204bc7810103003c3aa83f707f61df40408375194a329c0228c988103003c149838306fe497c04090d5235642ac0ad80eb02ea3b8c12982891739020636e8375010211e404b86d7008a38246308baf14a204ac3898104812f327456e8c5923ae31da040cca9175a293c62f8ae3193619942c683a5029e025c7d480812016380c45782d117fe038c78c812b22f618cc27c91c70e6e4b74622429386fe0dd42a99237114a050c08186dd0526312c1ca894515c20e741d58d068527050c081837f0aa6040445292370706497c21181750dba3b8c808900b2046076c9a39305119e4b120aec59109c6167c039815d15a90a2e57e85d115fd0a263a1900a8493198c8b6851304910a1636b8c8284f3297418a8a6284e729a486e8a0a84d7198c3328abd21ba2f4a12ecd0519e601d457c417d87be1d543c0806784ba0f7c2fe925f0b260dd40338a4f148a094452184cd02a206545bb8753035618840578a47146a207c51f406784ba0f7c2fe925f0b260dd41358151032a2ddc3a981ab015e0e14033817d18e6314c5f98c750cc6130c90382cd0d060c3a0bec1510b2605a407783df0bfa02bc5bb817d04e60c54646861517f109ce6418ffb188505f62c98b770036497c2cf854b12e610a40f0847302fa0362033cc7d1912324c0338bff06f2133421688bf059a0bca135d25f0b2609ac05a82570b3212941968315099a2b4c56e92070a9625e2135c3df0bfa497c2c9815707023b8c0b480ef03122b8c0d18ad721ae2b6455c8359099a0b4c56e86c90a9634e212ec3df0bfa164c6528a4d00e62b840a8819518961bb455a832d130a260c0d58c5d062205a464c80bba8d602ec06c425783122b62128ca0921ba293a0f0c15102d22ad48c081e0849320e48b6867c816302c4373423d86c21602116c7351461087e09083d883f318fc80e41f7914e2afa0f4c66307b90786280946b033a068413d41cb9a8235bc91f8d58809b032c26b804c838b0c1c18241ab82a21c6c1e688c9077212bc782419f80e62bf45808aff0e1e067a0d3ca6b150e28cc54d88451339067e422808a82c3163c641413b8a761b5c2c6841e824b492c38788c122da022c634411b892a283205ac18915c502362c990ab0a4a16ba045c58d1dc9013625c84b70a4215b42d740458b1a1b5c29d87e08007008c001403fa2420712011c03f008a008c04584071246100a011c04d011a011401f8023127a1e5c045813b03f242e2026c03f04120132046c08b007e01141598402808b022c0468045007e02d409d9135138d02d601f8161008a0922046c03f008a008c04687631279023630982ab033d011601f8045009b101c0454045841e036201fc08b007e008c022804d011a4da405a81a6811b0944026c045027600fc046893d08060a2c06e40458046) (ReplayFast.packedGroup 6 0x1dbc13440238eaa008a04dc18d013504164c0920f0fc639a2078c80b0f4102ee866821f1e09026e0c78a0a812f0c84376838b059a03c2046c58f0f6902063269286800f21d400340678222047a031c3d50d1e034c2964045808a02042d3806707064bac21e86dd0ce6018c0eb88ed03ee3b8c84d406380ce0e0c339804525d61b74040837f06ea02340728669012e02ec30d909b0ed210f4975923325a2018c38b8a1714d22a1408d8a9280c7426c3b492eb01ca1a6421e9233013641d41fc810519f61c4c0314105882a31f205dc66921361a6421e92eb24664b4430d8dc91b96039408280bb142a299c541811b152102ee04d80bb20e904165918cf91ada1c4c0a784770e5902ee20a8c7a81371f4c3358ee6812f10f4975923325a2169c1ca873d0c36027c62f8713012e2a64031d2eb2466352430d8d6f029e1a6425e92cb0a4a148c086836f185a0efc3a885d90cf20c5c2378b891056018a04bc14f09ba324c04b8c7c811b019c1c1804501024bac33986dd19124bac0468c870cca504a04ac51d02964ab4556408d99061b5c644406780ce02ec033808d24be025404d836b00e502560338081011a186c92f86dd25a201143b690dd0e7a172c81583431fd20f9483483d115b22b6c0828ae10c2a2b0a033c08d01021a649658525219a035c968804522a21b743ba809500ce011205dc08125a202ec637409b81362c1204ac0f50129041656b8c630312290a04fc76900e9025e08d87b481231d640f4404581220114984409181020dd40228699097a159430d925f01220e0c6548097190636046b7870f10fe027a04bcc89194a31f42798c92812332a46448c6f194a1974649404581224c3c04085650dba4b2c292838325a2169c1ba861b02ea025c0229201175e228484d4097990601d4954909b0e7e10fc0f140458aca1b74072804502761b5c84d812d0a7e025a048d0eb01021594048808125a2169c0928c8b020a01d492f8814824b1b74048859301024b441ba925f00e6067c23c85cb0e7e4b8444e917b27da2b4c0ab82e303b641e2048c1510b260204965852502fe05a407780c70c3615442a582e306ea1b740928c8b21d60f6c9009079213a3a4c0cd849301210496092875f037104960a88081259614940c083870a960dd409281510b260204965852502fe05a407780c70c3606041c385510a960dd409883090336326463b870b191904c68298c82823711dc25f84968217199c38240eb8256113a04fc58f0e1e473c394866911d9025692380a9205502362b280818102025404f80eb0bd6497c5368a6f0eaa169c08d8a77011a2ddc1c38a71085a042c3a98a7511d628da085cb7714e21d5453c86e90f9229d2075c09f012a1d54087809f012a2b5404a8081026e06a492f8e2b0c8a058c098859313ca03ac1c280ef097a17cc093854b277e027c63680610b3e023491081e1124e02a41a1810b29ae1fa43318d0b0816345a09bc095013e04c4636925f024e164c040859f013605440468b7724421d04054834302ba05a2098c0950f0103ae04f8593012a0e040758b9e821f01cc63740e58b1a058205ac4d720d5027e04f80950bfa094404a87810bfa020404f80b524be164c2cf8151011a2ddc91089270e820d0c057816902ba27942f994d70cc6291205ac5fd1499027e0c4812724be164c04080610eaa0dd404f81a301ca152c71581a90a0612f4077810f15b2163c33182490f7a02d42a48131243a35c2098c6d520e22b5c56c90d715b6104c2c786e2821f027c0c48ae081cb027c05a925f021e0204093922926f602543c0809f0312068c36e873d006e4d1408480e524c604c40d384d70b5613a42c9859f0686083c37b83190a661d0414485c926e904c60408127013e06240d186dd0e7a497c93181a72486148c290925f021e0204093922926f602543c0809f0312068c36e873d006e4d1408480e50eaa0184077813702fa0e14852859306ea0d0c10a820f02620c64a148387124e12cc3e7827b0cbe1c9c8f088b9059a20cc5648ac5098a2b1a0bec3810ce609ac8118343041e1bdc1e38318826f2cbc5878b23162e4c5c28c8322821f020492f809f03121cf409381a3012a1d54570817d070a043c5888b19164a198c2668136821f164c0b4925f0dba1cf45708127021e064c26b801b0e223af41a481f88327164c0b4925f24c61cf436e81270326069e0ed9012832703741a482150e2250244ca81d504f505f62c98a288263037406a83d1127d043e47d88f7062a23fa04fc0950f02049c92f8593010201843aa859f02a2023455a8b770ea6488449383cd0e820d0c057838502d203bc9bd81df026205744f281a90be61f1406b94d7013e198c13d91030b6a41c436a810f1ab2308434182cd1f49043e0878c05196a188414d415d956a4dec831803700360544852810903e213a49ba80d70b82172488786351f3d04c62c98169006e03bc093834324be01842cf8c4b02ba27943e2809f04f6440c83886d5194a043e08781270a9204c20aec10902ba13a42c0415d8dba0e547d390271cea4ed47be4131826a453c293410595362c9c1808d8481d7167c2718567047a03da05dcae30312293a051c23308f9026e05d8afe812b02541bf877d07ee02043aa8375273e02346528ca7001e32642d3808b115e45ec12e855b15c1025604a838306fe)))) (q (q (q (ReplayFast.packedGroup 6 0xbc09a82a100160ff4203877f0e8a0efc1dd85a302f61d549a483df0f3648a48528c9726be069c0d68557190614cc42d84cf08561efc437920b01aa01848ee8c7681ab036407084ab01a900be09a82a100160ff4203877f0e8a0efc1dd85a302f64d24077875507be13ac91490a526be069c0d68111005e1cf42c686cd0c5e227c4368adf033646a48538ae68223002c1fe84070efe0eec1df813509d64d240bd85a30e8a0a84914935f034e42940d6800b080e1d542ac934901de1b3442587c709d6062c91e84bd01ba02ac08892fd147906b6043841c834f38e40bf80dd035a4dea09ac00b080e05ec1fe877f07764d240818135192e044c3a38589034e2c8c39e8ae90e022b5a0d3d349020603ec005867525da0ff415e84070eaa0f7c63b81b90206351407d82bd1c7205fc64180dd00c2473403a885b0f7e133c26d851710de1684905919a826b4d2408181131a8a002c1fe84070efe0eec0bd80ef0eaa0f7c36b86cd0c5e227c43681a7026a020c07084bd23862b7a09acaab005e04d424c41a7a692040c6a280fb001619d497683fd057a101c3aa81a70373020c1e480e1017e136a0d3ce3901ba12f48e1855882f7002c67181e482df522c91f4091812211fc4a7415f899e4ef209cc17d02dd006600c8ca0826b2b441928ae28247011420340fd8dd21b5c82a924a805f216c58b40198ab22b7a005c383001603048d5895b248d002e005801906722d4407e801906720cec1c185931fda4d24007925f057a05b48fb92290c7a4324017803d01b2038413b829d10d103f600580fd267a328207ec0190676293c005c0fd269203bc1c182bd00320ce419d800b0b4e003c2c9925f214a47dc914816d0c7a4324017857f007a05fc06c80e129e209dc201930d05521d54434846b00ea25f207ec0fd00320ce49b6899101fa4d24077838300320a8419c800b063604e42ca817120be05b48ff85750afe048c971813515c2062c64f41358c4604d2091c0ff0672444ca638ec910be25ec85985c10246148c12183b703a104d62a4865f05960edc201877f250e19e40ea80d901ba018425e86c31132224c3e1885d23fa04d209fc18b18b504e607e934901de0f7c09c813d90b6321a09cc13915be2b7456c84cf247904e60c5809f190903f69a4801906720cec1c18139001e164c92f90a5245205b4017857f01b20384a7880ab261a032c25e80fc8273006419c833b027a04e450c413d8ed205ea09cd34901de0e0c15e801906720cec005831b027205c48ff8a4d1412188c51f859502da15fc2ba905f0542234c52585410b123b3452883bb0dee4a1c10981d509ca290c06c868f09a246a4030872f148d04e619d831b149a292436b81390d99006610d8019068904e6317889f093100661c1948d067e0e0c005831b02be4d2497681130e4a03bc07d813d23fe18f40d1817f01b20264167801918be2d4409f8c4c8033068c31e81391892312c6238027283a006209cc725033e1bb409c8ecb004e14a4319838d23f64a0c600828717f1067e3aa92d102df4db4650413998b204e4569802718c20eac143415f867e0e0c005831b0b1205f49a492ed02261c9407d813d23fe18f40d1817f01b2038404c82cf097a05bc6258b3f02be31320b7c9e118be2d4409fc98923f60e345ff413999fe34046568cf70ed206f2088ca6704f2297a074ca1906762cfa03fcff306a23e22033c6270dfd016603f80d901c213549f4400ba922002a00ccc7f194e322c18a8ca8801700640d3837d00ce002c0ab81a706fa4d24a3d8059075e0cec8ec87cd080603a417f82370eaa44dc0b78037007a0a04899886880b3069c005837d033e073ca3d85950ad615a49a480ef057a0c6c1a2812725da044c07d8139027a04fc8ff80d9222e08d401080bf00b214cc99491d9070e07640dc81cb02221c3c3ab8ccf1ac6353c3258d7483b32cac5968287164104463208111199e0a1c66441cf8ec205ba0e5caa119a2362c48e86ed090a35fc0f78800837330cc0ee932c82df16cc558400b86fa069c005806784620ec43e6816f23fe00f413b400b801600668d5941b0371002e1be8067075e002c3bf840280170df403383af06761c6c4f18a2d00320b9c9a49259001600dc41e41b9834e0d120cfc1a706fa278c9a490a10b863b240cf4067834e0d14a3d85950ad615a49a480ef06fa0af40d3831b25da044c09c813d027e03ec8ff80e101b208d425e81cb222e45c405f80590a661b940338c4d1976245a033c0670ec22d4498b8b4a80cf06e4033875b039e1cf45928b190c3e2c420e7c75b0e1e16241d58111117a14dc61640679aae2ccc6c28d6b00ce35ea0e5c9e3286e136ca2c80be837316243b586ed262e467c3138c7682bf150465d86230b5245643814111822220848e34019803a004c006801902bd06ae2ca9288834f528c07941a388362d4411c8ca482bf1ffc0af419f84ee0a0411b866c83372844507819389964e4a0c0c69d1fa505fe71c80d882fb1dbc3b58ca482c7148c3788a58811b0234284894e812b147c04a41618986244a057c20d042102a605780a882bb0ac40ec402d856e00b202fc12300bd052e0228400828f08bc93a413b808a059a09bc3bd028d04c62c889e4825b07cc43d41258eb225c208fc7590a1d034e19f821c819b034c00d80cc82374d841708cd4821b) (ReplayFast.packedGroup 6 0x16e14289de800b0a0c2e985cd00b61a4c33c80110f121714336801f01be15042c491310bae1b6400d840d21ba00144f6801713ba241c83c909b091616a4844886d095a45b40c386251355001686e854100360b340c7800511fa1cec46e4005800a043202dc05b132a00443c485c50ba619b406f91310bae1b6400d85cd0192135431a808900e6438c36b890081bf007c0089131003610342e985c513de277c336878913fe48b43319077082a13544e7401f802244c44f589f7003610440b589db231a272418a89f48023002c2e985c50cde0604008877f126a069a00bc90d13fd0046005801d0022174c2e2866f0bae006c00f801701be08fc9f3868f13c628b417541bd8dfa3f820d3c5d70b8a1b640a2909a8303175c2e285d30bb617349f981810ed627fa0c0c5cd0bb6175c2e285d327e627d20bbc16b02ee01cc36f417791ce24220b5c9f712c2240a0b1c16307d20fb480241639f660f9c7d140df8016019c00885c5220a03da066ccd500cd02d6126827d00cd024e1f580228117004400f85db019a4a6203ec179012501b613f824f00cf019c05a85a703ae2ebc497893100da2eb45cf808b0fb6289491083c1242a2e6c4ba80df0dda0c9c2c488ed00fa370c070408b81822ae40368b9f00ce2ebc2d1892f03ae05ac1ba837f173a022c5d384e30b2a040ca42854f23b6058c27789cd04462e6c03d8b3511020e741fd83f50de5022e38980b50b122eb40eb84dd0dae022c45788b9257621cc42993bd227212045d1416b975a24bc05a811f174e2e8c5d584cf10a904d602980d8823f05c42774067975a047c05a858900da2e7c033837f21aa2e745ca8511174612f426093711749019e0338ba700da2e7c82f85950e62054455a90d502d61a1c497946a823f02d42d387db00da2e7c0338ba7123a476c08f8bb100da2e7c0338ba7020627140eb89cd166a43cc4978103139a52142a7859510c213bc4b7850302e20fec1fa925d1c51047e0338ba700da2e7c3d28ab880db236c05a4067816a019c5cf806d031e289207ec30907ce0a1a036c0c11572019c5cf818d0169019e0338ba100da1ce407e80b50316289207ec06d23562ae2036c4eb03ae047c1bf8b9b00da21ac8bd91c7253a0e1c1fe80fd01e6037c560406d83ae02d409a818b277a047c29b81770f7e132455e806d179d05de05a81d7157e2f440368180826b047c0338135034e075c05a93bd0a6e1efc2648bc906fe13ac0bb8bce834f0dfc05a853709d6075c5e5817717a20606a668bd682ef4bb40fd413583ae02d49de8a2b099e28ba08fcbab1736019c05a85370b0a075c377811f17761c3c09a8abb0756062c45e8a27097a02140704135823e1bbc05a85370b0a075c86a884d117a133c5de411f8dde02d429b858503ae0e7c9a184cf1745019e03380b50b0a075c5d591a910de2174374851a81fb1ba4435886d10de45ec8b6885d02ee0c6c6a34067816a14dc2c281d70e1e019c5608151230a43545dc8b990dde0ea445e849d097a4dc45ec406780ce4d3c05a4067826a069c0338181016a14dc0eb8b95023e0eb407780fd139a4dfa0d3c13509d602d40eb831b067623b430f8bd3050e0eac5da4067826a1c54033818189d602d40eb8bd311da187a033c0b50a6e075c08f86d701de187c4e68bbd00ce2cd20bbc70f2496371c0454135818202d40eb8abd0c3e1b5c560411f8dae1ba429b858509ba165c9229053094648f40bb8441109502d605a8ba90dc214e42a28547174e05ec51840b5975206045cf86e1034e164c0eb800f174e058405a811f03ee1b5c03a862117aa1bfca0e88a91779047e5d486e115822af409a8315157d02d65d48181173e1b8421d81a7008a075c5f5800f03ee2f4c339914b174e1334331811f082a02d45ec4181837a06041ef8ba90bfa19da0dec181158205845d4418183022ea40dcc593008a3a0a0c0cba9026a1b5c0d381d70dc206046458bc7067a486451d4181973a0e3c1bb8180834f2ea40d38b9f02c2009c11682f90b061b8409a90dd062a2af20d6c04524f5069e5d481d7087a2eb455c80751745047e08f867f0e3a2e9a0c0c309026b2e9c09a818083372ad44074181974e075c0078073157104d62c8813482f70114a4641618b2604d6022918281cf039c088411382263f3c7eb86a11fb1044e08986b10d4e3f7a089c1811fa10446a0386ad0d72422a073c6a90d7e4202071c6ab0d6e422a06ac26d1fc502062d180e3090615fc040866e805f17d4873400b8706002c01783fd0782101c0a89096817f150c8e140598986058433f888f0d85014e0658452805f014c017933f00b2002c203802f0eaa4d2408180ef1942322463e92571935016600583fd080e1dfc3a283bf0776168c0bd93490226016405f9229214a06b202cc00b07fa0efc02c84070e8a0eec2d182bd2692138c82f80d4817f0a84914935f034d00be017805380164d2415e84070efa14a42c9816d0afa15fc02980e724be003c0bd83fd021200f401b92e302fe331411340538b26154c8d1852a805f04d400583fd080e1dfc3a28747077e0eec2d1817b26920af4150802f0b2a05c482f80ff02da0354029811101b2038426d80c5124a02fa088c57d0e22103c9cc801a80a738e40bf91ff01ba4dec12184db00a611ea06ac0ff0a9a335c9df912528d61b4c8c580d8805f)) (q (ReplayFast.packedGroup 6 0x500c0978a4e80ef001404a8ea501b205e443c803905760614561400980b61aa430c800b00ce0b1c0ba8033001a0fec77181a5008a01dc0048f9f29ae4eb406c898f1d7621e4043808d1e9d01de11483f70016019c771804506ea3a04746826f0cb24eb43f987f106be38940c1883f116e05e456f8ad90b1201da004c05b0d521afc005806705a20b1c0ba8033001a3b8c32b8045000e02fc8359073275a03644c78ec510f2021c0468f60800f2fd45a38045190a0fdc04a800700122b640c58a44817f002c03382c70922121c0bb800b00ce0b1c1fb800b00ce02541ba837f000e06ec0da8009034204cc928894f115e142495d408d89b6126c0e3400d8016019c7718fe31d22092c7c9800b1fc60234285908f0bea22344c691f52202441470f8f671dd2086c00682ed0256409420281431fee496c1db82f4811b002c13893ad080a086c4c74077a2e61caa019c145027a052c02d81750016019c07b810507ee01140038019017e002c03380f7020a0fdc003837f012a0dd40198ad315b243044a78ad70a6e218456e40338016019c2c480bf06fe03dc1148375006631540a7871324a222bc45c880d10e60d5c8d4839d18e61ce46214033817e002c033837f0b12061c07b8ee306ea00cc03b92af030205ac629407781de040408180fb18b2495c629808500ee007406c4033800a049c005806701ee08a404a83df029e1c4c92890c1129e023445785350a6e1504406811706ae0e7419a88090f6e00cc086810322e232348b78c76806700cc07c400786fe002c0a88f0523560bbc06f8165000d02fe1bf800b00ce04141fb80f7008a02fc068813715a604fc51f413780163b8c1fb8fbf06fe011409b817707422b7a09bcee3034604ca068c00b02b604dc06841a3831605e41d2839d1d62294451e86f70df104ce1ba8ad9141204cc4a740bf86fe002c033810507ee0b1c05f81a1808a068a0c3c37f0016019c08283f71dc60a4c07b80451e160b1c16881870342068e51f8c5b17de062c3c68ad28343002c0338ee31e1603dc149810507ee0b1c1688187017f02fc0bbc3f7008a2fec3c68018817f0b442c49251117221cc8d480bf18e62d1c5228087025e097a05fc375099e253c05f8176830f3c8c0608d9b00160dfc87880950302040449d80fb255a014c0048e9902f22aaa0c0c00b00ce0dfc02292af139a2d145a68b4721822d020bbc541149d05ae0fa9202827b05d402d814b0016019c771813d19563e8a0a5c00b00ce05d41fd8105028b011409c413d8016019c0228f17027a086c78582d112ad04f678b83fb1e5d04364558e2681bf43c449b91490771025604a896701be043409e406b859a0e5c40c806a827b0634478410d81be03040c788d081bf25fc06f8027021a23440c4816111e1043604a896681bf02544b3897f01be058404a88f1252e261a06fc09512fe058448589bd031223a4968875500e6280a04ac5d50b8e002c337800b00ce06840ce80f681174d8403340838016019c0d0819d26c1016e0418ae100b6058464f40838106329c02d8ca5190e1d5c03a408380b6327c041816115c1020e65280830eea01ca041c05b193e011400580670efa003c9198c9918f6321c20a8083029619cc36e8395043619a483a81a30c7a109c028408380b6327c3be923318f6003c64c8c87082a002c6528045076a0efc1dd92e50b26009c965914b251a520404a8f7680c716fc7b6405b80c631b4041805a81134c74033408380c631b4060818d15c1018e0be83df0b4e04f4652405b831e293200fc18f1411007600281a125dd006e38380b4802f3204649844315b500461c08066801300144e6808301f60404894400580220024002801b081a27149df89d70a4a52a40bb4011802e002400289d7002205aa00bc005081a27144698005277e14940c5801b295223ca008c005277e14942ca85d30bae06ac8c9872125e90026004876b0ed227d44eb8004801300142e985d70bb617342e289ff13ae4fca002c01b000a186ca048005001211a44ea400980120f7c3c08005008a175c2e286d90036332c00880171396273c33188f51266412c1bb89a0802f001400483df0f0200444998009000a0114206801d06ee005c33191b5206610544f74017800a01142eb85c50db210344f6801721bd00764d589ad062a2692008c5c5000a006c6658009008a175c36c805b13be27744e08621208a0ddc49989a28013174c2e28011003a002c03380170cde199400f80090ed2069a004c00500362ddc004401f800a1df4294401d8022250c4dd4011800a14a400e8011000a175c2e286d90ba626c4336800b0efa24d484d401d8022277c3b489dc8023001402285d70b8a1b642e9866d003a007c008800b00ce24d48258e8f04c23f8200fc5c50ba619b400280450036104426990bb132a0ac405a401d800a00742348010803b17142e9866d000a01142eb86d9003a002c0338935047e412c7c882551d1d00464dd89b3135e0c544dc4005802200144dd89b30dae26c489885d70b8a1b642e9866d0f12465c4dc4005800a1c3400f8589002244c42eb85c50db2006c20685d30cda1e2404489ff13da005c4ee854121ba41e484d848b0b52241c437806301162174500855f11c9022600887890b8a174c33680050e1a44c42eb86d9003610440a28fe921361acc84a943d13a9) (ReplayFast.packedGroup 6 0x1cc00f8011078a31c42b1811280e702f404b837f18de1dac03940bd8002025c628809718de15041ba805b129e319204bc14f0182025c0c78a4e812f053c06380bd0182063c51f8a5124421d4c51e8a35012e016a063c0bd02b2007c060801102420f14946818f244e0f140608a3d146a29441c882c5079a3e6a05ec779018e00440ac801f078a162405e41598ef2074a063c18f018e03040a740c78dd21de42a083df147e01cc1c79267003e231c4398159018e037425e92d91489056639883df017628d40648159148d04861ef832d029e054406080a902424884a5483cf14a2291c51a86e902b318a4522414f831a007a08cc5370a862922003c3cd000d044e1bf8c3f0b0a0dd49138bf1108e23048b691cf0cd2319205ec18f01820dd451e8393118245b429f91ce800f1e349858117000d007e0008045017a046406f837515be2b54571801f0226052c572878922a5052e2c486e922ae0f8c911411980222b4c05e801f0232011456f809506ea248456e853700b6253c56c401f80022b54022801f15bd044691e8ae2817b011456f8ad90b0e0dd405e800b15aa00445698773031e2824088886d22da2094089c6d5290a1cf2088c04515be002c56a8773012a064c56b886115ba057c02d40bd80022b643348ad515a2011456f837515c61de42cd80df017a1b6c0ab938915b902f63b580bd031e0942003c0c9000d039e08980e70d660442096c5e3089204b2051c04502b231aa033c0a300cd046e122811a8103091404041438812019a0a0c17f00cd002e00580668173091405c413f848a159a09ec245131504de12281ba8267091449b4129848a3332093c24523710496a3d80668117022c033411d848a4f6a08bc24527590436122935c820b091487940f9835e019a07bc245036d03c6122823a81d7091412040e98502019a072c27700cd037e122838481a720bc0a080668047008c80440078616001a068c3d123dd03362fe87888197008c8264005800a25d205fc005033502b600281f0811b0014388408b800a517a041c005023901ee002880e80b300149504051800a4322010c00500410136004800b00ce0114007925f2296016c00d804d190601645468d6b0c4219cc33286d700f6356c26b808301e601449359083209641d47f0844704b638749ed8f2c80a3002c033907b211a014438f935d2681020e00580670c7a53545bf407b809a01646b5800f19061b5c02d87690016019c332867302c22c6c2ce801b0c42002454684dd24be011421684370456308c66183b7225618f436e908c80b3006c007804d00b6320c00580670cca03943ac8c890e1e1ba436b94670a35013600d805b009a0c54022805b0036002c0338667009a01bc4168415099a003c92f914b00120164553807b1af6135c339906a80f7105429c84cd0016019c33380eb065d0166022806f10861e4c20a84cd0016019c333805880df18bc0b74059801e011492f914b001619cc308906a809b003c64d805b0036058400785a7009a027c593404d8c42133400580670cce058400785a70dd21d7c03a870f024a016433c8681163a0134564401ba4be31cc0b0925f15ae016c2d3809f24be31f2004c009067e01ba004c01b00122d4200dc009024e002c033806f063602540748b4f003601ec3328b4b0db606c47fd407b8002047a037c00b00de03ec080800100f619cc005808b00cd01ee00083fd080e045c2a9801300de0404046800b0efe0efc11d80b50016019c953811a80df00140a1806f00f602b40228083249d02b60b389cd00121d240c0408d82ae06b41bf81e48117335405a896d003a0f2203ecfd7037a3e8a00dc17d033d003600580b8801300040ef800b001251540ef800900164404066400983be002c004801b001a077c0058daf10d2169406c401b83be002c00d808a801b077c005896d001901de7eb8fb104da3982006c00d00cb002c0338cd50067002c339400d83be002c4b6803280134bb40d94007a4820f14175835c80030514005806700b63b8c0198175008a0dd400386d50fd64d749ab821b0072000416381430252292c5228a3501b21c9c06580ab115e22e4523884110e602b428687be8003002c7718657008a0dd47d18fe31f963b5c6fe83f70256050c7df8a45149600241bf8fd7147e0734000400782ea00cc005805b1dc6195c1ef800d07f60fdc0038fa31f7e3f2c7f080091fae1bf4000887913163d040ef860705ee0ccc40391150382070c758829905463dbc9d68fde80030f7c6fe8207089204bc00080f1066d0026731800b0cae3f2c0188fa307be22344c691f5220237f47a0812903be012417b806501e20cc2003c1750066016c00683fb001201dc003888d00f9001e005806704960b4416383fb1dc6195c80c906f1f1a02fc003407d8016016c771803302ea01141ba898d23ea44040698129149629141bf94b9147e25644a74077801a0fec0058ee30cae3a1c7478e8b111a47d47168129028613c4a5c8a488013016c005806705a205d4019800d07ee0fec7718657008a186435f86a90012094c03b8e8f1d023a247468e570dfa0234712807d1c9621e406c407d8c0e01f2046c4ad01ae136c0468dd480ef002c03381750066016c00683fb1dc6002412986a90d7e186416383f70cae0114125932728ba3e2c7c78077095a035c26d8def011b))) (q (q (ReplayFast.packedGroup 6 0x1260008fb0808f00047d740458002397201fc00106e100ee0008368807300046d0400d80023ee2005c001001601940068047078600ea019c07d0089000e000800280630004a46402f801a1e02016c001016900ae000948a804b000405680011f6600bc7ab802503d607b4706888d208100960008fb3005a412401286ad020640ec0188ebd005500c610c802a804b00040128ebf005a41249e191150fea18247d9829710ce0b740188033007202e4706403980023ecc0128ebf005a412430480b710cd00ce012811d01b100c60008fb3005a412430480251d7e219c0698001004a3afc01690491f660a5c73c860910ce0414819803100d204f4706402f800200b402d80af020500b600080e9005a3d5c05a8613055642fc48d85b0805b0004056802501b2223400080b500024104000802d1c1a3ecc0128ebf06b61f9c3d9828f009639e406e80ad011e031c01c80b3093605e481682af07b6018c3a380cb209a159426c803301020fc435e809c805b0184015c0d9004b00047d9802f01ae383405a802b004a06440ae82b9022e12b485f8603208240b47ab820507ca0124146803e804b000401780d71c1a39e401280ad1f66412402d81030bea02bc7ab802d025e04ac80288c51dbd00b60f580490522185a015c001005e02d405680d71c1a3ecc065904d0aca4674819802b20921aac02d402b800241340ae802d20823d5c35e802a805f00bc04580e2805f000481d805b01e641047d986ad2092497c01780ac81c7000434c80ca813b027469340d38246410205cc21502c502de0009041005606fc819409d906e40ca045c00d0f11021e0008046800b0014072407d8eca1af40714045808a424c84786a31fb901de04e80d2808b142c7f1869d0d663f9a01ac035008a17f42c98047009b059c100816c806b0204026403389b21092006c035000200cc00680ac806b02e40008033006a0854056403583be02e408480010066002c1ef83fd00ca047410580f105060ab41578145010e022c00580b9023a00cc1ef800111aa044c03b807d02ce043401a86fd1cce09b47db4035824a09b471080351c8d01f6000800b0172047401983df022601dc7588f410096440c7e585e308aa051c03e408b81ce044c03b808b1cc63ac47a08fdf011e012c9e187e70f6602dc24d84da81171a747da826d0115049679e8eab006a3eca089c11304ca098c73b8e491c461acc4874113822609840818f572082243c75f41139c4a392c7468e8b0d52243a078c0650016042409b80010016042407881e480cb000403240b9800200cc05681130172002a089c21b0225048e2fa812c82270424000800b07fa051406c81e50265042600080330169040e7d990410d524122079c6b10d7e3eca076c13f00b50226874816c805300a404486b30d46416a044c08920b103967028df11bbd034e076824281171a7473240898d524182040c77d01e501ae028816880a7014c132826100024132029ce9104c6000473f401f812a01ac00f810306861b7408380ff07a213f400080530112043404080ac811307241e886f70112022c444831880e701cc7f18fe70d423f52041c0830631004e2c980450b3e04940b685790afe023402380450b2605b40a9813b0bfa004c084408d81ca0b2c05640138b22436c0b8809500f6004c0988015144205ec2a5913724b2034c05a85071292023409a912c81d71704075410382061b72079c1230016052c08980f3025204ea0a5c033008a02b207ec0fd0dae0f840a5404f8af2013c028414f89c64672050c0a10041051e0868166817b000405e41458efa0132078c593035a3a0c0aa80f0827f04fc26384d1191d04fe63c84c918e904b602380f6824300dc028403d8bf600f407b4113827e002a05cc0010171042e000816681f300244a98ad3074e30f2074c0010159024e525818915bd003e00080928013003c51a800917e2030456180e9031a2fea074c00f146a0254000811f17f249a4013925f00b62fd426b8c0117e62fdc40e871c801f03a45fd80f917e2003c5fc804d0efa2fd42c5923317e6105429e800b0c36016c2548bff02162fda07cc0e917f605840c48ac281d303a40c78bf081d303a456182c1000203048d5928d07f903a60c580091469037e1f486c480e74744039402b805604b2067c4bf065d031e14781c680cf033c03340bda6c20392051c415014502b666a80e8814f02540a880a7214a02b205dc0f901d100d62ef803480d3065c3f387a30092112403440a3897e41b204bc697028d01ce03986ad0d724262039d0850d46421a00fc01f0db901ae27d86dc800b1ff400281ff1e05007e081834880231bdc18c4005840a1ff2000c005008a3284002804500222b7c00090dd18d500460a28045000a000463580c102a20dd402d801f0022316c0398bfb0f3a0e2c04b819501460fcc035881a812f0114002800118d601cc3ce8bfb003e004402d8ca30f0a02ec34080c907b63f9a039c045000a0004635801f0022316c02d87530f1a509c651838718924a74460806ba2da481c642401f80b60114002800118d603041ba80df078a489c0518bfb00d6001c6514005817a0dfc05e809700e6007c1e28375187e00442c48005070e0f346388563253a23048b691d500b5001605e8073003e025c0088095000a31a40638007800e2322063c0bd012e) (ReplayFast.packedGroup 6 0x3e434b8028813700cc02d4071945a019201dc03b00cb029405c806480a7014c0d440658136028c0388c5b02c20192038c0710137001c56980df18b606340524071800e026a010c03700e2008205cc189000e2b4a027c575009d025e8a9809680ef0d9c03b40a988761082007c471001d029e22d800e813b117400740898c62003a040c54d001d01a621a800e80cb09cc051405980b23862029c4d9001d0036044805301aa0032031c46d001e018c03480651bf101a6222844b1bed018e236800f1f9e37ec2238fc880b341fc224906c800f001c0ce810b014e0164910928d000e042c0a8804b0b2a067402c80a7244206b409c808b0152027405c400780d2029c3a980070102031a003c00705ae049c03140698196034c866852f096a01a406c40cb82a206b44278004814f05440d6806f000501a60a8804b0b2a042c01b80d7014d00fe0ab803e8093386c223906e804b012401240659f8e11247e7400d80a60032024c04900d21acc032403180621b72002c0050183022c00140b98dba030481540ab81d217dc079404d81d2381c05e403d812a04d2002c0cb01d200142c980df021600dc02680f2800b06b401e81570196042c05c80f3019603a42f780df0126033c0478005015501362fb85f90099032e08580870f82447404380df0b261804026d071009900f60ab81550216032c043803d01ee03ac01640498d461a7402440f381d21eec05e407980f2003a078c551001d007e15880bc8017002c00f40df801617f2021c00b0085033e005832a819b002c06640a9801602a2064c00b06c9030600580f4817f002c9ee40b380163192058c00b1a4502b60058d288157002c5a140a580163142051c00b14b5024e00583488123002c5204085801631ba037c00b0f0d00ae0058b008033002c56a401780160f5a001c02b0006005c0c6818f15b2030452240178006005c6424003802e00ac04a806f000600c405f80928007005c0378139003201bc00b8c97010a323c015813900b60244a5480c910a214bc44a80d3096a12ec25e86790006198c06f406f810a005c015813900b606340c784cf014a028c9de886d0c5e01bc0608091148d01be02d84cf014a028c9de886d14122b6c07e81fb00de003a052c095006202fc50440a395ba0304524408580b6126c00b802b012a029408580ab0182037407e80fb15be325c0518085026a02c400440ab80b6130c24d8017005604e4525818915be198c00183e906ee316c0409227194615dca12870f0e650296015818f031a005c02d84c3014a05440ab829f0005029608580ef0096165405280c102222b72052ca4f247a2922015c00b002e04e402d809518d600ac56a80bf0182319463481190f7e21b4317810b01de03d492240a38272003c26d80ad01450246069810b231a03bc91f800e8057002c00b8139021d005e00585652466003c00b8c69001631bc02d831518c9005e919800f0d3215942d3805b02c2135c00b8091014a00ac01340a580b62b742218c9a8123016c64484a515b1009e067849f0d3a0e2200bc01700b5008e236800e802700b40f380bc801f016c011800f0122020456b400f801603c4059809100460404577800f14ba1d4c0098108801f02440598aef0046040401380a5123e4a6463c800f181a33a4055853719ca1efc4358841106a032407940f1820203b6332837b05ae0092059c09115ae025408080b302c20422059c0b302c231e2059c0bf01e2040453d8a7f0a6e0ddc4a740818ea61c6c1e680b312ee1b44040409182020634080802318f2009c048877703122a12048c02318f2009c080817303120662011c00b00460404076809118f103b601189d102020434589810b00b20412048c5fd150e06240b08b128047008c08181b90121008e0818091020231e401180ec82071d7408040918226002c04885a70bfa066439887810aca04040818b1115de2c24a198b0c82270584048c10100460244080837719dd0246080802318f2354c677838f012234ea086c18d0201040e0c481018016318a07ec101021503b60c681031621008e63c818d01fa03b408a94a9004503f663c818d031e236450780bf01fa29fa084c18f18f1040e0c783c5150a32f44aa81490dde34ec60e862901e5008e0118ad681db23dc07e8b0d031e03745074023820631e4011810301820414076944f0e1104160c78a86804703040818023244232e40c78a5280470bc4190810502120ddc00583430f12008a084cceb031e2972082c00b079a0d0c047410382c22b5a079c0f31a7e040c0b08b0a8207002c68680f31a7e17f40c48a7c81e7002c0818ce71a1a1dcc0798b0b1386350405f83c51a7a32dc190802b1ff5040e0058d0d0ee603cc5858d410a82002c4e18d0d017e34f469b86250dae50cc45a8d4310ba48847958cb681e7002c0c68d0c81e3016408540e78ade15fc025408980a639a2000c00101110136000804c81cb00040b840238002008a046c001011902ee00080ba81c700047f6406f800201ba06ec001023d02fe00080be81a7000418640cb8002046a063c001028502e60008140816f000474140b580020d4a059c00106d902be00082a0815b00048a5409d80023ff2047c0011f5501ee000807a810300048bc406d80023eb2034c0011f690196000904280c7000403640618002367a025c00102d9)) (q (ReplayFast.packedGroup 5 0x3479280d9000201440478087005100360d680c0800f0014042800d000e03042d380750eaa186a006c0c102c20062003c0c1001a152c00380b1001e02b2003c005018203c42a580070026013c0154013800a03042d38054801f0014085801b01de009a006c00d000e03042d38042801b4b4c060400b80ae0302002c005000e095c05940058016003454481610009003600580df1909002e2d380c0800b02cc50890dd1515000e0d6810b000a05540a980208003000c0458003001600ec000800f001a00ca000c0030002152c04540018002000c85980110b2a1414083800f017e025400a84e300f636c406d400f819a003c017400d81ce042c05f8095019a022c01780af251a164c02b8035035a16ac00e803701b2007c532400b8006022c06f85a700061d54946802f2442010a000c0010be2088c31b82170155000636e800b0352002c8848139011602ac23a80010045002e04a86dd01ba4a342ca9147044644240188017001604e404580ab04064194104800d017600b400986930d22019c15780828027168c009400ba28e088c26b86950d22002c0854017812a1b7406e928d2212001c029809b004a022c01785a700e2005c04881890085004e2ff84e7257e451c946801301a220c404b40318062024a011c06300b2008c01f804b0091016602c802280af164c03f4027804e016a012c02500b5015604f805a80a701f402d404f862a016a026d20700b5012e35c805a8083133402d403f8d7e016a01ec2cd00b500ee076805a80670254002810b035a038470a812080530d2c026401d8696023200bc34b053e006200ac04f009500460008015013a029c00880bd0e32005a008c0c10b26038c0008011016e42d405e40178442001200ac0110bf2017407280a880230004074400f8dee4a32000c6010082017400080a7202a0382000c01d027200449c2819d008218040fe919d002a017404091131dba252c328864f00520004007806900f2017c175803f000e019400b8032801f0144050400180523b7403d808100d201e402a800f027202dc025800100ca15d40a88799019200ce045803a80530054051803c803b4674300804100ba014a008c601008201748ce8053222600b4052819d008218040fe919d002a0174040814f027201ac00e80c3018a01a402a805700220224053808b1b4e01cc02d4011805a0264003822500b600cc05b804b0052168c03b81c5002101ae05280d88067016c0378032802b005407f806a814b4674300804100ba444c0ce80a380f201ea019c3db006501fe05b8064806f00dc027403b816a01fc01d409186ee024203fc07f069e0d347ba4029802e) (q (ReplayFast.packedGroup 1 0x53400188ae8013001c0048001007a0304008804706ee015a004c0050182010400d4003800a01b4030803925e20112000c0070012030404a800b0006) (ReplayFast.packedGroup 0 0x140038001007a03042c7800900ae00341bb804d0e26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30904 : (runProg 6 (evenMask 217) (s30904,get4 s30904 0) p30904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h70 h72 h78 h88 h90 h102 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z7735,(R u1 Z3 1)⟩,⟨Z1006,(R Z4720 u120 120),Z1006,Z1006⟩,⟨(R Z1674 u80 80),(R (R Z5520 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z181,Z3795,Z7837,Z181⟩,⟨(R (R Z1147 u70 70) u88 88),Z5024,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1944,(R (R (R Z5625 u26 26) u90 90) u102 102),Z1944,Z1944⟩,⟨Z2796,(R Z7012 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z496 78),Z4232,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1390,Z5271,Z1390,Z1390⟩,⟨Z2202,(R Z5744 u124 124),Z2202,Z2202⟩,⟨Z3073,Z7421,Z3073,Z3073⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4452 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u78 Z1553 78),(R Z5399 u120 120),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2328 109),(R (R Z5857 u120 120) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7602,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7763,(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),Z4947,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1778 u102 102),(R (R Z5563 u102 102) u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2645,(R (R Z6889 u70 70) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z244 u70 70),Z3860,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1165,Z5050,Z1165,Z1165⟩,⟨Z2020,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2020,Z2020⟩,⟨Z2843,(R Z7095 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z557 107),Z4294,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1420,Z5298,Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z5770 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3153 u126 126),Z7460,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,(R (R Z5434 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6459 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3355,(R Z7647 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7787,(R u65 Z71 65)⟩,⟨Z1093,(R (R Z4981 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1843,(R (R Z5589 u26 26) u90 90),Z1843,Z1843⟩,⟨Z2681,(R Z6943 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z331 72),Z3882,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1198 u88 88),(R Z5219 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2051,(R (R Z5684 u102 102) u124 124),Z2051,Z2051⟩,⟨Z2860,Z7142,Z2860,Z2860⟩⟩,⟨⟨Z611,(R (R Z4372 u26 26) u90 90),Z611,Z611⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5341 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2248 43),(R Z5799 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3241,(R Z7508 u88 88),Z3241,Z3241⟩⟩,⟨⟨Z957,(R Z4592 u102 102),Z957,Z957⟩,⟨Z1608,Z5459,Z1608,Z1608⟩,⟨(R u113 Z2507 113),Z6649,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3436,(R Z7664 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7812,Z141⟩,⟨Z1109,Z5005,Z1109,Z1109⟩,⟨Z1879,(R (R Z5607 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u62 Z2742 62),(R (R Z6977 u70 70) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),Z4102,(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨Z1254,(R (R (R Z5243 u26 26) u90 90) u120 120),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5714 u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7264,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4424 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1501,Z5367,Z1501,Z1501⟩,⟨(R u45 Z2306 45),(R (R Z5828 u102 102) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3270,Z7548,Z3270,Z3270⟩⟩,⟨⟨Z990,(R Z4648 u102 102),Z990,Z990⟩,⟨(R u16 Z1628 16),Z5498,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2524 49),Z6788,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7683 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,Z7740,(R u1 Z18 1)⟩,⟨Z1017,(R (R Z4924 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5529 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z6846,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z3817,Z7842,Z187⟩,⟨Z1151,(R Z5031 u102 102),Z1151,Z1151⟩,⟨Z1953,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z1953,Z1953⟩,⟨Z2828,(R Z7023 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R Z509 u90 90),(R Z4244 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1394,(R Z5277 u102 102),Z1394,Z1394⟩,⟨(R u43 Z2210 43),(R Z5751 u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3077,(R Z7429 u88 88),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1573,(R Z5405 u124 124),Z1573,Z1573⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5865 u120 120),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7611,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7767,(R u1 Z38 1)⟩,⟨Z1042,Z4957,Z1042,Z1042⟩,⟨(R Z1782 u102 102),(R Z5568 u120 120),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2650,(R (R Z6905 u70 70) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3864,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1186,Z5194,Z1186,Z1186⟩,⟨Z2028,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2028,Z2028⟩,⟨Z2847,(R Z7108 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z570 16),(R Z4302 u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1430,(R Z5303 u120 120),Z1430,Z1430⟩,⟨(R u107 Z2236 107),(R Z5776 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z3181 62),Z7479,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z906,Z4536,Z906,Z906⟩,⟨Z1590,(R (R Z5438 u26 26) u90 90),Z1590,Z1590⟩,⟨Z2456,(R Z6474 u88 88),Z2456,Z2456⟩,⟨Z3373,(R Z7651 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z7791,(R u1 Z91 1)⟩,⟨Z1097,(R (R Z4985 u26 26) u90 90),Z1097,Z1097⟩,⟨Z1853,(R (R Z5593 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2699 49),(R Z6950 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u72 Z335 72),Z4056,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1206,Z5229,Z1206,Z1206⟩,⟨Z2057,Z5693,Z2057,Z2057⟩,⟨Z2866,Z7165,Z2866,Z2866⟩⟩,⟨⟨(R Z616 u80 80),Z4388,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5345 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R Z5804 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3252,Z7522,Z3252,Z3252⟩⟩,⟨⟨Z967,Z4604,Z967,Z967⟩,⟨Z1612,(R Z5473 u102 102),Z1612,Z1612⟩,⟨(R u113 Z2511 113),Z6693,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7668 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3756,Z7817,(R Z164 u8 8)⟩,⟨Z1113,(R Z5009 u124 124),Z1113,Z1113⟩,⟨Z1884,(R (R Z5611 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u62 Z2754 62),(R (R Z6981 u70 70) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1301 u90 90),Z5252,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5719,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3005 43),Z7289,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4432 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1513,(R Z5378 u120 120),Z1513,Z1513⟩,⟨(R u109 Z2313 109),(R (R Z5834 u102 102) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3275 62),(R Z7568 u88 88),(R u62 Z3275 62),(R u62 Z3275 62)⟩⟩,⟨⟨Z994,(R Z4664 u124 124),Z994,Z994⟩,⟨(R u16 Z1639 16),(R Z5505 u120 120),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2529 49),Z6801,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,(R Z7687 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7750,(R u65 Z23 65)⟩,⟨Z1024,(R Z4929 u102 102),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5539 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z6854,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3827,Z7846,(R u1 Z200 1)⟩,⟨Z1155,(R Z5038 u120 120),Z1155,Z1155⟩,⟨Z1961,(R (R (R Z5634 u26 26) u90 90) u120 120),Z1961,Z1961⟩,⟨(R Z2834 u120 120),(R Z7033 u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4262 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,(R Z5282 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2216 43),Z5756,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7433 u88 88),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4480,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1577,(R (R Z5412 u120 120) u124 124),Z1577,Z1577⟩,⟨(R u109 Z2356 109),(R (R Z6054 u70 70) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z7628,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z7775,(R u1 Z42 1)⟩,⟨Z1070,(R Z4963 u124 124),Z1070,Z1070⟩,⟨(R u43 Z1793 43),(R Z5577 u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2664,(R Z6932 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨Z1190,Z5203,Z1190,Z1190⟩,⟨Z2041,(R Z5660 u124 124),Z2041,Z2041⟩,⟨Z2852,(R Z7114 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4320 u26 26) u90 90),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1434 u26 26),(R Z5309 u120 120),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2240 107),(R (R Z5783 u120 120) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,Z7487,Z3211,Z3211⟩⟩,⟨⟨Z922,(R Z4560 u102 102),Z922,Z922⟩,⟨Z1600,Z5443,Z1600,Z1600⟩,⟨(R Z2484 u80 80),Z6553,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3382,(R Z7655 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,Z7796,(R u65 Z117 65)⟩,⟨Z1101,(R (R Z4990 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1862,(R (R Z5598 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R Z6961 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,(R (R Z4070 u26 26) u90 90),Z343,Z343⟩,⟨Z1214,(R (R Z5235 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2066,Z5701,Z2066,Z2066⟩,⟨(R u113 Z2934 113),Z7219,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4402,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1471,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1471,Z1471⟩,⟨(R u107 Z2273 107),Z5810,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3262,Z7530,Z3262,Z3262⟩⟩,⟨⟨Z979,Z4618,Z979,Z979⟩,⟨Z1616,(R (R Z5484 u102 102) u120 120),Z1616,Z1616⟩,⟨(R u113 Z2515 113),(R Z6722 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3470,(R Z7674 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3761,Z7825,(R u72 Z173 72)⟩,⟨Z1126,Z5014,Z1126,Z1126⟩,⟨Z1888,(R (R Z5616 u26 26) u90 90),Z1888,Z1888⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6997 u70 70),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z463,(R (R Z4202 u26 26) u90 90),Z463,Z463⟩,⟨Z1360,(R Z5260 u102 102),Z1360,Z1360⟩,⟨Z2175,Z5724,Z2175,Z2175⟩,⟨(R u107 Z3037 107),Z7406,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4436 u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1517,Z5384,Z1517,Z1517⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3279 62),(R Z7576 u88 88),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨Z998,Z4692,Z998,Z998⟩,⟨(R u16 Z1645 16),(R (R Z5511 u26 26) u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2550 113),(R Z6819 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,Z7708,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7759,(R u65 Z28 65)⟩,⟨Z1031,(R (R Z4939 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1755,Z5552,Z1755,Z1755⟩,⟨Z2628,Z6873,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z7850,(R u65 Z232 65)⟩,⟨Z1159,(R Z5044 u124 124),Z1159,Z1159⟩,⟨Z1967,(R (R (R Z5639 u26 26) u90 90) u120 120),Z1967,Z1967⟩,⟨(R Z2838 u120 120),Z7078,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4279,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R (R Z5289 u102 102) u124 124),Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R Z5763 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),Z7451,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,(R Z5428 u124 124),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6334,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3337,(R Z7643 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z7782,(R u65 Z64 65)⟩,⟨Z1082,Z4970,Z1082,Z1082⟩,⟨Z1833,(R Z5583 u120 120),Z1833,Z1833⟩,⟨(R Z2677 u120 120),(R Z6937 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z325 u8 8),Z3878,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1194,(R (R Z5209 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2047,Z5675,Z2047,Z2047⟩,⟨Z2856,Z7132,Z2856,Z2856⟩⟩,⟨⟨Z594,(R Z4358 u124 124),Z594,Z594⟩,⟨Z1444,Z5335,Z1444,Z1444⟩,⟨(R u43 Z2244 43),(R (R Z5792 u102 102) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3236,Z7500,Z3236,Z3236⟩⟩,⟨⟨(R Z933 u90 90),(R Z4576 u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1604,(R Z5451 u124 124),Z1604,Z1604⟩,⟨(R u49 Z2495 49),Z6599,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3417,(R Z7659 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7808,(R u65 Z127 65)⟩,⟨Z1105,Z5001,Z1105,Z1105⟩,⟨Z1870,(R (R Z5602 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R Z6970 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z4086,(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨Z1223,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1223,Z1223⟩,⟨(R u72 Z2093 72),(R Z5709 u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7236 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4412 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1491,Z5358,Z1491,Z1491⟩,⟨(R u45 Z2297 45),(R (R Z5820 u102 102) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u62 Z3266 62),Z7536,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z985,(R Z4628 u102 102),Z985,Z985⟩,⟨Z1620,(R Z5491 u124 124),Z1620,Z1620⟩,⟨(R u113 Z2519 113),Z6760,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R Z7679 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,Z3773,Z7832,Z177⟩,⟨(R Z1143 u88 88),Z5020,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1913,(R (R Z5620 u26 26) u90 90),Z1913,Z1913⟩,⟨Z2787,(R Z7005 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4220,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1371,(R Z5264 u120 120),Z1371,Z1371⟩,⟨Z2179,(R Z5739 u120 120),Z2179,Z2179⟩,⟨(R Z3047 u124 124),Z7413,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4444 u26 26) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u62 Z1528 62),(R Z5392 u102 102),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2324 109),(R (R Z5847 u120 120) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3283,Z7592,Z3283,Z3283⟩⟩,⟨⟨Z1002,Z4706,Z1002,Z1002⟩,⟨Z1658,(R (R Z5515 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u113 Z2554 113),(R Z6823 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3547,Z7731,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7736,(R u1 Z4 1)⟩,⟨Z1007,(R Z4726 u124 124),Z1007,Z1007⟩,⟨(R (R Z1675 u80 80) u88 88),Z5521,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨Z2575,Z6840,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z184 72),Z3799,Z7838,(R u72 Z184 72)⟩,⟨Z1148,(R Z5025 u120 120),Z1148,Z1148⟩,⟨Z1946,(R (R (R Z5626 u26 26) u90 90) u102 102),Z1946,Z1946⟩,⟨Z2797,(R Z7014 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z498 78),Z4236,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1391,Z5272,Z1391,Z1391⟩,⟨Z2203,Z5746,Z2203,Z2203⟩,⟨Z3074,(R Z7424 u88 88),Z3074,Z3074⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4454 u26 26) u90 90) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u78 Z1559 78),Z5402,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2329,(R Z5859 u120 120),Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u126 126),Z7604,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7764,Z35⟩,⟨Z1039,(R Z4949 u124 124),Z1039,Z1039⟩,⟨(R Z1779 u102 102),(R Z5565 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2646,(R Z6892 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3861,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1166,(R (R Z5051 u120 120) u124 124),Z1166,Z1166⟩,⟨Z2021,(R (R Z5646 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2844,Z7098,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z558 107),Z4296,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,(R Z5299 u120 120),Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z5771 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z3169 62),Z7464,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4524 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6460 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3357,(R Z7648 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3682,Z7788,(R Z87 u70 70)⟩,⟨Z1094,(R (R Z4982 u26 26) u90 90),Z1094,Z1094⟩,⟨Z1847,(R (R (R Z5590 u26 26) u90 90) u102 102),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z6944 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3883,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1199 u88 88),(R (R Z5222 u26 26) u90 90),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2052,(R Z5686 u102 102),Z2052,Z2052⟩,⟨Z2861,Z7144,Z2861,Z2861⟩⟩,⟨⟨(R Z612 u80 80),Z4374,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5342 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2249 43),Z5801,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3242,(R Z7510 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z958,Z4594,Z958,Z958⟩,⟨Z1609,(R Z5460 u120 120),Z1609,Z1609⟩,⟨(R u113 Z2508 113),Z6673,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R Z7665 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3735,Z7813,Z161⟩,⟨Z1110,Z5006,Z1110,Z1110⟩,⟨Z1880,(R (R Z5608 u26 26) u90 90),Z1880,Z1880⟩,⟨(R u62 Z2748 62),(R (R Z6978 u70 70) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1267,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5716,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7270,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4426 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1506,Z5368,Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R (R Z5829 u102 102) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3271,Z7559,Z3271,Z3271⟩⟩,⟨⟨Z991,Z4652,Z991,Z991⟩,⟨(R u16 Z1631 16),(R Z5500 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2525 49),Z6789,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,(R Z7684 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,Z7744,(R u65 Z19 65)⟩,⟨Z1018,Z4926,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5531,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),Z6851,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z191,Z3823,Z7843,Z191⟩,⟨Z1152,(R (R Z5033 u102 102) u124 124),Z1152,Z1152⟩,⟨Z1955,(R (R (R Z5631 u26 26) u90 90) u102 102),Z1955,Z1955⟩,⟨Z2830,(R Z7027 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1395,Z5278,Z1395,Z1395⟩,⟨(R u43 Z2211 43),(R Z5753 u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3078,(R Z7430 u88 88),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4466 u26 26) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1574,Z5407,Z1574,Z1574⟩,⟨(R u45 Z2334 45),(R Z5867 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z7619,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7768,(R u1 Z39 1)⟩,⟨Z1044,(R Z4958 u102 102),Z1044,Z1044⟩,⟨Z1784,(R Z5573 u120 120),Z1784,Z1784⟩,⟨Z2651,(R Z6909 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1187,(R (R Z5195 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2029,Z5657,Z2029,Z2029⟩,⟨Z2849,(R Z7109 u88 88),Z2849,Z2849⟩⟩,⟨⟨(R u16 Z576 16),Z4312,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1431,(R Z5304 u124 124),Z1431,Z1431⟩,⟨(R u107 Z2237 107),(R Z5779 u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z3182 62),Z7481,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4540 u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1591,(R (R (R Z5439 u26 26) u90 90) u120 120),Z1591,Z1591⟩,⟨Z2478,(R Z6478 u88 88),Z2478,Z2478⟩,⟨Z3375,(R Z7652 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,Z7792,(R u1 Z100 1)⟩,⟨Z1098,(R (R Z4986 u26 26) u90 90),Z1098,Z1098⟩,⟨Z1856,(R (R (R Z5594 u26 26) u90 90) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2700 49),(R Z6955 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u72 Z336 72),Z4062,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1208,Z5230,Z1208,Z1208⟩,⟨Z2060,(R Z5694 u120 120),Z2060,Z2060⟩,⟨(R u113 Z2921 113),Z7168,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4392 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1466,(R (R Z5346 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u107 Z2269 107),Z5806,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3258,Z7523,Z3258,Z3258⟩⟩,⟨⟨Z968,(R Z4608 u120 120),Z968,Z968⟩,⟨Z1613,(R Z5477 u120 120),Z1613,Z1613⟩,⟨(R u113 Z2512 113),Z6695,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7669 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3758,Z7819,(R Z166 u8 8)⟩,⟨Z1114,Z5011,Z1114,Z1114⟩,⟨Z1885,(R (R Z5612 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2757,(R Z6989 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),Z5257,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2155,Z5720,Z2155,Z2155⟩,⟨(R u43 Z3007 43),(R Z7399 u88 88),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4433 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1514,(R Z5379 u124 124),Z1514,Z1514⟩,⟨(R u109 Z2314 109),(R (R Z5836 u102 102) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3276 62),(R Z7569 u88 88),(R u62 Z3276 62),(R u62 Z3276 62)⟩⟩,⟨⟨Z995,Z4676,Z995,Z995⟩,⟨(R u16 Z1641 16),(R Z5507 u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3517,Z7693,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7752,(R u65 Z24 65)⟩,⟨Z1025,Z4931,Z1025,Z1025⟩,⟨Z1731,Z5546,Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z6855,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3828,Z7847,(R u1 Z206 1)⟩,⟨Z1156,(R Z5039 u124 124),Z1156,Z1156⟩,⟨Z1962,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1962,Z1962⟩,⟨(R Z2835 u120 120),(R Z7036 u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4264 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,Z5284,Z1409,Z1409⟩,⟨(R u43 Z2217 43),(R Z5757 u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7445,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4484 u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1579,(R Z5414 u120 120),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6086 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3327,Z7629,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,Z7778,(R u1 Z43 1)⟩,⟨Z1071,Z4965,Z1071,Z1071⟩,⟨(R u107 Z1815 107),(R Z5578 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2670,(R Z6933 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R Z321 u8 8),Z3875,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1191,(R Z5204 u120 120),Z1191,Z1191⟩,⟨Z2043,Z5667,Z2043,Z2043⟩,⟨Z2853,(R Z7115 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z584 16),Z4326,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1435 u26 26),(R Z5311 u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2241 107),(R Z5785 u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3232,Z7492,Z3232,Z3232⟩⟩,⟨⟨(R Z930 u90 90),Z4568,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1601,Z5445,Z1601,Z1601⟩,⟨(R Z2485 u80 80),Z6562,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3388,(R Z7656 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,Z7799,(R u65 Z118 65)⟩,⟨Z1102,Z4993,Z1102,Z1102⟩,⟨Z1863,(R (R Z5599 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R Z6962 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z346,(R (R Z4072 u26 26) u90 90),Z346,Z346⟩,⟨Z1216,(R (R Z5236 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2080,(R (R Z5702 u120 120) u124 124),Z2080,Z2080⟩,⟨(R u113 Z2937 113),(R Z7230 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4404,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1477,(R (R Z5351 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R (R Z5811 u120 120) u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3263,Z7531,Z3263,Z3263⟩⟩,⟨⟨Z981,Z4620,Z981,Z981⟩,⟨Z1617,(R (R Z5485 u102 102) u124 124),Z1617,Z1617⟩,⟨(R u113 Z2516 113),(R Z6723 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3471,(R Z7675 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3762,Z7827,(R u72 Z174 72)⟩,⟨Z1128,Z5016,Z1128,Z1128⟩,⟨Z1889,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1889,Z1889⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6998 u70 70),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z474,(R (R Z4204 u26 26) u90 90),Z474,Z474⟩,⟨Z1361,Z5261,Z1361,Z1361⟩,⟨Z2176,(R (R Z5728 u102 102) u120 120),Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z7407,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,(R (R (R Z4438 u26 26) u90 90) u102 102),Z724,Z724⟩,⟨Z1518,Z5385,Z1518,Z1518⟩,⟨(R u109 Z2319 109),(R Z5843 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 Z3280 62),Z7584,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z999,(R Z4694 u120 120),Z999,Z999⟩,⟨Z1647,(R (R Z5512 u26 26) u90 90),Z1647,Z1647⟩,⟨(R u113 Z2551 113),(R Z6820 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3533,Z7711,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7760,(R u65 Z29 65)⟩,⟨Z1035,Z4940,Z1035,Z1035⟩,⟨Z1771,(R Z5555 u120 120),Z1771,Z1771⟩,⟨Z2636,Z6874,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z233 65),Z3854,Z7851,(R u65 Z233 65)⟩,⟨Z1160,Z5046,Z1160,Z1160⟩,⟨Z1996,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1996,Z1996⟩,⟨Z2839,(R Z7083 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u107 Z551 107),Z4280,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,(R Z5291 u102 102),Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R (R Z5764 u102 102) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),Z7453,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4498 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1583,(R (R Z5431 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6336,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3339,(R Z7644 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,Z7783,(R u65 Z65 65)⟩,⟨Z1089,Z4973,Z1089,Z1089⟩,⟨Z1837,(R Z5585 u124 124),Z1837,Z1837⟩,⟨(R Z2678 u124 124),(R Z6938 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z328 72),Z3879,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1195 u88 88),Z5211,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,(R Z5676 u120 120),Z2048,Z2048⟩,⟨Z2857,Z7133,Z2857,Z2857⟩⟩,⟨⟨Z599,(R Z4360 u124 124),Z599,Z599⟩,⟨Z1445,(R Z5336 u120 120),Z1445,Z1445⟩,⟨(R u43 Z2245 43),(R (R Z5793 u102 102) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3237,(R Z7502 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z934 u90 90),(R Z4580 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1605,Z5455,Z1605,Z1605⟩,⟨(R u49 Z2496 49),Z6600,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3432,(R Z7660 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7809,(R u65 Z128 65)⟩,⟨Z1106,Z5002,Z1106,Z1106⟩,⟨Z1875,(R (R Z5603 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R (R Z6972 u70 70) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4088,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R Z1224 u8 8),(R (R Z5240 u26 26) u90 90),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2096 u102 102) u120 120),Z5711,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7237 u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4421 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1494,(R Z5360 u124 124),Z1494,Z1494⟩,⟨(R u45 Z2298 45),(R Z5822 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u62 Z3267 62),Z7538,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z986,(R Z4632 u102 102),Z986,Z986⟩,⟨Z1622,Z5494,Z1622,Z1622⟩,⟨(R u113 Z2520 113),Z6779,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3493,(R Z7680 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3774,Z7833,(R u72 Z178 72)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5021 u102 102),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z1930 109),(R (R (R Z5621 u26 26) u90 90) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2790,(R Z7006 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z486 78),(R Z4222 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1383,(R Z5265 u124 124),Z1383,Z1383⟩,⟨Z2197,(R Z5740 u124 124),Z2197,Z2197⟩,⟨Z3065,Z7414,Z3065,Z3065⟩⟩,⟨⟨Z750,(R (R Z4446 u26 26) u90 90),Z750,Z750⟩,⟨(R u62 Z1534 62),(R (R Z5393 u102 102) u120 120),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2325 109),(R Z5851 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3284,Z7593,Z3284,Z3284⟩⟩,⟨⟨Z1003,Z4708,Z1003,Z1003⟩,⟨Z1664,(R (R Z5516 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u113 Z2555 113),(R Z6824 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3550,Z7732,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7737,(R u1 Z8 1)⟩,⟨Z1008,(R Z4728 u124 124),Z1008,Z1008⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z5524 u102 102),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6843,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3800,Z7839,(R u72 Z185 72)⟩,⟨Z1149,(R Z5026 u124 124),Z1149,Z1149⟩,⟨Z1949,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1949,Z1949⟩,⟨Z2807,(R Z7015 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z500,(R Z4238 u120 120),Z500,Z500⟩,⟨Z1392,(R Z5273 u120 120),Z1392,Z1392⟩,⟨Z2204,(R (R Z5747 u120 120) u124 124),Z2204,Z2204⟩,⟨Z3075,(R Z7425 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4456 u26 26) u90 90) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5403,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2330 45),(R Z5861 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7608,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7765,(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),(R (R Z4953 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1780 u102 102),Z5566,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2647,(R Z6897 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3862,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1167,(R Z5053 u120 120),Z1167,Z1167⟩,⟨Z2022,(R (R (R (R Z5647 u26 26) u90 90) u120 120) u124 124),Z2022,Z2022⟩,⟨Z2845,Z7103,Z2845,Z2845⟩⟩,⟨⟨Z559,(R Z4298 u120 120),Z559,Z559⟩,⟨Z1422,(R Z5300 u124 124),Z1422,Z1422⟩,⟨(R u107 Z2230 107),Z5774,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3179 62),Z7466,(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩,⟨⟨Z883,Z4532,Z883,Z883⟩,⟨Z1588,(R (R Z5436 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6466 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3359,(R Z7649 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7789,Z88⟩,⟨Z1095,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1095,Z1095⟩,⟨Z1849,(R (R Z5591 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R Z6945 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z333 72),Z3884,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1203,Z5226,Z1203,Z1203⟩,⟨Z2054,(R Z5689 u120 120),Z2054,Z2054⟩,⟨Z2864,Z7154,Z2864,Z2864⟩⟩,⟨⟨(R Z613 u80 80),Z4376,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5343 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),Z5802,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3244,Z7514,Z3244,Z3244⟩⟩,⟨⟨Z959,Z4596,Z959,Z959⟩,⟨Z1610,(R Z5461 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2509 113),Z6677,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7666 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3737,Z7814,(R Z162 u8 8)⟩,⟨Z1111,Z5007,Z1111,Z1111⟩,⟨Z1881,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1881,Z1881⟩,⟨(R u62 Z2749 62),(R (R Z6979 u70 70) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4108 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u26 26),(R (R Z5246 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5717 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z7283,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4428 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1507,(R Z5369 u120 120),Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R Z5831 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3273,Z7560,Z3273,Z3273⟩⟩,⟨⟨Z992,(R Z4658 u120 120),Z992,Z992⟩,⟨(R u16 Z1633 16),Z5502,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2526 49),(R Z6794 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,(R Z7685 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7746,(R u65 Z20 65)⟩,⟨Z1019,Z4927,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5533,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),Z6852,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3825,Z7844,Z194⟩,⟨Z1153,(R Z5035 u102 102),Z1153,Z1153⟩,⟨Z1956,(R (R Z5632 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2831,(R Z7031 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z519 43),Z4252,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1403,Z5279,Z1403,Z1403⟩,⟨(R u43 Z2212 43),Z5754,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,(R Z7431 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4468 u26 26) u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1575,(R Z5408 u120 120),Z1575,Z1575⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5870 u120 120) u124 124),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3319,Z7623,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,Z7772,(R u1 Z40 1)⟩,⟨Z1063,Z4959,Z1063,Z1063⟩,⟨(R u43 Z1789 43),(R Z5574 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2653,(R Z6913 u70 70),Z2653,Z2653⟩⟩,⟨⟨Z315,Z3868,Z315,Z315⟩,⟨Z1188,Z5199,Z1188,Z1188⟩,⟨Z2032,Z5658,Z2032,Z2032⟩,⟨Z2850,(R Z7110 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z577 16),Z4314,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1432,Z5306,Z1432,Z1432⟩,⟨(R u107 Z2238 107),(R Z5780 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3183 62),Z7484,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4544 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1592,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1592,Z1592⟩,⟨Z2482,(R Z6486 u88 88),Z2482,Z2482⟩,⟨Z3378,(R Z7653 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7793,(R u65 Z115 65)⟩,⟨Z1099,(R (R (R Z4987 u26 26) u90 90) u120 120),Z1099,Z1099⟩,⟨Z1858,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z6958 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z4064,Z340,Z340⟩,⟨Z1210,(R Z5231 u120 120),Z1210,Z1210⟩,⟨Z2061,(R Z5698 u120 120),Z2061,Z2061⟩,⟨(R u113 Z2924 113),Z7169,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z618,Z4396,Z618,Z618⟩,⟨Z1467,(R (R Z5347 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2270 107),(R Z5807 u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3260,Z7526,Z3260,Z3260⟩⟩,⟨⟨Z970,(R Z4610 u124 124),Z970,Z970⟩,⟨Z1614,(R Z5478 u124 124),Z1614,Z1614⟩,⟨(R u113 Z2513 113),Z6697,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R Z7671 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3759,Z7822,(R Z167 u8 8)⟩,⟨Z1115,Z5012,Z1115,Z1115⟩,⟨Z1886,(R (R (R Z5613 u26 26) u90 90) u120 120),Z1886,Z1886⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6992 u70 70),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4196,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),Z5258,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2171,(R Z5721 u120 120),Z2171,Z2171⟩,⟨(R u43 Z3009 43),Z7401,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4434 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1515,(R Z5382 u102 102),Z1515,Z1515⟩,⟨(R u109 Z2315 109),(R Z5839 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3277 62),(R Z7570 u88 88),(R u62 Z3277 62),(R u62 Z3277 62)⟩⟩,⟨⟨Z996,(R Z4680 u120 120),Z996,Z996⟩,⟨(R u16 Z1642 16),(R (R Z5509 u26 26) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2532 49),Z6810,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3519,Z7701,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z7754,(R u65 Z25 65)⟩,⟨Z1029,(R Z4933 u120 120),Z1029,Z1029⟩,⟨Z1742,(R Z5547 u120 120),Z1742,Z1742⟩,⟨(R u113 Z2616 113),Z6861,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,Z7848,(R u1 Z207 1)⟩,⟨Z1157,Z5042,Z1157,Z1157⟩,⟨Z1963,(R (R Z5637 u26 26) u90 90),Z1963,Z1963⟩,⟨(R Z2836 u120 120),(R Z7041 u88 88),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4266,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1410,(R Z5287 u102 102),Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R Z5758 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),Z7448,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4492,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,(R (R Z5418 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6122 u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3328,Z7630,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7780,(R u1 Z45 1)⟩,⟨Z1076,(R (R Z4966 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u107 Z1819 107),Z5580,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6934 u70 70) u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z322 u8 8),Z3876,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1192,(R Z5205 u124 124),Z1192,Z1192⟩,⟨Z2044,(R Z5672 u102 102),Z2044,Z2044⟩,⟨Z2854,(R Z7116 u88 88),Z2854,Z2854⟩⟩,⟨⟨Z589,(R Z4340 u102 102),Z589,Z589⟩,⟨(R Z1436 u26 26),(R (R Z5314 u26 26) u90 90),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2242,(R Z5787 u124 124),Z2242,Z2242⟩,⟨Z3234,Z7493,Z3234,Z3234⟩⟩,⟨⟨(R Z931 u90 90),Z4570,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1602,(R Z5446 u102 102),Z1602,Z1602⟩,⟨(R u49 Z2490 49),Z6597,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3412,(R Z7657 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,Z7801,(R u65 Z125 65)⟩,⟨Z1103,Z4997,Z1103,Z1103⟩,⟨Z1867,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1867,Z1867⟩,⟨(R u113 Z2718 113),(R Z6963 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z352,Z4076,Z352,Z352⟩,⟨Z1219,(R (R Z5237 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u72 Z2082 72),(R Z5704 u120 120),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2946,(R Z7233 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4406 u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1480,Z5353,Z1480,Z1480⟩,⟨(R u107 Z2277 107),(R Z5813 u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3264,Z7534,Z3264,Z3264⟩⟩,⟨⟨Z983,(R Z4624 u102 102),Z983,Z983⟩,⟨Z1618,(R Z5487 u102 102),Z1618,Z1618⟩,⟨(R u113 Z2517 113),(R Z6727 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R Z7677 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,Z3763,Z7828,Z175⟩,⟨Z1130,(R Z5017 u120 120),Z1130,Z1130⟩,⟨Z1890,(R (R Z5618 u26 26) u90 90),Z1890,Z1890⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6999 u70 70),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4216,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1362,Z5262,Z1362,Z1362⟩,⟨Z2177,(R Z5735 u124 124),Z2177,Z2177⟩,⟨(R u107 Z3042 107),Z7410,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z727 16),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1519,Z5389,Z1519,Z1519⟩,⟨(R u109 Z2321 109),(R Z5844 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3281,Z7587,Z3281,Z3281⟩⟩,⟨⟨Z1000,(R Z4696 u120 120),Z1000,Z1000⟩,⟨Z1652,(R (R (R Z5513 u26 26) u90 90) u102 102),Z1652,Z1652⟩,⟨(R u113 Z2552 113),(R Z6821 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3545,Z7726,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,Z7761,(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z4942,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1772,(R Z5556 u124 124),Z1772,Z1772⟩,⟨Z2639,Z6879,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z237 65),Z3858,Z7852,(R u65 Z237 65)⟩,⟨Z1161,(R Z5047 u120 120),Z1161,Z1161⟩,⟨Z2017,(R (R Z5642 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2841,Z7086,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z554 107),(R Z4282 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1418,Z5292,Z1418,Z1418⟩,⟨(R u107 Z2226 107),(R (R Z5765 u102 102) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7456,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4500 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,(R (R Z5432 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6385,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,(R Z7645 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7785,(R u65 Z69 65)⟩,⟨Z1090,(R (R Z4979 u26 26) u90 90),Z1090,Z1090⟩,⟨Z1840,(R (R Z5587 u26 26) u90 90),Z1840,Z1840⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6941 u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z329 72),Z3880,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1196 u88 88),(R Z5214 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2049,(R Z5677 u124 124),Z2049,Z2049⟩,⟨Z2858,Z7135,Z2858,Z2858⟩⟩,⟨⟨Z605,Z4366,Z605,Z605⟩,⟨Z1447,(R Z5337 u124 124),Z1447,Z1447⟩,⟨(R u43 Z2246 43),Z5796,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3238,(R Z7503 u88 88),Z3238,Z3238⟩⟩,⟨⟨Z936,Z4586,Z936,Z936⟩,⟨Z1606,(R Z5456 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6613,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,(R Z7662 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,Z7810,(R u65 Z130 65)⟩,⟨Z1107,Z5003,Z1107,Z1107⟩,⟨Z1876,(R (R (R Z5604 u26 26) u90 90) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R (R Z6973 u70 70) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R Z4092 u102 102),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88)⟩,⟨(R Z1226 u8 8),(R (R Z5241 u26 26) u90 90),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5712,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7253,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4422 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1497,Z5362,Z1497,Z1497⟩,⟨(R u45 Z2299 45),(R Z5823 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3268 62),Z7541,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z988,(R (R Z4636 u102 102) u120 120),Z988,Z988⟩,⟨Z1624,(R Z5495 u120 120),Z1624,Z1624⟩,⟨(R u113 Z2521 113),(R Z6781 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R Z7681 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3793,Z7834,(R u72 Z179 72)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5022,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1931 109),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2793,(R Z7007 u70 70),Z2793,Z2793⟩⟩,⟨⟨Z489,(R Z4224 u102 102),Z489,Z489⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨Z2200,Z5742,Z2200,Z2200⟩,⟨Z3067,Z7415,Z3067,Z3067⟩⟩,⟨⟨Z767,(R (R Z4448 u26 26) u90 90),Z767,Z767⟩,⟨Z1547,(R (R Z5394 u102 102) u124 124),Z1547,Z1547⟩,⟨(R u109 Z2326 109),(R Z5854 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,Z7595,Z3300,Z3300⟩⟩,⟨⟨Z1004,(R (R Z4710 u120 120) u124 124),Z1004,Z1004⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R (R Z5517 u26 26) u90 90) u120 120),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6825 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3553,Z7733,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z7738,(R u1 Z12 1)⟩,⟨Z1009,Z4922,Z1009,Z1009⟩,⟨(R (R Z1677 u80 80) u88 88),Z5525,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6844,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3816,Z7841,(R u72 Z186 72)⟩,⟨Z1150,Z5028,Z1150,Z1150⟩,⟨Z1950,(R (R (R (R Z5628 u26 26) u90 90) u102 102) u120 120),Z1950,Z1950⟩,⟨Z2809,(R Z7018 u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z503 78),(R Z4240 u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1393,(R Z5274 u124 124),Z1393,Z1393⟩,⟨Z2206,(R Z5749 u120 120),Z2206,Z2206⟩,⟨Z3076,(R Z7426 u88 88),Z3076,Z3076⟩⟩,⟨⟨Z776,(R (R (R Z4458 u26 26) u90 90) u124 124),Z776,Z776⟩,⟨Z1572,(R Z5404 u120 120),Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R (R Z5863 u120 120) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7610,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7766,(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z4955,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1781,Z5567,Z1781,Z1781⟩,⟨Z2648,(R Z6902 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R Z272 u14 14),Z3863,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1185,(R Z5055 u124 124),Z1185,Z1185⟩,⟨Z2025,(R (R (R Z5649 u26 26) u90 90) u120 120),Z2025,Z2025⟩,⟨Z2846,(R Z7107 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z565,(R Z4300 u120 120),Z565,Z565⟩,⟨Z1423,Z5302,Z1423,Z1423⟩,⟨(R u107 Z2234 107),(R Z5775 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3180 62),Z7467,(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩,⟨⟨(R Z904 u26 26),Z4534,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1589,(R (R Z5437 u26 26) u90 90),Z1589,Z1589⟩,⟨Z2435,(R Z6468 u88 88),Z2435,Z2435⟩,⟨Z3372,(R Z7650 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7790,(R u1 Z89 1)⟩,⟨Z1096,(R (R Z4984 u26 26) u90 90),Z1096,Z1096⟩,⟨Z1850,(R (R Z5592 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u49 Z2694 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3885,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1205,(R Z5227 u102 102),Z1205,Z1205⟩,⟨Z2055,(R Z5690 u124 124),Z2055,Z2055⟩,⟨Z2865,Z7163,Z2865,Z2865⟩⟩,⟨⟨(R Z614 u80 80),Z4384,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1464 u124 124),(R (R (R Z5344 u26 26) u90 90) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2251 43),(R Z5803 u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3246,Z7521,Z3246,Z3246⟩⟩,⟨⟨Z960,Z4600,Z960,Z960⟩,⟨Z1611,Z5463,Z1611,Z1611⟩,⟨(R u113 Z2510 113),Z6681,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7667 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3739,Z7815,(R Z163 u8 8)⟩,⟨Z1112,(R Z5008 u120 120),Z1112,Z1112⟩,⟨Z1882,(R (R Z5610 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2750,(R (R Z6980 u70 70) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,Z5249,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5718,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3002 43),Z7288,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4430 u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1509,Z5372,Z1509,Z1509⟩,⟨(R u45 Z2312 45),(R (R (R Z5832 u102 102) u120 120) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3274,Z7563,Z3274,Z3274⟩⟩,⟨⟨Z993,(R Z4660 u120 120),Z993,Z993⟩,⟨(R u16 Z1637 16),(R (R Z5503 u120 120) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2528 49),Z6797,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,(R Z7686 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7749,(R u65 Z21 65)⟩,⟨Z1023,Z4928,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5537,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,Z7845,(R u1 Z195 1)⟩,⟨Z1154,Z5036,Z1154,Z1154⟩,⟨Z1959,(R (R Z5633 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2833,(R Z7032 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u43 Z522 43),Z4260,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1407,(R Z5281 u120 120),Z1407,Z1407⟩,⟨(R u43 Z2213 43),Z5755,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7432 u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u16 Z796 16),Z4472,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1576,(R Z5409 u124 124),Z1576,Z1576⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5982 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3322,Z7627,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,Z7774,(R u1 Z41 1)⟩,⟨Z1065,(R Z4962 u120 120),Z1065,Z1065⟩,⟨(R u43 Z1792 43),Z5576,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2654,(R Z6914 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z318,Z3873,Z318,Z318⟩,⟨Z1189,Z5202,Z1189,Z1189⟩,⟨Z2038,(R Z5659 u120 120),Z2038,Z2038⟩,⟨Z2851,(R Z7113 u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4318 u26 26) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,(R (R Z5307 u120 120) u124 124),Z1433,Z1433⟩,⟨(R u107 Z2239 107),Z5782,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z3184 62),Z7485,(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩,⟨⟨Z921,Z4556,Z921,Z921⟩,⟨Z1599,(R (R Z5442 u26 26) u90 90),Z1599,Z1599⟩,⟨(R Z2483 u80 80),Z6549,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3380,(R Z7654 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7795,(R u65 Z116 65)⟩,⟨Z1100,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1100,Z1100⟩,⟨Z1859,(R (R Z5597 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z342,Z4068,Z342,Z342⟩,⟨Z1212,(R Z5232 u124 124),Z1212,Z1212⟩,⟨Z2063,(R Z5699 u124 124),Z2063,Z2063⟩,⟨(R u113 Z2928 113),Z7214,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4400,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,(R (R (R Z5348 u26 26) u90 90) u120 120),Z1468,Z1468⟩,⟨(R u107 Z2272 107),(R Z5808 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3261,Z7527,Z3261,Z3261⟩⟩,⟨⟨Z971,(R Z4612 u124 124),Z971,Z971⟩,⟨Z1615,(R Z5481 u102 102),Z1615,Z1615⟩,⟨(R u113 Z2514 113),(R Z6716 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R Z7673 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3760,Z7823,(R u72 Z172 72)⟩,⟨Z1120,(R Z5013 u102 102),Z1120,Z1120⟩,⟨Z1887,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1887,Z1887⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6996 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z459,Z4200,Z459,Z459⟩,⟨Z1306,Z5259,Z1306,Z1306⟩,⟨Z2174,(R Z5722 u124 124),Z2174,Z2174⟩,⟨(R u43 Z3018 43),Z7402,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4435 u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1516,Z5383,Z1516,Z1516⟩,⟨(R u109 Z2316 109),(R Z5840 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3278 62),(R Z7574 u88 88),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z997,(R Z4684 u124 124),Z997,Z997⟩,⟨Z1643,(R (R Z5510 u26 26) u90 90),Z1643,Z1643⟩,⟨(R u113 Z2549 113),Z6814,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3524,Z7704,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7755,(R u65 Z27 65)⟩,⟨Z1030,(R Z4934 u124 124),Z1030,Z1030⟩,⟨Z1754,(R Z5548 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2617 113),Z6862,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3830,Z7849,(R u65 Z231 65)⟩,⟨Z1158,(R Z5043 u120 120),Z1158,Z1158⟩,⟨Z1964,(R (R Z5638 u26 26) u90 90),Z1964,Z1964⟩,⟨(R Z2837 u120 120),(R Z7070 u88 88),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4277,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1411,(R (R Z5288 u102 102) u120 120),Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R Z5761 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),Z7449,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1581,Z5420,Z1581,Z1581⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6302 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3335,Z7632,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,Z7781,(R u65 Z63 65)⟩,⟨Z1077,Z4969,Z1077,Z1077⟩,⟨(R u107 Z1828 107),(R (R Z5581 u120 120) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6936 u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z323 u8 8),Z3877,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,Z5207,Z1193,Z1193⟩,⟨Z2046,Z5673,Z2046,Z2046⟩,⟨Z2855,(R Z7117 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z593,(R Z4356 u120 120),Z593,Z593⟩,⟨(R Z1439 u26 26),(R Z5324 u124 124),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2243 43),(R Z5789 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3235,Z7496,Z3235,Z3235⟩⟩,⟨⟨Z932,Z4572,Z932,Z932⟩,⟨Z1603,(R Z5450 u120 120),Z1603,Z1603⟩,⟨(R u49 Z2491 49),Z6598,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3413,(R Z7658 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7804,(R u65 Z126 65)⟩,⟨Z1104,(R Z4999 u124 124),Z1104,Z1104⟩,⟨Z1869,(R (R Z5601 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R Z6967 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4080,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1222 u8 8),(R (R Z5238 u26 26) u90 90),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u72 Z2084 72),Z5708,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u62 Z2958 62),(R Z7234 u88 88),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4408 u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1490,(R Z5355 u102 102),Z1490,Z1490⟩,⟨(R Z2294 u124 124),(R Z5815 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u62 Z3265 62),Z7535,(R u62 Z3265 62),(R u62 Z3265 62)⟩⟩,⟨⟨Z984,(R Z4626 u102 102),Z984,Z984⟩,⟨Z1619,(R Z5490 u120 120),Z1619,Z1619⟩,⟨(R u113 Z2518 113),(R Z6736 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,(R Z7678 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z176,Z3765,Z7829,Z176⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5018 u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u45 Z1892 45),(R (R Z5619 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7004 u70 70),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z481 u14 14),Z4218,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1365,Z5263,Z1365,Z1365⟩,⟨Z2178,Z5738,Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R Z7411 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z730 16),(R (R Z4442 u26 26) u90 90),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u62 Z1523 62),(R Z5391 u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2322 109),Z5846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3282,Z7590,Z3282,Z3282⟩⟩,⟨⟨Z1001,(R Z4700 u124 124),Z1001,Z1001⟩,⟨Z1655,(R (R Z5514 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2553 113),(R Z6822 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3546,Z7729,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,Z7762,(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),(R Z4944 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1777,(R Z5561 u102 102),Z1777,Z1777⟩,⟨Z2642,Z6880,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,(R Z5048 u124 124),Z1163,Z1163⟩,⟨Z2018,(R (R (R Z5643 u26 26) u90 90) u120 120),Z2018,Z2018⟩,⟨Z2842,Z7094,Z2842,Z2842⟩⟩,⟨⟨(R u107 Z556 107),Z4286,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R Z5295 u124 124),Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z5769,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),Z7457,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,(R (R Z5433 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6457 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3353,(R Z7646 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7786,(R u65 Z70 65)⟩,⟨Z1091,(R (R Z4980 u26 26) u90 90),Z1091,Z1091⟩,⟨Z1841,(R (R Z5588 u26 26) u90 90),Z1841,Z1841⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6942 u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z330 72),Z3881,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1197 u88 88),(R Z5218 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,(R Z5682 u102 102),Z2050,Z2050⟩,⟨Z2859,Z7141,Z2859,Z2859⟩⟩,⟨⟨Z607,(R (R Z4370 u26 26) u90 90),Z607,Z607⟩,⟨Z1456,(R (R Z5340 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2247 43),Z5797,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3239,(R Z7507 u88 88),Z3239,Z3239⟩⟩,⟨⟨Z941,Z4588,Z941,Z941⟩,⟨Z1607,Z5457,Z1607,Z1607⟩,⟨(R u113 Z2506 113),Z6625,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R Z7663 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z7811,Z139⟩,⟨Z1108,(R Z5004 u102 102),Z1108,Z1108⟩,⟨Z1878,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1878,Z1878⟩,⟨Z2734,(R (R Z6974 u70 70) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4100,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1227 u8 8),(R (R Z5242 u26 26) u90 90),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5713 u120 120),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7261,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4423 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1500,Z5364,Z1500,Z1500⟩,⟨(R u45 Z2300 45),(R (R Z5825 u102 102) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3269,Z7545,Z3269,Z3269⟩⟩,⟨⟨Z989,(R (R Z4640 u102 102) u124 124),Z989,Z989⟩,⟨Z1625,(R Z5496 u124 124),Z1625,Z1625⟩,⟨(R u49 Z2523 49),Z6783,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,(R Z7682 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3794,Z7836,(R u72 Z180 72)⟩,⟨(R Z1146 u70 70),Z5023,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1939 u102 102),(R (R Z5624 u26 26) u90 90),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2795,(R Z7008 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),Z4230,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,(R Z5269 u102 102),Z1388,Z1388⟩,⟨Z2201,(R Z5743 u120 120),Z2201,Z2201⟩,⟨Z3070,Z7419,Z3070,Z3070⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4450 u26 26) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u78 Z1548 78),(R Z5396 u102 102),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2327 109),Z5856,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7601,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1005,(R (R Z4712 u120 120) u124 124),Z1005,Z1005⟩,⟨(R Z1673 u88 88),(R (R (R Z5518 u26 26) u90 90) u124 124),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2557 113),(R Z6827 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7734,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30904 ok30904)
