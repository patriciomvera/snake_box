import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s14449 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9932570644) (lf 155655) (lf 155655)) (lf 35737953542169) (lf 139104127590605) (lf 113260301500446)) (node (node (lf 113259295359110) (lf 9002776810074652622884) (lf 113259295359110) (lf 113259295359110)) (lf 5302231115) (lf 13872496543862660726840) (lf 136351522422836)) (node (node (lf 123708011454617) (lf 12617924658) (lf 123708011454617) (lf 123708011454617)) (lf 8120901657) (lf 3440925) (lf 87970326577160)) (node (lf 532529) (lf 7047258181) (lf 3375473) (lf 1098975075497836592))) (node (node (node (lf 13221568645) (lf 792724804620124198) (lf 13221568645) (lf 13221568645)) (lf 4362592311) (lf 13577312604388730732592) (lf 136350717116456)) (node (node (lf 10182836929063844724740) (lf 1098968476816965668) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8191291231262545068174) (lf 1711436586065756252) (lf 8855365006862502707272)) (node (node (lf 100066833784966) (lf 16376103028) (lf 100066833784966) (lf 100066833784966)) (lf 1810587) (lf 3408183) (lf 6125057697579801018376)) (node (lf 100067639189650) (lf 15638257863) (lf 3391869) (lf 1099008060846669932))) (node (node (node (lf 1122313) (lf 11409817642) (lf 1122313) (lf 1122313)) (lf 1581121) (lf 112434676557187077582389300) (lf 138550679928886)) (node (node (lf 1253401) (lf 7010564482205951082538) (lf 1253401) (lf 1253401)) (lf 123709085573325) (lf 14093884494345342271550) (lf 139654083887216)) (node (lf 57727649128485) (lf 16980353229) (lf 3195205) (lf 81373256155156)) (node (lf 11363716797751741530132) (lf 108807751488355205487591464) (lf 92369177608216) (lf 87970862792724))) (node (node (node (lf 10403029131) (lf 107764757299268) (lf 10403029131) (lf 10403029131)) (lf 1459221259681832964) (lf 2023543) (lf 2064508)) (node (node (lf 19059671060) (lf 855780690384846896) (lf 19059671060) (lf 19059671060)) (lf 974871) (lf 3326217) (lf 14966620196)) (node (lf 128104984289417) (lf 1013431976714764496) (lf 3359067) (lf 765702106002047012)) (node (lf 93696104730989123407855638) (lf 16040943819) (lf 131951596797976) (lf 765693304271880212)))) (node (node (node (node (lf 1204357) (lf 9003074038853966594068) (lf 1204357) (lf 1204357)) (lf 35737953443865) (lf 1957999) (lf 138549069316126)) (node (node (lf 5436219407) (lf 846773497975144484) (lf 5436219407) (lf 5436219407)) (lf 12249124504285802504266) (lf 136905708339416) (lf 105565330604086)) (node (node (lf 123158188531864) (lf 104466221613112) (lf 123158188531864) (lf 123158188531864)) (lf 16711885001) (lf 3359007) (lf 720657313366704136)) (node (lf 62126769446953) (lf 15906709733) (lf 3195253) (lf 1062947377990434866))) (node (node (node (lf 11074183301) (lf 936839992696242214) (lf 11074183301) (lf 11074183301)) (lf 69823350956087) (lf 132507191877809) (lf 105565196386356)) (node (node (lf 98966248267908) (lf 9002866882067200196644) (lf 98966248267908) (lf 98966248267908)) (lf 62127843434573) (lf 139104664527037) (lf 139651399532616)) (node (lf 126456052375686) (lf 2056395) (lf 3359035) (lf 7010510420318724866056)) (node (lf 133053122240658) (lf 16577781927) (lf 3539325) (lf 738678309348737038))) (node (node (node (lf 40134926082057) (lf 1044931881311469616) (lf 40134926082057) (lf 40134926082057)) (lf 175926223028272) (lf 139104933028083) (lf 112163608428616)) (node (node (lf 10330573028832560988180) (lf 1098971775351849002) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 132505178579145) (lf 1148555360443678942) (lf 122605479755796)) (node (lf 57728186064937) (lf 778271) (lf 3424585) (lf 90170692042788)) (node (lf 99517816152213) (lf 136904835915945) (lf 1245208) (lf 1098966279941685268))) (node (node (node (lf 11476787339) (lf 12751994942) (lf 11476787339) (lf 11476787339)) (lf 5302198343) (lf 16712130803) (lf 138553498501216)) (node (node (lf 1288081172555022350) (lf 1062952877964492848) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 1777815) (lf 3522833) (lf 1004400585250062384)) (node (lf 1400875) (lf 1013431976446263456) (lf 3408225) (lf 103365100011556)) (node (lf 1107989974220161174) (lf 9224444023324234301610) (lf 92369580261406) (lf 792714902036152340)))) (node (node (node (node (lf 80273610948740) (lf 792723705108496420) (lf 80273610948740) (lf 80273610948740)) (lf 4228276267) (lf 140203907735759) (lf 109962437656616)) (node (node (lf 1204243) (lf 801730897383931940) (lf 1204243) (lf 1204243)) (lf 8707854109071898132620) (lf 1024123) (lf 136351656640566)) (node (node (lf 125356406538405) (lf 12751192120) (lf 125356406538405) (lf 125356406538405)) (lf 1007709) (lf 3490079) (lf 765699906710355976)) (node (lf 12886352040) (lf 16443613413) (lf 3424633) (lf 129751768203320))) (node (node (node (lf 2617368583) (lf 792727003643379754) (lf 2617368583) (lf 2617368583)) (lf 8523341855) (lf 1085497268139327664) (lf 131953475846196)) (node (node (lf 3691241495) (lf 134151425392676) (lf 3691241495) (lf 3691241495)) (lf 7583965263) (lf 1139548161054703804) (lf 138552290541646)) (node (lf 57727112241189) (lf 6510321741) (lf 3375425) (lf 12617580552)) (node (lf 64325255864371) (lf 66528037642341) (lf 3441023) (lf 87970460139534))) (node (node (node (lf 110511187370117) (lf 103366039699506) (lf 110511187370117) (lf 110511187370117)) (lf 106115691421857) (lf 139104933028021) (lf 138551887888456)) (node (node (lf 7969714099905612644488) (lf 12617859114) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1080987069898653896) (lf 9408965512754617893054) (lf 134154579705972)) (node (lf 92919941079177) (lf 1826975) (lf 3391821) (lf 97867273437234)) (node (lf 134702859460773) (lf 136905372803273) (lf 139648178307096) (lf 6567779561946705330196))) (node (node (node (lf 112159649513604) (lf 1099005863165591656) (lf 112159649513604) (lf 112159649513604)) (lf 57729259970569) (lf 17114783987) (lf 138555109113976)) (node (node (lf 8191075032088930599054) (lf 9003074054247129382960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 2023575) (lf 3293461) (lf 1099000916437008432)) (node (lf 15704875146) (lf 1892581) (lf 3514795) (lf 801734201555959850)) (node (lf 31339772813337) (lf 7584194637) (lf 131951999451166) (lf 801722101290909716)))) (node (node (node (node (lf 4630683653) (lf 1062939682751217700) (lf 4630683653) (lf 4630683653)) (lf 138551351550132) (lf 62129856946225) (lf 9150404808059149271080)) (node (node (lf 12013723795) (lf 97867541135396) (lf 12013723795) (lf 12013723795)) (lf 100949364644900102929432590) (lf 16980599019) (lf 138551351017536)) (node (node (lf 1324114369164148775) (lf 12752224318) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 1827037) (lf 3326247) (lf 103364831543304)) (node (lf 3691421747) (lf 15369543845) (lf 3539321) (lf 1540236))) (node (node (node (lf 11208351879) (lf 882798996190953514) (lf 11208351879) (lf 11208351879)) (lf 140200686117023) (lf 16846315699) (lf 1490998)) (node (node (lf 10671546515) (lf 792726996664057898) (lf 10671546515) (lf 10671546515)) (lf 6510223433) (lf 2089087) (lf 138553498501216)) (node (lf 57728185999399) (lf 761933) (lf 3506497) (lf 738671712144752660)) (node (lf 31339638464533) (lf 108807751488355205487820872) (lf 86871619387416) (lf 747685509006147604))) (node (node (node (lf 900812294652502150) (lf 12617777208) (lf 900812294652502150) (lf 900812294652502150)) (lf 106115624304800) (lf 1135043461982863540) (lf 136353267253326)) (node (node (lf 972865490711117960) (lf 801737494453698608) (lf 972865490711117960) (lf 972865490711117960)) (lf 729111) (lf 3318163) (lf 950356289404665892)) (node (lf 128104447402121) (lf 1585320401457348696) (lf 3359055) (lf 127554087387240)) (node (lf 1499191) (lf 7315742763) (lf 105563317338136) (lf 9002749779680795328532))) (node (node (node (lf 13691363460) (lf 8560036937906308562980) (lf 13691363460) (lf 13691363460)) (lf 128107668971721) (lf 2039929) (lf 109963242962996)) (node (node (lf 8191210140077751713934) (lf 1098976173398360114) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8120967257) (lf 3473689) (lf 129757338239032)) (node (lf 7315218469) (lf 1990891) (lf 3211625) (lf 1098971776962953258)) (node (lf 31339772715033) (lf 139104127639757) (lf 9150395795362336374814) (lf 97866467393556))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1098981673104474132) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 66524816023605) (lf 1080994218402152652) (lf 123155906297886)) (node (node (lf 113260302033034) (lf 93469494558756) (lf 113260302033034) (lf 113260302033034)) (lf 13893214411) (lf 136905708437736) (lf 138550545711156)) (node (node (lf 105563922088088) (lf 8707718984583891894322) (lf 105563922088088) (lf 105563922088088)) (lf 15101272265) (lf 3473693) (lf 792710509358350344)) (node (lf 7583834161) (lf 7852630117) (lf 3457393) (lf 11812306992))) (node (node (node (lf 10000375941) (lf 801732003874881574) (lf 10000375941) (lf 10000375941)) (lf 4362592287) (lf 132507192107217) (lf 138549740404776)) (node (node (lf 810731505810817156) (lf 11006312484) (lf 810731505810817156) (lf 810731505810817156)) (lf 8781650092566125297806) (lf 1711436586065690716) (lf 131954818023496)) (node (node (lf 126456052383911) (lf 9003074061943710777406) (lf 126456052383911) (lf 126456052383911)) (lf 2056415) (lf 3424567) (lf 6493992579054663139336)) (node (lf 133053122248883) (lf 15638257831) (lf 3416479) (lf 15838838892))) (node (node (node (lf 2751668233) (lf 801737501433020464) (lf 2751668233) (lf 2751668233)) (lf 1441187619047669808) (lf 13724918087124272316468) (lf 139650191573046)) (node (node (lf 31337759285257) (lf 8707664936990316838954) (lf 31337759285257) (lf 31337759285257)) (lf 123709085573321) (lf 115457101795695841518534718) (lf 138555109113976)) (node (lf 57728185999397) (lf 794719) (lf 3260741) (lf 1062930885316018196)) (node (lf 103915996995749) (lf 108807751488355205353373736) (lf 98966247473176) (lf 103364831641620))) (node (node (node (lf 11476770955) (lf 114361827065936) (lf 11476770955) (lf 11476770955)) (lf 1459221259950268420) (lf 8523817079) (lf 2080894)) (node (node (lf 19059671060) (lf 1062946276330897456) (lf 19059671060) (lf 19059671060)) (lf 103367511432038938879508502) (lf 3375377) (lf 122606955462698)) (node (lf 1044931881915957412) (lf 8302034753247350751392) (lf 3391835) (lf 792723703766319140)) (node (lf 93696104730989123407757334) (lf 16040943787) (lf 136349643374616) (lf 8707628896098669903892)))) (node (node (node (node (lf 1138823) (lf 134150351650836) (lf 1138823) (lf 1138823)) (lf 66524816023593) (lf 69826572574799) (lf 139648580960286)) (node (node (lf 149538950479886) (lf 8560081973902582349860) (lf 149538950479886) (lf 149538950479886)) (lf 114912724033677) (lf 136905574121688) (lf 109963377180726)) (node (node (lf 1351717) (lf 134153036005432) (lf 1351717) (lf 1351717)) (lf 14564270233) (lf 3408159) (lf 666607515399782408)) (node (lf 7583703081) (lf 16443580645) (lf 3277173) (lf 1098976175009464370))) (node (node (node (lf 13221798021) (lf 1044926383753330726) (lf 13221798021) (lf 13221798021)) (lf 69823350956063) (lf 132507057660081) (lf 109963242962996)) (node (node (lf 2080579607) (lf 104464611000356) (lf 2080579607) (lf 2080579607)) (lf 5436465229) (lf 139104664395965) (lf 8855365009061525962828)) (node (lf 1384489) (lf 2056347) (lf 3391803) (lf 8560036922513145774088)) (node (lf 1482805) (lf 15503777959) (lf 3359103) (lf 747685508603494414))) (node (node (node (lf 79791760605869319544422404) (lf 1062946279820984368) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1441187619047669808) (lf 136905641320629) (lf 1638472)) (node (node (lf 10330573028832560988168) (lf 11408965674) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 132506252353741) (lf 1148555360443547838) (lf 122606553497636)) (node (lf 57727649128457) (lf 1843423) (lf 3457353) (lf 91270203670566)) (node (lf 134702322573477) (lf 136905372803301) (lf 123155503644696) (lf 10738630676))) (node (node (node (lf 11476885643) (lf 13154648132) (lf 11476885643) (lf 11476885643)) (lf 13893181639) (lf 17114800375) (lf 139653010145376)) (node (node (lf 1288081174635470870) (lf 1098981674983522352) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 2023635) (lf 3178773) (lf 116010288349232)) (node (lf 1400970) (lf 843877) (lf 3440993) (lf 1062939681409040420)) (node (lf 1107986125593821334) (lf 1941613) (lf 98966650126366) (lf 8707655917696434176020)))) (node (node (node (node (lf 1089541) (lf 801730904363253796) (lf 1089541) (lf 1089541)) (lf 172631513350194) (lf 140203773485263) (lf 1376296)) (node (node (lf 3422724115) (lf 7010564478907416199204) (lf 3422724115) (lf 3422724115)) (lf 100949364644900102929465414) (lf 1040507) (lf 138550679928886)) (node (node (lf 125355601207428) (lf 1099008059235991608) (lf 125355601207428) (lf 125355601207428)) (lf 680011) (lf 3522847) (lf 792721504474628104)) (node (lf 16107577512) (lf 15906676901) (lf 3449251) (lf 1146936))) (node (node (node (lf 9597689991) (lf 801734202898137130) (lf 9597689991) (lf 9597689991)) (lf 69823216672799) (lf 7852679219) (lf 136351522422836)) (node (node (lf 10671562903) (lf 6567806593440074252326) (lf 10671562903) (lf 10671562903)) (lf 5436448841) (lf 1139548161054572732) (lf 139651802185806)) (node (lf 31339370061863) (lf 8389402717) (lf 3408193) (lf 104462731952136)) (node (lf 29140480991253) (lf 66528037642313) (lf 3473791) (lf 1098966279539032078))) (node (node (node (lf 110512261243017) (lf 936846589766008882) (lf 110512261243017) (lf 110512261243017)) (lf 106115691323553) (lf 136905641205941) (lf 139651399532616)) (node (node (lf 972865490711134356) (lf 104465013653546) (lf 972865490711134356) (lf 972865490711134356)) (lf 1990867) (lf 3162371) (lf 116009483894820)) (node (lf 128104447402149) (lf 1843297) (lf 3440973) (lf 10738565176)) (node (lf 134702859460757) (lf 136905372803241) (lf 7379508360984463310872) (lf 738671706507608084))) (node (node (node (lf 112159649513604) (lf 15570567272) (lf 112159649513604) (lf 112159649513604)) (lf 57729796874249) (lf 16577880247) (lf 139654889193596)) (node (node (lf 8191210140627843104918) (lf 134152230699056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9076798002143725928598) (lf 3375385) (lf 1062972119552196658)) (node (lf 15704875146) (lf 1925349) (lf 3539297) (lf 93467884060714)) (node (lf 66524279136309) (lf 8389501005) (lf 136350046027806) (lf 7010564470111323176980)))) (node (node (node (node (lf 9463472261) (lf 1098968479770247204) (lf 9463472261) (lf 9463472261)) (lf 16913006781) (lf 62129722695761) (lf 109962437656616)) (node (node (lf 12013756563) (lf 103365099323428) (lf 12013756563) (lf 12013756563)) (lf 114912858267791) (lf 17114816755) (lf 7600977402648716738632)) (node (node (lf 1324114368224616454) (lf 13960183888) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 1810643) (lf 3162419) (lf 1044923083607834632)) (node (lf 7717969971) (lf 7047274535) (lf 3187075) (lf 1098982772079231038))) (node (node (node (lf 13355835527) (lf 1044928582776586282) (lf 13355835527) (lf 13355835527)) (lf 140200551833759) (lf 9224480056519836713138) (lf 123157516910646)) (node (node (lf 10671546503) (lf 846773498377797674) (lf 10671546503) (lf 10671546503)) (lf 7583965257) (lf 14093884496544902529118) (lf 139653010145376)) (node (lf 57727112241161) (lf 1024093) (lf 3522881) (lf 765693309909024788)) (node (lf 64325255864357) (lf 108807751488355205487820840) (lf 9150296712871999160344) (lf 765699907515662356))) (node (node (node (lf 900812294652502148) (lf 114359947362360) (lf 900812294652502148) (lf 900812294652502148)) (lf 106115624206496) (lf 1117027414004498612) (lf 1835104)) (node (node (lf 10671579283) (lf 8707664940288851722288) (lf 10671579283) (lf 10671579283)) (lf 680007) (lf 3178761) (lf 950357388916310052)) (node (lf 97318121808009) (lf 1585320401457348688) (lf 3457359) (lf 129753110642796)) (node (lf 34638441930803) (lf 16040960235) (lf 109961363914776) (lf 90169885884436))) (node (node (node (lf 1171471) (lf 6567806592340562624548) (lf 1171471) (lf 1171471)) (lf 8560262142083443769540) (lf 66528440295481) (lf 113261777895476)) (node (node (lf 106113677910169) (lf 11945836594) (lf 106113677910169) (lf 106113677910169)) (lf 6510288921) (lf 3490073) (lf 1728568)) (node (lf 7315267621) (lf 133056612319460) (lf 3309929) (lf 801737500090843184)) (node (lf 66524279136297) (lf 139104396091621) (lf 100066161770526) (lf 103364025581588))))) (node (node (node (node (node (lf 1106053) (lf 12617678868) (lf 1106053) (lf 1106053)) (lf 31339638497305) (lf 1135039063399416012) (lf 131951999451166)) (node (node (lf 113260302033030) (lf 6567833613938326896676) (lf 113260302033030) (lf 113260302033030)) (lf 15772262603) (lf 136905708437720) (lf 139650057355316)) (node (node (lf 123156108132504) (lf 9003074055346641010738) (lf 123156108132504) (lf 123156108132504)) (lf 16711950553) (lf 3490077) (lf 9396355080)) (node (lf 925745) (lf 7315693637) (lf 3482023) (lf 97865930571826))) (node (node (node (lf 11074117765) (lf 91270202982438) (lf 11074117765) (lf 11074117765)) (lf 8523358271) (lf 132507192074449) (lf 139649252048936)) (node (node (lf 98966248267922) (lf 1062952877159186468) (lf 98966248267922) (lf 98966248267922)) (lf 1712209) (lf 139105067245757) (lf 136352864600136)) (node (node (lf 126455112851590) (lf 129755123646526) (lf 126455112851590) (lf 126455112851590)) (lf 2056403) (lf 3522871) (lf 8560027915313891016712)) (node (lf 1089971177462849682) (lf 16040911047) (lf 3473789) (lf 16375709812))) (node (node (node (lf 4899151881) (lf 96767761121328) (lf 4899151881) (lf 4899151881)) (lf 1441187619047669808) (lf 13724936101522781798452) (lf 1572928)) (node (node (lf 48932092846101) (lf 97867943788586) (lf 48932092846101) (lf 48932092846101)) (lf 132506252353743) (lf 140204578889919) (lf 139654889193596)) (node (lf 57727112224777) (lf 778319) (lf 3293509) (lf 1098959682335047700)) (node (lf 103915996995733) (lf 136905372803303) (lf 100065759117336) (lf 936836693356052500))) (node (node (node (lf 13624254603) (lf 127555966599272) (lf 13624254603) (lf 13624254603)) (lf 125357748953220) (lf 8121147447) (lf 131956428636256)) (node (node (lf 2326620) (lf 1098975073886732336) (lf 2326620) (lf 2326620)) (lf 1777863) (lf 3408145) (lf 1099000916034355242)) (node (lf 1044931881915957384) (lf 1013431976714764448) (lf 3318163) (lf 801730903021076516)) (node (lf 855784546461073558) (lf 16846250155) (lf 138548666662936) (lf 9002776801278559600660)))) (node (node (node (node (lf 1204359) (lf 747687708834709540) (lf 1204359) (lf 1204359)) (lf 66524816023577) (lf 140203907735787) (lf 98967321215016)) (node (node (lf 1225023082331226120) (lf 9002803831672416895012) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 130306155323533) (lf 2056315) (lf 113261912113206)) (node (node (lf 125906229469349) (lf 1540152) (lf 125906229469349) (lf 125906229469349)) (lf 16711884953) (lf 3440927) (lf 738678308946083848)) (node (lf 7583834161) (lf 15638241477) (lf 3309941) (lf 11946524722))) (node (node (node (lf 1006706695) (lf 1098969579281874982) (lf 1006706695) (lf 1006706695)) (lf 4228309023) (lf 132506789224625) (lf 1474612)) (node (node (lf 3691192343) (lf 9003074047650059616292) (lf 3691192343) (lf 3691192343)) (lf 5436465225) (lf 139104127525053) (lf 131955220676686)) (node (lf 26940786663461) (lf 9224371956932425629850) (lf 3506491) (lf 8560081958509419560968)) (node (lf 31339638579237) (lf 1908841) (lf 3383707) (lf 765699907113009166))) (node (node (node (lf 92919001325703) (lf 1098975076840013872) (lf 92919001325703) (lf 92919001325703)) (lf 175926222979120) (lf 139104664576181) (lf 131954818023496)) (node (node (lf 10330573028832560971784) (lf 1062952877561839658) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 132506252353737) (lf 1148555359906676926) (lf 14161117240)) (node (lf 57728185999369) (lf 1827023) (lf 3490121) (lf 93469226926122)) (node (lf 134702322573461) (lf 136904835899593) (lf 131951596797976) (lf 6272631656766815633428))) (node (node (node (lf 13624500363) (lf 1044949473497514064) (lf 13624500363) (lf 13624500363)) (lf 1035941177416278150) (lf 16712130791) (lf 136355548954736)) (node (node (lf 1288081174635470862) (lf 12617908272) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 2023623) (lf 3195157) (lf 122607358115888)) (node (lf 1917099) (lf 942183) (lf 3473761) (lf 1098968478428069924)) (node (lf 1107989974220062870) (lf 68727060930637) (lf 100066161770526) (lf 9002803822876323872788)))) (node (node (node (node (lf 1409359877) (lf 90170691354660) (lf 1409359877) (lf 1409359877)) (lf 172631513350186) (lf 140203773452495) (lf 138549740404776)) (node (node (lf 10403094675) (lf 8707664933691781955620) (lf 10403094675) (lf 10403094675)) (lf 100948774286038799349235726) (lf 17114833147) (lf 139650191573046)) (node (node (lf 1026919682362613892) (lf 15838576696) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1007691) (lf 3162407) (lf 801728703729385480)) (node (lf 16107700401) (lf 16443547845) (lf 3473785) (lf 114361826902096))) (node (node (node (lf 11208302727) (lf 93469226237994) (lf 11208302727) (lf 11208302727)) (lf 106115691372703) (lf 16443662515) (lf 139650057355316)) (node (node (lf 10268893319) (lf 8560081975002093977638) (lf 10268893319) (lf 10268893319)) (lf 6510223437) (lf 1139548160517701820) (lf 131956428636256)) (node (lf 26940786663433) (lf 794717) (lf 3440961) (lf 114358336749576)) (node (lf 64324987412517) (lf 66528037642281) (lf 3506559) (lf 12617629710))) (node (node (node (lf 900803497552822404) (lf 1044932980823097394) (lf 900803497552822404) (lf 900803497552822404)) (lf 106115557105825) (lf 139104664461493) (lf 1671244)) (node (node (lf 972861642219094152) (lf 9003074050948594499626) (lf 972861642219094152) (lf 972861642219094152)) (lf 1728659) (lf 3187075) (lf 122606553661476)) (node (lf 97318121824393) (lf 12986944728738600517712) (lf 3457357) (lf 12617777292)) (node (lf 134702322458773) (lf 136904835670185) (lf 98966247473176) (lf 846766899831537684))) (node (node (node (lf 13691363466) (lf 16375873652) (lf 13691363466) (lf 13691363466)) (lf 99135754527527676485877768) (lf 17114783975) (lf 100067638165556)) (node (node (lf 8191210140627843104910) (lf 103366038847538) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1777753) (lf 3408153) (lf 14161428530)) (node (lf 3288686629) (lf 1990885) (lf 3195235) (lf 103365502664746)) (node (lf 35737953558553) (lf 139104396091627) (lf 138549069316126) (lf 8707664924895688933396)))) (node (node (node (node (lf 10000343173) (lf 11007164452) (lf 10000343173) (lf 10000343173)) (lf 16912982196) (lf 62129722695729) (lf 113260972589096)) (node (node (lf 1220629) (lf 855774093315080228) (lf 1220629) (lf 1220629)) (lf 131405532684431) (lf 17114816747) (lf 8855355999663247949896)) (node (node (lf 10847144912192706764806) (lf 1099008064067895404) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1810635) (lf 3424565) (lf 1098966279136378888)) (node (lf 11289920813158069854226) (lf 16040927463) (lf 3219847) (lf 12751831102))) (node (node (node (lf 11208417415) (lf 1062942981286101034) (lf 11208417415) (lf 11208417415)) (lf 105565935550622) (lf 2007157) (lf 131953610063926)) (node (node (lf 12282224791) (lf 9002803834970951778346) (lf 12282224791) (lf 12282224791)) (lf 7584096337) (lf 14093884496544902398014) (lf 136355548954736)) (node (lf 31339370061861) (lf 15101305037) (lf 3547567) (lf 792714907673296916)) (node (lf 64325255864341) (lf 108807456308923179341512744) (lf 6641584554839210524696) (lf 792721505279934484))) (node (node (node (lf 2885804043) (lf 127554087092280) (lf 2885804043) (lf 2885804043)) (lf 106115489988768) (lf 1135041812513980596) (lf 1966192)) (node (node (lf 10671579275) (lf 9002812845468741419056) (lf 10671579275) (lf 10671579275)) (lf 974919) (lf 3211529) (lf 1098994318561935396)) (node (lf 128104984289445) (lf 1585320401457315920) (lf 3539279) (lf 134151157153908)) (node (lf 31339772796967) (lf 16846266603) (lf 113259898847256) (lf 7010510426915794632724))) (node (node (node (lf 5301854223) (lf 765702100364902436) (lf 5301854223) (lf 5301854223)) (lf 8560262138234951729288) (lf 66528306077753) (lf 123157382692916)) (node (node (lf 123705863954585) (lf 855787295239290930) (lf 123705863954585) (lf 123705863954585)) (lf 8120901705) (lf 3375389) (lf 1826872)) (node (lf 1450033) (lf 7315726437) (lf 3342697) (lf 96766418944048)) (node (lf 66524279136281) (lf 132507057823949) (lf 9150404802561591132190) (lf 1062930883168108564))))) (node (node (node (node (node (lf 1138821) (lf 104463537258516) (lf 1138821) (lf 1138821)) (lf 66524279119897) (lf 1135039063399366860) (lf 136350046027806)) (node (node (lf 5435940873) (lf 792723698129174564) (lf 5435940873) (lf 5435940873)) (lf 1679437) (lf 1121531563521933528) (lf 9371954894725486215220)) (node (node (lf 1008911880453079192) (lf 129754318340146) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 15101272217) (lf 3522845) (lf 720654014831771656)) (node (lf 4362477609) (lf 7852564549) (lf 3178869) (lf 855781795131015218))) (node (node (node (lf 13221601413) (lf 103365234393126) (lf 13221601413) (lf 13221601413)) (lf 35738356211743) (lf 132507192074417) (lf 100067638165556)) (node (node (lf 98966046916740) (lf 1098981674178215972) (lf 98966046916740) (lf 98966046916740)) (lf 44535523156041) (lf 139105067180221) (lf 138551887888456)) (node (node (lf 1035927981128999046) (lf 129756331606096) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1728667) (lf 3178809) (lf 6494001586253917896712)) (node (lf 133052988022930) (lf 16040911015) (lf 3506557) (lf 720657313769357326))) (node (node (node (lf 4899282953) (lf 103365905481776) (lf 4899282953) (lf 4899282953)) (lf 175926223028280) (lf 13724936103172250566708) (lf 123158187999296)) (node (node (lf 10330428896601853558792) (lf 1062942977796014122) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 123709085556937) (lf 140204578824383) (lf 14161084424)) (node (lf 31339370061833) (lf 1040479) (lf 3342661) (lf 9933258772)) (node (lf 134702859460787) (lf 136904835915977) (lf 109961363914776) (lf 1044923084413141012))) (node (node (node (lf 10403045515) (lf 1540256) (lf 10403045515) (lf 10403045515)) (lf 125358017388676) (lf 8523800631) (lf 136354475212896)) (node (node (lf 19059671060) (lf 11811618864) (lf 19059671060) (lf 19059671060)) (lf 2023641) (lf 3457297) (lf 950357389721616432)) (node (lf 1044931881915941000) (lf 1013431976714698912) (lf 3375457) (lf 90169349177380)) (node (lf 1107989974220161190) (lf 15772246187) (lf 139648178307096) (lf 6567833605142233874452)))) (node (node (node (node (lf 1204363) (lf 765702107344224292) (lf 1204363) (lf 1204363)) (lf 94300641405253634983526424) (lf 140203907735783) (lf 100066832859176)) (node (node (lf 149538950479880) (lf 96768029491236) (lf 149538950479880) (lf 149538950479880)) (lf 8707854109071898132676) (lf 8523849851) (lf 123157516910646)) (node (node (lf 98967322140804) (lf 1062953972912341048) (lf 98967322140804) (lf 98967322140804)) (lf 761931) (lf 3473695) (lf 747685508200841224)) (node (lf 132504104607913) (lf 15638241445) (lf 3408249) (lf 104463000387640))) (node (node (node (lf 2617319431) (lf 11141382182) (lf 2617319431) (lf 2617319431)) (lf 8523341879) (lf 1085498367650955440) (lf 123157382692916)) (node (node (lf 2080563219) (lf 129753378816036) (lf 2080563219) (lf 2080563219)) (lf 6510223439) (lf 1139548161054703836) (lf 136353267253326)) (node (lf 22542605918217) (lf 1810525) (lf 3350935) (lf 7010564463514253410312)) (node (lf 31339638579221) (lf 66528037642343) (lf 3408255) (lf 792721504877281294))) (node (node (node (lf 92919001325701) (lf 11812470832) (lf 92919001325701) (lf 92919001325701)) (lf 106115691421873) (lf 139104933028069) (lf 136352864600136)) (node (node (lf 720660063086346376) (lf 1098981674580869162) (lf 720660063086346376) (lf 720660063086346376)) (lf 1080987069898670284) (lf 1148553160883421374) (lf 14966423608)) (node (lf 97318121824421) (lf 2089183) (lf 3375437) (lf 96767761809456)) (node (lf 103915996881045) (lf 136904835899561) (lf 138548666662936) (lf 6493992585651732906004))) (node (node (node (lf 9463480452) (lf 1098992669026058320) (lf 9463480452) (lf 9463480452)) (lf 1646665) (lf 16712130743) (lf 139654083887216)) (node (node (lf 105014166282383) (lf 104465416306736) (lf 105014166282383) (lf 105014166282383)) (lf 1630359) (lf 3277077) (lf 1098994319367241776)) (node (lf 15704875146) (lf 1594336947366314084) (lf 3490145) (lf 11007000612)) (node (lf 35737953558581) (lf 8389533805) (lf 1294366) (lf 96766955749396)))) (node (node (node (node (lf 4630585349) (lf 1044925284241702948) (lf 4630585349) (lf 4630585349)) (lf 139101174472885) (lf 1974385) (lf 100066832859176)) (node (node (lf 12013707411) (lf 9002812838871671652388) (lf 12013707411) (lf 12013707411)) (lf 100949364644900102929465358) (lf 16980599027) (lf 136352327729216)) (node (node (lf 125356406513796) (lf 16375513144) (lf 125356406513796) (lf 125356406513796)) (lf 12765696389844770111562) (lf 3211559) (lf 87970057486344)) (node (lf 1466419) (lf 16443547813) (lf 3506553) (lf 129754989690988))) (node (node (node (lf 13355786375) (lf 103365502828586) (lf 13355786375) (lf 13355786375)) (lf 140200686117047) (lf 16577880243) (lf 109963377180726)) (node (node (lf 12282175639) (lf 6567833617236861780010) (lf 12282175639) (lf 12282175639)) (lf 7583965261) (lf 1139544861982818492) (lf 136354475212896)) (node (lf 57727649128487) (lf 8389369933) (lf 3473729) (lf 87970863480852)) (node (lf 64324987412501) (lf 62129453998121) (lf 3539327) (lf 738678309751390228))) (node (node (node (lf 900812293645844612) (lf 11946688562) (lf 900812293645844612) (lf 900812293645844612)) (lf 106115624304816) (lf 9298276040563618513076) (lf 1687630)) (node (node (lf 972865490711134344) (lf 134151828045866) (lf 972865490711134344) (lf 972865490711134344)) (lf 974937) (lf 3285391) (lf 129756533358700)) (node (lf 128104984289447) (lf 12986944728738600517712) (lf 3490125) (lf 107762878087236)) (node (lf 1098981675319574692) (lf 8855486620552901755048) (lf 100065759117336) (lf 8707601874500905631764))) (node (node (node (lf 112159649513604) (lf 6494001601647080685604) (lf 112159649513604) (lf 112159649513604)) (lf 128107132035271) (lf 17114783927) (lf 105565196386356)) (node (node (lf 8191210140627843072142) (lf 1062947375842525234) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6510288969) (lf 3424537) (lf 14966734898)) (node (lf 7315267627) (lf 1990887) (lf 3178857) (lf 1062942979943923754)) (node (lf 66524816023607) (lf 132507057873101) (lf 98966650126366) (lf 9002812830075578630164)))) (node (node (node (node (lf 11074084997) (lf 765703206855852070) (lf 11074084997) (lf 11074084997)) (lf 1564735) (lf 13577312605488242360368) (lf 123156577386536)) (node (node (lf 3556974613) (lf 1062939679261130788) (lf 3556974613) (lf 3556974613)) (lf 8781650092566125297862) (lf 2072701) (lf 113263120072776)) (node (node (lf 127005875314855) (lf 15839232108) (lf 127005875314855) (lf 127005875314855)) (lf 2056413) (lf 3359031) (lf 10738532360)) (node (lf 133602945179827) (lf 16577798375) (lf 3375485) (lf 13959790672))) (node (node (node (lf 13356032135) (lf 1098971778305130538) (lf 13356032135) (lf 13356032135)) (lf 139650863194294) (lf 68727597867061) (lf 136351656640566)) (node (node (lf 12282159239) (lf 801734195918815274) (lf 12282159239) (lf 12282159239)) (lf 114912858317001) (lf 14093884496544365527102) (lf 138554572243056)) (node (lf 26940786647049) (lf 16980386013) (lf 3178821) (lf 801722106928054292)) (node (lf 64324987297813) (lf 108807751456828358694338600) (lf 7379454317788934766616) (lf 801728704534691860))) (node (node (node (lf 9597722763) (lf 1310776) (lf 9597722763) (lf 9597722763)) (lf 11953940561512800755716) (lf 1135043461982748852) (lf 2031736)) (node (node (lf 2326548) (lf 97868346441776) (lf 2326548) (lf 2326548)) (lf 581655) (lf 3293449) (lf 14161313828)) (node (lf 128104447385737) (lf 123709622460577) (lf 3424599) (lf 1310860)) (node (lf 34638441930791) (lf 15906726059) (lf 123155503644696) (lf 6494019607249497178132))) (node (node (node (lf 86871016292486) (lf 846770199440212004) (lf 86871016292486) (lf 86871016292486)) (lf 8560262142083443769480) (lf 13872496543863466033208) (lf 131953475846196)) (node (node (lf 123708011454623) (lf 936852088532107314) (lf 123708011454623) (lf 123708011454623)) (lf 5973286937) (lf 3391773) (lf 16376389748)) (node (lf 401449) (lf 7852597349) (lf 3285391) (lf 103365905317936)) (node (lf 35737953542185) (lf 139104396091597) (lf 109961766567966) (lf 1098959680723943444))))))
set_option maxRecDepth 524288 in
private def p14449 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ac032431984760c624b5c47512d5283e24a8952913706f40df889a941b14ac2854a0b86960cf4163836294130d2c18482cd06d1281e19d80e28aaf15c42ab49b9869626e2502c46b090a1224501c44b12d126061a1898086b30d0c1ac42a189220a824abc957018d28061a480ab01d524de17f8049126d27fe04e80d293fb14c412445498932125c1bd453d8b2615220ffc1ff12190fd622883f48a0f14f428349fb867e27324e9c3470926274a2d5c5ad068e16ac25e496386962592240c963090127e623789f788a212124fac493068e08bc23384bc92e30cd4249823112e20b6416b893293e711bc24449f1892608bc4de49ef88a2120a0fdc1fb13db1194240495386a208ec4a941038696040c1b249938692264a4f5c4ff0a6527a6134827493cf0ce407049e5861a12121aac46b090908ce1a4823306a913a629e84e8807700ec04045598b5a15624f1c33f0b030d2c07e830706c903362c0841e818f033416c80c68b0326242c049e18192264627b853493070aac04545838b0a160a2d0c2e905e212121ffc34107fe12ba2b7c3430b410fee1a7846b09950fd6258848507f60fd44c145398ade15c429c824c8b4326444e141e788fe079c2d049df844602ac4afc24712be25d24eec33b013e26dc27a80c893b7124c1188933868e24ca4bfc34712fd276621f82a08b1f0bbc17681e883cf168c2c741e583ca0bc40f349d78a0a15c42d344a1892210fc2504933926603aa4eac47713930d3c4e449d388c608944bf499381d6257c125495d92ba092218cc3210632264a150c34305f20ccc15049d183c2084c290c5210a57168c295451f8b5a147a4e7c47108ea0dea4c8c991049527361a582cd06060d8229dc53d0a75272e2d9855b8b0a156a4e4c4950995271e02280ca81b30d2411980d8938b085c12e49c385f20cd41ac49c186861194249822f097a262c1ac49bf8442091a4dec19904250bf617e83b309010f5e1d183d6937711bc24249b9867a0b2c1b049b5879626d41bd49b7813e038a4dac3f5093212ba4d9c38f022125564aa85aa93630d4411a89b1006603da4d8c351046a26541d580db0021036624780d906a926be17b82b906ad260619a89808a2714f428945238b26148a4c2c33505f62604064856b8ad613de2c984f6930711b4234837a81b303644c1497d845225f44c2495d92ba16aa122c5310489265e1a7823901e60cac2654509932e14224c7c49d09360dea288c511131e09224d6c5710add068604b81a092af038c27ac4ff09e913ce055895701d5016e27980c880b30164002805a93570cfc2594969879625a24d4c0750f31269e0cc8900934b112c229837a933f11ac1a78449089e12544cf49a3871611724d0c491094123f60cc88fc933f13244cec40d081e0dea4cdc30d01a526660f881e092e30d1c4b849978b5a159a4cac351046a264e05e80f292e30d642b385ad0a1216ac4b8495986762562292c53d0a4926462b7898f8ae214e24c6c30907a212224c5c567131316b42d5498786820ffc25a4985868e119c11484bc93070d1c233823309792566115895893030bec1ac497f897a25f62d585ad0a62091a4bdc49112f30d240588199045a084c29585a30a1603aa4b7c34b12dd25de2d185a092eb0d2411180ea92db0c344b649738b42168c2d74959868e123c4ac85a10b46142c2d7897181d60b8425e496f860a25924b6c0fb0166034a4b5c39d09910a862508359054216824b4c46b069e0f141bd849d081a13224b3c449089e0dea27fc5a309fd259619f836492c715bc2b8859692c3089c494824712bf14244aec5ad0a61256e05b847703d1256624784a092af038c28489558b5a13f21d5c0dd01e505ce031817287530eac1d482f292a711dc26549518b2e13ee2b884fa82e30f7c03cc06302e101d603a800700f1253e1ef816c8a2b0e8c0ab85148e4b0b941738724929b025c0e689468a8b01a40b744d38aca1512245c38b07ad120e24182e70915000e26980028b1316242ce85788b1b0e1c131451b8052073c08b44d98b36146a25bc4d90b1912c6258831f096d252e01f82f28b17150c26bc57f0b15135604984330a7e150c26a84d70a3613bc2c5819d088607f40504949804a043a28ac03902490e962cd8514853b00ec14e83a504d906961cb8435022e00240d245278a36166c293493f805613c61cc826489b3136427840018272077449f800103390f9e0158399022501b61f3806d02e1251e21a81a68d570e5c21a81a70012045a350c1a103460024203c375022d10162028373080d1a76018811a810b16b428440838106002c042469b8d561a6c34e82ab0d411a6e15b82b10d351aae15d82b3055a1aaa4a2c02f0736046a392c34b06be1324194829e8a9716142a5412d826e04b4392494386960c141b2494181ba004249fc39b02390f0e18580d487830c2c06b436b87860dac1e042bf89fe0a862d1856884d70d341358283057e0a8249ec34b058e0cf41b0493b8e2e1c3c0ee8714927310e40d3417387c605ca49bc0cb09e714242d684f2926b0c3406b4933897a036628885710b69033e06c82e9019d24c60358170925f104c04043f987f21006200837a925b063415b808a92530d2449441c183320702495c30103fa11fa494c22706ab02c4075406585f60d52030c06100ca0cb2038c02300e1) (q (ReplayFast.packedGroup 6 0x155e0bb8557117e1e2246fc07506820184037801b004603523cec1f3092a1334027879d045a17aa313c217127a189c44848bf87b60e4c4e748919122244244ec89d0f1f243c177878e9123076c49e821701ea237c44882111195224645f878582ea05dc44888f705de1e1246fc495009e13320edc50d04aa24f410b80f5092a13340ed804f11f1076e49e82170a1a095445680f511de076c46f436980c20da2492c8df11ce06c40d781ad11e61fbc534888e91f3236447082111171037e27f80de915b24f431c4881857e0392434c881115a05dc446450d8a1a1254266804f10d122ae47c8211115521a64348211108122ae48881ad115523e646581ad1105234e498832c8f3b234c477817502ee22ac49282ef0f39013e1f1816c809b013c026801090ef04ec43b448185f20ed4240835891b7056c08748c38bf206642fe48b791be22640bd8906912f1dc43b281790f11215e42b889711b605d444a489782ee05e4442487b801e029a42bc8c3116e05ec43d46278c4e07f40f985c28c4f171410386268fa3215c47c8897037a1f4247cc1bb03721fda42bc8f90fe206fc44845578eca05d43bd450d927a085c07a88568977008c05343a7874e28ba189c2f906b10b8e03a875e84d3143c2ad850d069201f413482e306260a5221cc50b0672038218ac30112a10a4e18a8292886f0a0420582890aae12ea07ac1a3087210dc26540bb817203dc07a80bb12810bbe0128a6680cb0ae4032427d85d20bbc13e4a7f93ea182a05cc0db017203ca200c3db080129f604f88049497272424a84710966292c25a452b93e214ac2d789f494f711644054a1994320d9417382e9132d2866190831f0472286411c84ca94f3027c3e544a1867a128253bc3ed0922128a53ac303059a0d32539c301008a032a538c43f0541079e19981e694df29ac3c041e7887e079a536c7690efe05d43ba48cd82ea05ec46648e982f223a2535c1750ef129a601485ed872e045a13cc22f046217b202dc0ab00b62802032c04500c909de13c827705e50e861d0839f05e5299e1c9811694cb001c0b74a63858a0d9a292c5250b6d1286165836683cf079c2504521815a0664117846713e214840f04a618676039252fc2bd06b5291e17c8a468e0b01643824343813e0d0a52ec4ff01c902a62d58566814b02a400480a494b716444bb850a94b3118c4edc0ab13b5295e18289ba873b0cfc182839c94ab009403743898712120a0bec3ad02fa1082529ca0704cf0afc4c040218042099a524c18f04ad0e7624a846b07f613241288355091212d42278449073a2922528c46f06aa08dc24484cb099e114c1ce898e92a301141d98950949f132c26783550912127424d839d07160dea526c025022d292e1c8845a94930f6c1bd43d587aa122220ac07d0ac5104e20a841306f509b613682f28b3702c42cd45578aae16d250fc4fd010a15644c1ca1f0ac5115e030806e8833260c20c828886ef0ddc22b45998a261662523c2bf06b1291605a80569487017c0374a41862a0a2251fc9ad06b528f620884c894770bc406949ef87a627ba51cc07d01d928de13480be946b0c34519c3d3091128c61e98482945f00e40944a2d85e21222515c57707750d5e284835694531254513c46b09912896233859c879f0f3c1bd4a23861a0352510c0b301ad287e16f8294943b08b44f944d1843e102426840e189fe038250dc23b01e5272e14989cb097503a627b80e894330bc4079453d84d201f4074853d04e9285e23b823b09a1284e2318a12942b156c2874a13881612ea239c2ed09110da6011806e833f11cc0cf836893db0c5425d49c3891e270623184ba92a3032c4a889ae81d3143407449b5892626c62318346935f07f44f640cb815a07f4065407780be01da4c2c305069925161828360926702ac2b145ad93160d622d1c4630b3b123c1a3445f85060a7a22cc45f06ea11622cdc493045a24ca2c9c4770995164619d89a0817f0a041494037817e00dc1794585878a26d2074c34501d115fe1868a048afb02f44d8434386862612279c34909e513560d884d48aeb0be44e04571867626da2b2c343135d04d61a189c2825b04d409644bd82762512076c34901d90d761a1835c852b0d1414a435b86860d6a1a3c3470979158e1a480e8897f0d1c25f44bb868e12ea261c34709850a661a2829885270d141494297868a0a5a282c5710a0915362b8854c86df16741b745418b3a1502276c59d09d915562c2855489cf161427342e38b260b8a2b0c5930b2114762c9851c8abf168c2af45518b46154218bc5ad062d14a62d685288a5f14bc2be45478a5e151a26fc56509bd13be2bf84ee8007166c001436f8aea0dba18bc561062d157e2b1831685c7157c1714a1188c6276a4f9c0b101d70d24075435786860d5a4b5c0b301e513061a384c0925711944954965869e25aa355c30d13e50eae1a883aa8b1b0d3c4b2443b803216320e5c1cb0d5506960e581a486d30b4c21d436786960d9a1b2c34b06c90d8e1a5836286c30d2c1b0434d86960da2151c34d05450a7e1a6829e89a30d3c26844c9869e1322266c34f099924d605b893481ef0d4407b40f186a203c2079c35101e503d61a880f489970d3c26544cf869e133a505c30314150fee24a83fa927b08dc4ea456b860624f207cc35101f1019617d83430196) (ReplayFast.packedGroup 6 0x4f60a18141027a21720a1c84902862112136c3a904d913ce24a89aa87cb0f940b643b5813e13ca198c559010a0ed215ac331056a0d6a2a8c80b122e06e445842dd85a6117214cc23f13950a5e14c829705ba27b220cc281055601f419c85630aba142c287855109ce10624e5c0b301fa03da0b7c009000e05bc1bc81a6939309c412f4227844e02c423f457588d628d229cc18d0a72297a0f3c2f903cd0f0619a857480a303ec05b83c100a215f24c7c33506b10ffe49c84ca879b267c1ff43c7879a0f1c4c7492586660d6a239c1ab124909a61568268886b10d422e42e585ca11ca393c989010a124c393465980fa196245ac22b0cc5157603e855d052d0ae645a857282630ae4098472387a2120a2d5c5ab0a61130604289890e461302497c39708b91426284835a8c37011430d46af925e1aba48ec48f09450a4e26082dd052523ae51f85b4919f0f2c24143c38786192a44bc0ab041a225a1aec2bd06b90a8e48e88cf02ee23aa01bc03700ad0a0e14182a289df13bc2a149af892226761f784a2932715042bc498388ee08dc26743b580fa260a0fdc3b503f5134623084d092a30dd40d34941849214c44c4876892630e9408d492f80f609aa488c3b50312107a1ffc49507fd243e04e8a068abb1574289856292070cec1f9887713ae128a133c26714c123fe506821491e309244f580e4861f0c3c0724875844e02c44c9487390ea21cc23e885e916b14ec1244893831a0922288c8b50b9113260c6807d112511fe28880ea853f11fc20882c5063a0c7c14f82ed099123a61f6833b056e225607285558a06141c2aa85a911290a9e1538a3690f30cf4160887908bd238e0c6807d01d9237e160836291b70cf40ef48d18482230610c8866917f275c07248bd80fa0a0450f80e4849b0ce40c680e513d60932240c20b09010f0e05b805307850d8618182c306c11c960c6824c8abf10fc316447f88220b14531872506c10d2620984c8852b0d2414a42db85b6157a14ac28100fa0aac14a856305b6157c285431788ca07dc23f40c988ca0c0429885350a3e158427b81e1125606dc06440bf8502156418b82db017d0dde1b88376916b08344ef48ad915a1afa453c15b02cd170602385c08847108c26441238052299a090c097034d00f60908123007a0ea22ccc06d0659164e4958599143910860c583b508410e8e11b859282cf0e5c1d1416382c6229c0b3441581561052459c477099d12d624a84b4915b10fc33f48a7806a04a203fc005000e01fa14ac28100fa158c50a8294912f088c4c9489589460c445204893844603b234cc699087e19da448c16f06e6045a434c869112205ec0ba88d4912323c40bc88bc91170b9c51d47398e861ce40bd873c88c7118c249840b139521e61728362866f0cdc53b4877867203920e6c1bd03991f660ba88e88f3b0c044d740cb8602032a21bc217086d143619e850c8aaf02cc2ab4797803e236a034c06902d51e5618283548f2302f450d43a7860e0e9a3c3c0ff143107560ea8a688eeb0cfc4a24769892608944d8472d816e05121cec39d12dd0a4e2058293097d03b628880ec886f114425842a9855210da395c305067a0d9209fc46b03ad04be3e887ff035a1f62096c15b02250416082812f025a21e409f872a84fb09f41e0472784620d1c391c2e101d51c8634d88c702f622e234dc17502f2238a313c77d0f2205dc3b9412f820a1cb4445812f116917e60ae84708b3702cc4cd43cf861a0d521e4c3c9079d1486182846b149d13364c0898b13e911d6005807288e30e3c1d1c025022505661c7815f003e044a093c159074600d4093445b803a015a22ac03502491006233859a87c700bc08e40a981520d6a167c3bd04af14bc28c41df860e0d920ebc30d091107360dc88a6832707c42904173845a0cec0ed89f2828b0c1c08080d280ef006c03b4137837206bc4424095812a06e40d78894812b227c0d988f680cf0254033801082630bdc1ae4105820a050409b814b0e410416082814502621c9a082c8770e4503d60b98257020a272423a8471092a133407a840100ea05cc3cc40f583ae05cc24a84cd127a12c422a839703be013c07a8896820b27242388495099a26740828192834b1e5c3ba81790ed104164e4847107f605cc24a84cd139e0f6c25a84b108b60d0419f8321133a104c0eb82ed05e20b9c49e82cf020a06940ad815d0bf1041612c807507c60f6c313889700ea0b3c0e681a9001e24bc07c810501aa014c34d87948c4f00340d488968bf309fc34d88fe83af125426685f902e6013c2dd410d821a11540eb45f982e624622ddc21111a1155e07d80f28a1b0b041b043a78202258a175c3970221077e0b983fb00ea0d04525417387f6085c31381730c65076e52e850a82e722b40cc879d03b6224431388ad0a1a095449e821701ea272423a847105d6125426683fb069e05cc0ef85bb009e0e9c2ab8075068201842fc43a788ea11c417888b3074e03e406e87710bf301d403780250802215a0b9c5f90f0e05cc46045f982ea05dc44988bf120516ee2dd85f88f3b076c2868255127a085c07a89c905d60bc41738495099a0d3c46f8557009e1dc22ddc1f1045a16ea2fcc22d0bf1189e456850d04aa085c4e482eb05e20b9c24a84cd069e189c07d88df0f3a239c027877302ea05dc3b388bf0f21))) (q (ReplayFast.packedGroup 6 0x4ac0008839070a052c137875b101e0fac1c1838109ba25cc3cb814f107e20ec388881f08fa0e6c1df837f0e9a15e43dd80250ba50e063ad880f000220e41c2814b04de0e0c09583eb10620c3c0128331107e29341c7883b083a11f41b585790a8209843dd83810e22014c0524261803209821c1c383039e00643dd4001829609bc3ad880f073200ac1f38117025606ac41a84db0e2205640968151107620c440f837d083a0e6c1de88370aee0cc40e183a509b220fc41984330001136e41a875b101e00ac26d883f066220da26dc75b101e00ac1cc83e70256052c13783eb09b6207c0a78153106220ec187841d08fa20dc1b5851b0af61eec26f80150186205226dc75b101e00ac1cc811703560f9c095814b04de00bc27887bb002a030c02584db07c620cc0e1883687c7024c1f144f18eb6203c1cc84f082971d6c407814b127e20e2278c51b106d052e0a5875b101e13c40ae883b029e207c1cd87ad06fa04ac1f588370e2209c400b88350706137441f85bf08fa00a41df874d0af2174e2a083808707073c3dd838304c113c63ad880f09e220ec238874c89e31d6c40784f10052043c0e7883689e31eb4388875b101e0f9c41c8271002e1eec278874c8b7f1eec3888835019e030c0de85d2870707441c1883e89e30f9c41c8385004a059c087883f04c220dc1c1c1c31066135441a414b8f5a1c443ad880f07d620c41878025106e0e0c23883e7021e20ec41c81cf04e2052c3dd8835019e030c2df43838eb6203c1f5830f004a20c441b8331107e1eb4388812b0706146c0e7838f073220ec41c8271083a0e04269857b11760daa1c0c01707020a1c053800f00e10e0e3ad880f07d60c3c01287ad0e221eec1c184f110710e0e00a812b0eb6203c1f5830f004a20dc198883f070624142a384e1106a030c26a8815106609c40e1883b071e2932482c0150eb6203c1f5830f004a20dc198883f0706098421d827107e620ec1c78117106a06ac0e180c3096e20ca3d6c75b101e0fac00f815910760df44828831061e107441b8331107e257c0958151103e20d41cd847d077615dc1d2869d0f59257e00f8331107e0f9c08788390386073c41987bb106a006449ac4d508760a1c27149058eb6203c00f815b0e9a234e005806e919b0a1c12f4457894a12ac22b43d782ae0f5a420c28700e92056025802d0f5b290c3d6475b82f221023abc81502f220d226ec2eb03aa0e5c2f68a4d002600ac00f812b0e6e0c3c3ad87570e0225cc0a783850eb21d2c3a98271073600bc061804b09ba138445ec5410a5e097c1f883bc825b007c096425784ae0efa45dc47d1069138e03a830e866307442f6430f8e9e1d6c0bb874c811701f40c0808b09c6139419884ff061d09d613a8996819302b40644513866a22041ad42978a2616dc287855b00fa102c14b43d5861211bc1ea45158a2a120a245c46f061a1aac2458484915b11dc0f6447583ee26fa0cfc497033d015600d847500a9167607f8962868f13f427f89890ad20d1c16b835888a708ac07284fd010a262407582e10b39112e04e89e6886f0aac45e4349861211ac1aa848908a6112c1e3834884ff0c2413f40678166019a1c0c381139106760d8819c886b11bc18686ab090a0e2c21a43df80da0f7c469417d842e10dc241825d07d605f2452c1ad12090b4e16981a68d33181c21f86088d2f1a6434b4889915a1af22afc55f0cc121fe115848f12fe0b844af4037926a02dc4cd801d08de0c1c1a58943146a282418d80368fb321fc46687d9117521fe44488a502ee21fa4bec075068201820d4c2350351242e127825310cd226e3fd889b121525ce0ae89b287ff08dc23b83ff12b5077e186846b01660d4407e81df06360c7c19082f3144e0a74078452781fa0d32107c30d07a90676107852703390dfe00a837f04e209844c983be86330cfc18c491d867622fc48e48df88de07a2448c33d11bd1da619d899c8c3725cc19b439f83fa0bf21c4c305067e085c21b845107120e7a2d6c89101ed108e04f8a5287eb029c06a4327842e0c9a1b1c49104250c9e18683f48633108c3ba429b891e1702141c2c10505019e07e830700ce272a01dc0fd060e02f41a5847704761e4418c89cb07560c9c1b182f3053600ea01fc03f0249108e24a846b0846267c25740f392d2126c513406780ce03ca0f3c46503cd152617c85ad0ed10e7e2598483090a0e7c2a445c183ea25f22c5c20d13a5130611584c113f90ff61fe837a8713114c1c44387870e162a1c6c38d0086186a1c6c5c10bb509961c68264869b0c1c1a6458b84c2162c223444384c2162c22149c78e6e12dc3a8400b8016001c02b419d886606721f1c1dd07c526ae0fa89be932f0bfc4e34917847203d247dc10103bd034e0698a45019d12de0498433014212dc22244ef814213bc13148cf919e06e40d988fa919f20040d687f8810300340078080828713fc2b4835a827b04f40a143e3874a13641f1836d033922c607d80b308d6265a448c30d00cf035c0698033003a019a40bc01f071e0452405c2d5014d1f4e1be839b04e6106c1de45ab870212f412f85410a2d0b7e0198055000e020213ac2d905be09d22aec48f045611fc12482e10b55096611a8258836f11b4234837b12ce233a0a4c1c302de069c00788908287204440a8149102d05063e981b71141) (q (ReplayFast.packedGroup 6 0xcc015845a80fb016416f83d3145a03c2010c305059a0f444c6848305da0082039c23b1165019603e80ab01d2265a02fc2ff008a14f202ec33903b624a2010c27b04fe0e540104057929609b2025c2bf10ed00d611980318032142a016c46d078a1222015c18f146a28c41e9846d03aa058a014c1f900c900962358309078e122200dc46b01e6075a00cc4ff10ed005e0218956802b0ce421b4013844223f2008c0ab13b9000e16b89d080031d6c40e8003000221aa005c025002d0006009800102ee1d6c427802b0732045c0e183e702560cc428d812d02ba053c005801900221c043a987590eba1cdc3a880150e950066436885b10a621bc39a87c5105200560ee847d0186024c0ce400b87ce053c0ae8399025a00ac08b81c3035604ac28d800b0f8e215438d885d1056030c00a809307c613ac050400b87ce053c1cc812d0056045c0e181ab02560cc428d841b00160e1c1dc87b910462094139836b01860054049857909da0282005c41b06fa04ac1cd800b0e2e1c7438a847d003228aa005c00b0fa5004e001800102ee1d54430884710b20e641f3812d149a04ac0ae814f0e322194413839b005e004443182730fa615dc2bd83a509be04740ee885103921f0c0618015009500461458074801715dc1d284bc80071d6c40e800b0006219c0088759004a004c00bc1cf0035004e012833110e2217400b80410f8e033c06181bd002621540e185d480270e1400940118016005c4338385000205dc1f5838f0a3600a418787530e6e25cc06181ab03a2070c3ae8751138e024c0084029871e146c00b8385004a11c4526833102ba06ac0e188450f7a213442180c30027024c25b801187e613ba005c00310ce00040bb83bd00161c4c38085f90e35002e0ac801f10921d6442e83310f2e21c40e781c30f8e004c42a400390ce0e1400083d902ee1d6c001826f04e2004401486d30daa20443a4870d004601bc521800f00161ea4095838700620e6c08d851706de00b40e98457043900b640d8433014e071440940298052073c016801b0e9d00b60e780290f2e1c0400dc87b00dd0046001827104de219c00081770eb600443db87090f821cdc3de815b003e1e5c453805900ae034c0e187c9111600d405a830d0f7e11f43dc81eb0272077430c4019874a04ac1c3839b03ba0462008c75b103a000c1388385000205dc1f5801109ba006400d874f0e2621144a4847d037a04ac0a884e310420a1c1cd843b0a86134c26b857b088e0fbc1dd401b80320eb43cb871708fa06f42418680803321343cb871c8023000c138826f10ce00040bb81d10022213438e80190eb90046001827104de00040bb80110e2e21143a9801982b6007c469401190ce070c0d58019000609c413783850022006c380875102b6135402c826301820fcc4e3401b88fa0094009871502b6015c02c8035016a266c0a58822802700641c284d51082098a008c019070a00040bb83eb126a210a001c867000205dc3ad8003002220443a7802512920cc40d581cf109a1ef400988448023000c43383bd003600b40878797022200143808371024a00443a5402d8356073c0e887370eba004c3a9401b804a25240b381cf03560eb40c8824f10e6120c52180750c9e006c05d826b0cb217ca00dc7b30f4e1ec4009c47d0299004609d82608007219c1c280010eb604ac0018013002e006400883870736006c3a487b70eae01bc521800f0f521a7428c852f077e11f405381d31035006e0088387073604ac1c2815b06621c5c167871d0d3a11f412b401182560e140bb88110e260cc40a88381109a2084422847d0736095c34e400390ce00040bb875b00360db41cd800310221d3c410802502a20cc44228713109a044c0d581bd03621ef400888428007006c1cd836d10ce1d6c1c38003029e20943a58025066220b408981ab037a06c43dc88230023025c05340038eb600040bb8867003600441cd8387005a01741b6812b070a1d243ab80031082097a001c53f0a8e000c27080910096030406187b70046028c0d581d30226206a008c011103a0e6c0a7874b04fa1eaa008c39b06da20443a787af07022084012805f00720b3c1988845109a044c0de81b10f7a210c04b8010803704ac4338385000205dc3ad8383003620443a78381004a0b3c1988845109a11f41bf83bf0f7a15e40e785d280370e0c00d812b10ce0e141de814f07721d2c3d583bf004a017c2bc80730a8223321dec75b10390e0e095838310ce0e1400081770eb61a741de85790a82097c14383f1083a053c03a8748883b01d43a543f1800205dc42743bd82560e141df83bd10221d3c0128331108a11f442643bd903a0ee60a788250e9611f4012833110590e1e1c3870f029e1c321c3c15502b620321c1c3850a2e22f428c401b8256098400081770eb60b3c1c0815b0e921ea400d8a42870320443a787af003e290a167c70d0e021c1c13ec025148509861cd8271002e0e142d584bd07e20b3a0a6c019070a09841c3844309a60fbc1b6857b0771052e09c8620822711f41c28017029a044c12f83f307e211042c4836a8227150c26984d70af611041f7836a800320d40008839070a052c137875b101e0fac1c08113107e20dc1c1810f022200a400f838f0f761c4413e883b037a053406185bc822713741cb8383022600943aa4381906e) (ReplayFast.packedGroup 6 0x241bd81e7022a288c0e481550fb1045622c81a9029e070a01cc47709361254192834f03da07a401c8125127204841b883a90012045418683770351079e1c983910351076e0e681d3092a090410c81e703b5070e0378a6d0726070c3bf41e784760cac05e80f90936127424a85450cd203f42e78201013e079c09087fa83cf16ec48041db839a08ec0e984950482086433480fd0b9e080448441cd892a076c0f7849b0346090410c81cc83b7125432041d3892a23420e8c5290a61009624d849d064a0d3c05b830d0d56009400d83c90742122a0e7c2d505a507360cc88f48393054422a40238046202a0e2c1c50ed605d43bb41c582ee05ec3b041c388b20a8c0c08696835706ec45241a9913607343ea81bb100506962098a2882df02dc456414783e6079a01ec0ff007904ce0e1816e817f0d1405f40c983e60322093c85f109e051c09981270e3d04ce427885f026620ba075c33501d5068619c88948137071c04d8946833f1d043a281b10e7d02c618680fb1441000e0cc822d016207c41da805b0622000a0c9c3b713d106462498a1282ff08e42ab417d831a092a0b2c22111e1050619d8a070a0e16a44d04105820a1f440d881b50281057e47589f481d70d5c075415d81560a520a2c795087a164209ec53b112504be27a899682530cfc182810282330c144dc410d887a1e52082c7d1025e06bc0d988a081af057c40b40a9887203aa03ec32506460bca008c301040e004202fc0ab00bd00a611a8239043e00a403e80ff01f6196c05480e10c7902a60868467099a17342498335057a02a203ec0d7007a00a411a8239043e041431d866b00fa1992082c02904720414086c0e10cdd041611a802901ae0414086863d0cda27d426685af0b9a13fc059890f1335043606b82bd0666059c1ad410581ae00f411a8239020a038410f863b0cd601f6512833b00f9041601e8239005208d4332863d078219ba06bc0290cba00f411c80d70cd60af411c803d0a2619aa06bc0e101ad03a6228817c81c30af428940d781c200f411a82390c76242c3348667138a18bc0cc80d70b9602cc186899b1442068400e80a7001e0614037877a81af271406080d681c300f407082f90cb5038610f89b50b6a26b401e835d0cb500f601e830312c61984014865d0472198c07080e9043e168c2d78977066e195201ec0e901c200f40148239043e19343298649136a16bc4bb8105066e1942082c21f007a08e432980e1005219344da85b10a46158411a863708ce03a41d3859d067e171c17a80ad03fa046449581fb03c218ac21e8611032e085c25884b3021a0f7420140e9807a282c32540e1807a038419e8a0b1286193a070c03d005208d411c86630926038432f8943130a197431c864b0caa0cbc161846707da0aa432b40e181c225bc33040e18c9e19c4181859c810313f443b407d8b5e25dc4d74053813a051201ec029046a08e432e86390cc627d401e85af0b9225dc1d38661066e236c32a403d88ce27d42d785b109fe15841cf865f12860cf4015c8770ca900a601480ff14ea08e410f803d016623ec0a283a7060e0c84197809d0056014a034c77d0ece05d43b940538cbe198c33080e712aa168a01ec02901fe08d401e896f00a500f601480ff046a00f4029c5c90cbe014c31c403d805203fc2508a75046a08e41a88943060a261418d8321058a01f407080e9007a0e34034842d04ba172404081c700ea04a40bf8702810318e433181930c5901a601480ff14ea250c1908305130a0b1403e80e9071a0c6c11a8351007a0384016831f063a128424482f108d203c404081a9025204141278429085601d403483e9034a2694175410584ba04140e8892e825324ec30740e9860a00b407f8943064208d407483d3031e05941788129007203c2070c02901fe250c1908a75060a2614162807d14620e3438f40298cb600a407d85c9046a18e411c84cd0cc500a6014865b0472087c32f83350cc6124c4d8898b0625035e31d815d0cd5014e0fe885e8053196c4338235047200a42cd805304ce17142e889f502c616ba029c24f043e014c31c81910b91014e19a82170c8219cc233849301ca13f427f89890ad2130c2b284090ca20b8c1e882c9085d00a619a8235043e067c02980a5042e074c32085cf090628c405683d10c2a00a43284053843e08e411a819f01660c3406b801d00a6190c3398327034218d40538199001e01bc3a8405381660c3406b801d043e08d40cf809d066a093c24980e10ad2038c2b284fd0a52084c029821703a61c8c32840538356066431b805307a2043c09e860e835718ac02983d10c1a043c09e40e1866a03820cfc491013a281c27e85070a5216a410a8169066a00042514191899a02b431a81f10685059e2b4816389fe29820aec5cb032618ba08cc467023227d20adc55b054d05364c8899681a7063411480d30489052e18289f8827701141d982bb05fa16542cb854b09f609d209cc44d033d04b610b8258825711bc074411d88de28ca08dc4930121045e00381168233149405681991331044e02582b4822307dc43a40f386b20b644ba40e9860a28ca05dc2b10175034e4c4855908160ac414940bb8456028205ac40b1382118c16d85ae814708944a040a1852e28e2049c3ed123902464ae84be806702ac20c402b932a02cc078899b01ae)))) (q (q (ReplayFast.packedGroup 6 0x5ac0b6800f06f2069c003821709560264082400784aa253c0b58063001e085c0b68379034e05c4035800707ca01b4257809510160cb20b8c1710d95025612a80950e71016e467805b0fb505c60b8817b0de606b437c41718dda06b43744137866a039204ac25500f207140eb809502f61d9c0d78764814f095410b84ad0952129c08281cf014e05d409b81710d920f7a09bc7e103761f9204dc255110e085c03084bb01361f3c4a381bd1119029e3f481bb0fd9026e04d80a70fd206cc46c40a7837206b43f3409b910e04dc3e740798ec61df40d681bb03721dec3c0894d0e79008e25682170046076a038ca4701c900260048071094a12ac3b786df0dc20da2038c25500e2223c03c8341095a070a04cc00710f501e603880090136095410b81ef095e125c24c8121013206c442b80790ec9026643480790ed901c6004809b04aa085c0dd86ff035602640bd807103fe008c3684071868212b443487a100c601c204cc1ab04aa085c04c86ef0242025c1bc81ff095a21a453280a683ff07fc25741ab84aa085c24b81ab024205ec04c41ff84aa129c1ef81db14dd07be04d821703fe1b840f741ff8dba073c0d886da83df00243b781db894e0da20d5c217092e129c09081aa83a7085c0ed84af03a61b3c0b886e283b7008c36641d384aa0f7c1b480688137095437d88a311ce1bf40ba81db119612b425383de801300240f784a904aa026a0e4c1cf03a5026e39c876f0372076c3be406f928e018600781fe8013085c0f784ab094a12a40308255013606b40dc81c9039a018c0378009128e1fe20e4c16902ea05e204dc21703de12ac25284a900c2095436f81c90fb622bc37081af02ee22dc441809b0b31018645188cf0df61bf44a3806103ff002403741f9837e1fa40ba87e083e706e43f6817b02ea1d1440481710fc907be2a881ef037606f43ed41ef900206fc45141e791fe28720edc91502f6228a0dac3971499035e0da81db08e605d40bb81e70362084449180d705de22a20f4c1531365079e483878d05de22620edc8c50362235a0dac8f9119605d40bb8785042222720d5c1ab11ee06d448941d7928e003c0b5410b8216231c0dc81ad039a253442b417983ae06e43ef81790fd5075e34d88b883a7026c19641cd8fc61f7c0bd87cc829306140a44027804e09920a4c1c911cd04ce0a48133080d07263f78473037206f444781cb11e5070e03a876f02f61e8a075c0ab05f603aa0e0c557064216020d4c46b0006132a0d1c33b08a505ce30d89f482df055410f8347140d055607d80b30b5a25aa067c1350ada160c19a820b0312120448884d10add013602680ce829f11bc4f24147860a14320a2c05703d503d612780f48213094407a40998132042446e81ad111904260dd81b11109041e3bd81b10f0102664728887036a2362012c3930a35004e202892680230c542ff4003800618b4012809908461722001c0250c5a026400980030b92004432d81070cbd004e0128013028a004c0848025014a18b424a809f0cb61e1c083869914f50426012862d0026051432d849b034600940528013013212543c3810902aa17ea0a2c5cb0f0e16e208fc33b117e164208ac63d02e617c2001c115013e000c31c411592f61712084c4590d3216e404f87f70ffe081c46140d78f161e6c1088778802f027c1028016804b05143168109004a0cac009817f0132053c06b8147022a17ca06bc14f065605fc24d811f01ad053e246897913b2045431f41458026009424a823713060ffc0b7840f001a049410e8a488213042400941158936047a06bca710bf9016e45181af1131009604c801301ae016c0848495057a009206bc49b092a045406b8109863e23ec32d40d7867612541ad856912ee26842af865e804b222415086bc8027035c0a28013029e1a240848025098e256a0a2c0130cee004c2ec8013028a191c2118098828b035c04c81a90ae2141c2d481448353004c2ec4155813e07c42b885010a3a05543ca414f829e126c0ec81a3092a08644d34155887a07020a7c0130c51035e24a821900261a5c06b411f92d204fa08ac3cf134604fa084c49b092a10d40d141078936125452b811f08b9035608a89ba817f0ce405f84fd136d026624a86608027004c3164039831a18c2009c4950482086400981d30072016c235849b093a0c941a780d5034624e404c89190476041c0a78109060a0e841bd40d5892a090410c803900b6029406a411f88d60c143ca811587161222084c46b020e053c1c5879481ab240448681af1009016e24d846b092a0f3c4d181d68027090400984951181004e009821f048200e42908108807300e424a82410432116408a89208027004c01c84950482086402d80d501af116449040d5843e004c24a843512b5016e24d821f08ee016c05b843d022a0c3424380d501ae06a208ac43f0cbd016e05b812103d1004e24a82410432126c0d1821f002618e201cc1150072125412082190bea088c08f84950bea088c02d890903de22cc320405b892a17d4111824109361274262823d02aa19c401283c90b9e1224100809f05ea016a0aac2031219053e24481d7060a041a08fc4c71231045624a8241043212540ff8614807309040e981db06a6042424e81cd04760cac05e80f90a8a11dc24a82410432126c01c81ed03d2047c49c8121001e) (q (ReplayFast.packedGroup 6 0x3fc19e856b028e25144768799054a094c030828d1232247c1f7802d04f2013c1168695073a1a4a027c5210c1500b6129830501fe105c52b846f087a03542448521075a0f5c02781e5005a052c4a34095892201c619d88bf0ed101062f780ab1422197a016c041013a050401685e4809f179c35486b300be182a020c0410b72177411880a0808300b42c88805121a167c2d380c3018a1c9c2a6860113d217fa016c6090d4e017c3584023850e006e000865a801b177c07f85b880171b1450886c2800729fc2fd400182120004005809700061914006821b00c60654476400f83a2084a006c645001a08ec24a83fb142e102419a865d057a297c0c685690ada197c27f8583019e038c20f8613013a0ecc1e1400d8c8a00341128662801b0cd40274003812e042400586550006283c00d865f00821982001c0710006043c19a8663044a008a001c6550212002c000809701660d4419a8003012a0d04186846f001e00b451a89e509320a144c381c903d6026c0068124809f013c32e40b9866a297a04bc0010c8a18e41108335011b0604478407180021912031c1830cb9002e0008645001617ba027c06314bd006e23b80b7069e0c3435583cd00360d544c68a050796104416e8435028901060b3813480170cd407284fd09fe02142b480f28007198c32f85490c890006084800b000202cc07d823901ee01ec1d580b9122e22c40018335009e01c4020404f81c21afa020c3350d7a0af41ad85690ae613fc2748a07013a0134310818b011a010402380d106161a92000c6550212002c19a8001127a041404b4001825a000c19a83cf087a0004090835906b60bdc02782bd01ae0d24351404f857a181431e867f12f61afa000c13f079e0d0424a8a29089225940278001000e0fe425a4001892a0d3c43380f50952000204bc071012e181a001c12d079e04fc08281270afe000a090c5670ad202144bb85910241000e09f846b000606a45138a3d04a2195c21282af1235049e2ba8a030006184c5138427024d002e084800b025b0cd4038865e8247043c19a8123025a25b404e81310d821b1415e8143140d04c64b6809d066a04c40b7869282630cd40af822f057a0d1c50386be825b181430585fb057a057a091c33512e21b0434a82bd0a122872005c123001617ba091c9710cc504863498a1d0c11045e3488a1d0c0d043e24984910d89042e2c58662812b0d0404a4109866a04242e440958272114404a410991022602083c5e713e21752082c237061a29440d440d7857a0abc35640a787ee0ff204dc30d005a28d40024099845218e2002c12508aa00141fa4097866a1b0c07284fd09fe02142b4898f124a04c416c82af0d4a1abc2b140958b0a120a03cc0bd046a11bc0f688df132a036c07b812d04b6251c28a406f841a01b6392806b82c614ca031c18d057101264ff8a0680530cfc1b3402585fe01240c9401f813e1722007c30d005a259c0db89e480030004187800f0dae25f452a400f8002007c007884a803f000441e400f82ea2062005c02902a9001e10b800701f6002c2fb800f042e0424003800b074e287428584ff003e04dc343401f8802003a003c00f00c608bc0358063042e003c003825504a2007c037849303ce08542fb852d01fe141409b867c803f01b40358217014a003c0ec80070d4209440fe802500f2030c340801f0e520774397401f803e05642f6848280f31fcc0ee87dc804b01b410b8251014a00940618806804b085c003802504a21cca036c06b042e1752035c0630a56003a031c109001e076410b868500b6029400386a103321fc40f885d080b7027c2f34025803e0544087400f801e002e0038217001600940e581d5036a01ac03140258016085c003802502460bbc035805b0e75018e3b9873b035e1dc2012c00b042e09440038255004a01b452a806301ad01b603587710c4e06c43bc4025826601b404a86270ef206f439d400b8016085c003802509520bbc02dc7a5037a1e4a012c169000e095410b80250396025431381bd0f0205dc3d0402582d2085c128800704aa00940da80d6804b05a431381af0f1205dc3bd400b82d2001c12a809700b60754012800b0c4e041c0bb878903621e8202dc00704aa085c02d817701321ff43fa8743036206d403c409989520bbc0cf4097842e001c0368747012b2934030895080f31fb43a2817705de2022037c8e102ee1e3a036c51b06ea0482035c16d02d60dcc08b405b8fd21f9c39e81b1036a1fb2007c2170cea085c084800704a2003c319863500b618bc034c33500e1016e1d380ff0b8629642f54023868e0392007c02303d207940e5800e804711bc241848903960ba446f400f88de16840f64009842e18b2003c2170c5a001c12a805b0012003c03580690dda221c01181f880d7003c00482550376223a007c00900b6129c25484ad042e003c0e7825511ca223437881ff03e5002602d84a9000e0954004817500d6232437281f3004629aa035c00902ea016c25384a9095a06fc0dd81d3014d016e10b800f000e095402d81c500d602540368079037a01bc434409590fa05dc44f4079839a05dc3eb406d812e12ea035c1750e4205ec0dd810b11a9016e007800704aa016c390817903762534434405b84aa026c03c400f800e0954128805b1156215c37a86f70f1a12b40ed4007842e) (ReplayFast.packedGroup 6 0xa7c32b80290c7202f411d847700e6254c18f832b139a1e4407c864b053a0b7c02282ad00fa0d7c39a402b8216172200dc20d14e626444df40198cba197c00c80030026008c183802b005a006c2f780fd053201ec3318639013207dc0be80d30a6e195c2738891125a195200dc0130032008c015802d060e17bc07e858d0c72006c330402d831a044431c402b8032008c009802b031a00b401d85ee805700ac013c18d0cc608ac05d80270cad00b6051866280570c1c017818d13aa087c01682490a1a00ac299402f805a1984474850d0ca900b62648656804f130412480ed081214cc03d8026805713fc015402789fe0a0c015402380d2196a00dc1f700d9006632e85c90cbe00640098023093e009a00cc5c90cbe004c10680190046004400d824d0e4a195429a856b09ee1a2c106813b05c2265a00dca0f0215004600180110bdd006632e865f005a004c00d8475003214ca016c5c90cbe004c106802d005e26042b9853b0e4900be2c586ba805b18e40168a0f004500b6009801b06720adc01686b70c0e088c075402d831a083429c88970c0500a6106806b137d009e23280ad041a0c041108475019214c429a851f0ac213dc0f181e103f60c5c3ce80cb005e066c1d783b1088a24c42c340238cc2197c009865d00de1722009c0030c89004628886448013198c01a86388007000c008800901f60b8a008c0110006002432a801302020d34162801d8bde005432b40138cb6002408986548023197400180110012195400983a7056e03ec00e802300f225b404e802701720afc4f340278d1e14ac4fa867d0b66160c0744023874e04b432d401d922e0e9c19c86bb110202e2009c0090caa000c00880230012000c009803d0381004e25c8655056e03ec009896d0162027400e80270d7215f4091402786720fb42aa80e68027195415b812d0d720fb40b980130d1e01441684023856e02cc19c80230f0e1b141f6855500a6039a011c023009602e2011c2b701f60ce435d86b9116205fc1f683370d6e036c06e85550b4a039c2c1809d009a108430f40118006008c0088605004e0e9c01640118bde008c0018011074e00a2008c0090caa008c474897100061ae4393840109fa0044349402d92e21ad2014c9710cb5008e01480090caa17bc331893d0c7200c450e401188961cb2006c38d0e09001e33180070cad000e001802301fe0024171400788161972001c0030b92002432a8007004627ec00680110bfe00b43004011801a001c0048655004627ec00880330e4e0202019c6550d661aa4016c2c5056601143cf80550e69004614f8656801b002432a80150bdd001e2e48023005a0034182896f000e0e7401980410712029400840418012195419c89db0e4e118427e89f7136e18b2019c02312de001c1c480a514fa1a12006c0410cc6008c19f80090cae0d84006804f0c95003649e8353000e13cc21e865d001a197c2c98638805b002432a8339055600b41ce8033092605743028389081602fc2fb402d8012195415582810672017c019802d000e0b8a02fc2ab05020d14249815d0c0a02d430340338c1600cc360402d867e0ce449e84b509e60fac21e82890a9e154c0428561022e24ac31c40038cc2000c247800912061952001c023005a000a027c0450ebe015438f402d8f0e198a001c5c90046002432a802d060a013c02f80030c121a4c055822d0152100404f86c5140a1a0a001c0610972298427e89890e4e000a030c11f14c210f427e808500c2182c50e869480c31e54011405f8cc2013c004805f0ca9013e3308023005a295c21e811e805b013c016806114c1017e4748114809f013c00489a8809f002432a80230052013c3628609053e0054358404f801201d43af82550012195401180750f060fcc00c81a10a160aac04489330c160a7c300402d8c12296436140298012195433088e90cb9008e2e4865b001219540258980802329f42fb400b81b2179a004c023067a23ec011800b0942002432e400b8046002407f802d002215ac165800b00521e6403f8a4280230cf42f086050156276c50884610d7a0c142b58147128a122435186ad054a0eb402f400b805a008c07f80110012001c027811900c229842f286090156002a030c4fd0e4e17ba027c605004f009c35f402d8022198a013c72709fa2982008c00900460cf43c388fb004e004432e856b067a23ec3c382cb053e020c014c91b0f6a022404388ed0e62063c02c40278ad60cf4395836506ce128417a82a50582178430286a30d7a1ab4055805f082a019423d82688023197412a82510ad60cf416589b905ce132c26783290936103c0538431051e009c148400980460044004872b04a21484027400980460cf447d802d004600440278a0b00c2002410b8029014a0a94160818500e229e42f185db0bba0ecc20580cd032101c602d87ca80c3008c008802d009e043c33087690b3e2624331865f1386064420488790cad013e003825104aa03fc087818500e223bc30482310d8900b6008802d0012085c07a80a5029100b604b80230ad602542f286c30d4e0c54349401180460cf447d886700460a1c00080ff030a00b4030804f0ad600341168638801b00342fd80110c0d013e0278663012f24f41d1848d00e21982027c18500c208c4027406191da094c48c404f81fe17ba016c023030a))) (q (ReplayFast.packedGroup 5 0x1ab200bc18d044e18e2009ca01076a143c33c815b0cf500363308001001a001c00985ef002e197406081d9031a0cec23f80af0036298200bc21f0456148433140138bde004c45a8661002e060c0d186c0802f157423f80ab0bcd004e2f7810d0cc2088c00985c8801b000400385ef04460c1400686930c7a23a447186550a1a1a32006c063044d002e006800b0bc9004e52d8a00801f0cbc081400d83ea2582003c001000e1dd415289e3067e0034507814b001e04644e6812b0caa0e3419c80e50a06139c04781870c25003e031862d001e089402085c8801f029423783050bce005c02d820107aa12243f486a902c20114385400d93c6003c18c800c801f1dd44f1800f07f6087c009801f00c6172404f82010486037c299401f8baa19d401c81f5015a090c299853509fe13dc43b89970caa0b1c33c400d8232195419c833f139a007c00682250926039427e85010a5213dc01181070bad008e01186750d16027c01d4023937a07d405689970cf1003608c833f139a27bc006401f8d2a179c35481f5015a04bc0724017854a1b042f386850c4a016c1008043002e031c19c84f90caa152c16082c70d660094354400f8eea003c3ba801f0c7a08940c68893023614cc20584ff0d1a21dc1608654803f08a424989f50b8216dc09e85e0801f1b0434a85e7031a08840fa80ad048614cc29a84ff09ee21dc4cb8655058e1aa2006c0750019001e000801f0482003c0038660801f00ac07e8037047e019a003c02b060a008c01780470812003c003402f8056198a011c02b01fa02cc1828663013218e40198a24803f198400083510482008c01880bd005e08640528805003e18b2017c12b08de04641828021090a0e3402c87310d8e071c01740318b92298427f8533135618e2011c001060a00fc01180490cc6011c204800f8cba024c0c6865511220a0c018800f01de065c2c74049800e198c023c48f0cba06341128090807f011c00080490caa15ac01f8638809323a431e806b1355011e2f080470bad00fe01f80ad03ea1a8c0a689aa808f0cec0c681648003196c08980008083124c04f820112fe091c17082d713c100fe0fa806c807b061c01a403b808a08044ab40358566011c047402f805e07aa007c493044a003a019c5af09fe0122018c2c108bd00be17983a9007d003e0078248805b09dc02b402b861a11ac1a780b303be149c2c0831b05e609dc1724029861a083c0ab815300ae1bac37381ad0db1008e11d8520803713f427f85070a5214cc2d48363048e09244d081890339004e22887948023197c008865f0b92004c00c802b004600a43308a0f13f618e400d864a8053) (q (ReplayFast.packedGroup 4 0xcd444080048003002400083390ca900060008223011900060008011000e000400885ef060e02cc07e85810ebe0c84078807714410026000800700020042002c1350009000623c8000800f0c1c4dc8018800b197c000c007000200140058119060a002408e814f004210f4006800f12b2046432a8877002a140c27380130eea0b1430e803d0d3d004e311803d0d4d003e004811900420c1408e8655067217a42ff8187006a2974272400d823200240108305023a195443b850309ce003414f801c801b189401e86a88013046432a800d097200242f7400d823219542f7805d002a1a5414f868c8017046418282410252003c005846f023a0084242843d0bde08ac00b400b801e0904094800d001610f44ac8660801712e40058660801f198c00d85ef04820c14081831f001e046432a829f0446289c204840d081e269401080130b91006e3ca8662802f25642f286230d4e02ac5008209126d002e43f800b0bae28c41048616801b17ec2dc829b0c1100160008007001a005c32e83050296006c2f7818d004e053c224844f0d560d2c05b814b08de0cfc3ba8305145212544b281a512ce0f841ed84b5039207ac01682d5000a00a4316401b8482003c2f785c904460ed431640178002003400385ef002e18f43ba82a5060a017432a850d0116) (ReplayFast.packedGroup 0 0x30c8a0014000865a800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14449 : (runProg 6 (evenMask 217) (s14449,get4 s14449 0) p14449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h42 h64 h72 h78 h86 h87 h92 h93 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4397 u23 23) u42 42) u87 87) u106 106)
  have u81 := (R (R (R (R Z4398 u23 23) u42 42) u87 87) u106 106)
  have u33 := (R (R (R (R Z4399 u23 23) u42 42) u87 87) u106 106)
  have u97 := (R (R (R (R Z4400 u23 23) u42 42) u87 87) u106 106)
  have u14 := (R (R (R (R (R Z5109 u23 23) u42 42) u78 78) u87 87) u106 106)
  have u22 := (R (R (R (R (R Z5425 u23 23) u42 42) u86 86) u87 87) u106 106)
  have u6 := (R u22 (R u14 (R u8 Z261 8) 14) 22)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s14449 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1425,Z2777,(R (R Z5292 u42 42) u106 106)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z7421,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u45 Z1892 45),(R Z3077 u64 64),(R (R Z5640 u42 42) u106 106)⟩,⟨⟨Z822,(R (R (R Z7704 u30 30) u64 64) u128 128),Z822,Z822⟩,(R u43 Z2252 43),Z3454,(R (R Z6715 u6 6) u16 16)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R u49 Z2525 49),Z3826,(R Z6980 u6 6)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7308 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u29 Z1573 29),(R Z2866 u64 64),(R (R Z5405 u42 42) u106 106)⟩,⟨⟨(R Z483 u42 42),(R Z7451 u92 92),(R Z483 u42 42),(R Z483 u42 42)⟩,Z2044,(R (R Z3181 u30 30) u64 64),Z5798⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u109 Z2317 109),Z3574,Z6779⟩,⟨(R (R Z1301 u81 81) u93 93),(R u113 Z2604 113),Z3874,(R Z7032 u6 6)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7331 u16 16) u64 64) u128 128),Z141,Z141⟩,Z1625,Z2968,(R (R Z5530 u23 23) u87 87)⟩,⟨⟨Z565,Z7580,Z565,Z565⟩,Z2077,(R Z3236 u64 64),(R (R Z5859 u42 42) u106 106)⟩,⟨Z1002,(R u109 Z2363 109),Z3633,(R (R Z6907 u6 6) u92 92)⟩,⟨(R Z1330 u30 30),Z2653,(R (R Z4946 u42 42) u106 106),(R (R Z7178 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7363 u16 16) u30 30),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1755 u33 33) u42 42),Z2999,(R (R (R (R Z5575 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R (R u14 (R (R Z693 u6 6) u13 13) 14) u16 16),(R Z7644 u92 92),(R (R u14 (R (R Z693 u6 6) u13 13) 14) u16 16),(R (R u14 (R (R Z693 u6 6) u13 13) 14) u16 16)⟩,(R u43 Z2224 43),Z3359,(R (R Z6348 u64 64) u128 128)⟩,⟨Z1034,(R Z2482 u128 128),Z3733,(R Z6933 u6 6)⟩,⟨Z1383,(R u113 Z2719 113),(R (R Z5043 u42 42) u106 106),(R Z7217 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7288,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1430,Z2787,(R (R Z5301 u42 42) u106 106)⟩,⟨⟨(R u8 Z363 8),(R Z7425 u30 30),(R u8 Z363 8),(R u8 Z363 8)⟩,(R Z1967 u6 6),(R (R Z3103 u92 92) u128 128),(R (R Z5666 u42 42) u106 106)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z7733 u30 30) u92 92),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,(R u107 Z2276 107),Z3460,(R Z6748 u16 16)⟩,⟨Z1219,(R u113 Z2549 113),Z3843,(R Z6988 u6 6)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7314 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1579,Z2876,(R (R Z5511 u23 23) u87 87)⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z7466,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,Z2052,Z3202,(R (R Z5806 u42 42) u106 106)⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 Z2325 109),Z3589,Z6798⟩,⟨(R (R Z1306 u81 81) u93 93),(R u113 Z2616 113),Z3879,(R Z7053 u16 16)⟩⟩,⟨⟨⟨Z161,(R Z7338 u16 16),Z161,Z161⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2973,(R (R Z5551 u23 23) u87 87)⟩,⟨⟨(R Z588 u16 16),(R Z7595 u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2087,(R Z3258 u128 128),(R Z6036 u6 6)⟩,⟨Z1007,(R u45 (R u43 Z2395 43) 45),Z3654,(R (R Z6917 u6 6) u16 16)⟩,⟨Z1341,Z2663,(R (R (R (R Z4973 u23 23) u42 42) u87 87) u106 106),(R Z7186 u16 16)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u43 Z1789 43),(R u107 Z3028 107),(R (R Z5579 u23 23) u87 87)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z7656 u30 30),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u107 Z2230 107),Z3399,Z6452⟩,⟨Z1042,(R Z2486 u128 128),Z3759,(R (R Z6937 u6 6) u30 30)⟩,⟨(R Z1409 u92 92),Z2731,(R (R Z5202 u42 42) u106 106),(R Z7228 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z7295 u16 16),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u29 Z1477 29),Z2821,(R (R Z5331 u23 23) u87 87)⟩,⟨⟨Z406,(R Z7434 u92 92),Z406,Z406⟩,Z1993,(R u45 (R u29 Z3115 29) 45),(R (R Z5695 u42 42) u106 106)⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,(R u45 Z2300 45),Z3465,(R Z6766 u16 16)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R u113 Z2553 113),Z3860,(R (R Z6997 u6 6) u92 92)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7320 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1588 29),(R Z2892 u128 128),(R (R Z5517 u23 23) u87 87)⟩,⟨⟨(R u43 Z531 43),(R (R Z7488 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u8 Z2059 8),(R Z3206 u128 128),(R (R Z5841 u42 42) u106 106)⟩,⟨Z993,(R u45 Z2331 45),Z3614,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨Z1311,Z2639,Z3883,(R (R Z7058 u16 16) u92 92)⟩⟩,⟨⟨⟨Z182,(R (R Z7344 u16 16) u30 30),Z182,Z182⟩,Z1654,Z2985,(R (R Z5557 u23 23) u87 87)⟩,⟨⟨Z613,(R (R (R Z7604 u30 30) u64 64) u128 128),Z613,Z613⟩,(R Z2101 u72 72),Z3263,(R Z6094 u6 6)⟩,⟨Z1018,(R u109 (R u107 Z2421 107) 109),Z3672,(R (R Z6921 u6 6) u16 16)⟩,⟨Z1351,Z2671,(R (R Z4978 u23 23) u87 87),Z7191⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R Z7390 u16 16),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1853,(R u107 Z3037 107),(R (R Z5584 u23 23) u87 87)⟩,⟨⟨Z772,Z7683,Z772,Z772⟩,(R u107 Z2240 107),Z3418,Z6488⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R u113 Z2506 113),Z3763,(R Z6960 u6 6)⟩,⟨Z1416,(R u22 Z2750 22),(R (R Z5231 u23 23) u87 87),(R Z7238 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7303 u16 16),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1568 u78 78) u93 93),Z2844,Z5360⟩,⟨⟨(R u65 Z446 65),(R (R Z7443 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2021,(R u109 Z3139 109),(R (R Z5777 u42 42) u106 106)⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,(R u109 Z2313 109),Z3506,(R (R Z6770 u16 16) u30 30)⟩,⟨(R u29 Z1255 29),(R u113 Z2558 113),Z3864,(R (R (R (R Z7008 u6 6) u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7325 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1608,(R u113 Z2937 113),(R (R (R (R Z5526 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R u107 Z551 107),(R Z7568 u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u8 Z2067 8),Z3211,(R (R Z5855 u42 42) u106 106)⟩,⟨Z998,(R u45 (R u14 Z2338 14) 45),Z3618,(R Z6902 u6 6)⟩,⟨Z1321,Z2649,(R (R Z4931 u42 42) u106 106),(R Z7174 u16 16)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z192 u72 72),(R Z192 u72 72)⟩,(R (R Z1674 u92 92) u128 128),(R Z2995 u106 106),(R (R Z5569 u23 23) u87 87)⟩,⟨⟨(R Z617 u92 92),(R Z7633 u92 92),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u43 Z2214 43),Z3326,Z6302⟩,⟨Z1025,(R (R Z2458 u16 16) u64 64),Z3680,(R (R Z6927 u6 6) u16 16)⟩,⟨Z1360,(R u49 Z2688 49),(R (R Z5015 u42 42) u106 106),Z7200⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z7406,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z1880,Z3052,(R (R Z5619 u42 42) u106 106)⟩,⟨⟨Z776,(R Z7695 u92 92),Z776,Z776⟩,(R u43 Z2248 43),Z3436,(R Z6556 u92 92)⟩,⟨(R u22 Z1102 22),(R u113 Z2515 113),Z3794,(R Z6969 u6 6)⟩,⟨Z1421,Z2768,Z5244,(R (R Z7247 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z7263 u30 30),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1426,(R Z2783 u86 86),(R (R Z5298 u42 42) u106 106)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z7422 u64 64) u128 128),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R u109 Z1918 109),(R (R Z3100 u92 92) u128 128),(R (R Z5641 u42 42) u106 106)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z7708,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u107 Z2273 107),Z3455,(R Z6719 u6 6)⟩,⟨(R u22 Z1216 22),(R u49 Z2527 49),Z3829,(R (R (R Z6981 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7309 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1575 29),Z2869,(R (R Z5406 u42 42) u106 106)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z506 u78 78),(R Z506 u78 78)⟩,Z2046,(R (R Z3182 u30 30) u64 64),(R (R Z5803 u42 42) u106 106)⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z7813,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u109 Z2320 109),Z3575,Z6781⟩,⟨(R (R Z1302 u81 81) u93 93),(R u113 Z2605 113),Z3875,(R (R (R Z7033 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z7332 u16 16),(R u8 Z158 8),(R u8 Z158 8)⟩,(R (R Z1646 u16 16) u30 30),(R Z2970 u42 42),(R (R Z5531 u23 23) u87 87)⟩,⟨⟨Z579,Z7584,Z579,Z579⟩,Z2080,Z3237,(R (R Z5860 u42 42) u106 106)⟩,⟨Z1004,(R u45 (R u43 Z2383 43) 45),Z3637,(R Z6913 u6 6)⟩,⟨Z1338,Z2654,(R (R Z4966 u23 23) u87 87),(R (R Z7179 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7364 u16 16) u30 30),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1756 u33 33) u42 42),(R u43 Z3005 43),(R (R (R (R Z5576 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z7648 u92 92),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,(R u43 Z2225 43),Z3392,(R Z6412 u92 92)⟩,⟨(R Z1037 u92 92),Z2483,Z3735,(R Z6934 u6 6)⟩,⟨Z1385,(R u113 Z2720 113),(R (R Z5044 u42 42) u106 106),Z7223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7292 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1431,Z2795,(R (R Z5302 u42 42) u106 106)⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z7429,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,Z1982,(R (R Z3104 u92 92) u128 128),(R (R Z5674 u42 42) u106 106)⟩,⟨⟨Z883,(R (R Z7739 u30 30) u92 92),Z883,Z883⟩,(R u107 Z2277 107),Z3462,(R Z6754 u92 92)⟩,⟨(R u8 Z1220 8),(R u113 Z2550 113),Z3847,(R Z6990 u6 6)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7315 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1582,Z2882,(R (R Z5512 u23 23) u87 87)⟩,⟨⟨(R u43 Z519 43),(R (R Z7467 u64 64) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u8 Z2053 8),Z3203,Z5819⟩,⟨Z989,(R u109 Z2327 109),Z3591,Z6801⟩,⟨Z1307,(R u113 Z2617 113),Z3880,(R Z7054 u16 16)⟩⟩,⟨⟨⟨Z165,(R Z7339 u16 16),Z165,Z165⟩,(R (R Z1650 u16 16) u64 64),Z2976,(R (R (R (R Z5553 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2089,(R Z3260 u128 128),(R Z6044 u6 6)⟩,⟨Z1008,(R u109 (R u107 Z2409 107) 109),Z3656,(R (R Z6918 u6 6) u16 16)⟩,⟨Z1342,Z2665,(R (R Z4974 u23 23) u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u107 Z1815 107),(R u107 Z3031 107),(R (R Z5580 u23 23) u87 87)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z7658 u30 30),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u107 Z2233 107),Z3412,(R Z6454 u92 92)⟩,⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R u49 Z2490 49),Z3760,(R Z6942 u6 6)⟩,⟨(R Z1410 u92 92),Z2734,(R (R Z5222 u23 23) u87 87),Z7234⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7296 u16 16),Z35,Z35⟩,(R (R u29 (R Z1489 u13 13) 29) u30 30),Z2827,(R (R (R (R Z5334 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R u1 Z414 1),Z7436,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2017,(R u45 (R u29 Z3121 29) 45),(R (R Z5696 u42 42) u106 106)⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z7764 u92 92),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,(R u45 Z2306 45),Z3467,(R Z6767 u16 16)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R u113 Z2555 113),Z3861,(R (R (R (R Z7000 u6 6) u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7321 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1591,(R u49 Z2902 49),(R (R Z5518 u23 23) u87 87)⟩,⟨⟨(R u107 Z545 107),Z7490,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u8 Z2062 8),(R Z3207 u128 128),(R (R Z5842 u42 42) u106 106)⟩,⟨Z994,(R u45 Z2332 45),Z3615,(R (R Z6862 u64 64) u128 128)⟩,⟨Z1315,Z2645,Z3884,(R Z7066 u16 16)⟩⟩,⟨⟨⟨Z187,(R Z7347 u16 16),Z187,Z187⟩,Z1659,Z2987,(R (R Z5558 u23 23) u87 87)⟩,⟨⟨(R Z614 u92 92),(R (R Z7611 u64 64) u128 128),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u109 (R u107 Z2140 107) 109),Z3317,(R Z6234 u16 16)⟩,⟨Z1019,Z2435,Z3674,(R (R (R Z6922 u6 6) u16 16) u92 92)⟩,⟨Z1352,Z2672,Z4982,(R Z7192 u92 92)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z1856,(R u107 Z3041 107),(R (R Z5586 u23 23) u87 87)⟩,⟨⟨Z773,(R (R Z7687 u64 64) u128 128),Z773,Z773⟩,(R u107 Z2241 107),Z3432,Z6520⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R u113 Z2507 113),Z3764,(R (R Z6961 u6 6) u92 92)⟩,⟨Z1417,(R u22 Z2754 22),(R (R Z5232 u23 23) u87 87),Z7240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7305 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1569 u78 78) u86 86) u93 93),Z2852,(R (R Z5384 u42 42) u106 106)⟩,⟨⟨(R u65 Z449 65),(R (R Z7444 u30 30) u92 92),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2029,(R u109 Z3143 109),Z5789⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u109 Z2314 109),Z3553,(R Z6774 u16 16)⟩,⟨(R u29 Z1267 29),(R u49 Z2579 49),Z3866,(R Z7014 u6 6)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7327 u16 16),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1617,Z2942,(R (R Z5527 u23 23) u87 87)⟩,⟨⟨(R u107 Z556 107),(R Z7569 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u8 Z2068 8),(R Z3232 u64 64),(R (R Z5856 u42 42) u106 106)⟩,⟨Z999,(R u45 (R u14 Z2339 14) 45),Z3619,(R Z6904 u6 6)⟩,⟨Z1322,Z2650,Z4934,(R Z7175 u16 16)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z7356 u16 16) u92 92),(R Z193 u72 72),(R Z193 u72 72)⟩,(R (R Z1676 u92 92) u128 128),(R Z2996 u106 106),(R (R (R (R Z5572 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R u109 Z657 109),Z7639,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z2216 43),Z3351,Z6306⟩,⟨Z1027,(R (R Z2459 u16 16) u64 64),Z3684,(R (R Z6928 u6 6) u16 16)⟩,⟨Z1361,(R u113 Z2708 113),(R (R Z5023 u42 42) u106 106),(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨⟨Z300,Z7412,Z300,Z300⟩,Z1884,Z3061,(R (R Z5632 u42 42) u106 106)⟩,⟨⟨Z809,(R (R (R Z7696 u64 64) u92 92) u128 128),Z809,Z809⟩,(R u43 Z2249 43),Z3437,(R (R (R Z6566 u64 64) u92 92) u128 128)⟩,⟨(R u22 Z1108 22),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3799,(R Z6971 u6 6)⟩,⟨Z1422,Z2771,(R (R Z5252 u42 42) u106 106),(R (R Z7248 u30 30) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1427,(R Z2784 u86 86),(R (R Z5299 u42 42) u106 106)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z7423,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R u109 Z1924 109),(R (R Z3101 u92 92) u128 128),(R (R Z5642 u42 42) u106 106)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z7728,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R u107 Z2274 107),Z3456,(R (R (R Z6730 u6 6) u64 64) u128 128)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R u49 Z2528 49),Z3830,(R (R Z6982 u6 6) u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7310 u16 16) u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1576 29),Z2872,(R (R Z5407 u42 42) u106 106)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z7457 u30 30),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,Z2049,Z3191,(R (R Z5804 u42 42) u106 106)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7814 u64 64) u128 128),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u109 Z2323 109),Z3579,Z6788⟩,⟨(R Z1304 u81 81),(R u113 Z2613 113),Z3877,(R (R (R Z7036 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z7333 u16 16) u92 92),(R u8 Z159 8),(R u8 Z159 8)⟩,(R (R Z1647 u30 30) u64 64),(R Z2971 u42 42),(R (R (R (R Z5545 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨Z581,(R (R Z7587 u64 64) u128 128),Z581,Z581⟩,Z2083,Z3250,(R (R Z5862 u42 42) u106 106)⟩,⟨Z1005,(R u45 (R u43 Z2393 43) 45),Z3639,(R Z6915 u6 6)⟩,⟨Z1339,Z2659,(R (R Z4967 u23 23) u87 87),(R Z7182 u16 16)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7365 u16 16) u30 30),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1781 u97 97) u106 106),(R u43 Z3009 43),(R (R Z5577 u23 23) u87 87)⟩,⟨⟨(R (R (R u14 (R (R Z695 u6 6) u13 13) 14) u16 16) u30 30),(R Z7650 u92 92),(R (R (R u14 (R (R Z695 u6 6) u13 13) 14) u16 16) u30 30),(R (R (R u14 (R (R Z695 u6 6) u13 13) 14) u16 16) u30 30)⟩,(R u107 Z2228 107),Z3393,Z6444⟩,⟨(R Z1040 u92 92),(R Z2484 u128 128),Z3756,(R Z6935 u6 6)⟩,⟨(R Z1407 u92 92),(R u113 Z2725 113),(R (R Z5045 u42 42) u106 106),Z7225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7293 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1432,Z2815,(R (R Z5327 u23 23) u87 87)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z7432,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1985,Z3105,(R (R Z5687 u42 42) u106 106)⟩,⟨⟨Z924,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z924,Z924⟩,(R u107 Z2278 107),Z3463,(R Z6764 u16 16)⟩,⟨(R u8 Z1221 8),(R u113 Z2551 113),Z3848,(R (R (R Z6991 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7318 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1584 29),Z2885,(R (R (R (R Z5515 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R u43 Z522 43),Z7484,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u8 Z2056 8),Z3204,(R (R Z5839 u42 42) u106 106)⟩,⟨Z990,(R u109 Z2328 109),Z3595,Z6824⟩,⟨Z1309,Z2628,Z3881,(R Z7055 u16 16)⟩⟩,⟨⟨⟨Z175,(R Z7341 u16 16),Z175,Z175⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2979,(R (R Z5555 u23 23) u87 87)⟩,⟨⟨(R Z591 u16 16),(R Z7601 u30 30),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2092,(R Z3261 u128 128),(R (R Z6062 u6 6) u92 92)⟩,⟨Z1009,(R u109 (R u107 Z2419 107) 109),Z3658,(R (R Z6919 u6 6) u16 16)⟩,⟨Z1343,Z2668,(R (R Z4975 u23 23) u87 87),Z7189⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7383 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1833 u97 97),(R u107 Z3033 107),(R (R Z5581 u23 23) u87 87)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u107 Z2238 107),Z3413,(R Z6456 u92 92)⟩,⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R u49 Z2496 49),Z3761,(R Z6944 u6 6)⟩,⟨(R Z1411 u92 92),Z2748,(R (R Z5223 u23 23) u87 87),Z7236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7297 u16 16) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u29 (R Z1490 u13 13) 29) u30 30),Z2830,(R (R Z5338 u23 23) u87 87)⟩,⟨⟨(R u65 Z437 65),Z7440,(R u65 Z437 65),(R u65 Z437 65)⟩,Z2018,(R u109 Z3134 109),(R (R Z5697 u42 42) u106 106)⟩,⟨⟨(R Z933 u81 81),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u45 Z2309 45),Z3498,(R Z6768 u16 16)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R u113 Z2556 113),Z3862,(R (R Z7003 u6 6) u30 30)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7322 u16 16) u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1604,(R u113 Z2928 113),(R (R Z5520 u23 23) u87 87)⟩,⟨⟨(R u107 Z547 107),Z7507,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u8 Z2064 8),(R Z3208 u128 128),(R (R Z5853 u42 42) u106 106)⟩,⟨Z995,(R u45 (R u14 Z2333 14) 45),Z3616,(R (R Z6873 u64 64) u128 128)⟩,⟨Z1316,Z2646,Z3885,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z7348 u16 16),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1665,Z2990,(R (R (R (R Z5560 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R Z615 u92 92),Z7628,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u109 (R u107 Z2141 107) 109),Z3318,(R Z6236 u16 16)⟩,⟨Z1021,(R Z2456 u64 64),Z3675,(R (R (R Z6923 u6 6) u16 16) u30 30)⟩,⟨Z1353,Z2674,(R (R Z4985 u42 42) u106 106),(R Z7193 u30 30)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,Z1862,(R u107 Z3042 107),(R (R Z5592 u42 42) u106 106)⟩,⟨⟨Z774,(R (R Z7688 u30 30) u92 92),Z774,Z774⟩,Z2242,Z3433,(R (R Z6530 u64 64) u128 128)⟩,⟨(R u22 Z1096 22),(R u113 Z2508 113),Z3767,(R (R Z6962 u6 6) u30 30)⟩,⟨Z1419,Z2762,(R (R Z5233 u23 23) u87 87),Z7244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1570 u78 78) u86 86) u93 93),Z2853,(R (R Z5397 u42 42) u106 106)⟩,⟨⟨Z459,(R Z7445 u92 92),Z459,Z459⟩,Z2041,(R u109 Z3145 109),Z5792⟩,⟨⟨(R Z960 u17 17),(R Z7792 u30 30),(R Z960 u17 17),(R Z960 u17 17)⟩,(R u109 Z2315 109),Z3566,(R Z6777 u16 16)⟩,⟨(R Z1278 u17 17),(R u113 Z2602 113),Z3868,(R (R (R Z7015 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7328 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1619 u87 87) u93 93),Z2946,(R (R Z5528 u23 23) u87 87)⟩,⟨⟨(R u107 Z557 107),Z7576,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u8 Z2069 8),(R Z3234 u64 64),(R (R Z5857 u42 42) u106 106)⟩,⟨Z1000,(R u109 Z2357 109),Z3620,(R Z6905 u6 6)⟩,⟨Z1323,Z2651,Z4939,(R Z7176 u16 16)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7357 u16 16) u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1677 u92 92) u128 128),(R Z2997 u106 106),(R (R (R (R Z5573 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R u109 Z659 109),Z7641,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u43 Z2222 43),Z3352,Z6342⟩,⟨Z1028,(R (R Z2460 u16 16) u64 64),Z3688,(R (R Z6930 u6 6) u16 16)⟩,⟨Z1362,(R u113 Z2712 113),(R (R Z5036 u42 42) u106 106),Z7207⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z7413 u92 92),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1887,Z3067,(R (R Z5638 u42 42) u106 106)⟩,⟨⟨Z810,(R Z7697 u30 30),Z810,Z810⟩,(R u43 Z2250 43),Z3451,(R (R (R Z6568 u64 64) u92 92) u128 128)⟩,⟨Z1201,(R u49 Z2523 49),Z3800,(R (R Z6972 u6 6) u92 92)⟩,⟨Z1423,Z2772,Z5255,(R Z7253 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7271 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1429,(R Z2786 u86 86),(R (R Z5300 u42 42) u106 106)⟩,⟨⟨(R u8 Z360 8),(R Z7424 u92 92),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1943,(R Z3102 u92 92),Z5646⟩,⟨⟨(R Z826 u78 78),(R (R Z7729 u64 64) u128 128),(R Z826 u78 78),(R Z826 u78 78)⟩,(R u107 Z2275 107),Z3458,(R Z6732 u16 16)⟩,⟨(R u8 Z1218 8),(R u49 Z2530 49),Z3842,(R Z6984 u6 6)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7311 u16 16) u30 30),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1578,Z2873,(R (R Z5509 u23 23) u87 87)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z7459 u30 30),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z2050,Z3193,(R (R Z5805 u42 42) u106 106)⟩,⟨⟨(R Z986 u81 81),(R (R Z7839 u64 64) u128 128),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u109 Z2324 109),Z3581,Z6794⟩,⟨(R (R Z1305 u81 81) u93 93),(R u113 Z2614 113),Z3878,(R Z7037 u16 16)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z7334 u16 16) u30 30),(R u8 Z160 8),(R u8 Z160 8)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z2972 u42 42),(R (R Z5546 u23 23) u87 87)⟩,⟨⟨(R Z586 u16 16),(R Z7593 u92 92),(R Z586 u16 16),(R Z586 u16 16)⟩,Z2086,Z3252,(R (R Z6026 u64 64) u128 128)⟩,⟨Z1006,(R u45 (R u43 Z2394 43) 45),Z3641,(R (R (R Z6916 u6 6) u64 64) u128 128)⟩,⟨Z1340,Z2662,(R (R Z4970 u23 23) u87 87),(R Z7183 u16 16)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1782 u97 97) u106 106),(R u43 Z3018 43),(R (R Z5578 u23 23) u87 87)⟩,⟨⟨(R (R u14 (R (R Z696 u6 6) u13 13) 14) u30 30),(R (R (R Z7651 u64 64) u92 92) u128 128),(R (R u14 (R (R Z696 u6 6) u13 13) 14) u30 30),(R (R u14 (R (R Z696 u6 6) u13 13) 14) u30 30)⟩,(R u107 Z2229 107),Z3395,Z6450⟩,⟨(R Z1041 u92 92),(R Z2485 u128 128),Z3758,(R (R Z6936 u6 6) u92 92)⟩,⟨(R Z1408 u92 92),(R u113 Z2726 113),(R (R Z5046 u42 42) u106 106),Z7227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7294 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1437,Z2818,(R (R Z5328 u23 23) u87 87)⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z7433 u64 64) u128 128),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,Z1990,(R u45 Z3108 45),(R (R Z5693 u42 42) u106 106)⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z7744 u92 92),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,(R u45 Z2299 45),Z3464,(R Z6765 u16 16)⟩,⟨Z1245,(R u113 Z2552 113),Z3859,(R (R Z6993 u6 6) u92 92)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1585 29),(R Z2891 u128 128),(R (R Z5516 u23 23) u87 87)⟩,⟨⟨(R u43 Z525 43),(R (R Z7485 u64 64) u128 128),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u8 Z2058 8),(R Z3205 u128 128),(R (R Z5840 u42 42) u106 106)⟩,⟨Z992,Z2329,Z3613,Z6831⟩,⟨Z1310,Z2633,Z3882,(R Z7056 u16 16)⟩⟩,⟨⟨⟨Z181,(R (R (R Z7342 u16 16) u64 64) u128 128),Z181,Z181⟩,Z1653,Z2983,(R (R Z5556 u23 23) u87 87)⟩,⟨⟨(R Z612 u92 92),(R Z7603 u30 30),(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z2099 u72 72),(R Z3262 u128 128),(R (R Z6064 u6 6) u92 92)⟩,⟨Z1016,(R u109 (R u107 Z2420 107) 109),Z3671,(R (R Z6920 u6 6) u16 16)⟩,⟨Z1350,Z2669,(R (R Z4977 u23 23) u87 87),Z7190⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z7386 u16 16),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z1837,(R u107 Z3035 107),(R (R Z5583 u23 23) u87 87)⟩,⟨⟨Z758,(R (R Z7666 u64 64) u128 128),Z758,Z758⟩,(R u107 Z2239 107),Z3417,Z6486⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3762,(R (R (R Z6945 u6 6) u64 64) u128 128)⟩,⟨Z1414,(R u22 Z2749 22),(R (R (R (R Z5229 u23 23) u42 42) u87 87) u106 106),(R (R Z7237 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7302 u16 16),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1558,Z2840,(R (R Z5357 u42 42) u106 106)⟩,⟨⟨(R u65 Z440 65),Z7442,(R u65 Z440 65),(R u65 Z440 65)⟩,Z2020,(R u109 Z3137 109),(R (R Z5776 u42 42) u106 106)⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,(R u45 (R Z2312 u13 13) 45),Z3500,(R (R Z6769 u16 16) u92 92)⟩,⟨Z1254,(R u113 Z2557 113),Z3863,(R (R Z7005 u6 6) u30 30)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7323 u16 16) u30 30),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1605,(R u113 Z2934 113),(R (R Z5523 u23 23) u87 87)⟩,⟨⟨(R u107 Z548 107),Z7567,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u8 Z2065 8),(R Z3210 u128 128),(R (R Z5854 u42 42) u106 106)⟩,⟨Z996,(R u45 Z2337 45),Z3617,(R (R Z6901 u6 6) u16 16)⟩,⟨Z1317,Z2647,Z3886,(R Z7173 u16 16)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,(R (R Z1673 u92 92) u128 128),Z2994,(R (R (R (R Z5566 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R Z616 u92 92),(R (R Z7632 u64 64) u128 128),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u43 Z2213 43),Z3324,(R Z6278 u16 16)⟩,⟨Z1022,(R Z2457 u16 16),Z3677,(R (R Z6925 u6 6) u16 16)⟩,⟨(R Z1355 u92 92),Z2677,(R (R Z4996 u42 42) u106 106),Z7198⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z7399,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1869,(R u107 Z3044 107),(R (R Z5611 u42 42) u106 106)⟩,⟨⟨Z775,(R Z7693 u92 92),Z775,Z775⟩,(R u43 Z2247 43),Z3434,(R (R Z6532 u64 64) u128 128)⟩,⟨(R u22 Z1099 22),(R u113 Z2512 113),Z3793,(R Z6967 u6 6)⟩,⟨Z1420,Z2763,(R (R Z5241 u42 42) u106 106),Z7246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7307 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1572,(R Z2865 u64 64),(R (R Z5403 u42 42) u106 106)⟩,⟨⟨(R u14 Z471 14),(R Z7449 u92 92),(R u14 Z471 14),(R u14 Z471 14)⟩,Z2043,Z3158,(R (R Z5796 u42 42) u106 106)⟩,⟨⟨Z971,(R (R (R Z7793 u30 30) u64 64) u128 128),Z971,Z971⟩,(R u109 Z2316 109),Z3572,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨Z1284,(R u113 Z2603 113),Z3873,(R (R (R Z7026 u6 6) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7330 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1620 u87 87) u93 93),Z2959,(R (R Z5529 u23 23) u87 87)⟩,⟨⟨(R u107 Z558 107),(R Z7578 u92 92),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2076,(R Z3235 u64 64),(R (R Z5858 u42 42) u106 106)⟩,⟨Z1001,(R u109 Z2358 109),Z3632,(R Z6906 u6 6)⟩,⟨Z1327,Z2652,Z4943,(R Z7177 u16 16)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1754 u33 33),(R Z2998 u106 106),(R (R (R (R Z5574 u23 23) u42 42) u87 87) u106 106)⟩,⟨⟨(R (R (R u14 (R (R Z692 u6 6) u13 13) 14) u16 16) u30 30),(R (R Z7642 u64 64) u128 128),(R (R (R u14 (R (R Z692 u6 6) u13 13) 14) u16 16) u30 30),(R (R (R u14 (R (R Z692 u6 6) u13 13) 14) u16 16) u30 30)⟩,(R u43 Z2223 43),Z3357,(R (R Z6346 u64 64) u128 128)⟩,⟨Z1031,Z2479,Z3719,(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128)⟩,⟨Z1365,(R u113 Z2714 113),(R (R Z5042 u42 42) u106 106),Z7215⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u87 87),(R Z7414 u30 30),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1888,(R Z3075 u64 64),(R (R Z5639 u42 42) u106 106)⟩,⟨⟨Z813,(R Z7699 u30 30),Z813,Z813⟩,(R u43 Z2251 43),Z3452,(R (R Z6712 u64 64) u128 128)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R u49 Z2524 49),Z3823,(R (R Z6973 u6 6) u30 30)⟩,⟨Z1424,Z2774,(R (R Z5279 u42 42) u106 106),(R Z7255 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14449 ok14449)
