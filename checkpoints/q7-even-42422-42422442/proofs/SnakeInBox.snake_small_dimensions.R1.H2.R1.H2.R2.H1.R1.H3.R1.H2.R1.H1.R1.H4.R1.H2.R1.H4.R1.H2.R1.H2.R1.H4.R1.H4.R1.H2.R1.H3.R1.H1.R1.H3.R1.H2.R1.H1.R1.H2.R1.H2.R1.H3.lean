import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s10601 : Store4 := (node (node (node (node (node (lf 1138821) (lf 1777753) (lf 12080070708) (lf 1138821)) (node (lf 2080579607) (lf 1908841) (lf 9395920908) (lf 2080579607)) (node (lf 1466419) (lf 1720444884832075870) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 3539327) (lf 100344827939107644646129676) (lf 100344827939107644646129676))) (node (node (lf 13221666949) (lf 1007643) (lf 13690830906) (lf 13221666949)) (node (lf 3959676955) (lf 1080994218402152652) (lf 114358739402766) (lf 3959676955)) (node (lf 35737953542185) (lf 3522845) (lf 35737953542185) (lf 35737953542185)) (node (lf 8781650092566125297806) (lf 16913031292) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 13624500363) (lf 15101305045) (lf 1135020364117164096) (lf 13624500363)) (node (lf 417827) (lf 141303419363505) (lf 114360215797796) (lf 417827)) (node (lf 1613893) (lf 3473729) (lf 1613893) (lf 1613893)) (node (lf 114912858317001) (lf 524316) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 1225023082331226124) (lf 1585320401457315920) (lf 13691240524) (lf 1225023082331226124)) (node (lf 7315218469) (lf 1135041811574325428) (lf 17181573200) (lf 7315218469)) (node (lf 57729796874309) (lf 3342703) (lf 57729796874309) (lf 57729796874309)) (node (lf 729171) (lf 13690830878) (lf 729171) (lf 729171)))) (node (node (node (lf 1204363) (lf 5973286937) (lf 954862082686713908) (lf 1204363)) (node (lf 1237127) (lf 16846266603) (lf 78074720927756) (lf 1237127)) (node (lf 31339638579237) (lf 17249042672) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 1597470) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 13355786375) (lf 1728715) (lf 16107044922) (lf 13355786375)) (node (lf 1279072873654468620) (lf 132507192090831) (lf 97866467393556) (lf 1279072873654468620)) (node (lf 12416622761) (lf 3473695) (lf 12416622761) (lf 12416622761)) (node (lf 53331750412365) (lf 10201022488) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 9463480452) (lf 16980353237) (lf 16107044928) (lf 9463480452)) (node (lf 3557105701) (lf 141303419117745) (lf 96768432144426) (lf 3557105701)) (node (lf 125908377215173) (lf 3375433) (lf 125908377215173) (lf 125908377215173)) (node (lf 132505178595529) (lf 14227767324) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 12013707411) (lf 9445746397716005191840) (lf 138552290541646) (lf 12013707411)) (node (lf 7315267597) (lf 8523849851) (lf 7315267597) (lf 7315267597)) (node (lf 114912455614601) (lf 3187075) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 16107044894) (lf 974931) (lf 974931)))) (node (node (node (lf 7158066364012550996100) (lf 15101272265) (lf 112162266251316) (lf 7158066364012550996100)) (node (lf 10330573028832560988168) (lf 68727060930637) (lf 93467883945996) (lf 10330573028832560988168)) (node (lf 64324987412517) (lf 3408145) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 1597504) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 40134926082057) (lf 6510321749) (lf 13422362688) (lf 40134926082057)) (node (lf 1288081172555055126) (lf 16175194319) (lf 11007164452) (lf 1288081172555055126)) (node (lf 1414197357163397146) (lf 3162419) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6510223439) (lf 10201579544) (lf 6510223439) (lf 6510223439))) (node (node (lf 1171471) (lf 1040479) (lf 116561655005256) (lf 1171471)) (node (lf 6789194545579406164104) (lf 2007157) (lf 114361021104176) (lf 6789194545579406164104)) (node (lf 8412634141899923931268) (lf 3457359) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506252353741) (lf 1032220) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 46732801187861) (lf 1990851) (lf 138552693194836) (lf 46732801187861)) (node (lf 1400975) (lf 1711436586065756268) (lf 1400975) (lf 1400975)) (node (lf 8560262142083443753096) (lf 3473789) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 581655) (lf 11274813480) (lf 581655) (lf 581655)))) (node (node (node (lf 10000375941) (lf 1007709) (lf 112155286831162) (lf 10000375941)) (node (lf 7969822190145161576596) (lf 139104127639757) (lf 129751768203276) (lf 7969822190145161576596)) (node (lf 134702322458773) (lf 3375389) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929432590) (lf 14228676692) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 9597722763) (lf 6241820701) (lf 1080976068271767616) (lf 9597722763)) (node (lf 15033704600) (lf 13577312605488510795824) (lf 93469494558756) (lf 15033704600)) (node (lf 175926222979120) (lf 3506491) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510223437) (lf 11274616860) (lf 6510223437) (lf 6510223437))) (node (node (lf 3288457229) (lf 1843297) (lf 116561923440716) (lf 3288457229)) (node (lf 3288686629) (lf 139104664461525) (lf 17181327410) (lf 3288686629)) (node (lf 13490512007) (lf 3408225) (lf 13490512007) (lf 13490512007)) (node (lf 9003002018649834406084) (lf 475166) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 810731505810817156) (lf 16443547845) (lf 15033417824) (lf 810731505810817156)) (node (lf 4362477609) (lf 141304224768245) (lf 4362477609) (lf 4362477609)) (node (lf 13758980235) (lf 3383707) (lf 13758980235) (lf 13758980235)) (node (lf 1777815) (lf 123156577386536) (lf 1777815) (lf 1777815))))) (node (node (node (node (lf 1204357) (lf 6510288981) (lf 900818886352961588) (lf 1204357)) (node (lf 2080563219) (lf 62129453998121) (lf 107761266884616) (lf 2080563219)) (node (lf 11289920812058490978322) (lf 1720444884563640414) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 100344827939109294114897932) (lf 13087473688) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 13221798021) (lf 104576584825608356753915930) (lf 13825065018) (lf 13221798021)) (node (lf 1279038238836817932) (lf 1957999) (lf 10738630676) (lf 1279038238836817932)) (node (lf 35737953542169) (lf 3359007) (lf 35737953542169) (lf 35737953542169)) (node (lf 8781650092566125265038) (lf 1335422) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 1155085) (lf 15101305037) (lf 14227767360) (lf 1155085)) (node (lf 1351843) (lf 141303419347177) (lf 129753378816036) (lf 1351843)) (node (lf 46734412161093) (lf 3506497) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709085573325) (lf 13422362652) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 1225023082331226120) (lf 141302345375905) (lf 116562057658446) (lf 1225023082331226120)) (node (lf 7315218445) (lf 2023543) (lf 17181802604) (lf 7315218445)) (node (lf 44535120437257) (lf 3457393) (lf 44535120437257) (lf 44535120437257)) (node (lf 974937) (lf 13825064990) (lf 974937) (lf 974937)))) (node (node (node (lf 1335435) (lf 15101272277) (lf 1008905279020466228) (lf 1335435)) (node (lf 1253401) (lf 15906726091) (lf 81373255860236) (lf 1253401)) (node (lf 31339638579221) (lf 17249042656) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 1597498) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 1122313) (lf 2056395) (lf 16912449594) (lf 1122313)) (node (lf 10478164980977407000588) (lf 16175194347) (lf 129752305074196) (lf 10478164980977407000588)) (node (lf 12416622745) (lf 3490079) (lf 12416622745) (lf 12416622745)) (node (lf 5436465229) (lf 10201071640) (lf 5436465229) (lf 5436465229))) (node (node (lf 112159649513604) (lf 16980353229) (lf 16912449600) (lf 112159649513604)) (node (lf 1026919682161262724) (lf 7852679219) (lf 114360618450986) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 3457357) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506252353743) (lf 15033171996) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 1220629) (lf 9445746397716005126304) (lf 13825458254) (lf 1220629)) (node (lf 7315169293) (lf 8389615675) (lf 7315169293) (lf 7315169293)) (node (lf 7969930299079227113608) (lf 3375485) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 679959) (lf 16912449566) (lf 679959) (lf 679959)))) (node (node (node (lf 9463472261) (lf 15101272217) (lf 116560312827956) (lf 9463472261)) (node (lf 101715631349909) (lf 7584194637) (lf 96766418878476) (lf 101715631349909)) (node (lf 64324987412501) (lf 3457297) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 13423370312) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 110511187370119) (lf 6510321741) (lf 1135017065582231616) (lf 110511187370119)) (node (lf 1288081172555055118) (lf 16040943823) (lf 792724804620124198) (lf 1288081172555055118)) (node (lf 175926222979120) (lf 3178809) (lf 175926222979120) (lf 175926222979120)) (node (lf 7583965263) (lf 109955994861596) (lf 7583965263) (lf 7583965263))) (node (node (lf 5301854223) (lf 778271) (lf 123158724870216) (lf 5301854223)) (node (lf 8560118009301034123428) (lf 68727329169461) (lf 129754184122416) (lf 8560118009301034123428)) (node (lf 8412670170696942895236) (lf 3359067) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506252353737) (lf 92363272028190) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 117108257235091) (lf 8929278100447367282850) (lf 14228111444) (lf 117108257235091)) (node (lf 1368207) (lf 1711436586065756252) (lf 1368207) (lf 1368207)) (node (lf 1663051) (lf 3506557) (lf 1663051) (lf 1663051)) (node (lf 974871) (lf 1134999473396121640) (lf 974871) (lf 974871)))) (node (node (node (lf 11074117765) (lf 761883) (lf 113254932676666) (lf 11074117765)) (node (lf 7969822186296669536392) (lf 132507057823949) (lf 134149814779916) (lf 7969822186296669536392)) (node (lf 1098979476296319124) (lf 3391773) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 100949364644899552838074382) (lf 15033720928) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 10403029131) (lf 8389369933) (lf 13690830912) (lf 10403029131)) (node (lf 1835169) (lf 13577312605488242360368) (lf 96768029491236) (lf 1835169)) (node (lf 1614019) (lf 3350935) (lf 1614019) (lf 1614019)) (node (lf 7583965261) (lf 475164) (lf 7583965261) (lf 7583965261))) (node (node (lf 5435940877) (lf 12986944728738600517712) (lf 123158993305676) (lf 5435940877)) (node (lf 3288686605) (lf 139104664330421) (lf 134152767569976) (lf 3288686605)) (node (lf 15503843527) (lf 3490145) (lf 15503843527) (lf 15503843527)) (node (lf 8117540287063797563540) (lf 109955995140126) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 954862087250813074) (lf 16443547813) (lf 138554572243056) (lf 954862087250813074)) (node (lf 7583703081) (lf 141304224768237) (lf 7583703081) (lf 7583703081)) (node (lf 13893197963) (lf 3408255) (lf 13893197963) (lf 13893197963)) (node (lf 2023623) (lf 131952670539816) (lf 2023623) (lf 2023623))))) (node (node (node (node (lf 1335429) (lf 6510288969) (lf 918833285130879028) (lf 1335429)) (node (lf 1253527) (lf 132506789159081) (lf 114358336749576) (lf 1253527)) (node (lf 1089970077883973778) (lf 14093884496544902529118) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 130305886871749) (lf 1597468) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 7231862348606289805445) (lf 1810635) (lf 14227767354) (lf 7231862348606289805445)) (node (lf 10478164980977407000588) (lf 69826572574799) (lf 90169885884436) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 3408159) (lf 35737953443865) (lf 35737953443865)) (node (lf 8781650092016033906830) (lf 1597566) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 237581) (lf 16980386013) (lf 1135023662652096576) (lf 237581)) (node (lf 1400995) (lf 141303419347153) (lf 134151425392676) (lf 1400995)) (node (lf 117111747322053) (lf 3522881) (lf 117111747322053) (lf 117111747322053)) (node (lf 132505178595533) (lf 13690830876) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 1225023082331209736) (lf 9445746397716005191888) (lf 123159127523406) (lf 1225023082331209736)) (node (lf 3288637453) (lf 2023667) (lf 17181868148) (lf 3288637453)) (node (lf 57729796874249) (lf 3482023) (lf 57729796874249) (lf 57729796874249)) (node (lf 729111) (lf 14227767326) (lf 729111) (lf 729111)))) (node (node (node (lf 1597579) (lf 14564368585) (lf 12080119860) (lf 1597579)) (node (lf 10330573011789929414664) (lf 15772246187) (lf 10738565132) (lf 10330573011789929414664)) (node (lf 64325255864371) (lf 17248944352) (lf 64325255864371) (lf 64325255864371)) (node (lf 130305886822541) (lf 112161125400640) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 4899151881) (lf 9224371956932425629850) (lf 1032250) (lf 4899151881)) (node (lf 1279072873654419468) (lf 132507192058063) (lf 134150351650836) (lf 1279072873654419468)) (node (lf 12416524441) (lf 3522847) (lf 12416524441) (lf 12416524441)) (node (lf 53331750412361) (lf 116558433779736) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 13691363466) (lf 794719) (lf 1032256) (lf 13691363466)) (node (lf 10847144904496058220550) (lf 16846332147) (lf 129753781469226) (lf 10847144904496058220550)) (node (lf 125908377247941) (lf 3359055) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709085556937) (lf 16107044892) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 29139004497941) (lf 1990885) (lf 123159530176596) (lf 29139004497941)) (node (lf 1450155) (lf 8523833403) (lf 1450155) (lf 1450155)) (node (lf 8560226109437932765320) (lf 3391869) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 778263) (lf 1032222) (lf 778263) (lf 778263)))) (node (node (node (lf 10000343173) (lf 14564270233) (lf 123157382692916) (lf 10000343173)) (node (lf 101715631349897) (lf 8389501005) (lf 101164465455116) (lf 101715631349897)) (node (lf 64325255864357) (lf 3375385) (lf 64325255864357) (lf 64325255864357)) (node (lf 100948774286038799349235726) (lf 13691805772) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 110512261243017) (lf 8389402717) (lf 109959619084352) (lf 110512261243017)) (node (lf 1288081172555022350) (lf 16040911055) (lf 15839002732) (lf 1288081172555022350)) (node (lf 21475369016) (lf 3359035) (lf 21475369016) (lf 21475369016)) (node (lf 62127843418185) (lf 245788) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 13892706443) (lf 1843423) (lf 13422805064) (lf 13892706443)) (node (lf 8560081976655523119240) (lf 139104664576213) (lf 101167015591986) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 3391835) (lf 5302198343) (lf 5302198343)) (node (lf 1745107) (lf 11274616862) (lf 1745107) (lf 1745107))) (node (node (lf 117108257235077) (lf 16443613413) (lf 131956428636256) (lf 117108257235077)) (node (lf 532529) (lf 1711436586065690716) (lf 532529) (lf 532529)) (node (lf 5302231115) (lf 3539325) (lf 5302231115) (lf 5302231115)) (node (lf 1777863) (lf 92367432974376) (lf 1777863) (lf 1777863)))) (node (node (node (lf 13221601413) (lf 1007691) (lf 131948912050234) (lf 13221601413)) (node (lf 2080612379) (lf 139104396091597) (lf 17181016076) (lf 2080612379)) (node (lf 1107986675349635222) (lf 3473693) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8781650092566125297862) (lf 15033983072) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 11476770955) (lf 6241755165) (lf 1135019264605519936) (lf 11476770955)) (node (lf 15033704600) (lf 13577312604388730732592) (lf 97867541135396) (lf 15033704600)) (node (lf 1630403) (lf 3375425) (lf 1630403) (lf 1630403)) (node (lf 7583965257) (lf 109955995140124) (lf 7583965257) (lf 7583965257))) (node (node (lf 5436219407) (lf 1585320401457348696) (lf 131955086458956) (lf 5436219407)) (node (lf 7315267627) (lf 1135041812513980596) (lf 17181376568) (lf 7315267627)) (node (lf 13893165191) (lf 3514795) (lf 13893165191) (lf 13893165191)) (node (lf 9003002018649834406036) (lf 524318) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 954862087049461892) (lf 15369543845) (lf 16107159664) (lf 954862087049461892)) (node (lf 7583834161) (lf 141304224719085) (lf 7583834161) (lf 7583834161)) (node (lf 100344827885064449117683724) (lf 3473791) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1630359) (lf 138549740404776) (lf 1630359) (lf 1630359))))) (node (node (node (node (lf 1597573) (lf 6510288921) (lf 927840484519837748) (lf 1597573)) (node (lf 1237139) (lf 7449960491) (lf 127552476479496) (lf 1237139)) (node (lf 1482805) (lf 141304224686305) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 1335326) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 2617368583) (lf 2056413) (lf 15033172026) (lf 2617368583)) (node (lf 1279072873654468628) (lf 13503521126143666995278) (lf 96766955749396) (lf 1279072873654468628)) (node (lf 1405154423310975000) (lf 3440927) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1712209) (lf 10200793112) (lf 1712209) (lf 1712209))) (node (node (lf 5167620109) (lf 14832804045) (lf 15033172032) (lf 5167620109)) (node (lf 1466531) (lf 141303419347121) (lf 17181212708) (lf 1466531)) (node (lf 125907840344261) (lf 3547567) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709085573321) (lf 13825064988) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 10403094675) (lf 8302034753247350751392) (lf 131955220676686) (lf 10403094675)) (node (lf 7315267621) (lf 2023655) (lf 7315267621) (lf 7315267621)) (node (lf 99135754527527676485877768) (lf 3449251) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 680007) (lf 15033171998) (lf 680007) (lf 680007)))) (node (node (node (lf 1597587) (lf 14564368537) (lf 1135006070465888308) (lf 1597587)) (node (lf 10330573028832560988180) (lf 1941613) (lf 90169349013516) (lf 10330573028832560988180)) (node (lf 29140480991253) (lf 3375377) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 112163272884288) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 4899282953) (lf 1810525) (lf 918844280247222336) (lf 4899282953)) (node (lf 10551960965571011592206) (lf 16175194343) (lf 17181081620) (lf 10551960965571011592206)) (node (lf 1414197357163462682) (lf 3326247) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 5436465225) (lf 123155503644696) (lf 5436465225) (lf 5436465225))) (node (node (lf 13691363460) (lf 778319) (lf 112163608428616) (lf 13691363460)) (node (lf 1384615) (lf 16846315699) (lf 17181261866) (lf 1384615)) (node (lf 117111747289221) (lf 3440975) (lf 117111747289221) (lf 117111747289221)) (node (lf 132505178579145) (lf 16912449564) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 46731190542357) (lf 1876163) (lf 131955623329876) (lf 46731190542357)) (node (lf 11476983951) (lf 16980599027) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443769480) (lf 3416479) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 974919) (lf 918826688061112360) (lf 974919) (lf 974919)))) (node (node (node (lf 13221568645) (lf 761931) (lf 131953475846196) (lf 13221568645)) (node (lf 7969714099905612644488) (lf 132507057873101) (lf 114358605185036) (lf 7969714099905612644488)) (node (lf 64324987297813) (lf 3424537) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 13826023502) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 900812293645844612) (lf 6510321693) (lf 927853678659469376) (lf 900812293645844612)) (node (lf 1319064) (lf 1974385) (lf 2097312) (lf 1319064)) (node (lf 21475369008) (lf 3391803) (lf 21475369008) (lf 21475369008)) (node (lf 5436448841) (lf 92363272028188) (lf 5436448841) (lf 5436448841))) (node (node (lf 13892706439) (lf 1827023) (lf 113263388508236) (lf 13892706439)) (node (lf 128654337392778) (lf 134706483601589) (lf 134152364916786) (lf 128654337392778)) (node (lf 13893181639) (lf 3375457) (lf 13893181639) (lf 13893181639)) (node (lf 1990867) (lf 12080021534) (lf 1990867) (lf 1990867))) (node (node (lf 117110136316053) (lf 15906676933) (lf 138553498501216) (lf 117110136316053)) (node (lf 925745) (lf 1711436585663037532) (lf 925745) (lf 925745)) (node (lf 13893214411) (lf 3359103) (lf 13893214411) (lf 13893214411)) (node (lf 2023641) (lf 116559507521576) (lf 2023641) (lf 2023641)))) (node (node (node (lf 11074183301) (lf 614427) (lf 524346) (lf 11074183301)) (node (lf 3959660571) (lf 139104127590605) (lf 96766553096206) (lf 3959660571)) (node (lf 1515577) (lf 3490077) (lf 1515577) (lf 1515577)) (node (lf 8191291231262545068174) (lf 16107724912) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 13624254603) (lf 8389369885) (lf 13825065024) (lf 13624254603)) (node (lf 319523) (lf 141303419363565) (lf 101166076067876) (lf 319523)) (node (lf 1663171) (lf 3408193) (lf 1663171) (lf 1663171)) (node (lf 7584096337) (lf 112155286831132) (lf 7584096337) (lf 7584096337))) (node (node (lf 5436219405) (lf 1585320401457348688) (lf 138552156323916) (lf 5436219405)) (node (lf 2885984269) (lf 1135041812513849524) (lf 127556503011396) (lf 2885984269)) (node (lf 8486430125394151096454) (lf 3539297) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9002984002601856041108) (lf 13422362654) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 954862087250813060) (lf 7449927719) (lf 16912466044) (lf 954862087250813060)) (node (lf 16174686377) (lf 1720444884832141406) (lf 16174686377) (lf 16174686377)) (node (lf 100344827939109294114947084) (lf 3506559) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076798002143725928598) (lf 11275321384) (lf 9076798002143725928598) (lf 9076798002143725928598))))))
set_option maxRecDepth 524288 in
private def p10601 : Prog := (q (q (ReplayFast.packedGroup 6 0x4640654149841a052217bc12f06720cdc195837b05e10b7628c80b2831707540c542718416090428f426f827609c4137820f03b6147c03b82dc85e30284157c2ff046307cc058420384620c6c10142ad8482076a155c2f104320bda133c25f0a2a02ca12dc2af055609ca068c0cf023902fe06780d0804f009c13f80be8407080c12d40e3855a056c0ce400b892612ec07584d2800b0014005804881bf037c071849101c2123a071c0e304cd037e24c84c301be1332032c04700c90b860e181de84cf03ac25c407d8a0e0b8201dc03b0ada012200cc01900f902b6120820b04cd028e051821b0159008e00f802303b5008628f8523004201e2027c20d009d15b600c801d03b515062a0812e8a77027429d456b808e08f4054402d82aa00b22b4c29505e909ee13d856b0ad213222b5c0d901ca12422b4c0df092509ee25d827b0971159e06c80e70999159607084d284f7036c24740cb803e023e13d80ca811b0204047853a805b00b404645638432097229ec09f047e02a20dfc1bf04bd06e611b853c80ff027c054407b80fe000c03d40a58372011c0524561844a077a2afc1c50341018e017806284b708c412d451381420bb4289455d813a02c2272c26d09c9022602980888ab70c64280834d0a9b153405745598a3a09722abc2cd05b900e601c80488aab055c0ce44ff806a04b427f455382ea088a2a8c0530165153e0288379838a05dc1bc44ef838a13ba2a6c1f103290cc602984ea811b0204029808d062e0cc22a5c17f06960c722a3c35106510d8e01c83628a4b00640244521843a0c12274c22105fd0d561058354869f002403c4331864e0d3c198408982aa0652043c089010d0de615881a085c30d6412d427985d20bfa0a8c27902a10b7e0bb819c84db0b8413682de86df087c0ca4365847e0bca1b0c02304fa032a1aec173051e064a00ac015002e076a1aac24103bd021e04380108663093c2a34323847e0cc2126c24d0a4909861268322814b093405240b384a602ca081c24d04c103060608102832b093c0ca425f849a097a17fc25105fd02be12980ae816b094c05a430184a20c02182c2510609066e127819a8333093c0cc4197849e065a18fc35d063d0d2e1b2834a86270d94189435386de0d52111c37904450cd61bc833486770cec1b0422386a6088a1aac3550445033617680a109d102fe05f80cc8163094c058425b849a096a27dc20d048e1482181c25106050526124814884d7095c27d40cb8186032a134c25504d5099e12a826884cb095413341df84aa09920edc1d503b506960ea81de82a304ec0a8415f827a057a0d0c2570341067612b819c8347095c0d1410584ae0692063c0c70209073610881cc8083031402044f1842213c22a4c0550021151e057821f032915160bb81928293075416c81488a87095c0ab81fe8a830cdc19241cd84aa090c0e6826689ff021427f453f847e13b2284c2550a1114f604e80a686b709341ad425d849a097229dc253010202c204cc06b013114e62998132868f0d7c2768321868e0c82297c2450a5d0dde1bc825106ee0bfa287c2550a1d14de11b82ed013e144e28981e503c613a20eec20f03b914d612a80b704d114ce283833e8a6301c40534367846e0274129836683bb0b6c0ee431b86b20dbc18d80a8869b0de41a6452f860e149a290c1d50a41013e0ea804e86c7007402441d986ca0d8a0a4c14903b107760ea824903b9141604081350a0a142a296c36d067d13a612884e88a1b0944286452b863e0d741b944e989d202c2294c085041e026209cc5050271140e2818136866f0dbc19b404b8026012a293c25503a608441324345868e0d121bec37d06a30d941a8450f848a09a20eec07703b9142612181d104c91376016808c8663027417480a7066214221adc2370a1d0c8e19e834306f20d74191835b09ba02c2116c1d504590d9e287808106be02c4196c34706590c5e1b383168a4b0cf41a1837906ba0c8c1ad80b104360972281c50306ed145628a83228a4707540ee4521828a076228fc1d503b114761ae835a89db027c053408f89da023a28dc0810a15146619183790a2f0cf409b44dd83ca097226cc4d9098e12bc084809309b90bce17582f28a270944289451586f20d5a284c2510a11144e12e835706f2142619183770a110da611f83688a230de41bb450f840e0972286c2ff06ee0de419e813482df055c0b7436d86de0db2285c253014202c21b4c25105d20da41b6836f064a0dec284c0b103e60bfa27ec4fd06d90cae1ae832a8a0f0dbc18d45058646140e1bc833c86d30ba4179433386460cc61bc8318851b0954281404f848e05140ed404d809a0004027428b84f20b72116c24103b905660ac8010831708340ff418583160614116428985120a2c116415386620da419940d78276008c13e815280830a3402080d68a07090410582668a030de419144f584aa075410581fe833f09540e18177033d05c612b84f482db05c40fa816c89ff085404d40a5846e029412d831b09fb0dbc1ac44fb82f606920f6c1f303da0bfa27cc25702ae05dc0e0819e89ef09540e384f582ae068a279c15704aa071c0cf44f184aa0734121826489df05dc0c744ed86460de418a44eb84a6028417680b309d30bfc273c32b06ba0dfa14fc09f025d0a6614c829f04e500ee01d803f0459) (q (ReplayFast.packedGroup 6 0x78e125819283c30914248410f813e08fc12b83648043082c010400180020d3a084c10f0211076e0a984e483af01ac26c410f8126043a0e4c26d02a612b20d8c0eb091906b6105828a83530cfc09b41a5866a0cf20ccc2ed026a14340f68342804f09fc013832f054d05be10a803502dd035611f8572805b082401640d383760af204ac0d3012a03520bfc23d02fe087c10e852a82ff08f4023817f03ae0d2c110837105e9057e04e814a829f091c0a7413b846e08ca088c2e90ab500b60d7802c82070914134837d042602da04cc11f0131003604e80b2800f0e2c0818391072e00341ce8385013e001c1cc81b1008a080a006c3970722040c088852f001a057a003c13b000e0e7408c827100d60b440cc83a1070a08fc29f832106ea0bca0ccc1ad097614bc088c3a5073e01f607e82ed054a0cca003c20d000e0e1404f8111074209bc1758395033206a40f0807c822304ec1c282370492076c03584ed0632141c2888359074a097417681e305fd001e1c1820d0276001c00781a500d6072412481110a3d072610383a1046a13341a38384834b083409d81db034a0e14117824905a20d6c0e483a0835b04ec003800f023209c4088c2db00f1040e081839f07220e5c1c2809f04560e22081c397020604441c2415f872a0e840578388822300341ca823d02be0e22006c13b000e04fc006825e82070e4c1cb839d035a08141c2809f046e0444081426f848e09ba065c119019609c212fc24303a201240c84111808a0c6a084c111021106660d4819906ae097a25ec2ed054a0c0225dc24104dd12e61f6846105e211aa254c2490a3d126612181de86fb09140ef435f863215aa1a6c2a300a205aa1a2c3070a110ce61768332832f09740f2850a816b06cc152819700a602d2199c5030601023e10484dc8047008c0474311813a06e419980b082db00d40b642f1847a057a046c09d011907be05b80ac82a3083c28f4013802600e2030c053013a011407a8061061e0c440f785070aa1005e29181db05ce13fc00b815080ef01dc1084197865a0e04194835100a60a940cb42d386f60c9417682f08597147428b42ab85da0c020a0c31d06420d2c1ba82f5055608740a041ff80d6028a060c3190a0e14441ac82ff03c60972041c083018107ce04e80a90632140428881698aba07cc13c415f813a011c0d581fe821b091c0a2818e8183043406041538896110c169840c805305a4014815e81bb03742b383390991037625d84c301ba12e2088c111021a045425e4111897e044426a4127847214c2060c12702a60302113c243044d0a6e17682f684630bac14f41ed83c615620b5c1c30add056619e81ed04c214440f184e881c3038426741178462145a089c29b04e5005600a8564821f043c25284c5022612f2087c10f09520444256410f822e043c26b40c185960302019c21502b20044019816a84cf0d34280809d0ad108ce04e826680fb08ec023807d0a79002e00582328213135c262810909b50936174809d09ea04dc0f9824c849f08fc283836d0a7e093c179430d86320dac29f8365049f01ac186400b849e002c0728498849f03ac07384928467130c2ba800a83df0d34280854c8333093c1198552832f06640cb81ef0a41066e1ad835f068a0d642838357066a08dc176809f026204dc06d80a8816b02d405981f103e6087c110819b06fa0c122b1c23704b9041605080b280af015c082454b81f2018a12fc23504bd048e09185048077075401d451d8142144428082ed055d0dde02984a086df152c1af430383620dba126c377067908c6280851106020c0c110823083db0cf41a1824d0a2214742b181ec8aeb03a4247457385d20bd2082c17702090dbe1a6850100a602d405981f106dd15c6042812d01a115be0bb81a0838b05dc0e281928abf05dc2af414f829e076a2aac17704d50af607b82bc82cf00bc0b341c182ee07042aa456982ea1536029854c828f051c0c7433b82020472197c33b065d15960ed81510a45009610a8075004912de16d8210861b0b441084277861a12da13ac27704ea147a2adc23f052a14ae2b5852b05e9155e09b85338a6602a22a8c21701510bde05082f68a970d1409b45198486074413245158142154227ec0f5026d052e02280a8804b052c00a856d0046009227ac5190161134e08f806b0a510da612181c306d20b7a115c0fd00a60b72113c1c304c90536136822b044e155c0a68275031d133611a825c8517076c145852284af14ac05441ff80a605d42ad80a883af011c2a5856a82af095c0ab81d705ca07fa173c085025a026a140c23b0ad108b60f980b483030c1c0e58354827304e405940af80a605d411d825301420bac05980af064a07ac1a9414182820602044c1b702ea0222108c20b0459056609e815883cf0a8c2aa402b850200ac108405582ae0152057c25302ea014c0d582e7015e079c1a9832482830504168827085b30b6429142bd85260af20c1c069018d05f60be82170305046e1688101023504160ae81048317095c0ab818a80ab01540d180570021072627e82f282e307240b8426b839209aa108c211038e05ba173c17500a602bc2a3819482b70b9c0ad84f484d70ac42aa405580aa09aa0b8c2b102e1124610881c704c90da60fa8264867303642b242e1813a0da2156c24305c1046610582ac8197) (ReplayFast.packedGroup 6 0xffc09685710052040410c829e808707cc01bc47d082e0bb4169851d05ee0b2c283833d0202023409a857102160b8c051805909d500ce00b8027002a00d4042820b068a09041c4838707da0fa401980fd0386051c19c813701220f7c1518341020206f40b58129062601440fd854b0ae20f5201ac01504160d140fb80b7051a089c0d38033006a07cc021403580c2119a019c3ed07d201f41f14027804e0f64215804f0859009e013803303ee00d40138033002a093c1bd81f7006e013c23e8043845611aa01bc3ed07d212f41f1403587d611ec1158468804f00cc00a802707da10b423f846b049e014c1928104804f00dc00a80170416146405b803303ee0bb401a812f020207041f5846905960cc407c82e3004d00d600a8337066a0b4c18683ea8067005c00a820b055a0c2400b801506f2014401a83ed085a11fc0198104806b005c00a820b044e02dc10081fb03fa0de40798035006f0f64027842a806b005409e83eb05960a6c07c8101004f15c41fe4017802e00dc0fb8027006a11f2013c1f7004e10840f9845c804f08f41028027085100d601a8460806f07dc1f083e9006b08f4013c04701fa155a00bc027006e009c0fb80150086015c297818103ba12e400b81f70a3a0a6c102833d0822115c2278135021600d202bc45f0856081423f404381160054027842d08c2010c12782eb061a011c07c8325067e0cd4087850b026a020c097404f802a0b84168821100d60c8a01bc08503ee0f841ec83ed047a011c176807f0aae0c6407c83350a220f5409782ff025a040417180d0804f005401380b7051a072c027803708be0bc4234404f83ee00541f083d907d60fb41f18175009d00de00a805707da0ec401b842c80af07dc00a82e900ae093c169820c80af0f6409f83a8809f0ba4128823f049e0c341bd81e90445010e12781a8806f093c192851a80671404186400d847e0032013c30703dd005e02183d8802b0264213813b08da02840528249013e083c1ce839b0172021401381ed0a460b5412d8015009e053c1f380bb0a52025c08f812d07f200dc07c80570272014c2324015804e0284042813b013211b40528249041e005407c801707f1009e04c813b08da02840528427073a0e6c05c806b00ea01cc013845b0066114c1f3803508ca0ac41bc80570a9100d628a8053035e055419283290a0e0d4427682170329009e05080850132109c23c82ed013e15ac18c83350a2204bc080802701f20fe409680cf023a0b8c17f40278132109c23c82ed013e15ac18c8335025e040409885110a0208f40508085027611b405281dd082a02e415b8197023e04841fc80ff019e047417183e701760c14082851509660a1c01340158132109c09d846d014202940ee84150492027c107845b008e08f4099811f0242026c1fc80350029029604c847708f208fc00683e6813304ec04c80a880670a740e780330219026605080bb046e02641ec842d02b205f426981348133028410780bb010a029411b819901320302052c1f7017608dc05080b907da02940358529023e04b41ff80f9027204cc0288053008e11ac1bc8460814b08dc2768311063207942808303014a0414235854f08c100ce0bc804f028a073c0398032814302841d783a7076208dc28983a881430284053812301430674050836703360f62050c13b006206741f384270a360cb41c080d508ee0b6c12482ed03ee0c9419b81310142040428380810a0a033427a811f024a0b8c1fc80d103f2036c0ff8522833b11e41b383ec817304ec08b80b9033a11d423e823707d205640be813500d6047c05d8528833b085411b819c842b11e421383e703e703f416540b9817209da053c23703ee0d6c1ab83590a02141c053806d07ae146c2004123875e0f9c2138123082906e603a814e82fb06e4188850703ca05f20f4c1e904f104f6127830d067e0cd409a8231023e0cea060c23705da0304276400d83e6093402c813d001904ee11c81f7027508362ad83e084030ac409441f7813a027c1ec41a5836e00bc03241978a7213b2048c09f05da0242094c1c305bd010e21182f1084100a6121821309da01fc03580430136064c0e180288123065c09b408d81fa03e41fd40318886069408b83ad07ca11cc040855d065a0e0406a8471048a0c1c297853508a207dc0fc820108e60f9421280a1020200c408f812501a20fda018c3e5010215741938317011a0244036803108260fdc09480d0838308fc09d411788de06941f2844308e603f405a8463013a045c09b82dd05460cfc028850702d608320abc117069a0b720a3c17703820acc15a815704e60a640a3420d8ad61162104c35d05e9022604485470a29081e0b4853c8223027408842058a3a0d7a0dfc1b7090905fe14881bb02fd06d60d78376834b11b405483c8832f0694097413b808a03d42ab40a9884a110c1f2809f046e098409b81970152017c02c813a832f0c64283850106b2065a0a5c09f0295067607e836f037d044e14b811282fb0d642b1413f8a7604f627380d4823304640c3835481b3130426580d909a1001e09e813f033a001a0a1c1b5028605f2101c24906c2008c25440a185da02842a0851a80130024001804882d3147418c40e986e60c7c05140d5847e09340b481f3064a0db407480d482df0a140b741338a6604ca0f6c24905b1))) (q (ReplayFast.packedGroup 6 0xc002855f0426142412180390026007400d8007031e03641618014800b084c28481d102ee038c12182a905820afc277819301ba001413e80d70032017c02d401f80121554013400782ee090c0e883790562001c16384ef06c6064a008c2b1016e0da2004c01f006e0964014800d005e0084226802d0022041c0044011801a10340088059001d00b60068031016e0eac0e6806f005a10c2018c1d1006202dc146402f814e00a61da83c107a20084029801f01ea00d2010c055078d007e01b803c802304ac2064003856203c42af81cb034205ec001804b01da0082001c00303960ac4078805d060e157c0b8801f005200bc00883f507e60fbc08883d2805f00ec2178435022210ca008c011087500a61df83bd00220eda00fc00303960ac4078855f02e200341dc83c3078a004601781be800703fc0e582b101e206840bd81a302ba07ec0fa80c50052033c09682e7000602fc00f80108053072c15880f1016e00a202fc2d700ed01760d181a103ea158202cc3230a3a0a6c035836b00b100fe01f811280b700fc1394011807e0042024c0c5018609ea01fc391001a0e1201ac137067a14042888034804f00fc218400f8092107a005c02707e1000e001800f00d2002a02cc11b06c9015e0de80fb00c50156006843e809f0f7429b844c809300341dd4045867a05642808511043608641574041801a0f1201fc00d078500f604883ce80770f6c00683b2806b08b413c4033801a0f3a015c2810a5a13f2014c1a3034207d41128264804f00341dc4025889200341e64023888e00341e5402180460084012402380461222012c49f00b61342011c49300ba125a010c05f00b2128200ac01509be0594241401582c2058c243400b810e0472003c12903ea0ab2000c007002a0002003c015000e022c0054015802a00342064015800e01b4004808b004601b4045801500f6022c014401580da022c00a809b004a008404580b7096a06c4258402184160754183824504aa0bec17e827504e2008403381850141009610882fd004d002601580250003001c006840b011600340008045095e1274037804d0812090c004402b800e022c012800b80da12bc000c0010a4a002a012c007004a0c2a011c0bd008a128c011848c804b0034206808b004a01ec036800d039100a605b84a2804b0c2403c806d011600a40008525001a112c00a806d05d2011424780c9004a01d407f849280530054105824104aa084425281ad059a00ec245802701ca0b1c2534027894a12ac075848a804b08fc07380e501d20bd2011c0010a490066107836100460542003c00700c1002e022849c8013082c013400780f2029c00580090032001c0278117001a1034022809d001a01c40558319063a0c4c1a581d9089210ec07b8293028600d406981bb00ca10c4015843e800f00640068029081a0114026848d008a013400a849d091e098c0648045009a125c122800d012e06ec0de81b3071a0e3c21b83ef085e02140ad818b0292009427f82e500e6001a014c045009a02dc24640198086003403f4017801a110a004c00b0012003402b840d042601f2004c00d081a002c02b820b04aa0114004850f051a12340c3809900a9002602280150416095400b800900aa028c1778119018e075a00bc49d091e098c00b82fd0422126c04981150929005e06f804103c5002e00680190016054c13680a4801700640268045093a0c2402b800d002a002c2478263092e00cc20784050052005a019c00d019200cc21e83f305e206dc220816f086500ce04e800d05d2156c21d4019801a006418481db00ae084c24c80150066131c022849d03120124271803d01c10066006803f02a609b400680450936002400c84ad05c2103c0388444807f074402b82130a3214241218255001a0054019809500aa00e4024803d007e0534108827109f6063406e82c1034202a408482cf030502a620381b508050256022800d0902123c24b80a9012a103c06483f2812b025422081af08660a140a2816c812b07140bb82c705860afc13d809501de0682054c09d04a208fc174801706320c8411183750411029e00683dc814b0134022849a8017005414680ad04260c2428c82c50592002a051c2030012015417782f9018e0422050c2890541026e105824504aa002402a82f90041002e026800a80530a54014409985f209c2048c00d089501f604e800d00fa045c0938169083d01f600683070a12010c03e809106320bc428e8418812f0274006841d040a10e2048c09d001a106c1028436811b011c103408381f6069203ec09d00f901fe21d82f1087d01f62b5812708b101e6006844c80eb00341f84061801a111a02bc00d0755015602682470075013e11c823d08b1010e18381cb020500de18381d10205001e0e382730566001a01ac1ab04cd00ce10781b8805308ec0a04007800e015200bc23f02bd00561b080ca801b003409d801707c9003600b813b002a045c2398031042600342388245068a0c1c22c81df03960bc423140278ada04640048078802f005c00a820b03ee009c1a2802908520f6421680fd016a055c2114029802a005c1058027068a07dc1208035010a0774019803700860e941d180fd045604dc16e846b067a0cfc1a0805102ee070c0a3815b066a141c0ec819f02d611540fd82a3037a0aec15c8283051e) (q (ReplayFast.packedGroup 4 0xeac0f080810012023c013400980d601bc25b8010800f0f0400783d10006009407e82cb0769000e00e8005001e000c2978009004e010c010800701120ed2003c01d000600240028043004205d4007800d047a011c00c844c800b0014226803d003a0f7400380250612004c004801b09c2070c05a843e802705fc1e04007801e001422683dd078200f400e8003011a0022002c03d003a003c00683d1000a0ed400f80250006001c00480af004e0f1c0db8012803f003c00681f307a1007600e802307a20ed41e0804509f90076011800f001a013a00dc4f1037a009a00cc2ed04a2027c0a5804d063212041114005800a0c2200bc3c105da027412980b50a3a10fc1a4830f002e014400c82a306020dec1bf832b016207940f581f10036009c27984f902e610ec11e835280370a0c0de816680330f040b584f70876020c01340178a3a0c3c059805709d60cb401382e30702071c2a182ab0452079a00ac51d063204b402c803d03ba004411c814a8027072c2704011802e0f22004c0410875001e00280070a4e0894135800d078d001e00281d3000613840d58040800b001c174802b0009001e1838032800b00341e28003803e002400881d10006084c284855502ee038c12180050a8a0644163827b01ae006402f8049007d00160bb81d10aaa) (ReplayFast.packedGroup 1 0x60094002801d04b2003c003800d089a00041ee80b50a3a008418a80090426021400a80170015002600683dd016e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10601 : (runProg 5 (evenMask 217) (s10601,get4 s10601 0) p10601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h95 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u31 := (R u95 Z1572 95)
  have u96 := (R u95 (R u91 (R u87 Z1603 87) 91) 95)
  have u93 := (R u95 (R u91 (R u87 Z1609 87) 91) 95)
  have u79 := (R u95 (R u91 (R u87 Z1615 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1616 87) 91) 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10601 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z2242,(R (R (R Z5605 u60 60) u93 93) u124 124),(R u65 Z20 65)⟩,⟨(R u43 Z519 43),Z2628,(R (R Z6065 u30 30) u94 94),(R u43 Z519 43)⟩,⟨Z1254,(R (R Z3235 u31 31) u64 64),Z1254,Z1254⟩,⟨Z1968,Z3886,Z1968,Z1968⟩⟩,⟨⟨(R u65 Z70 65),(R u45 Z2311 45),(R (R (R Z5729 u60 60) u93 93) u124 124),(R u65 Z70 65)⟩,⟨(R u45 Z634 45),(R Z2783 u86 86),(R (R Z7139 u30 30) u94 94),(R u45 Z634 45)⟩,⟨Z1424,Z3458,Z1424,Z1424⟩,⟨Z2046,(R (R Z4724 u60 60) u124 124),Z2046,Z2046⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z2356 109),(R Z5772 u96 96),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2875,(R (R Z7455 u30 30) u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z3617,Z1731,Z1731⟩,⟨Z2076,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),Z2076,Z2076⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z2460 u16 16) u64 64),(R (R (R Z5836 u60 60) u124 124) u127 127),(R (R u8 Z377 8) u16 16)⟩,⟨(R u22 Z1102 22),(R Z2998 u124 124),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u22 Z1102 22)⟩,⟨Z1849,Z3825,Z1849,Z1849⟩,⟨(R u43 Z2210 43),(R (R (R Z5289 u60 60) u79 79) u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u43 Z2251 43),(R Z5611 u96 96),(R u65 Z28 65)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u113 Z2712 113),(R (R Z6892 u30 30) u94 94),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1309,(R (R (R Z3312 u96 96) u124 124) u127 127),Z1309,Z1309⟩,⟨Z1985,(R (R (R Z4244 u60 60) u79 79) u124 124),Z1985,Z1985⟩⟩,⟨⟨(R u65 Z118 65),(R u109 Z2322 109),(R (R (R Z5747 u60 60) u93 93) u124 124),(R u65 Z118 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z2816,(R (R Z7239 u30 30) u94 94),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1441 91),Z3464,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2051,(R (R (R Z5009 u60 60) u93 93) u124 124),Z2051,Z2051⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u109 Z2361 109),(R (R (R Z5783 u60 60) u96 96) u124 124),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u22 Z894 22),Z2886,(R (R Z7569 u30 30) u94 94),(R u22 Z894 22)⟩,⟨Z1771,Z3652,Z1771,Z1771⟩,⟨Z2081,(R (R (R Z5180 u60 60) u78 78) u124 124),Z2081,Z2081⟩⟩,⟨⟨(R u65 Z440 65),Z2484,(R (R Z5850 u60 60) u124 124),(R u65 Z440 65)⟩,⟨(R u22 Z1111 22),(R u45 Z3108 45),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1870,Z3866,Z1870,Z1870⟩,⟨(R u43 Z2217 43),(R (R (R Z5307 u60 60) u79 79) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z2273 107),(R (R Z5629 u60 60) u124 124),(R u65 Z34 65)⟩,⟨(R Z590 u16 16),Z2748,(R (R Z6962 u30 30) u94 94),(R Z590 u16 16)⟩,⟨Z1316,Z3393,Z1316,Z1316⟩,⟨Z1991,(R (R (R Z4580 u60 60) u96 96) u124 124),Z1991,Z1991⟩⟩,⟨⟨Z161,(R u45 Z2330 45),(R (R (R Z5758 u60 60) u96 96) u124 124),Z161⟩,⟨(R (R Z747 u16 16) u31 31),(R u87 Z2823 87),(R (R (R Z7298 u16 16) u30 30) u94 94),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1490 u30 30) u31 31),Z3553,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u8 Z2058 8),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u8 Z2058 8),(R u8 Z2058 8)⟩⟩,⟨⟨Z300,(R u45 (R u43 Z2394 43) 45),(R (R Z5804 u60 60) u124 124),Z300⟩,⟨Z1036,Z2946,(R (R Z7654 u30 30) u94 94),Z1036⟩,⟨Z1780,Z3684,Z1780,Z1780⟩,⟨Z2089,(R (R (R (R Z5191 u60 60) u78 78) u124 124) u127 127),Z2089,Z2089⟩⟩,⟨⟨Z478,(R u113 Z2518 113),(R (R Z5860 u60 60) u124 124),Z478⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (R Z3180 u30 30) u64 64),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1889,Z3877,Z1889,Z1889⟩,⟨(R u43 Z2223 43),(R (R (R Z5379 u60 60) u96 96) u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z2300 45),(R (R Z5709 u93 93) u96 96),(R u65 Z66 65)⟩,⟨Z614,Z2768,(R (R Z7005 u30 30) u94 94),Z614⟩,⟨Z1353,Z3451,Z1353,Z1353⟩,⟨Z2021,(R (R Z4684 u60 60) u124 124),Z2021,Z2021⟩⟩,⟨⟨(R u65 Z221 65),(R u45 Z2336 45),(R Z5764 u96 96),(R u65 Z221 65)⟩,⟨(R (R (R Z826 u78 78) u79 79) u96 96),(R Z2864 u64 64),(R (R Z7414 u30 30) u94 94),(R (R (R Z826 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z3595,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u8 Z2064 8),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩⟩,⟨⟨(R u8 Z356 8),Z2435,(R (R Z5825 u60 60) u124 124),(R u8 Z356 8)⟩,⟨(R u22 Z1096 22),Z2989,(R (R (R Z7704 u30 30) u64 64) u94 94),(R u22 Z1096 22)⟩,⟨(R u107 Z1819 107),Z3759,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2202,(R (R (R (R Z5265 u60 60) u79 79) u93 93) u124 124),Z2202,Z2202⟩⟩,⟨⟨(R Z506 u78 78),(R u113 Z2556 113),(R (R (R Z5867 u60 60) u124 124) u127 127),(R Z506 u78 78)⟩,⟨(R u8 Z1218 8),Z3185,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z1925 109),Z3881,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u107 Z2230 107),(R (R Z5409 u60 60) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z2243 43),(R Z5608 u96 96),(R u65 Z21 65)⟩,⟨(R u43 Z525 43),Z2647,(R (R Z6849 u30 30) u94 94),(R u43 Z525 43)⟩,⟨(R Z1278 u27 27),(R (R Z3236 u31 31) u64 64),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z1969,(R (R Z4112 u60 60) u124 124),Z1969,Z1969⟩⟩,⟨⟨(R u65 Z71 65),(R u45 Z2312 45),(R (R (R Z5735 u60 60) u93 93) u124 124),(R u65 Z71 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z2787,(R (R (R Z7179 u16 16) u30 30) u94 94),(R (R Z692 u16 16) u30 30)⟩,⟨Z1425,Z3460,Z1425,Z1425⟩,⟨Z2047,(R (R (R Z4726 u60 60) u124 124) u127 127),Z2047,Z2047⟩⟩,⟨⟨Z247,(R u109 Z2357 109),(R (R (R Z5776 u60 60) u96 96) u124 124),Z247⟩,⟨(R u113 (R u65 Z866 65) 113),Z2877,(R (R Z7457 u30 30) u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z3618,Z1742,Z1742⟩,⟨Z2077,(R (R (R Z5162 u60 60) u78 78) u124 124),Z2077,Z2077⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z2481,(R (R Z5840 u60 60) u124 124),(R (R u8 Z378 8) u16 16)⟩,⟨(R u22 Z1105 22),Z2999,(R (R (R Z7793 u30 30) u64 64) u94 94),(R u22 Z1105 22)⟩,⟨Z1850,Z3829,Z1850,Z1850⟩,⟨(R u43 Z2213 43),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z2269 107),(R Z5612 u96 96),(R u65 Z29 65)⟩,⟨Z565,(R u113 Z2713 113),(R (R Z6908 u30 30) u94 94),Z565⟩,⟨Z1310,(R (R (R Z3313 u96 96) u124 124) u127 127),Z1310,Z1310⟩,⟨Z1986,(R (R (R Z4544 u60 60) u93 93) u124 124),Z1986,Z1986⟩⟩,⟨⟨Z141,(R u109 Z2325 109),(R (R (R Z5750 u60 60) u93 93) u124 124),Z141⟩,⟨(R Z696 u30 30),(R u87 Z2817 87),(R (R Z7261 u30 30) u94 94),(R Z696 u30 30)⟩,⟨(R u91 Z1442 91),Z3465,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u8 Z2053 8),(R (R (R Z5018 u60 60) u96 96) u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u109 Z2363 109),(R (R (R Z5786 u60 60) u96 96) u124 124),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z934 u86 86),(R u49 Z2902 49),(R (R Z7599 u30 30) u94 94),(R Z934 u86 86)⟩,⟨Z1772,Z3675,Z1772,Z1772⟩,⟨Z2083,(R (R (R Z5184 u60 60) u78 78) u124 124),Z2083,Z2083⟩⟩,⟨⟨Z459,Z2485,(R (R (R Z5851 u60 60) u124 124) u127 127),Z459⟩,⟨(R u22 Z1114 22),(R u45 Z3115 45),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1885,Z3873,Z1885,Z1885⟩,⟨(R u43 Z2218 43),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u107 Z2275 107),(R (R Z5640 u60 60) u124 124),(R u65 Z62 65)⟩,⟨Z603,(R u22 Z2750 22),(R (R Z6973 u30 30) u94 94),Z603⟩,⟨Z1317,Z3395,Z1317,Z1317⟩,⟨Z1993,(R (R Z4612 u60 60) u124 124),Z1993,Z1993⟩⟩,⟨⟨Z176,(R u45 Z2331 45),(R Z5759 u96 96),Z176⟩,⟨(R (R Z748 u16 16) u31 31),(R u87 Z2829 87),(R Z7308 u16 16),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z3581,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u8 Z2059 8),(R (R Z5064 u78 78) u79 79),(R u8 Z2059 8),(R u8 Z2059 8)⟩⟩,⟨⟨(R u8 Z309 8),(R u45 (R u43 Z2395 43) 45),(R (R Z5808 u60 60) u124 124),(R u8 Z309 8)⟩,⟨Z1037,Z2965,(R (R Z7656 u30 30) u94 94),Z1037⟩,⟨Z1781,Z3733,Z1781,Z1781⟩,⟨Z2092,(R (R Z5198 u79 79) u96 96),Z2092,Z2092⟩⟩,⟨⟨Z489,(R u113 Z2521 113),(R (R (R Z5861 u60 60) u124 124) u127 127),Z489⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (R Z3181 u30 30) u64 64),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1890,Z3878,Z1890,Z1890⟩,⟨(R u43 Z2224 43),(R Z5380 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 Z2301 45),(R (R Z5710 u93 93) u96 96),(R u65 Z67 65)⟩,⟨Z615,Z2772,(R (R Z7007 u30 30) u94 94),Z615⟩,⟨(R Z1356 u94 94),Z3452,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2022,(R (R Z4698 u60 60) u124 124),Z2022,Z2022⟩⟩,⟨⟨(R u65 Z225 65),(R u45 Z2337 45),(R (R (R Z5765 u60 60) u96 96) u124 124),(R u65 Z225 65)⟩,⟨(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96),(R Z2865 u64 64),(R (R Z7425 u30 30) u94 94),(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3613,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u8 Z2065 8),(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩⟩,⟨⟨(R u8 Z357 8),(R Z2457 u16 16),(R (R Z5829 u60 60) u124 124),(R u8 Z357 8)⟩,⟨(R u22 Z1098 22),Z2991,(R (R Z7739 u30 30) u94 94),(R u22 Z1098 22)⟩,⟨(R u107 Z1827 107),Z3762,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2203,(R (R Z5268 u79 79) u96 96),Z2203,Z2203⟩⟩,⟨⟨(R Z508 u78 78),(R u113 Z2557 113),(R (R Z5869 u60 60) u124 124),(R Z508 u78 78)⟩,⟨(R u8 Z1220 8),Z3186,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 Z1931 109),Z3882,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u107 Z2238 107),(R (R Z5412 u60 60) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u43 Z2247 43),(R Z5609 u96 96),(R u65 Z22 65)⟩,⟨(R u107 (R u91 Z548 91) 107),Z2673,(R (R Z6850 u30 30) u94 94),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1305 u93 93),(R Z3237 u31 31),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z1975,(R (R (R Z4180 u60 60) u78 78) u124 124),Z1975,Z1975⟩⟩,⟨⟨Z87,(R u109 Z2315 109),(R (R (R Z5740 u60 60) u93 93) u124 124),Z87⟩,⟨(R Z693 u16 16),Z2795,(R (R Z7193 u30 30) u94 94),(R Z693 u16 16)⟩,⟨Z1430,Z3462,Z1430,Z1430⟩,⟨Z2048,(R (R (R Z4728 u60 60) u124 124) u127 127),Z2048,Z2048⟩⟩,⟨⟨(R u22 (R u8 Z261 8) 22),(R u109 Z2358 109),(R Z5777 u96 96),(R u22 (R u8 Z261 8) 22)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2880,(R (R Z7459 u30 30) u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,Z3619,Z1768,Z1768⟩,⟨Z2078,(R (R (R Z5169 u60 60) u78 78) u124 124),Z2078,Z2078⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z2482,(R (R Z5844 u60 60) u124 124),(R (R u8 Z379 8) u16 16)⟩,⟨(R u22 Z1107 22),(R u107 (R u91 Z3041 91) 107),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u22 Z1107 22)⟩,⟨Z1856,Z3830,Z1856,Z1856⟩,⟨(R u43 Z2214 43),(R (R (R Z5300 u60 60) u79 79) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z2270 107),(R (R (R Z5614 u60 60) u96 96) u124 124),(R u65 Z30 65)⟩,⟨(R Z587 u16 16),(R u113 Z2726 113),(R (R (R Z6923 u16 16) u30 30) u94 94),(R Z587 u16 16)⟩,⟨Z1311,(R (R (R Z3315 u96 96) u124 124) u127 127),Z1311,Z1311⟩,⟨Z1988,(R Z4558 u96 96),Z1988,Z1988⟩⟩,⟨⟨(R u8 Z159 8),(R u109 Z2328 109),(R (R (R (R Z5751 u60 60) u93 93) u124 124) u127 127),(R u8 Z159 8)⟩,⟨(R (R Z697 u16 16) u30 30),Z2819,(R (R Z7263 u30 30) u94 94),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 Z1447 91),Z3467,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2054,(R (R Z5044 u60 60) u124 124),Z2054,Z2054⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R u45 (R u43 Z2383 43) 45),(R (R (R (R Z5787 u60 60) u96 96) u124 124) u127 127),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R Z960 u27 27),(R u113 Z2924 113),(R (R Z7601 u30 30) u94 94),(R Z960 u27 27)⟩,⟨Z1774,Z3680,Z1774,Z1774⟩,⟨Z2086,(R (R (R Z5187 u60 60) u78 78) u124 124),Z2086,Z2086⟩⟩,⟨⟨Z471,(R u113 Z2508 113),(R (R Z5854 u60 60) u124 124),Z471⟩,⟨(R u95 (R u87 Z1176 87) 95),(R u45 Z3121 45),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1886,Z3874,Z1886,Z1886⟩,⟨(R u43 Z2221 43),(R (R (R (R Z5311 u60 60) u79 79) u124 124) u127 127),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u107 Z2277 107),(R (R Z5644 u60 60) u124 124),(R u65 Z63 65)⟩,⟨Z608,(R u22 Z2754 22),(R (R Z6992 u30 30) u94 94),Z608⟩,⟨Z1322,Z3432,Z1322,Z1322⟩,⟨Z2018,(R (R Z4640 u60 60) u124 124),Z2018,Z2018⟩⟩,⟨⟨Z187,(R u45 Z2332 45),(R (R Z5760 u96 96) u127 127),Z187⟩,⟨(R (R Z749 u16 16) u31 31),(R u87 Z2832 87),(R (R (R Z7366 u16 16) u30 30) u94 94),(R (R Z749 u16 16) u31 31)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z3589,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2061,(R (R (R (R Z5070 u60 60) u78 78) u79 79) u124 124),Z2061,Z2061⟩⟩,⟨⟨(R u87 Z342 87),(R u109 (R u107 Z2409 107) 109),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u87 Z342 87)⟩,⟨Z1038,Z2978,(R (R Z7688 u30 30) u94 94),Z1038⟩,⟨(R u43 Z1789 43),Z3735,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5205 u60 60) u79 79) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z500,(R u113 Z2553 113),(R (R Z5863 u60 60) u124 124),Z500⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (R Z3182 u30 30) u64 64),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u45 Z1892 45),Z3879,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z2228 107),(R (R Z5381 u96 96) u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 Z2309 45),(R (R Z5713 u93 93) u96 96),(R u65 Z68 65)⟩,⟨(R u45 Z622 45),Z2774,(R (R (R Z7008 u30 30) u64 64) u94 94),(R u45 Z622 45)⟩,⟨(R u91 Z1410 91),Z3455,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2043,(R (R Z4700 u60 60) u124 124),Z2043,Z2043⟩⟩,⟨⟨(R u65 Z226 65),(R u45 Z2338 45),(R Z5766 u96 96),(R u65 Z226 65)⟩,⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z2866 u64 64),(R (R Z7435 u30 30) u94 94),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3614,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u8 Z2068 8),(R (R Z5148 u78 78) u96 96),(R u8 Z2068 8),(R u8 Z2068 8)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z2458 u16 16) u64 64),(R (R Z5832 u60 60) u124 124),(R u8 Z363 8)⟩,⟨(R u22 Z1099 22),(R Z2994 u124 124),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u22 Z1099 22)⟩,⟨(R u107 Z1828 107),Z3763,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2204,(R (R (R (R Z5274 u60 60) u79 79) u96 96) u124 124),Z2204,Z2204⟩⟩,⟨⟨(R Z510 u78 78),(R u113 Z2558 113),(R (R (R Z5870 u60 60) u124 124) u127 127),(R Z510 u78 78)⟩,⟨(R u8 Z1221 8),Z3195,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1966,Z3884,Z1966,Z1966⟩,⟨(R u107 Z2239 107),(R (R Z5415 u60 60) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z2249 43),(R Z5610 u96 96),(R u65 Z23 65)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u49 Z2694 49),(R (R Z6851 u30 30) u94 94),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1307,Z3304,Z1307,Z1307⟩,⟨Z1982,(R (R (R Z4242 u60 60) u79 79) u124 124),Z1982,Z1982⟩⟩,⟨⟨(R u1 Z100 1),(R u109 Z2316 109),(R (R (R Z5744 u60 60) u93 93) u124 124),(R u1 Z100 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z2810 u23 23),(R (R Z7229 u30 30) u94 94),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1437 u27 27) u60 60),Z3463,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2049,(R (R (R Z4934 u60 60) u79 79) u124 124),Z2049,Z2049⟩⟩,⟨⟨(R u8 Z262 8),(R u109 Z2360 109),(R (R (R Z5780 u60 60) u96 96) u124 124),(R u8 Z262 8)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2881,(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,Z3620,Z1769,Z1769⟩,⟨Z2080,(R (R (R Z5175 u60 60) u78 78) u124 124),Z2080,Z2080⟩⟩,⟨⟨(R u65 Z437 65),Z2483,(R (R Z5847 u60 60) u124 124),(R u65 Z437 65)⟩,⟨(R u22 Z1108 22),(R u107 (R u91 Z3045 91) 107),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1862,Z3861,Z1862,Z1862⟩,⟨(R u43 Z2216 43),(R (R (R Z5304 u60 60) u79 79) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z2272 107),(R Z5615 u96 96),(R u65 Z32 65)⟩,⟨(R Z588 u16 16),Z2734,(R (R Z6937 u30 30) u94 94),(R Z588 u16 16)⟩,⟨Z1315,Z3392,Z1315,Z1315⟩,⟨Z1990,(R Z4560 u96 96),Z1990,Z1990⟩⟩,⟨⟨(R u8 Z160 8),Z2329,(R Z5753 u96 96),(R u8 Z160 8)⟩,⟨(R Z746 u16 16),(R u87 Z2820 87),(R (R (R Z7264 u30 30) u64 64) u94 94),(R Z746 u16 16)⟩,⟨(R (R Z1489 u30 30) u31 31),Z3506,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u8 Z2056 8),(R (R Z5048 u60 60) u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R u45 (R u43 Z2393 43) 45),(R (R Z5793 u60 60) u124 124),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u91 (R u87 Z967 87) 91),(R u113 Z2937 113),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1775,Z3683,Z1775,Z1775⟩,⟨Z2087,(R (R (R Z5190 u60 60) u78 78) u124 124),Z2087,Z2087⟩⟩,⟨⟨Z472,(R u113 Z2509 113),(R (R Z5857 u60 60) u124 124),Z472⟩,⟨(R u87 Z1186 87),(R u109 Z3137 109),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1888,Z3875,Z1888,Z1888⟩,⟨(R u43 Z2222 43),(R Z5374 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z2299 45),(R (R Z5647 u60 60) u124 124),(R u65 Z65 65)⟩,⟨Z613,Z2763,(R (R Z7003 u30 30) u94 94),Z613⟩,⟨Z1327,Z3434,Z1327,Z1327⟩,⟨Z2020,(R (R Z4664 u60 60) u124 124),Z2020,Z2020⟩⟩,⟨⟨(R Z190 u72 72),(R u45 Z2333 45),(R Z5761 u96 96),(R Z190 u72 72)⟩,⟨(R (R (R (R Z824 u72 72) u78 78) u79 79) u96 96),Z2840,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R (R (R (R Z824 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z3591,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u8 Z2062 8),(R (R Z5078 u78 78) u96 96),(R u8 Z2062 8),(R u8 Z2062 8)⟩⟩,⟨⟨(R u87 Z345 87),(R u109 (R u107 Z2419 107) 109),(R (R Z5820 u60 60) u124 124),(R u87 Z345 87)⟩,⟨(R (R Z1093 u86 86) u93 93),Z2982,(R (R Z7703 u30 30) u94 94),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u107 Z1815 107),Z3758,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5244 u60 60) u79 79) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z501,(R u113 Z2554 113),(R (R Z5866 u60 60) u124 124),Z501⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z3184 u30 30) u64 64),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u109 Z1918 109),Z3880,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u107 Z2229 107),(R (R Z5405 u60 60) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 Z2310 45),(R (R (R (R Z5714 u60 60) u93 93) u96 96) u124 124),(R u65 Z69 65)⟩,⟨(R u45 Z628 45),Z2777,(R (R Z7109 u30 30) u94 94),(R u45 Z628 45)⟩,⟨Z1413,Z3456,Z1413,Z1413⟩,⟨Z2044,(R (R Z4712 u60 60) u124 124),Z2044,Z2044⟩⟩,⟨⟨(R u65 Z227 65),(R u45 Z2339 45),(R (R (R Z5771 u60 60) u96 96) u124 124),(R u65 Z227 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2868,(R (R Z7444 u30 30) u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3615,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u8 Z2069 8),(R (R Z5149 u78 78) u96 96),(R u8 Z2069 8),(R u8 Z2069 8)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z2459 u16 16) u64 64),(R (R Z5835 u60 60) u124 124),(R u8 Z369 8)⟩,⟨(R u22 Z1101 22),(R Z2995 u124 124),(R (R Z7777 u30 30) u94 94),(R u22 Z1101 22)⟩,⟨Z1833,Z3764,Z1833,Z1833⟩,⟨Z2205,(R (R (R Z5282 u60 60) u79 79) u124 124),Z2205,Z2205⟩⟩,⟨⟨(R Z511 u78 78),(R u49 Z2588 49),(R (R (R Z5872 u60 60) u124 124) u127 127),(R Z511 u78 78)⟩,⟨(R u87 Z1234 87),(R (R Z3234 u31 31) u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1967,Z3885,Z1967,Z1967⟩,⟨(R u107 Z2241 107),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10601 ok10601)
