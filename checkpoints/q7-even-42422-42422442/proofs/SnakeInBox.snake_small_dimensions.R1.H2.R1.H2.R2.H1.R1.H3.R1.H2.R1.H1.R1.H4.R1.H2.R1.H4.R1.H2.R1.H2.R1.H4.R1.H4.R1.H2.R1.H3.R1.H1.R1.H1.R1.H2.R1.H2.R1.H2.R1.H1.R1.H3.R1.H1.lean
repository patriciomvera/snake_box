import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s10144 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 1728711) (lf 127554087092280) (lf 1161938600137375748)) (node (lf 1237015) (lf 15503777959) (lf 1237015) (lf 1237015)) (node (lf 1409168) (lf 3326211) (lf 1409168) (lf 1409168)) (node (lf 1630279) (lf 100065759117336) (lf 1630279) (lf 1630279))) (node (node (lf 22541666230281) (lf 104576584825608356753915930) (lf 22541666230281) (lf 22541666230281)) (node (lf 1261056277933662230) (lf 139104127639757) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 16443154597) (lf 3359031) (lf 16443154597) (lf 16443154597)) (node (lf 5302231115) (lf 102265856147496) (lf 5302231115) (lf 5302231115))) (node (node (lf 112711552868493) (lf 16980353237) (lf 112711552868493) (lf 112711552868493)) (node (lf 156136825372684) (lf 16980549875) (lf 156136825372684) (lf 156136825372684)) (node (lf 138001528627387) (lf 3424597) (lf 138001528627387) (lf 138001528627387)) (node (lf 8781650092566125297806) (lf 1835104) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 14026940559) (lf 1925351) (lf 14026940559) (lf 14026940559)) (node (lf 99517413531813) (lf 16510779624) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911309471) (lf 3416479) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709085556937) (lf 138550948364346) (lf 123709085556937) (lf 123709085556937)))) (node (node (node (lf 1204363) (lf 1108007568218308758) (lf 130854501482606) (lf 1204363)) (node (lf 10671562903) (lf 15638257865) (lf 10671562903) (lf 10671562903)) (node (lf 102816619602099) (lf 3522833) (lf 102816619602099) (lf 102816619602099)) (node (lf 1035941177416278150) (lf 92369580261406) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 92919001391241) (lf 9224371956932425629850) (lf 92919001391241) (lf 92919001391241)) (node (lf 1269787) (lf 1135037413930598604) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161190) (lf 3473729) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15772246155) (lf 123156577386536) (lf 15772246155) (lf 15772246155))) (node (node (lf 87420906365063) (lf 778271) (lf 87420906365063) (lf 87420906365063)) (node (lf 88521357615247) (lf 16980549845) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 3408225) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5436448841) (lf 109963242962996) (lf 5436448841) (lf 5436448841))) (node (node (lf 1466515) (lf 16443580645) (lf 1466515) (lf 1466515)) (node (lf 127005875314855) (lf 16980598971) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819284126) (lf 3383707) (lf 12819284126) (lf 12819284126)) (node (lf 696403) (lf 138552156323916) (lf 696403) (lf 696403)))) (node (node (node (lf 1613957) (lf 6510288969) (lf 1613957) (lf 1613957)) (node (lf 12282159251) (lf 1049465172316979368) (lf 12282159251) (lf 12282159251)) (node (lf 133603213631667) (lf 3391773) (lf 133603213631667) (lf 133603213631667)) (node (lf 99135754527527676485861384) (lf 100066161770526) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 7379382255801213173892) (lf 6241820749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10671579283) (lf 202317388120144) (lf 10671579283) (lf 10671579283)) (node (lf 3825655861) (lf 3408201) (lf 3825655861) (lf 3825655861)) (node (lf 130306960629957) (lf 112161729380396) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 711647915559436422) (lf 12986944728738600517712) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8191210140627843072142) (lf 139104664461525) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 3514795) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223433) (lf 102266795671606) (lf 6510223433) (lf 6510223433))) (node (node (lf 12147957893) (lf 15906676933) (lf 12147957893) (lf 12147957893)) (node (lf 57728185999399) (lf 1711436586065756268) (lf 57728185999399) (lf 57728185999399)) (node (lf 21475344440) (lf 100065222246416) (lf 21475344440) (lf 21475344440)) (node (lf 1744981) (lf 103365100175396) (lf 1744981) (lf 1744981)))) (node (node (node (lf 13356032135) (lf 761883) (lf 13356032135) (lf 13356032135)) (node (lf 1253401) (lf 1941613) (lf 1253401) (lf 1253401)) (node (lf 64325255864357) (lf 3359007) (lf 64325255864357) (lf 64325255864357)) (node (lf 1044945627757707400) (lf 123155906297886) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 13624270987) (lf 1024093) (lf 13624270987) (lf 13624270987)) (node (lf 12550627467) (lf 2007157) (lf 12550627467) (lf 12550627467)) (node (lf 3825639465) (lf 3457357) (lf 3825639465) (lf 3825639465)) (node (lf 100948774286038799349235726) (lf 1638472) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 1225023080250851340) (lf 15101206689) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 123705863954577) (lf 2023607) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564735) (lf 3457393) (lf 1564735) (lf 1564735)) (node (lf 123709085573325) (lf 123157516910646) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 98966248243332) (lf 1892455) (lf 98966248243332) (lf 98966248243332)) (node (lf 1342130966965346314) (lf 9335178535360133824700) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 117111747322053) (lf 92369177608216) (lf 117111747322053) (lf 117111747322053)) (node (lf 729159) (lf 103365502828586) (lf 729159) (lf 729159))))) (node (node (node (node (lf 1138821) (lf 2023623) (lf 129753110380600) (lf 1138821)) (node (lf 2080579607) (lf 1908841) (lf 2080579607) (lf 2080579607)) (node (lf 1376400) (lf 3350935) (lf 1376400) (lf 1376400)) (node (lf 13893181639) (lf 102264782405656) (lf 13893181639) (lf 13893181639))) (node (node (lf 40133852274697) (lf 1810635) (lf 40133852274697) (lf 40133852274697)) (node (lf 1261056277933662216) (lf 139104127639725) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 1098981675319574692) (lf 3375425) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 13893214411) (lf 109962437656616) (lf 13893214411) (lf 13893214411))) (node (node (lf 1171471) (lf 16980353229) (lf 1171471) (lf 1171471)) (node (lf 19059671052) (lf 16443662549) (lf 19059671052) (lf 19059671052)) (node (lf 105015911276715) (lf 3359067) (lf 105015911276715) (lf 105015911276715)) (node (lf 1712209) (lf 2064508) (lf 1712209) (lf 1712209))) (node (node (lf 1204243) (lf 1990887) (lf 1204243) (lf 1204243)) (node (lf 1026915284316102788) (lf 8389615675) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819316918) (lf 3441021) (lf 12819316918) (lf 12819316918)) (node (lf 123709085556881) (lf 112163608428616) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 80273610948740) (lf 6510288981) (lf 134153036365940) (lf 80273610948740)) (node (lf 10268893319) (lf 15638257833) (lf 10268893319) (lf 10268893319)) (node (lf 133602945179827) (lf 3408153) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535120437257) (lf 94568603549726) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 110511187435657) (lf 6510321749) (lf 110511187435657) (lf 110511187435657)) (node (lf 253979) (lf 16040935654) (lf 253979) (lf 253979)) (node (lf 1107989974220161174) (lf 3506497) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 100344237589254090412032012) (lf 138549740404776) (lf 100344237589254090412032012) (lf 100344237589254090412032012))) (node (node (lf 113810124972175) (lf 1843423) (lf 113810124972175) (lf 113810124972175)) (node (lf 8191075032088930599054) (lf 16980549813) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150619963546) (lf 3440993) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510223437) (lf 112162266251316) (lf 6510223437) (lf 6510223437))) (node (node (lf 12147957907) (lf 15638241477) (lf 12147957907) (lf 12147957907)) (node (lf 126456052375686) (lf 16846315707) (lf 126456052375686) (lf 126456052375686)) (node (lf 21475344440) (lf 83572547584016) (lf 21475344440) (lf 21475344440)) (node (lf 1745107) (lf 12617777235) (lf 1745107) (lf 1745107)))) (node (node (node (lf 9597689991) (lf 6510288921) (lf 9597689991) (lf 9597689991)) (node (lf 10671546503) (lf 7449960491) (lf 10671546503) (lf 10671546503)) (node (lf 1089973376486105234) (lf 3440925) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 128106595147973) (lf 102265185058846) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 1138699) (lf 761941) (lf 1138699) (lf 1138699)) (node (lf 10671579275) (lf 16443662515) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813337) (lf 3424585) (lf 31339772813337) (lf 31339772813337)) (node (lf 8707800064226900869260) (lf 1474612) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 927820697673220230) (lf 1585320401457348696) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8191210140077751713934) (lf 9298262528114529304756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 3539297) (lf 139100906021037) (lf 139100906021037)) (node (lf 53331750363153) (lf 109963377180726) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 14295441541) (lf 16443547845) (lf 14295441541) (lf 14295441541)) (node (lf 57728185999397) (lf 1711436586065756252) (lf 57728185999397) (lf 57728185999397)) (node (lf 2621496) (lf 102264245534736) (lf 2621496) (lf 2621496)) (node (lf 12544200349672429731908) (lf 1044925284241702948) (lf 12544200349672429731908) (lf 12544200349672429731908)))) (node (node (node (lf 1122313) (lf 1007691) (lf 1122313) (lf 1122313)) (node (lf 31337759301641) (lf 8389501035) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058227) (lf 3408159) (lf 12685058227) (lf 12685058227)) (node (lf 1044949476249747592) (lf 138549069316126) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 1155085) (lf 15101305045) (lf 1155085) (lf 1155085)) (node (lf 19059130380) (lf 68727329415221) (lf 19059130380) (lf 19059130380)) (node (lf 3825639449) (lf 3490125) (lf 3825639449) (lf 3825639449)) (node (lf 131405666967695) (lf 1671244) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 1225023080250851336) (lf 1013431976714698912) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 123705863905425) (lf 16577880247) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341815) (lf 3482023) (lf 4228341815) (lf 4228341815)) (node (lf 123709085573321) (lf 138550679928886) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 116560313385106) (lf 16577798375) (lf 116560313385106) (lf 116560313385106)) (node (lf 129205167038635) (lf 2072801) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377215173) (lf 102264782405656) (lf 125908377215173) (lf 125908377215173)) (node (lf 974937) (lf 103366039699506) (lf 974937) (lf 974937))))) (node (node (node (node (lf 1204357) (lf 1630359) (lf 104466222415934) (lf 1204357)) (node (lf 3691192343) (lf 7047258185) (lf 3691192343) (lf 3691192343)) (node (lf 32439284441139) (lf 3408145) (lf 32439284441139) (lf 32439284441139)) (node (lf 15503794375) (lf 112160387203096) (lf 15503794375) (lf 15503794375))) (node (node (lf 84122371432583) (lf 1810587) (lf 84122371432583) (lf 84122371432583)) (node (lf 10805780617) (lf 139104127590605) (lf 10805780617) (lf 10805780617)) (node (lf 93696104730989123407855638) (lf 3408193) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15772262603) (lf 112161460944936) (lf 15772262603) (lf 15772262603))) (node (node (lf 43432789811215) (lf 794719) (lf 43432789811215) (lf 43432789811215)) (node (lf 10551960965571011592206) (lf 16443662517) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276699) (lf 3490139) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510223439) (lf 100067638165556) (lf 6510223439) (lf 6510223439))) (node (node (lf 1237139) (lf 1990891) (lf 1237139) (lf 1237139)) (node (lf 1026919682362613892) (lf 16980599027) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 105015844192414) (lf 3506557) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709085524113) (lf 138551887888456) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 1122437) (lf 5973385289) (lf 114361826410552) (lf 1122437)) (node (lf 12282175639) (lf 15638241449) (lf 12282175639) (lf 12282175639)) (node (lf 133603213615283) (lf 3424537) (lf 133603213615283) (lf 133603213615283)) (node (lf 99135754527527676485877828) (lf 1294366) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 110512261177481) (lf 6510321741) (lf 110512261177481) (lf 110512261177481)) (node (lf 221195) (lf 16040935630) (lf 221195) (lf 221195)) (node (lf 1107986125593821334) (lf 3522881) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 100344827939109294114947084) (lf 1409068) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 113810124955787) (lf 1827023) (lf 113810124955787) (lf 113810124955787)) (node (lf 8191210140627843104918) (lf 16443547861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224218816401005428890) (lf 3473761) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53331750395921) (lf 123157382692916) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 14295441555) (lf 15638241445) (lf 14295441555) (lf 14295441555)) (node (lf 31338833174565) (lf 16846250171) (lf 31338833174565) (lf 31338833174565)) (node (lf 21475344440) (lf 1179664) (lf 21475344440) (lf 21475344440)) (node (lf 1990867) (lf 747687708834709540) (lf 1990867) (lf 1990867)))) (node (node (node (lf 13355786375) (lf 5973286937) (lf 13355786375) (lf 13355786375)) (node (lf 12282224791) (lf 16846266603) (lf 12282224791) (lf 12282224791)) (node (lf 31339638579237) (lf 3473693) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912455614601) (lf 109961766567966) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 10403045515) (lf 8389369933) (lf 10403045515) (lf 10403045515)) (node (lf 12550660251) (lf 16846315699) (lf 12550660251) (lf 12550660251)) (node (lf 3825655849) (lf 3457353) (lf 3825655849) (lf 3825655849)) (node (lf 8707854107422429315212) (lf 1490998) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 9346855575561) (lf 1585320401457348688) (lf 9346855575561) (lf 9346855575561)) (node (lf 88521357598865) (lf 2023667) (lf 88521357598865) (lf 88521357598865)) (node (lf 138551150198964) (lf 3228003) (lf 138551150198964) (lf 138551150198964)) (node (lf 5436416017) (lf 112162400469046) (lf 5436416017) (lf 5436416017))) (node (node (lf 14295670937) (lf 16443547813) (lf 14295670937) (lf 14295670937)) (node (lf 128104447402149) (lf 1711436586065690716) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 109960827043856) (lf 1613893) (lf 1613893)) (node (lf 12544308438262711230546) (lf 91270202982438) (lf 12544308438262711230546) (lf 12544308438262711230546)))) (node (node (node (lf 13745036271623) (lf 614427) (lf 13745036271623) (lf 13745036271623)) (node (lf 1261038683667218440) (lf 8389501005) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12148170917) (lf 3490079) (lf 12148170917) (lf 12148170917)) (node (lf 1044949476249731208) (lf 1376296) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 3020038157) (lf 15101305037) (lf 3020038157) (lf 3020038157)) (node (lf 156136825372684) (lf 68727329300533) (lf 156136825372684) (lf 156136825372684)) (node (lf 3825541145) (lf 3359055) (lf 3825541145) (lf 3825541145)) (node (lf 113813078204559) (lf 1687630) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 1225023080250834952) (lf 1594336947366314084) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 123156108132496) (lf 2023657) (lf 123156108132496) (lf 123156108132496)) (node (lf 4228341791) (lf 3449251) (lf 4228341791) (lf 4228341791)) (node (lf 114912858284177) (lf 109963645616186) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 116560313335940) (lf 15638257863) (lf 116560313335940) (lf 116560313335940)) (node (lf 8707709974640019669132) (lf 2064608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 125908377247941) (lf 109961363914776) (lf 125908377247941) (lf 125908377247941)) (node (lf 729111) (lf 12617777208) (lf 729111) (lf 729111))))) (node (node (node (node (lf 1204359) (lf 2023575) (lf 127555966599272) (lf 1204359)) (node (lf 3691241495) (lf 7047028777) (lf 3691241495) (lf 3691241495)) (node (lf 63225610018867) (lf 3457297) (lf 63225610018867) (lf 63225610018867)) (node (lf 15503843527) (lf 123155503644696) (lf 15503843527) (lf 15503843527))) (node (node (lf 84122371432581) (lf 1728667) (lf 84122371432581) (lf 84122371432581)) (node (lf 87971199107208) (lf 139104127393965) (lf 87971199107208) (lf 87971199107208)) (node (lf 855784546461073558) (lf 3440961) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772278987) (lf 113260972589096) (lf 15772278987) (lf 15772278987))) (node (node (lf 87420906365067) (lf 778319) (lf 87420906365067) (lf 87420906365067)) (node (lf 10551960982613777399830) (lf 139104664576181) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001528610995) (lf 3375457) (lf 138001528610995) (lf 138001528610995)) (node (lf 53331750395977) (lf 102266661453876) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 1269907) (lf 133056612319460) (lf 1269907) (lf 1269907)) (node (lf 100616656707719) (lf 16980599019) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819316894) (lf 3539325) (lf 12819316894) (lf 12819316894)) (node (lf 1008921229322158224) (lf 113263388508236) (lf 1008921229322158224) (lf 1008921229322158224)))) (node (node (node (lf 1351813) (lf 5973385241) (lf 1351813) (lf 1351813)) (node (lf 10671546515) (lf 15638012073) (lf 10671546515) (lf 10671546515)) (node (lf 102816619585683) (lf 3375389) (lf 102816619585683) (lf 102816619585683)) (node (lf 99135754527527676485877768) (lf 98966650126366) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 110512261243017) (lf 794717) (lf 110512261243017) (lf 110512261243017)) (node (lf 483355) (lf 16040902862) (lf 483355) (lf 483355)) (node (lf 1107989974220062870) (lf 3547567) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 130305886871749) (lf 109962706092076) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 113810124955783) (lf 1826975) (lf 113810124955783) (lf 113810124955783)) (node (lf 8191210140627843104910) (lf 16443416757) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 3490145) (lf 103916399665325) (lf 103916399665325)) (node (lf 5436448785) (lf 138550545711156) (lf 5436448785) (lf 5436448785))) (node (node (lf 14295670931) (lf 16443613413) (lf 14295670931) (lf 14295670931)) (node (lf 57727112241189) (lf 2072701) (lf 57727112241189) (lf 57727112241189)) (node (lf 2621502) (lf 98965710602256) (lf 2621502) (lf 2621502)) (node (lf 1728659) (lf 90170691354660) (lf 1728659) (lf 1728659)))) (node (node (node (lf 13355835527) (lf 1007709) (lf 13355835527) (lf 13355835527)) (node (lf 12282159239) (lf 15906726091) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864371) (lf 3522845) (lf 64325255864371) (lf 64325255864371)) (node (lf 1044949476249747652) (lf 112160789856286) (lf 1044949476249747652) (lf 1044949476249747652))) (node (node (lf 11476787339) (lf 761933) (lf 11476787339) (lf 11476787339)) (node (lf 12550627475) (lf 9224480056519836713138) (lf 12550627475) (lf 12550627475)) (node (lf 3825655833) (lf 3391821) (lf 3825655833) (lf 3825655833)) (node (lf 8707854109071898083468) (lf 1523770) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 44531361882121) (lf 1585320401457315920) (lf 44531361882121) (lf 44531361882121)) (node (lf 123705863954585) (lf 2023655) (lf 123705863954585) (lf 123705863954585)) (node (lf 138551150198956) (lf 3342691) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510223377) (lf 113261912113206) (lf 6510223377) (lf 6510223377))) (node (node (lf 14295670917) (lf 15369543845) (lf 14295670917) (lf 14295670917)) (node (lf 1044928033423917192) (lf 1711436585663037532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 46734412161093) (lf 86871619387416) (lf 46734412161093) (lf 46734412161093)) (node (lf 1098999269653364932) (lf 1044926383753330726) (lf 1098999269653364932) (lf 1098999269653364932)))) (node (node (node (lf 13745036271621) (lf 1007643) (lf 13745036271621) (lf 13745036271621)) (node (lf 1261056275853262856) (lf 8389500973) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16443154611) (lf 3244331) (lf 16443154611) (lf 16443154611)) (node (lf 1663051) (lf 100066832859176) (lf 1663051) (lf 1663051))) (node (node (lf 5167521805) (lf 14832804045) (lf 5167521805) (lf 5167521805)) (node (lf 19059671066) (lf 68727329169461) (lf 19059671066) (lf 19059671066)) (node (lf 1531963) (lf 3391829) (lf 1531963) (lf 1531963)) (node (lf 8191291231262545068174) (lf 1736788) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 9731956873) (lf 1990885) (lf 9731956873) (lf 9731956873)) (node (lf 123156108083344) (lf 2007273) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228309023) (lf 3391869) (lf 4228309023) (lf 4228309023)) (node (lf 123709085573265) (lf 112162668904506) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 116560313385092) (lf 15638257831) (lf 116560313385092) (lf 116560313385092)) (node (lf 11611218065) (lf 3252619) (lf 11611218065) (lf 11611218065)) (node (lf 1026932878649892996) (lf 1245208) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 581655) (lf 104464342564920) (lf 581655) (lf 581655))))))
set_option maxRecDepth 524288 in
private def p10144 : Prog := (q (q (ReplayFast.packedGroup 6 0xc740634217853a08e401f81cf01820c5418b833706ce085a11ac0410365081e171820705e5079611e81d903b905a60f282a8829b057411a414b829a05a40a5440d801e03921afc15f02ba0f4212ec46f072508d611a825d040f081c0b741db83b60d7a10dc40d07f9085e17a8217043511ce14e82f0881b0964206446f82ba11ba238c08d005108c60ef81dc82ef08c40bb446f82b60e42128c23504b9031604280c4832308340c840a382c2028a115c20b04560942198c417043e0cc2236c0b5049e0ba41218228886f02d4065402581aa0224053843700491186115820b08c111ae11d843e868b053c0708122851b0a2c14642f7841e0d12178c2f1042e0bda0b4c10902d1117e0af83b4886b059c0954319863205ba037c0e700dd10ae06d825a883b0904164843e86d3090c215403580ce00d400540c9845e10d41294051819200d4028421986120d4a02ec03f00b9030e099843c817702ec10c80c28127024c21f40cf887e01a4049c01100f1011e0478047011e0344067809308390d9605a80ce811f02c404780cc85a7020c122427d810a091213dc09306d1097614e82e305e908861108364839309f413d8208832307240c840a1810a02820bbc17708a504460eb825480ff08bc22f407b805e066a002c07f000a01ea00ec11102120b4a000c25d003a0002234c2330156109c0244133855e0122062c1330141028e05a80a2808b0114062446784e205fa026c0b3009a032a232c0ab018d118e0c4820888c3117c157825284070c4419f82028437086c0d6445f815602fa168c1a105a1117616a81ec838f08ac10581c702ee094222dc2e902a20be2014c029014d116608881ec851b0a3413344478112029a0c8c177046206442294445866e0c5221dc28f051a05fa018c013006110ae173822882170b6c08581ec81a702d40694429801201e20c1c1a50451024604b8090805b00b4147818284a3114c20c834904a10da6047800a86c7032c05a8162840711341794199851e080c0cc436186c60bca1adc15901a50476073842881eb047407a812c86b30c441a1412582120492101c20305c10d4621f807702fd0676147819c85670054104417d82fa10fa048c091001509161228444849309241594345846610aa18cc24506310d0e11c80be8673091421d4257848a095a0dcc247037109561228254818b0924062422186a2088219bc35b06710c1e1ad830686030d8419b42d186d20b42110c34504410b461a1822080030c0400040c78492031a128c24504a10ade11f835882f709040bd425b8496111a0f6c1ed056d0776125825a837f09340df41c1849a07020cdc08d014d034612780d08197093c06540cd849e0332067c24f019d04a60b0812881a7093c0694183830607740cd417b83d60b440bd4437849e10da22bc161012a04aa198c2bf06611156125823d03c2096a216c2390879105e15f841686770d941a8833a866307a411c833105e50126122842c808f011c024800a882f08e42154253848a094a1aec0d700550aae12580d705550cce1248083018d0cbe119843c85cf0b9c1728266861b0d7419941f383d210f420b81f282db0c341ae832702d90c5e197831688a707a40f9445186220c9205ec237017905c609a8170867b0cf4091444f810602820fac1e903e90cf600780e2860b0c441824309865e0c220a4c3690679028e17481510291027605181fd0139113610f8217017d1106221832686b307ac22041f786b60d620bdc17b03ed0d3e0f582c904821102035c089049e035406580a7008e01ac012432b869e0d441958172840f0cfc192406f80ee01bc0054129849e025405a80d2817b00fc05e4127834608a2092c127040e04a2015c24f0249009e01580a6804b009c012800a86430da4190432d865e0cb2225c15b02d91126011809e887708440e98250885b08bc216431986460cac1b4835106320d3c21d80c682330ff4205811907e1111e11e81e304b511161178213085a02841a5844386ba0c32219c2d705aa099a18ec31d086605ba220c17903ed10fe0f581f6887b02bc05f42b38156020c15980c6887707f4129442b83d210aa21cc2e305e505260848148886f02cc02380ca886b05b41a7843386a20caa218c2d9012a10be084812a824b058404a8124885b084c129435f8306066a19fc36106bd0cc61b1834103e906460c8833f06c20cc21a0c35d0681106e11981e9041607d420d8410885707d41a0835d062602fa213c2af017d0c461b0831086af057c207816d06320da419143038156103c159c0bf06320da418742ab811204920d4c1a904510aa6125842681730b5c05c411f80d2047c159428185b2099614782e081730a0410440b7817202dc00541b184ca0aaa0d7c1b1035e08a200cc0190411097612e830306ad0a5e1548295852a0a5c1144429812e04ba0dbc2d905c106ce0db822303650ace159811286ab01a408942ff85fe0d5412e44278476096a212c36906310cd61ad83348847092c0f582088843064c104441f85da0bac133441d8166002a20dc34908330d8419f441786820d7418942af86220d841a442ad85d20be2130c2af04c20ab220ac2a1054a099a209c1cf007e0162207c2490156103a092c0b501990416098815b020a0492207c15f081d1046122820b0456094a207c087018d06ae11681cd0355) (ReplayFast.packedGroup 6 0x8cc0348123071901a6155805f82b205bc19280c1075a017c0814041801a009c1e1837f03e20db4010810100820ae400282db02120d1404f8388808308cc020405f81c2053c19f83110406113405d82b905ea00ec1a28299028603f2020c2f7063a07d2013c3b5082e0dfa010c13d00420982007c15b076d003608f82fd0856036c006800f011a020a007c05f04660e6c18183da801b010408f82fd001a036c2158233001e0234162819b004e006c0a580ab017e0c4c1a0812107be05dc1ee400f8082047c17e800d01b6059412e840502ae0ffc007842b00d20e440a683d480d3021c09a80ff0711003e1e88087072500360f8824b01b6012c006842b046607a4099800e801b022416c806b001a03540f78069065504ce0578029077609440d0836707ae0e9c1968364801f00a40358155001e0f1a08fc3c30082047c1bf8233041e0edc12482e3065e07cc18b817506ce113c12882f5053204cc06c825b077504ce1c5839703c608d208fc04101e30f041bf8133076d020e16280a7004e006c1f483ab03220f92020c3c305fa010406e81f10106023421580db058a029c013801b01e20564119811f029503c604682d903be03c20a5c397071206441ca408380820bf40b5808306fe027e0558233041e02fc0a5839c81070dfc05582d90466083c1908083017e0cc415c8313062a0ecc14082e108860d040fb810907720a0c04f8335068a062c15883ac82d703741c6414b862604f412b405f81b6034402f844680830f0c17e80410247021c1da4041876a01041c682ab02b201ac1d982bf017205aa020c04101b2096c1da83bb053a048c1bf404187220ddc091829d053e0e5c1c581e30082052a0dec2bf04050646143819081830c4419f80c0836705640824197844e032a0aec15d06c505b609882bf02bf05cc05cc2030649026e05c81d50135054e1af837a8297083c11980a102460c2c14c8419036605d419a4123841e08cc050830b06220cfc1f6412182ba047e0558361017d046609b816d0141013e026804f0015045e0b984510179030611c80c0822b00e4104410f845e0442082c197022103ee0ae80af05c903960a980e481eb04c414640f382be0c62060c0c1043e0762000c29b0001038e0b983270886008c04e40c98262056c064844b03fa07ec082832280e30b6404682e902120544165812d02460b8413f807104da03d411180e3054603ec17c8225029503c6087800c81df08f40934039802e080411481bd007103b607680f307e903b6077840101da0fca077c0ef01e20fba007c115001e047c08c400f801e04561fe83fb022a045c205812107e106c613181b083db0e9414e83aa81cb0ba4121846e801f003c1aa825f01c9073e08681ec83470a9c12181a2835b073c14e81ac806b08bc060816f006a02a41ad44298572080a1adc04306b502f611c81cf007e0a740d680bc8657006409642038472080a01bc03700a50b0616081ec835b087410f832b0359000e001842884d309ac134843e887308bc0614431845e0ce2217c08901ae0332126c019025d06f61268201037a08a21b2c13502e50cd6107845283eb083c0fa417d847e05f2175c2430669074610881d083cf0bac0f340d381a60d9220bc20f05e704dc17980a0881b056423243f7810a04dc12243ed889a0bd206ac0d50112009a099c133065d088611c842d062e0d9c21c41a185c6091c0d0822087cf036412d402981aa00a21b1c42d06c30c44192816e86bf056c0b74357827a05ca1a6c20d082d0b1e0e482e080530224014410b858e042a157c2af037d08861108250817308542244019803202e2190c0ab05ed0abe15780bc81e70fdc07983ec820b0c84082433b8156105a0dcc1b907cd0c6605582e5845e0c6206ec0d90055007e10283248003007c00040d381be037404480d2849308cc0ae824882170b940854035845e00f401a432b86760bd20fac23303e90c761a0821f06c109d609d827501760ace188832502e509d602b826182e6110404e4035806a09520ddc1bb04c1004e0448012824309d409040398072014a045c08b056500560ca801503110b6e0b08430858b036c238423182620d5a116c243054e116a111c267083e0b14086845c8433022406b843683ff0b6409541d984720d3203ec1cb04a900360cd800d00f907060c18266816307640e0401381ae004c05841df85b210ba009c0130199063e09b844a814304dc050405984c6044a025c1df00950026003800900a500d610c80588027029c009800d00690486090840c813708540ff809b031d0816188842c839b0c3c21640b98172118a0dfc22d039a0952033c06700f1034606b808906c602c2063c28f005e076a025c04b046203641118225037e081406540b18112035c068408782be021c05580c680d701ac0588024851b0cac088416b826205aa0bec2cd02f909761af825c8463036411841e785b611620bbc20d02ed065e18e8352827304e40b94185830a065a087c10f025506d617582ed051a107c16b82e0830f061c17341a3836a06cc0d181e6886b023421a41c183460702237c2a705f1113e171834d853e0bd2093c24d024d0cde0c3820884af110c22741d183a2095a19ac10b082a0be2138c335069909be138826f087d0ac614f82b0863b0cb40b742f3888205ca060c03d0181081e0ae8206818f)) (q (ReplayFast.packedGroup 6 0xb6404a816100920932000c0010052001c13a8137047205cc01082f3008e0984191832503f20e9400d81490622012c14780bb03b601540dc40298472011c1e5400784720bcc023821507c50006006813700020ae40af400182fa08ec0f58093000e018c0328061041201240c48279026e08e40b982f3064a0c9c10a8311067e080c22183c90686113417a82bd057602740568000803b0b6c1b680b5049e0dfc167823b03d600741ed82390042011c1cf83d502fa018417081b50516073c034401d878604dc0148239008e05cc19283270622030422180bb003a0ec2014c2cf056e04dc0b982f3064a0c9c10a83110182110c05d83af003b02740a78057043500360f08179056e0b0c16f818500d1000e012824f000a000c17e83bf005202241e0800d045e10740ba802b003a00c421e831106920442018c41d02ea0b240f583d107be0b641a7820905c20f740c082830422074c2188271031900ae006822f083a0b240f5837306e210f416c831104120b841a4819303a20dd2006c075045e10740ba802b003a003421e80c906220f2c1a4834f06720f22015c37301920dba014c3c10052037c20e801102ea0b2412081eb049e00ac16c8095008a08240498067003a032c02d8039001205f40c3402b845e017c01e8311069e0172014c22f06e6030c1b5401d807e06fc1578349043a0c040d5400d81ea0f1a001c025000a0efc17e824f03d60ba405a82410452067c20e8175000602241e0822f003a003401481eb05d2090400680b5049e01ac01c820905ae0b5416c806907a9003605a824f001a0dc2014c03f0356111405d401d878208bc1b6801d009d003616c802880071074008824f03d60ba405a82410452007406f800300f200ac13d8007086e014c01c81a704120b5c16e843301d605ec13b80ed006203dc1d4800d073d01ae0d980d280d307ac0be823f083e0702030c2d70866107c0c1404f851a04c41d9404b843a0d62024c12705da107c2198336808f00fc0d68216808b1074164824103d6093c16c8095021606dc0e4826b08420b9c133829106a20bac0d2811b06d204b4059806e80770b640f58281049900760a882cf016a07ac12782e9003a090420e81af05590096022802505f6012c06c8035077608dc024804702aa0fac1e183b7015e0734171803b0779011e0228025006a012406c823b02d20b3c1a8826900ee011c0db8162809303641dd816905f602d406e804f076a01241bf80d90552018410c4049878604dc11d81eb049e01241668297053a100a024c0990476024c024808e809f037406c816900ea01dc02383b506fe01260ac8119042a0ee201ac005077d0096022800505fa0f041df8025009200d41bf403d883a004416481eb049e00f416c809505c20724210826b08760a4201ec22f007a017c1c28311069201f2024c2c9048200740678069009e01241c0406985b2115a00ec24f048202d40f5841d00220b2400e845b08ce0a54137843304ce0a24170405f807a10f41c140498092084c1a58443076603141da405d8692010a02dc3df08720e12022c3e70089003e0b1800f0809013e1fb837e801b003413e837e808b001402283bf004b01b40124045800a0bf4027805b077e0d3c1c380450705016e1e08035845e00d4024404f8486093c05a82e9077e07ac164841d069e05f42368127035e069422d8093000e01942198209058e0622021c22f0092010a026c311087a080c1f04045845e10f418883490087094c108837c807b08bc109804906920d2c1888443087a02841e8403b848e0b42007c00f0769004e044824f009a013c009800a806b0d241888042801b04dc09a8378800b003417d8004805304540944005800a0f04230838c800b001401a800d011208cc1d983c10416104420d834906a60ae41888419065a02ec2298139007605d41ce802906da00fc022803d077602941d68199034500d61e0805b006a00340028071078210441a38425071a103c1da4035806a0f0402dc41106920c441198043887a0eda01ac00d000a0f0403580a3011210441a98309065a0d2418882cb076a0db40eb8035075a08b41dd841300ba010c00d80d302b205c411581c7073a05d40cc83b880830074165824308b60a9420a82a108660a2c170400586fe00141e084690719001602081f10009010602080f0808b04441a48311020a02fc0ac80a901990106006804101460ed2020c37f026e021412283c0804f10f41c9401d85d20b5408682c0801b00341e14013832e022a006c00d05fa01a400983b7003a0e32009c233004e022406b80410336004c00d815902de0c941948311060e02f405f843d01520f7c065823d008607740e1805a8083035c044816301a210bc0218225015207740e180a70036016c18280be804f009c020837f00420e72020c233076e00be16c843d04420dfc189831105720c34221832505020b840b983b90506026a00ec233024100361e1804105fa00341198045011a01a402f83b3037a007419281390739007604682d903e206f41988325041a05bc1dc815900f600bc132812b04b20674139801c80bf017c0ef4069801a0db2022c04105fa00341b680690106027c0558087078a0cec0de834d03fa0c6c19283d3008a04e41eb80c7073d027e1c8816d071d020e155815902de0c940de83b280d3003417e804106da) (q (ReplayFast.packedGroup 5 0x4bc08e836d01d2011c1dd824b0025002e00382d9006a0014004808d084601d411d81eb0496000423582e100e601b41348193039205fc148842b001e10d408982b502ce06c408e803b0162079402880ee8013002400282fb078500260008035071a0024167837f0156002c1d9400d84720bbc05f8203062e0c941b382f108e607b409c83ca801308e401a80050002001c1c680ab0476092c2358011017e0c3c212815d076e002404980cf00ca07fc0ac833306fd00260f382d903d606dc1348009002a0a4420f82670842025c0068090802b072413f8081081a0492004c43b05160b6408481e70012025c073812c802701a403980b6801f023416c81e700d202dc08e80e7028a04b2006c0b70351002605b8068800f048c000838c800b0bf400080050012001c1df83c1071a0b2416c82e1045e003403f8311064a0d2409c825503a2072c00783a5069e0e8a007c28f07710036117807f06220d2412a81d103960f241a783ca800f000417e80050012001c1c6822f01e60f1403f8311064a0d2409c810f04aa07441cf8371038a0f4c01683d6800f001c1cc400985960f0400483bf0482107403a81b704d201dc009800d002a03ec1c1800f07410056117837701860e4a006c2cb02a20424006833c802701dc16581b700ea1074140843b002602ac11784270085004e117804306920104188802680130f0400483be801f04f416940098012117c18c400980ea0022006c2cb08b6039415184670512088a005c13b05660d0a004c39107ee0dda003c3d904620f32001c0b902dd000600182fb000600940028001000e035c1df807502aa003c06b808900e60aa403a81eb049e0b640cd842300da004c0ca8019002a016409640078786000c01a8005004a00041b68007076e08e4102832506fe0d5c017839c800f001c0048381003e054a004c42d06220c940c783b4800f0e0c11c83d1000e04dc15c8173009a0c92003c3d1026e045c1ef80e3056e0f72000c001077e0db400383c3055605640b78325062202f41dd400784320aac06b82a9047606ec044807303d60d7405a813f049e05f403a845503ca00240308209002e00e400580370312051c0a0803304f207241fc83fb080e102414980f907720ecc1da831f050a041c17f400186fe0efc00e836d016a093c00083cf027605cc130832500460c441f280bb001a00fc1f44001816a093c0008007005204ec00d82390042011c0b983a507aa0c942148280803708e4023826100460f8a003c24f016a000411d800d03d605f4003817d03d602d4127802102e60984192802304060f4c1d182b9012a0584024803a800f02d4127813b078a) (ReplayFast.packedGroup 1 0x5000200d4003800900160b241e182b9071a08e40018207076d000e03a82c3057202ac001810308560032001c003058a08e404682d902b2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10144 : (runProg 5 (evenMask 217) (s10144,get4 s10144 0) p10144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  intro h16 h23 h30 h63 h64 h74 h78 h87 h88 h92 h96 h108 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4417 u23 23) u63 63) u87 87) u127 127)
  have u81 := (R (R (R (R Z4418 u23 23) u63 63) u87 87) u127 127)
  have u33 := (R (R (R (R Z4419 u23 23) u63 63) u87 87) u127 127)
  have u97 := (R (R (R (R Z4420 u23 23) u63 63) u87 87) u127 127)
  have u14 := (R (R (R (R (R Z5114 u23 23) u63 63) u78 78) u87 87) u127 127)
  have u32 := (R (R (R (R (R Z5550 u23 23) u63 63) u87 87) u96 96) u127 127)
  have u56 := (R (R (R (R (R Z5583 u23 23) u63 63) u87 87) u120 120) u127 127)
  have good : Claims4 f s10144 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u107 Z2232 107),(R (R Z7357 u16 16) u92 92),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z512,(R u113 Z2617 113),Z512,Z512⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),Z3327,(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨Z1784,(R (R Z5001 u63 63) u127 127),Z1784,Z1784⟩⟩,⟨⟨Z158,(R u45 Z2312 45),Z158,Z158⟩,⟨(R (R Z588 u10 10) u16 16),Z2768,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u74 Z1353 74),Z3572,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u45 Z1892 45),(R (R Z5372 u63 63) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z289,(R u109 Z2361 109),Z289,Z289⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R u124 Z2973 124),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1496,Z3710,Z1496,Z1496⟩,⟨Z2046,(R (R (R (R Z5580 u23 23) u63 63) u87 87) u127 127),Z2046,Z2046⟩⟩,⟨⟨(R u88 Z389 88),(R u113 Z2511 113),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z920,(R u124 (R (R Z3102 u92 92) u108 108) 124),Z920,Z920⟩,⟨Z1610,Z3875,Z1610,Z1610⟩,⟨Z2086,(R (R Z5752 u63 63) u127 127),Z2086,Z2086⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u107 Z2241 107) u108 108),(R (R Z7367 u16 16) u30 30),(R u65 Z28 65)⟩,⟨(R u107 Z545 107),(R u124 Z2662 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1281,Z3399,Z1281,Z1281⟩,⟨(R Z1833 u97 97),(R (R Z5207 u63 63) u127 127),(R Z1833 u97 97),(R Z1833 u97 97)⟩⟩,⟨⟨Z184,(R u109 Z2328 109),Z184,Z184⟩,⟨Z618,(R Z2781 u120 120),Z618,Z618⟩,⟨(R Z1408 u92 92),Z3617,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z1936 109),(R (R Z5411 u63 63) u127 127),(R u109 Z1936 109),(R u109 Z1936 109)⟩⟩,⟨⟨Z331,(R u45 (R u43 Z2395 43) 45),Z331,Z331⟩,⟨Z752,(R u124 Z2984 124),Z752,Z752⟩,⟨Z1515,Z3759,Z1515,Z1515⟩,⟨(R u56 Z2061 56),(R (R Z5624 u63 63) u127 127),(R u56 Z2061 56),(R u56 Z2061 56)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R u113 Z2550 113),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z971,(R u109 Z3141 109),Z971,Z971⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),Z3881,(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5837 u63 63) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u43 Z2247 43),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u107 Z554 107),(R Z2677 u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1293,Z3452,Z1293,Z1293⟩,⟨Z1863,(R (R Z5257 u63 63) u127 127),Z1863,Z1863⟩⟩,⟨⟨Z189,(R u45 Z2334 45),Z189,Z189⟩,⟨(R u109 Z657 109),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1414 32),Z3653,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z1986,(R (R Z5487 u63 63) u127 127),Z1986,Z1986⟩⟩,⟨⟨(R Z347 u87 87),(R Z2457 u16 16),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z775,Z2989,Z775,Z775⟩,⟨Z1552,Z3763,Z1552,Z1552⟩,⟨(R u56 Z2066 56),(R (R Z5662 u63 63) u127 127),(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨(R u74 Z499 74),(R u113 Z2554 113),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z998,(R (R Z3180 u30 30) u64 64),Z998,Z998⟩,⟨(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R Z4848 u63 63) u127 127),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64)⟩,⟨Z2155,(R (R Z7298 u16 16) u30 30),Z2155,Z2155⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u45 Z2301 45),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z565,Z2734,Z565,Z565⟩,⟨Z1322,Z3460,Z1322,Z1322⟩,⟨(R Z1887 u108 108),(R (R Z5306 u63 63) u127 127),(R Z1887 u108 108),(R Z1887 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),(R u45 (R u14 Z2339 14) 45),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u109 Z664 109),Z2946,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u32 Z1424 32),Z3675,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2018,(R (R (R (R Z5558 u23 23) u63 63) u87 87) u127 127),Z2018,Z2018⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R u128 Z2481 128),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z812,(R u124 (R u107 Z3035 107) 124),Z812,Z812⟩,⟨Z1572,Z3829,Z1572,Z1572⟩,⟨Z2077,(R (R Z5701 u63 63) u127 127),Z2077,Z2077⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z2575,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨(R (R Z1068 u17 17) u23 23),Z3209,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1768,(R (R Z4951 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u43 Z2212 43),(R (R Z7323 u16 16) u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z2238 107),(R (R Z7358 u16 16) u92 92),(R u65 Z20 65)⟩,⟨(R u43 Z519 43),Z2628,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),Z3328,(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,⟨(R u107 Z1815 107),(R (R Z5011 u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩⟩,⟨⟨Z159,(R u109 Z2315 109),Z159,Z159⟩,⟨(R (R Z591 u10 10) u16 16),Z2769,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R Z1355 u92 92),Z3614,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z1918 109),(R (R Z5389 u63 63) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z300,(R u109 Z2363 109),Z300,Z300⟩,⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R u124 Z2975 124),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30)⟩,⟨Z1503,Z3733,Z1503,Z1503⟩,⟨Z2049,(R (R (R (R Z5586 u23 23) u63 63) u87 87) u127 127),Z2049,Z2049⟩⟩,⟨⟨Z406,(R u113 Z2512 113),Z406,Z406⟩,⟨(R Z932 u81 81),(R u45 Z3115 45),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z3876,(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨Z2090,(R (R Z5795 u63 63) u127 127),Z2090,Z2090⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u43 Z2243 43),(R (R Z7368 u16 16) u30 30),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u107 Z547 107),(R u124 Z2663 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1284,Z3433,Z1284,Z1284⟩,⟨Z1850,(R (R Z5221 u63 63) u127 127),Z1850,Z1850⟩⟩,⟨⟨Z185,(R u45 Z2330 45),Z185,Z185⟩,⟨(R u45 (R u14 Z622 14) 45),(R (R (R Z2835 u87 87) u120 120) u127 127),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1409 u92 92),Z3618,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z1965,(R (R Z5417 u63 63) u127 127),Z1965,Z1965⟩⟩,⟨⟨Z335,(R u109 (R u107 Z2409 107) 109),Z335,Z335⟩,⟨Z772,(R u124 Z2985 124),Z772,Z772⟩,⟨Z1516,Z3760,Z1516,Z1516⟩,⟨(R u56 Z2063 56),(R (R Z5631 u63 63) u127 127),(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨(R u74 Z488 74),(R u113 Z2551 113),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 Z3150 109),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R (R Z4750 u63 63) u127 127),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6257 u16 16) u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u43 Z2249 43),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u107 Z556 107),(R u49 Z2694 49),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1305 u81 81),Z3454,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1866,(R (R Z5267 u63 63) u127 127),Z1866,Z1866⟩⟩,⟨⟨Z194,(R u45 (R u14 Z2336 14) 45),Z194,Z194⟩,⟨(R u109 Z659 109),(R u113 Z2928 113),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1416,Z3654,Z1416,Z1416⟩,⟨Z1992,(R (R (R (R Z5520 u23 23) u63 63) u87 87) u127 127),Z1992,Z1992⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z2458 u16 16) u64 64),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z776,Z2997,Z776,Z776⟩,⟨Z1554,Z3764,Z1554,Z1554⟩,⟨Z2067,(R (R Z5679 u63 63) u127 127),Z2067,Z2067⟩⟩,⟨⟨(R u74 Z500 74),(R u113 Z2556 113),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1004,(R (R Z3181 u30 30) u64 64),Z1004,Z1004⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R (R Z4858 u63 63) u127 127),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨(R Z2177 u10 10),(R Z7302 u16 16),(R Z2177 u10 10),(R Z2177 u10 10)⟩⟩⟩,⟨⟨⟨Z141,(R u45 Z2309 45),Z141,Z141⟩,⟨Z573,(R u56 Z2736 56),Z573,Z573⟩,⟨(R u74 Z1339 74),Z3462,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z1888 u108 108),(R (R Z5312 u63 63) u127 127),(R Z1888 u108 108),(R Z1888 u108 108)⟩⟩,⟨⟨Z247,(R u109 Z2356 109),Z247,Z247⟩,⟨(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),Z2953,(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30)⟩,⟨(R u32 Z1425 32),Z3677,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2032,(R (R (R (R Z5565 u23 23) u63 63) u87 87) u127 127),Z2032,Z2032⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z2483 u108 108),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z821,(R u107 Z3041 107),Z821,Z821⟩,⟨(R u32 Z1573 32),Z3830,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2080,(R (R Z5707 u63 63) u127 127),Z2080,Z2080⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R u113 Z2603 113),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1077,(R u128 (R u124 Z3302 124) 128),Z1077,Z1077⟩,⟨Z1771,(R (R Z4968 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u43 Z2213 43),(R (R Z7344 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z2239 107),(R (R Z7362 u16 16) u30 30),(R u65 Z21 65)⟩,⟨(R u43 Z522 43),(R u56 Z2640 56),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1255,Z3393,Z1255,Z1255⟩,⟨(R u107 Z1818 107),(R (R Z5035 u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩⟩,⟨⟨Z172,(R u109 Z2317 109),Z172,Z172⟩,⟨(R u74 Z602 74),Z2777,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1383,Z3615,Z1383,Z1383⟩,⟨(R u109 Z1924 109),(R (R Z5396 u63 63) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩,⟨⟨Z309,(R u45 (R u43 Z2383 43) 45),Z309,Z309⟩,⟨(R Z746 u16 16),(R u124 Z2976 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1504,Z3739,Z1504,Z1504⟩,⟨(R u56 Z2057 56),(R (R Z5597 u63 63) u127 127),(R u56 Z2057 56),(R u56 Z2057 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R u113 Z2515 113),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z933 u81 81),(R u109 Z3137 109),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1621 u96 96) u127 127),Z3878,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨Z2093,(R (R Z5816 u63 63) u127 127),Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u43 Z2244 43),(R (R Z7735 u30 30) u92 92),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u107 Z548 107),(R u124 Z2669 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1287,Z3434,Z1287,Z1287⟩,⟨Z1858,(R (R (R (R Z5234 u23 23) u63 63) u87 87) u127 127),Z1858,Z1858⟩⟩,⟨⟨Z186,(R u45 Z2331 45),Z186,Z186⟩,⟨(R u45 (R u14 Z627 14) 45),(R (R (R Z2837 u87 87) u120 120) u127 127),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1410 u92 92),Z3619,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z1967,(R (R (R (R Z5430 u23 23) u63 63) u87 87) u127 127),Z1967,Z1967⟩⟩,⟨⟨Z341,(R u109 (R u107 Z2419 107) 109),Z341,Z341⟩,⟨Z773,(R u124 Z2986 124),Z773,Z773⟩,⟨Z1517,Z3761,Z1517,Z1517⟩,⟨Z2064,(R (R Z5646 u63 63) u127 127),Z2064,Z2064⟩⟩,⟨⟨(R u74 Z489 74),(R u113 Z2552 113),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z991,(R u109 Z3151 109),Z991,Z991⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R (R (R Z4825 u23 23) u63 63) u87 87) u127 127),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u43 Z2251 43),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u107 Z557 107),(R u113 Z2712 113),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1309,Z3455,Z1309,Z1309⟩,⟨Z1870,(R (R Z5284 u63 63) u127 127),Z1870,Z1870⟩⟩,⟨⟨(R u65 Z231 65),(R u45 Z2337 45),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u109 Z660 109),(R u113 Z2937 113),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u32 Z1418 32),Z3656,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z1994,(R (R (R (R Z5531 u23 23) u63 63) u87 87) u127 127),Z1994,Z1994⟩⟩,⟨⟨Z354,(R (R Z2459 u16 16) u64 64),Z354,Z354⟩,⟨Z808,(R u124 (R u107 Z3028 107) 124),Z808,Z808⟩,⟨(R (R Z1568 u78 78) u96 96),Z3769,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u56 Z2068 56),(R (R Z5686 u63 63) u127 127),(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨(R u74 Z501 74),(R u113 Z2557 113),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1019,(R (R Z3182 u30 30) u64 64),Z1019,Z1019⟩,⟨Z1731,(R (R Z4875 u63 63) u127 127),Z1731,Z1731⟩,⟨(R Z2178 u10 10),(R (R Z7310 u16 16) u92 92),(R Z2178 u10 10),(R Z2178 u10 10)⟩⟩⟩,⟨⟨⟨Z146,(R u45 Z2310 45),Z146,Z146⟩,⟨(R (R Z586 u10 10) u16 16),(R u56 Z2748 56),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u74 Z1341 74),Z3465,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z1889 u108 108),(R (R (R (R Z5339 u23 23) u63 63) u87 87) u127 127),(R Z1889 u108 108),(R Z1889 u108 108)⟩⟩,⟨⟨(R u14 Z261 14),(R u109 Z2357 109),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R u14 (R Z693 u10 10) 14) u16 16),Z2964,(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨(R u32 Z1430 32),Z3680,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2035,(R (R (R (R Z5571 u23 23) u63 63) u87 87) u127 127),Z2035,Z2035⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z827 u78 78) u96 96),(R u128 (R u124 Z3083 124) 128),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u32 Z1575 32),Z3861,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2082,(R (R Z5724 u63 63) u127 127),Z2082,Z2082⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R u113 Z2604 113),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1146,(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),Z1146,Z1146⟩,⟨Z1774,(R (R Z4970 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u43 Z2214 43),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z2240 107),(R (R Z7365 u16 16) u30 30),(R u65 Z25 65)⟩,⟨(R u43 Z531 43),(R u56 Z2647 56),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1258,Z3395,Z1258,Z1258⟩,⟨(R u107 Z1827 107),(R (R Z5050 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩⟩,⟨⟨Z178,(R u109 Z2324 109),Z178,Z178⟩,⟨(R (R Z616 u92 92) u108 108),Z2780,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1407 u92 92),Z3616,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z1930 109),(R (R Z5402 u63 63) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩⟩,⟨⟨Z328,(R u45 (R u43 Z2393 43) 45),Z328,Z328⟩,⟨(R Z747 u16 16),Z2979,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1505,Z3758,Z1505,Z1505⟩,⟨Z2060,(R (R Z5607 u63 63) u127 127),Z2060,Z2060⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z970,(R u109 Z3139 109),Z970,Z970⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),Z3879,(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R Z2100 u120 120),(R (R Z5822 u63 63) u127 127),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u43 Z2246 43),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u107 Z551 107),(R u124 Z2674 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1292,Z3451,Z1292,Z1292⟩,⟨Z1862,(R (R Z5246 u63 63) u127 127),Z1862,Z1862⟩⟩,⟨⟨Z187,(R u45 (R u14 Z2333 14) 45),Z187,Z187⟩,⟨(R u45 (R u14 Z628 14) 45),(R (R (R Z2838 u87 87) u120 120) u127 127),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1411 u92 92),Z3620,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z1975,(R (R Z5480 u63 63) u127 127),Z1975,Z1975⟩⟩,⟨⟨Z344,(R u109 (R u107 Z2421 107) 109),Z344,Z344⟩,⟨Z774,(R u124 Z2988 124),Z774,Z774⟩,⟨Z1550,Z3762,Z1550,Z1550⟩,⟨(R u56 Z2065 56),(R (R Z5652 u63 63) u127 127),(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨(R u74 Z495 74),(R u113 Z2553 113),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z993,Z3158,Z993,Z993⟩,⟨(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R (R Z4837 u63 63) u127 127),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7297 u16 16) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 Z2300 45),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u107 Z558 107),(R u113 Z2713 113),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1311,Z3458,Z1311,Z1311⟩,⟨(R Z1884 u108 108),(R (R Z5291 u63 63) u127 127),(R Z1884 u108 108),(R Z1884 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),(R u45 (R u14 Z2338 14) 45),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u109 Z663 109),Z2942,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u32 Z1419 32),Z3672,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z1995,(R (R (R (R Z5541 u23 23) u63 63) u87 87) u127 127),Z1995,Z1995⟩⟩,⟨⟨Z366,(R (R Z2460 u16 16) u64 64),Z366,Z366⟩,⟨Z810,(R u124 (R u107 Z3033 107) 124),Z810,Z810⟩,⟨(R (R Z1569 u78 78) u96 96),Z3774,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u56 Z2069 56),(R (R Z5692 u63 63) u127 127),(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨(R u74 Z505 74),(R u113 Z2558 113),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1039 u92 92),(R (R Z3184 u30 30) u64 64),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1742,(R (R Z4936 u63 63) u127 127),Z1742,Z1742⟩,⟨(R Z2202 u108 108),(R Z7315 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩⟩⟩,⟨⟨⟨Z152,(R u45 Z2311 45),Z152,Z152⟩,⟨(R (R Z587 u10 10) u16 16),(R u56 Z2749 56),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R u74 Z1343 74),Z3521,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z1890,(R (R Z5362 u63 63) u127 127),Z1890,Z1890⟩⟩,⟨⟨(R u14 Z262 14),(R u109 Z2360 109),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),Z2965,(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30)⟩,⟨Z1466,Z3708,Z1466,Z1466⟩,⟨Z2044,(R (R (R (R Z5576 u23 23) u63 63) u87 87) u127 127),Z2044,Z2044⟩⟩,⟨⟨(R u88 Z385 88),(R u113 Z2508 113),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z829 u78 78) u96 96),(R u128 (R u124 Z3089 124) 128),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u32 Z1578 32),Z3874,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2084,(R (R Z5731 u63 63) u127 127),Z2084,Z2084⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R u113 Z2605 113),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R u88 Z1239 88),Z3322,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R Z1780 u97 97),(R (R (R (R Z4978 u23 23) u63 63) u87 87) u127 127),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u43 Z2223 43),(R (R Z7354 u16 16) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10144 ok10144)
