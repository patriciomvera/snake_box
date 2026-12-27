import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s40360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 8560226103384309628990) (lf 57349)) (node (lf 10671579275) (lf 918836589504331834) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874309) (lf 810734802398773278) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 720652915320127496) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 810742498980167724) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108407095464) (lf 93467883945996) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 43432789794823) (lf 3473785) (lf 43432789794823) (lf 43432789794823)) (node (lf 130303739076749) (lf 9371756720948718764056) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 12482773050) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846332147) (lf 101166211137574) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465157) (lf 810737553727979550) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124557991190806554) (lf 1144008871808172060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761931) (lf 954873077803057216) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 1071957877524906022) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3440925) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777367054) (lf 918844288233209928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 119311039013061) (lf 9371783745845017919518) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 7231862342004387381256) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3440975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766245) (lf 112159850332176) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 837764096744439852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 8781587004781436207116) (lf 8389501035) (lf 8389501035))) (node (node (lf 113810124955783) (lf 3473791) (lf 113810124955783) (lf 113810124955783)) (node (lf 1384593) (lf 9371783742546483036184) (lf 1384593) (lf 1384593)) (node (lf 134704470204565) (lf 17046683712) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 13154648132) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7822230218758660702340) (lf 927836086473162787) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1432213954964701214) (lf 954865381221548060) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 2056403) (lf 123153356161088) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 104465013653546) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 13221568645) (lf 13221568645)) (node (lf 123156108132504) (lf 83572547584016) (lf 123156108132504) (lf 123156108132504)) (node (lf 1663051) (lf 954849990474891294) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 79172890787856) (lf 15637881001) (lf 15637881001)) (node (lf 5436465229) (lf 1008900882584829996) (lf 5436465229) (lf 5436465229)) (node (lf 1067481769849749676) (lf 107761669537806) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520417992841) (lf 107212584484888) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482805) (lf 9298086838244058185752) (lf 1482805) (lf 1482805)) (node (lf 103367511432038938879508502) (lf 13825409102) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1135041811574325428) (lf 1062977066146562152) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1261021641035644936) (lf 1335360) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1663171) (lf 109959216431132) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 1062926485121818636) (lf 8389369885) (lf 8389369885)) (node (lf 17047716064) (lf 15570763880) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 1008885487810871312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100344827939109294114947140) (lf 138549740404776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3375473) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 7600896326860307644468) (lf 5436416017) (lf 5436416017)) (node (lf 16040911055) (lf 1098979474081218580) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 548892) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 1144001175226662940) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288981) (lf 954865381221597242) (lf 6510288981) (lf 6510288981)) (node (lf 8523849851) (lf 114360215797796) (lf 8523849851) (lf 8523849851))) (node (node (lf 101715631349897) (lf 15033720928) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747289221) (lf 123153356161052) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 1728696) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 114362363281476) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 9003074065242245660740) (lf 1138821)) (node (lf 837756402512576650) (lf 102262634922019) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99135754527527676485877828) (lf 112160789856286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 81372987424776) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3424585) (lf 92919001325703) (lf 92919001325703)) (node (lf 10847144904496058220550) (lf 774698308798349328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629901) (lf 109962706092076) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 936849886958714892) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 1400975) (lf 112160387203096) (lf 1400975) (lf 1400975)) (node (lf 1745107) (lf 116560715481146) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 1062940782262845478) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 900827138461597726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855786745484361882) (lf 12482723868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007691) (lf 1008918473160097856) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675347548) (lf 129753513033766) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1409359877) (lf 1409359877)) (node (lf 88521357582479) (lf 1135017070347386952) (lf 88521357582479) (lf 88521357582479)) (node (lf 119310502109321) (lf 954849988058808350) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 7010510420318724866056) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 12416524455) (lf 9664659472) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 8265042159511796252716) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315497005) (lf 936836692953399310) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 107212047613968) (lf 1187857) (lf 1187857)) (node (lf 32439150206995) (lf 954846689523925016) (lf 32439150206995) (lf 32439150206995)) (node (lf 9002984002601856041108) (lf 123158724870216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676543674628493180980) (lf 15973220462) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910035) (lf 13087703092) (lf 1677910035) (lf 1677910035)) (node (lf 17114325151) (lf 109955995140124) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 8265060189303468556360) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 129753781469226) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 7526956208386795044880) (lf 1335331) (lf 1335331)) (node (lf 13893214411) (lf 94569274638376) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 8560145008904202862600) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3514795) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 7600959357463881646096) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 102266661453876) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817679) (lf 900827138058944536) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987297813) (lf 1008889887468552216) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023641) (lf 14228062292) (lf 2023641) (lf 2023641)) (node (lf 8121147495) (lf 91270471270436) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275853246472) (lf 13423108168) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 46734412128261) (lf 1008918473160097820) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832804045) (lf 1728672) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 1044942878038360132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 6641539514444890226704) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939107644646129676) (lf 7600896320263237877800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121032777) (lf 10738565132) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 711652312061558808) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573325) (lf 927840484519837748) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449976913) (lf 129752305074196) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013707411) (lf 112161125400604) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 900812289282998300) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288969) (lf 7600959380553625829434) (lf 6510288969) (lf 6510288969)) (node (lf 8523833451) (lf 134151425392676) (lf 8523833451) (lf 8523833451))) (node (node (lf 6789122479188201341064) (lf 1335416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412634141899923931268) (lf 756691603112132638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 14161674320) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 127557308317776) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 1138823) (lf 1138823)) (node (lf 1279072873654468628) (lf 112161125400640) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527527676485877768) (lf 10604183582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 101165808287752) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 3244363) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503515783) (lf 6862999522521609830416) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132620) (lf 123156845821996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 1958055) (lf 10201530392) (lf 1958055) (lf 1958055)) (node (lf 1744981) (lf 139650460008506) (lf 1744981) (lf 1744981)) (node (lf 66528306159669) (lf 11946688562) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117110136283283) (lf 954870333990141982) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126002723126591642) (lf 13825064988) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810643) (lf 1008919572671742016) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 8560226090190170095654) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035209) (lf 1144001175226941470) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 12349145096) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3490133) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402121) (lf 7379535378184181071888) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 9298077842039919706156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 7674584203072756809742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 13087408144) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816485367955) (lf 1143997876692058136) (lf 102816485367955) (lf 102816485367955)) (node (lf 974937) (lf 113263388508236) (lf 974937) (lf 974937)) (node (lf 139104664461525) (lf 1098982773421408318) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080563207) (lf 900827139937992756) (lf 2080563207) (lf 2080563207)) (node (lf 21475369022) (lf 123151745286172) (lf 21475369022) (lf 21475369022)) (node (lf 6510321741) (lf 8265069198701746569292) (lf 6510321741) (lf 6510321741)) (node (lf 17114816703) (lf 12349489202) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 756683904920027152) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 102265856147496) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 720654015100207116) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3228003) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550774955) (lf 1008885489422041104) (lf 12550774955) (lf 12550774955)) (node (lf 53331750395977) (lf 113261777895476) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 1044923084413141012) (lf 7449927759) (lf 7449927759))) (node (node (lf 114908697043081) (lf 1135014318682636312) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025331) (lf 86865713807388) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 138553498501216) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 93469494558756) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929289) (lf 13691805772) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681115943859833552900) (lf 1008919572671741980) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 14966620196) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 1062977067757174888) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134925950983) (lf 3473729) (lf 40134925950983) (lf 40134925950983)) (node (lf 125906229469349) (lf 7379409277394614468624) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082829) (lf 954855485616947240) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751456828358694338600) (lf 1044923083876270092) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891648401546) (lf 3178869) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234469) (lf 94568200896536) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573265) (lf 1135006070465888308) (lf 123709085573265) (lf 123709085573265)) (node (lf 202317522370664) (lf 8560226080294565445652) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1220629) (lf 116561319460892) (lf 1220629) (lf 1220629)) (node (lf 12416614552) (lf 92367030124572) (lf 12416614552) (lf 12416614552)) (node (lf 5973286937) (lf 918836586618650682) (lf 5973286937) (lf 5973286937)) (node (lf 17114833147) (lf 8781587017975575740452) (lf 17114833147) (lf 17114833147))) (node (node (lf 7969822190145161576584) (lf 16912769148) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302198343) (lf 7527046288075924013086) (lf 5302198343) (lf 5302198343)) (node (lf 15101206689) (lf 15839518828) (lf 15101206689) (lf 15101206689)) (node (lf 3211535) (lf 129757942218856) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 123156241842240) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 7379535385880762466334) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 1062937482117349384) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3457357) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 9371756716550672252944) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806735) (lf 7379535393577343860780) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 130851279847436) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480971) (lf 3359103) (lf 10671480971) (lf 10671480971)) (node (lf 16040419471) (lf 7379535382582227583000) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632852) (lf 14227767360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 127555698163816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117110136283269) (lf 92369916002344) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956091) (lf 16912449564) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 1008922871206674496) (lf 1827019) (lf 1827019)) (node (lf 16980549869) (lf 8781695105466144456742) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560226109437932765320) (lf 900806794946347038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 900799095143661584) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 9371873825534146887724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 7674611224670521081870) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250834952) (lf 1134996725959720976) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1089973376486105250) (lf 9298059816646293913624) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 679959) (lf 138552156323916) (lf 679959) (lf 679959)) (node (lf 1135041812513980628) (lf 1071964474192019524) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546515) (lf 12483584058) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 918844280247222300) (lf 565315) (lf 565315)) (node (lf 8389369941) (lf 14966390792) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 134152364916786) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 79169132396560) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 113260972589096) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 8781289767206029213708) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 3244397) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 900803493189877784) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395921) (lf 138550545711156) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 7674593213570546450452) (lf 17114718443) (lf 17114718443))) (node (node (lf 10805715081) (lf 92369915805724) (lf 10805715081) (lf 10805715081)) (node (lf 101716973625493) (lf 954849988058529820) (lf 101716973625493) (lf 101716973625493)) (node (lf 1630359) (lf 139654889193596) (lf 1630359) (lf 1630359)) (node (lf 1693419988264583256) (lf 936849888569327652) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 101715631349909) (lf 14228414548) (lf 101715631349909) (lf 101715631349909)) (node (lf 125908377215173) (lf 1008922871206674460) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 950373881725190182) (lf 1827023) (lf 1827023)) (node (lf 3514795) (lf 114361960628286) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113757855906) (lf 92368640737296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306155323589) (lf 7527172394363048755240) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541542568) (lf 7231862344203410636812) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 17043571204107) (lf 3375481) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739125925) (lf 9371720692151699734552) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085524113) (lf 9371864822732938641460) (lf 123709085524113) (lf 123709085524113)) (node (lf 8255348851) (lf 936838893184614436) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944596496389) (lf 13087211548) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 918828887084204060) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 954865383637680186) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 93469628776486) (lf 17114816755) (lf 17114816755))) (node (node (lf 1946378259) (lf 17047249022) (lf 1946378259) (lf 1946378259)) (node (lf 15503843527) (lf 6862999530218191224862) (lf 15503843527) (lf 15503843527)) (node (lf 876647) (lf 950373883335802942) (lf 876647) (lf 876647)) (node (lf 3326223) (lf 134156257230956) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3490065) (lf 8707800055974254477374) (lf 90119)) (node (lf 12550660251) (lf 918841538850160698) (lf 12550660251) (lf 12550660251)) (node (lf 44535120437257) (lf 102265185058846) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1324080283297005574) (lf 6862963493724590800912) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306960629957) (lf 9371756731943835041836) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 7674611223571009454092) (lf 1925227) (lf 1925227))) (node (node (lf 9961376916589078724614) (lf 3506553) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1062944631225090188) (lf 102264782405656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229187940496) (lf 109963645616186) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662515) (lf 11141382182) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509573) (lf 10940039198) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276699) (lf 12080021532) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 1008916274136809536) (lf 1007709) (lf 1007709)) (node (lf 9372081034555501134010) (lf 107763280150566) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357615255) (lf 954873085252239432) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035269) (lf 900806791725056030) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 8781388844198808289288) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3457359) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 113259361976336) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644899552838074382) (lf 9371783753541599313964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 101165808336910) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 11611218065) (lf 900803493190172696) (lf 11611218065) (lf 11611218065)) (node (lf 9003002018649834406084) (lf 112163608428616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 13959954512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 927836086473351212) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 1008908577555300380) (lf 12819325087) (lf 12819325087)) (node (lf 1728667) (lf 138546787582016) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 107763548586026) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 123156108132496) (lf 6862873421732043227152) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302231115) (lf 9298113863140357341214) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 15637749897) (lf 1134986279256588304) (lf 15637749897) (lf 15637749897)) (node (lf 44535523155985) (lf 9371954890327439704108) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413930401964) (lf 114358739402766) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956873) (lf 878296495538143256) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 9371873814539030609944) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 138552290541646) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 1071984265401319528) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 548928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 1144024264971190300) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 1062965519932293132) (lf 15101305045) (lf 15101305045)) (node (lf 2080992) (lf 15839199340) (lf 2080992) (lf 2080992)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 79172890492944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344237589254090412032012) (lf 139649252048936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121032807) (lf 738678309214519308) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552835723) (lf 3408241) (lf 112711552835723) (lf 112711552835723)) (node (lf 24741897609229) (lf 86871619387416) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223377) (lf 837768494790950964) (lf 6510223377) (lf 6510223377)) (node (lf 17114718415) (lf 107762072190996) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 1597468) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319140) (lf 11274616860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973385289) (lf 1008908577555349562) (lf 5973385289) (lf 5973385289)) (node (lf 8389615723) (lf 127554355527716) (lf 8389615723) (lf 8389615723))) (node (node (lf 119307817394313) (lf 15033172035) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907840311429) (lf 139646433427484) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 1827000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 127556503011396) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 8781695128555888640080) (lf 1204357)) (node (lf 15944730714125) (lf 109955995140131) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135164195684672269221896) (lf 113260301500446) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 7674512142180183867400) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3457353) (lf 110511187370119) (lf 110511187370119)) (node (lf 1324114368157466630) (lf 9297933711458680799248) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898132676) (lf 112161729380396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 1044936278015803404) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431691) (lf 3375485) (lf 113809185431691) (lf 113809185431691)) (node (lf 1958059) (lf 113259898847256) (lf 1958059) (lf 1958059)) (node (lf 1728707) (lf 123157785346106) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 101166479573034) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 918823944785068062) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078634) (lf 524316) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 614427) (lf 112158239719488) (lf 614427) (lf 614427)) (node (lf 1711436586065756268) (lf 130853024677926) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 2483101701) (lf 2483101701)) (node (lf 105014166282391) (lf 1144024269602144328) (lf 105014166282391) (lf 105014166282391)) (node (lf 128106595131529) (lf 1008893184392560670) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 8781397851398063046664) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 11342766217) (lf 138548129792016) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 900814491527741484) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792233005) (lf 1044923084010487822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 756694357259911184) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289668610479358230546) (lf 1008889885857677336) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9003002017000365523092) (lf 13422755912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 16375873652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080579607) (lf 837768497676632116) (lf 2080579607) (lf 2080579607)) (node (lf 139650796044446) (lf 112155286831132) (lf 139650796044446) (lf 139650796044446)) (node (lf 9224371956932425629850) (lf 7822347338732888768584) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 130853293113386) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 7600743184681767469072) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 774711502937882664) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 8560226073697495678984) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559941) (lf 3539297) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994520700901422022666) (lf 9371846788543219826704) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6510223439) (lf 12080119860) (lf 6510223439) (lf 6510223439)) (node (lf 8523735147) (lf 8560226076996030562318) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940559) (lf 954870333587488792) (lf 14026940559) (lf 14026940559)) (node (lf 1387172460461703188) (lf 756691601501437980) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777815) (lf 138552693194836) (lf 1777815) (lf 1777815)) (node (lf 8523800691) (lf 7010510435711887654948) (lf 8523800691) (lf 8523800691))) (node (node (lf 88520954929301) (lf 13422362691) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926090784102505085681668) (lf 1135019264605519900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353237) (lf 116012436684880) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 1044949475108126800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552453) (lf 86871082516496) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114897932) (lf 900812289283194920) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121032745) (lf 855771899526365196) (lf 8121032745) (lf 8121032745))) (node (node (lf 774698310208405636) (lf 3506545) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351139264859291684) (lf 9371657641756916432920) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 114912858316945) (lf 954862082686713908) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449944145) (lf 130851816718356) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 112163272884252) (lf 12013723795) (lf 12013723795)) (node (lf 101716973658265) (lf 927833887449874460) (lf 101716973658265) (lf 101716973658265)) (node (lf 8120967257) (lf 9298059835337991585850) (lf 8120967257) (lf 8120967257)) (node (lf 8523833403) (lf 8560145024297365651492) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969714099905612644488) (lf 983107) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670170696942895236) (lf 7379454321087469649950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 15570985064) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 129756331606096) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 1279072873654468620) (lf 113254932676643) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485861384) (lf 138549069316126) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 10738532360) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3375437) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035920284480454790) (lf 810727102059282448) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 11543707692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 114358605185036) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 3473789) (lf 10671497359) (lf 10671497359)) (node (lf 1564815) (lf 138548666662936) (lf 1564815) (lf 1564815)) (node (lf 64327135043605) (lf 13422362688) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 1507488) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516071190661) (lf 1008913529518686238) (lf 99516071190661) (lf 99516071190661)) (node (lf 9224227823600260169882) (lf 14227767324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 113257751363648) (lf 1810635) (lf 1810635)) (node (lf 1711436585663037532) (lf 8707800042780114944038) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 1135023667417153620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668906121) (lf 7527172388865490616350) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1044936277747367944) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 12416524453) (lf 7527109330774125920272) (lf 12416524453) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 9371864818334892130348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 91268994875406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389073414974177288) (lf 89619861864464) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 7527172385566955733016) (lf 133603213615283) (lf 133603213615283)) (node (lf 729111) (lf 116561923440716) (lf 729111) (lf 729111)) (node (lf 139104664461493) (lf 936856485370658884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 21475369022) (lf 8053587996) (lf 21475369022) (lf 21475369022)) (node (lf 8389402717) (lf 1144027563506466894) (lf 8389402717) (lf 8389402717)) (node (lf 17114783983) (lf 114361155321906) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 774698303697944592) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 11274813480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 6272532573176966791180) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888517) (lf 3309923) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611234443) (lf 1143993478646005776) (lf 11611234443) (lf 11611234443)) (node (lf 5436448841) (lf 116560312827956) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 90169885884436) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 1144003925751349272) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 900806791724777500) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023647) (lf 139653010145376) (lf 2023647) (lf 2023647)) (node (lf 139654554599654) (lf 7674611236765148987428) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 101715631349911) (lf 13825761358) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111747322053) (lf 113257751363612) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 950373881590972452) (lf 1040479) (lf 1040479)) (node (lf 3318163) (lf 1071984267011932264) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229502117) (lf 7526983229984559317008) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 1008898681950699560) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 1062937482385784844) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828891447050372) (lf 3277173) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234445) (lf 6862963498122637312024) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 1144013269854847028) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317522370640) (lf 747687708834709540) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 15944596496403) (lf 123156241842204) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716906541208) (lf 1144006672784883740) (lf 101716906541208) (lf 101716906541208)) (node (lf 8120901657) (lf 9298077849736501100602) (lf 8120901657) (lf 8120901657)) (node (lf 16980599027) (lf 8707908128071660404772) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969822190145161560200) (lf 16913031292) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13893181639) (lf 774706005379743774) (lf 13893181639) (lf 13893181639)) (node (lf 8302034753247350751392) (lf 15973638254) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244303) (lf 130857453863016) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 1335435) (lf 1335435)) (node (lf 10551960965571011592206) (lf 123158389325888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035271) (lf 7527109338470707314718) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 828752500516749320) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 3490125) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241161) (lf 102264245534736) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 7527109346167288709164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 134149814779916) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176328683662) (lf 7600896311467144855576) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726246480931749908) (lf 15033172032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528306045013) (lf 129754721419372) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 810731505810817156) (lf 918826693899681832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956063) (lf 17046683676) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 116556286296128) (lf 2056415) (lf 2056415)) (node (lf 16980549853) (lf 12349423658) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954577) (lf 684626310076760080) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262138234951729288) (lf 9371846796239801221150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 114358336749576) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160357) (lf 918813493921579024) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 8265096202707324796972) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 12349194254) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 1135014318145765392) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089970077883973778) (lf 9371846792941266337816) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974919) (lf 139651667968076) (lf 974919) (lf 974919)) (node (lf 1135041812513980596) (lf 1044949473497514064) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546503) (lf 12482797626) (lf 10671546503) (lf 10671546503)) (node (lf 614467) (lf 927851479636181020) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 116009215295500) (lf 6241820701) (lf 6241820701)) (node (lf 17114833121) (lf 12752191550) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 900799095143366672) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 116559507521576) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 720657313635139596) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3342701) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550758539) (lf 918817891967795224) (lf 12550758539) (lf 12550758539)) (node (lf 5436448785) (lf 139650057355316) (lf 5436448785) (lf 5436448785)) (node (lf 16040943823) (lf 93468420816916) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 107213926793244) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025317) (lf 1008893184392282140) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023575) (lf 900822184887844922) (lf 2023575) (lf 2023575)) (node (lf 1693419988264484952) (lf 1044936279626416164) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119307817394325) (lf 14227767363) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111478853765) (lf 116556286296092) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 14161362986) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 129755123646526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 6862945479326081286160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724033677) (lf 7600959370658021179432) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 7674584201973245181964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 17043571204103) (lf 3408249) (lf 17043571204103) (lf 17043571204103)) (node (lf 11611185293) (lf 98966247473176) (lf 11611185293) (lf 11611185293)) (node (lf 1008921229322191048) (lf 8265069185507607035956) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852679219) (lf 1044925284241702948) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 138551552344092) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 927836086473162780) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 1135009369001230394) (lf 15101272265) (lf 15101272265)) (node (lf 17114816747) (lf 12349390886) (lf 17114816747) (lf 17114816747))) (node (node (lf 3959660571) (lf 102265520652346) (lf 3959660571) (lf 3959660571)) (node (lf 13893165191) (lf 810734798640676894) (lf 13893165191) (lf 13893165191)) (node (lf 876611) (lf 1044951124778221630) (lf 876611) (lf 876611)) (node (lf 3375377) (lf 134156391448686) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 8781587032269226901566) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 927843788759089210) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 10603724830) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 7231754255613330292744) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3375433) (lf 84122371432583) (lf 84122371432583)) (node (lf 1324114368224616482) (lf 7527046280379342618640) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 121509793800333) (lf 102266124582956) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 97865930522636) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593089371192508422) (lf 3539321) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1400999) (lf 10201071640) (lf 1400999) (lf 1400999)) (node (lf 696403) (lf 112162668904506) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 936839992696242214) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 837768490630152220) (lf 102816351084699) (lf 102816351084699)) (node (lf 761883) (lf 109959216431168) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 114360350015526) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 88521357615247) (lf 1008916280780783688) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455598217) (lf 918821190502973470) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 828753600028393480) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399558) (lf 3490127) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 116557896908816) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300615) (lf 7527172396562072010796) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 10738581518) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892837519) (lf 3539327) (lf 13892837519) (lf 13892837519)) (node (lf 11544101008) (lf 918817891968090136) (lf 11544101008) (lf 11544101008)) (node (lf 8117540287063797563540) (lf 113263120072776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 64328208916533) (lf 15570567272) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 954862087250813060) (lf 954870334929666092) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17114325179) (lf 102262634922012) (lf 17114325179) (lf 17114325179)) (node (lf 2056395) (lf 139646433427520) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 114360618450986) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 1008894837821472912) (lf 684626312492679184) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214667) (lf 1134993975838441502) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041038983332) (lf 7231979435594699227144) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944059559947) (lf 3473761) (lf 15944059559947) (lf 15944059559947)) (node (lf 128105521160329) (lf 1143993478645547024) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 1135001672419835948) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 127552879132686) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059465) (lf 10939990040) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 8265096191712208519192) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 139651802185806) (lf 1827033) (lf 1827033)) (node (lf 8121147507) (lf 1099005863165591656) (lf 8121147507) (lf 8121147507))) (node (node (lf 1261056275853262868) (lf 1597504) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 46734412161093) (lf 927853678659469340) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 14161133582) (lf 15101305037) (lf 15101305037)) (node (lf 2064608) (lf 15973417070) (lf 2064608) (lf 2064608)))) (node (node (node (lf 13355835527) (lf 3244351) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 1143993478645252112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827885064449117683724) (lf 837761893963087912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121032805) (lf 747685508469276684) (lf 8121032805) (lf 8121032805))) (node (node (lf 112709673787525) (lf 3441009) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964965) (lf 711652308303462424) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553310987325458780586000) (lf 900818886352961588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1144045712696983758) (lf 114359142055956) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10134659219) (lf 102265520603164) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 837761893560287260) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901717) (lf 102262634971194) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 129753378816036) (lf 8389615675) (lf 8389615675))) (node (node (lf 119309428072601) (lf 15033983072) (lf 119309428072601) (lf 119309428072601)) (node (lf 8412670172896167502018) (lf 92369580261406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 14161526846) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 129755526299716) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 9003056057440805912656) (lf 1335429)) (node (lf 1279038238836817932) (lf 109962102112320) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754491495030974873608) (lf 116558836432926) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892547) (lf 738678308946083848) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111943) (lf 3490121) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342766215) (lf 9371720687753653223440) (lf 11342766215) (lf 11342766215)) (node (lf 8117504253868195217548) (lf 113261241024556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1071957875780075532) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564839) (lf 116558433779736) (lf 1564839) (lf 1564839)) (node (lf 1990867) (lf 12483231802) (lf 1990867) (lf 1990867)) (node (lf 68727597867123) (lf 11409817642) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516071190675) (lf 954849988058570782) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078618) (lf 13422362652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007643) (lf 1135019264605519936) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756252) (lf 134151559610406) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 1135019269370642508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107668971721) (lf 86869472182302) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 93467615510536) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3424597) (lf 2885804043) (lf 2885804043)) (node (lf 15637749927) (lf 139647641436176) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717199) (lf 9371846803936382615596) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 1071944681774759950) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44531361898509) (lf 10939924496) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920812058490978322) (lf 83570937298968) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729171) (lf 138551887888456) (lf 729171) (lf 729171)) (node (lf 139104664576181) (lf 936853186835775550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910023) (lf 98960341893155) (lf 1677910023) (lf 1677910023)) (node (lf 21475369022) (lf 113254932676636) (lf 21475369022) (lf 21475369022)) (node (lf 1810525) (lf 8265069196502723313736) (lf 1810525) (lf 1810525)) (node (lf 17114816759) (lf 134151828045866) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13221798021) (lf 3522857) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 9371630615761105649680) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 98967321215016) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 8707908112678497615880) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3162467) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994736873683535806474) (lf 7600977371862391160848) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412305) (lf 109963242962996) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960527) (lf 8781587005880947834894) (lf 7449960527) (lf 7449960527))) (node (node (lf 88520417976457) (lf 1008913529116033048) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740197) (lf 10603446300) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728711) (lf 139652204838996) (lf 1728711) (lf 1728711)) (node (lf 8523800679) (lf 7674593222366639472676) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122774184073) (lf 13423370312) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 1144026463994478620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353229) (lf 122609506451536) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 1062963873617641552) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 6862900443329807499280) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082885) (lf 918826688061112360) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047028777) (lf 882793497290637324) (lf 7047028777) (lf 7047028777))) (node (node (lf 918813498284261508) (lf 3539313) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1351139264859291660) (lf 92369177608216) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 123709085573321) (lf 1008905279020466228) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315726417) (lf 134150351650836) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013756563) (lf 113260637044764) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 954855485616750620) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288921) (lf 9371846811632964010042) (lf 6510288921) (lf 6510288921)) (node (lf 8255332411) (lf 8560226089090658467876) (lf 8255332411) (lf 8255332411))) (node (node (lf 7969822190145161576596) (lf 1597560) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670172895966150788) (lf 756691606870229022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101304993) (lf 15571083368) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 130855843250256) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1335431) (lf 1335431)) (node (lf 10478164980977407000588) (lf 113260637044800) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455614661) (lf 139648580960286) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 855771899257929736) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3391821) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384489) (lf 7379508356586416799760) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 138550008840236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 127552744914956) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (node (lf 1958079) (lf 139648178307096) (lf 1958079) (lf 1958079)) (node (lf 102762974726248130400632900) (lf 13690830912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867109) (lf 107764488863812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117108257235077) (lf 1144021518340046878) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 15033171996) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1135020364117164096) (lf 2056413) (lf 2056413)) (node (lf 16980599029) (lf 8781587019075087368230) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769540) (lf 7600959365160463040542) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1062950676256882696) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 11342749833) (lf 7600896307069098344464) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297806) (lf 927836089292013612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 7674593210272011567118) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250851340) (lf 107212047908880) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 133603213598867) (lf 7600959361861928157208) (lf 133603213598867) (lf 133603213598867)) (node (lf 680007) (lf 123158993305676) (lf 680007) (lf 680007)) (node (lf 139104664330421) (lf 1044942876427747396) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671562903) (lf 107214464286772) (lf 10671562903) (lf 10671562903)) (node (lf 21475369022) (lf 138546787123228) (lf 21475369022) (lf 21475369022)) (node (lf 6510321693) (lf 1008922872817385556) (lf 6510321693) (lf 6510321693)) (node (lf 17114783935) (lf 127555295051826) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 9663905808) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 109962437656616) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 78074720927756) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932933) (lf 3342691) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772000427) (lf 756688302966538264) (lf 15772000427) (lf 15772000427)) (node (lf 44535388905489) (lf 123157382692916) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584176538450182222) (lf 7231862348601457147924) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 114909770817677) (lf 1144021517937393688) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 918821190502694940) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826967) (lf 16912449656) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164312) (lf 97867541135396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840344261) (lf 1135020364117164060) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 14161330214) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 1099005864776204392) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692565637) (lf 7600770206279531741200) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 92367030321192) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108474212521) (lf 1098966279404814348) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891648401540) (lf 3309941) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218155) (lf 8264916047727113371672) (lf 15906218155) (lf 15906218155)) (node (lf 114912724066449) (lf 9371846808334429126708) (lf 114912724066449) (lf 114912724066449)) (node (lf 202317522337872) (lf 101166076919844) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 29138736029715) (lf 123158389325852) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416516248) (lf 11543085084) (lf 12416516248) (lf 12416516248)) (node (lf 15101272277) (lf 927843785873408058) (lf 15101272277) (lf 15101272277)) (node (lf 16980599019) (lf 8781695104366632828964) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 17046683683) (lf 1269787) (lf 1269787)) (node (lf 15503794375) (lf 9297933719155262193694) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 16376291444) (lf 843877) (lf 843877)) (node (lf 3260687) (lf 134155988795496) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399830) (lf 10939727936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 7600896314765679738910) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3359055) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 9664200720) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 7822257251347178405932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 8560226075896518934540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3408255) (lf 13892706443) (lf 13892706443)) (node (lf 1417385) (lf 7822257240352062128152) (lf 1417385) (lf 1417385)) (node (lf 134704738771093) (lf 983104) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306044981) (lf 134152767930484) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954846693886673028) (lf 11544059948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705567) (lf 102258876825628) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 1135023662652096576) (lf 1826971) (lf 1826971)) (node (lf 16980484317) (lf 936849888971980842) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 5829855753602429288464) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443769480) (lf 918821193455861790) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 127552476479496) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 128104447385737) (lf 927820693310537744) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523156041) (lf 954857687056285740) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598604) (lf 936849887092932622) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520417992845) (lf 1144003925214478352) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061900174174208146) (lf 7600977376260437671960) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 581655) (lf 116562057658446) (lf 581655) (lf 581655)) (node (lf 1135041812513849524) (lf 1062963872007028816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 711652314142883974) (lf 13087752250) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1614019) (lf 954873077803057180) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 14161117196) (lf 8389369933) (lf 8389369933)) (node (lf 2081020) (lf 13154844740) (lf 2081020) (lf 2081020)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 10134560903) (lf 10134560903)) (node (lf 55528357437477) (lf 918813493921284112) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162573) (lf 123156577386536) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 6051198665889813790732) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772115115) (lf 927825091356753944) (lf 15772115115) (lf 15772115115)) (node (lf 6510223433) (lf 837768491032854580) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452495) (lf 97866467393556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071633) (lf 286748) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 86869471903772) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002143725928598) (lf 918836583665762362) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693419988130267224) (lf 104464611000356) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907571875973) (lf 1135023662652096540) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826975) (lf 14966669354) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 130854635290686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 756683906530738192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960662733) (lf 9371846801737359360040) (lf 130306960662733) (lf 130306960662733)) (node (lf 1049465172316979368) (lf 91268860657676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789811215) (lf 3424633) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218149) (lf 810731500105793560) (lf 15906218149) (lf 15906218149)) (node (lf 941365585509941392) (lf 927840487338524724) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395719213236274) (lf 1062939682751217700) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46731190542357) (lf 139648916504604) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 94566053412892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272217) (lf 918844280247222336) (lf 15101272217) (lf 15101272217)) (node (lf 17114816699) (lf 936849888703545382) (lf 17114816699) (lf 17114816699))) (node (node (lf 3959676955) (lf 900822190994817082) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 7379508364282998194206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 1062965523287736382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 7674728344649111994430) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1106053) (lf 3178773) (lf 8560226106682844512324) (lf 1106053)) (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874249) (lf 109961766567966) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 78074452492296) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3408201) (lf 110510650499207) (lf 110510650499207)) (node (lf 10847144904496058220550) (lf 7600833256674315042832) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886822541) (lf 11543248940) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 12349177868) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564843) (lf 109961363914776) (lf 1564843) (lf 1564843)) (node (lf 942163) (lf 113262180548666) (lf 942163) (lf 942163)) (node (lf 16846315699) (lf 1044926383753330726) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 900809546275553310) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260109995) (lf 98960341893148) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007699) (lf 927853678659469376) (lf 1007699) (lf 1007699)) (node (lf 68727732084845) (lf 127554489745446) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (node (lf 105014166282395) (lf 109964249989192) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107668906181) (lf 927828389891932190) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 91268592222216) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 3342673) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 123154966773776) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967751) (lf 7600959372857044434988) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 855771899660582926) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600770206283894702214) (lf 1335363) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 927825091357048856) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 116561655005256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676557187077582389300) (lf 15839002732) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237015) (lf 94566053412899) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 1144016568389681180) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 7600977402648716738632) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 127554758180906) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 123156108083344) (lf 7379382255796850196496) (lf 123156108083344) (lf 123156108083344)) (node (lf 99740291179273090748661770) (lf 1144001175227400222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 7674701293364533772296) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3490145) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560118005452542083208) (lf 7527172381168909221904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465225) (lf 1144008871808794668) (lf 5436465225) (lf 5436465225)) (node (lf 1135037413527748780) (lf 129751902421006) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10805715087) (lf 13087473688) (lf 10805715087) (lf 10805715087)) (node (lf 64324987412501) (lf 954846691940007960) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 123159530176596) (lf 1777863) (lf 1777863)) (node (lf 8523817079) (lf 828753601907441700) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261056275853262856) (lf 13422362659) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 55531042086981) (lf 954875276826345500) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980386013) (lf 14161182740) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 16376070260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3277119) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 6346391609265000529936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100344827939109294114947084) (lf 7379535391378320605224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258185) (lf 101165808320524) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 7379409281792660979736) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858317001) (lf 918833285130879028) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449976937) (lf 127553281785876) (lf 7449976937) (lf 7449976937))) (node (node (lf 10403094675) (lf 109964249595932) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 92363272028188) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 7527172404258653405242) (lf 5973385241) (lf 5973385241)) (node (lf 8523833459) (lf 130852890460196) (lf 8523833459) (lf 8523833459))) (node (node (lf 119309428007049) (lf 983075) (lf 119309428007049) (lf 119309428007049)) (node (lf 7822338331541218279556) (lf 6862945487022662680606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 14161576004) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 130855037943876) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 1597573) (lf 1597573)) (node (lf 10478164980977407000588) (lf 109964249595968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527523827993837576) (lf 123155906297886) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892515) (lf 747685508200841224) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3539273) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503532199) (lf 98965710602256) (lf 15503532199) (lf 15503532199)) (node (lf 8707800064226900869260) (lf 116559775957036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 104463000387596) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 1368207) (lf 123155503644696) (lf 1368207) (lf 1368207)) (node (lf 1728659) (lf 138550948364346) (lf 1728659) (lf 1728659)) (node (lf 66528306159701) (lf 1062942981286101034) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117108257235091) (lf 954849988058832926) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998013082) (lf 13690830876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 1144026463994478656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436586065690716) (lf 8560145025396877279270) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 1008919579315667022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119311039013001) (lf 1134993975837982750) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 97865662087176) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3473749) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 837748699823554576) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 918828890037256236) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639757) (lf 90169483231246) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 9664225296) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 1134990677303099416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729159) (lf 139651399532616) (lf 729159) (lf 729159)) (node (lf 134706483601589) (lf 1044939577892864062) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080563219) (lf 98960543318068) (lf 2080563219) (lf 2080563219)) (node (lf 21475369022) (lf 116553870213148) (lf 21475369022) (lf 21475369022)) (node (lf 6510321749) (lf 9371900862525073948744) (lf 6510321749) (lf 6510321749)) (node (lf 17114816751) (lf 8560172049193664806954) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 352291) (lf 711647907975233552) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 810740296198815784) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 8781695088973470040072) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3195235) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736881380117200906) (lf 9371864802941729341456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465169) (lf 112162266251316) (lf 5436465169) (lf 5436465169)) (node (lf 8523735143) (lf 10738630676) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731940489) (lf 107212585238552) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 837756396002066460) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023635) (lf 15033368672) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 8781397866791225835556) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 13691543628) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115941660810297348) (lf 954876376337989660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 14161313828) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 1071971072872398928) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271623) (lf 3440961) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517145063557) (lf 711647910256951312) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323595) (lf 927833887450071080) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 936836692819181580) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351139264859242508) (lf 756688304577249304) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 114912858284177) (lf 98964100087860) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657385143260479568) (lf 7674728321559367811092) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7748434236364146507923) (lf 116559171977244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614568) (lf 1008898681950502940) (lf 12416614568) (lf 12416614568)) (node (lf 8120901705) (lf 7600977394952135344186) (lf 8120901705) (lf 8120901705)) (node (lf 8255266875) (lf 8707800041680603316260) (lf 8255266875) (lf 8255266875))) (node (node (lf 7969822186296669536392) (lf 16912449571) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 94568603549726) (lf 1630279) (lf 1630279)) (node (lf 15101272225) (lf 15839420524) (lf 15101272225) (lf 15101272225)) (node (lf 3162383) (lf 134154378182736) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 1597575) (lf 1597575)) (node (lf 1279072873654419468) (lf 113254932701248) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128106595147973) (lf 837756396404949022) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1044923083607834632) (lf 1990851) (lf 1990851))) (node (node (lf 92919001391241) (lf 3440973) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 7600869285471334072336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 139649520484396) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3539325) (lf 13892722831) (lf 13892722831)) (node (lf 1958031) (lf 837753097870065688) (lf 1958031) (lf 1958031)) (node (lf 102762089264516544363790356) (lf 13825065024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 114361558630480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136316053) (lf 11274616867) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244511) (lf 983068) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 1144027563506122816) (lf 1810587) (lf 1810587)) (node (lf 16980599021) (lf 8707908129171172032550) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 123158389522528) (lf 88521357598865) (lf 88521357598865)) (node (lf 7969930299079227113608) (lf 7822320294045380313118) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 1071957875511640072) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3359067) (lf 10403045515) (lf 10403045515)) (node (lf 15637749925) (lf 9371783738148436525072) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125265038) (lf 9298086849239174463532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 93468018163726) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250851336) (lf 900827137522073616) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 837768498751226002) (lf 7822320290746845429784) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 974931) (lf 13691191372) (lf 974931) (lf 974931)) (node (lf 134705544077493) (lf 1062957274937262148) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10268893319) (lf 12482723875) (lf 10268893319) (lf 10268893319)) (node (lf 2621505) (lf 139646432968732) (lf 2621505) (lf 2621505)) (node (lf 6241820749) (lf 14161084424) (lf 6241820749) (lf 6241820749)) (node (lf 17114718399) (lf 129754318340146) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 837748699420655632) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 112161460944936) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 7674485122781442850828) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431499) (lf 10200776728) (lf 102815948431499) (lf 102815948431499)) (node (lf 6510223437) (lf 12080578612) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485263) (lf 91269397528596) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 107212987154460) (lf 14026940557) (lf 14026940557)) (node (lf 134702322573461) (lf 927828389891653660) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023623) (lf 17046683768) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583272) (lf 12349374500) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88520954912905) (lf 14227767331) (lf 88520954912905) (lf 88520954912905)) (node (lf 112713432342661) (lf 1144027563506122780) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 14966636582) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 1071986466035187820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 9371657637358869921808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130305886871693) (lf 1144006672785080360) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542600) (lf 90169349013516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 774702706844860440) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 918833288083767348) (lf 123709085556881) (lf 123709085556881)) (node (lf 202317388120144) (lf 11007164452) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 46731190509587) (lf 10939727900) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716906541208) (lf 837764092583575580) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 9298086856935755857978) (lf 14564368585) (lf 14564368585)) (node (lf 16980598971) (lf 8781713118765142343716) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080612379) (lf 17046986878) (lf 2080612379) (lf 2080612379)) (node (lf 13490512007) (lf 98966650126366) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 16375513183) (lf 876645) (lf 876645)) (node (lf 3293455) (lf 130857722298476) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335443) (lf 3391773) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399822) (lf 139651063988288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 837756400163045406) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 7010501413119470108680) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3408207) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333122667058069512) (lf 109960827043856) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 100949364644900102929465358) (lf 8264979109117012951084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 3441023) (lf 10671480967) (lf 10671480967)) (node (lf 1417361) (lf 837753101628162072) (lf 1417361) (lf 1417361)) (node (lf 134705007206549) (lf 16912449600) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305913909) (lf 12751994942) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087250813074) (lf 13087637548) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1432213955031851066) (lf 927843783054671900) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1728715) (lf 1144030862041055296) (lf 1728715) (lf 1728715)) (node (lf 1139548161054703836) (lf 1044936280029069354) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (node (lf 88521290481808) (lf 6198790635077291409424) (lf 88521290481808) (lf 88521290481808)) (node (lf 8560262142083443753096) (lf 927828392710619166) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 129751499767816) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3375457) (lf 13624500363) (lf 13624500363)) (node (lf 12416524425) (lf 1008885487811166224) (lf 12416524425) (lf 12416524425)) (node (lf 53331750412365) (lf 9371900847131911159852) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598572) (lf 1044936278150021134) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731956877) (lf 1144021517400522768) (lf 9731956877) (lf 9731956877)) (node (lf 1089973376418857106) (lf 9298077831044803428376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974871) (lf 123159127523406) (lf 974871) (lf 974871)) (node (lf 1103514964915290292) (lf 1098992669026058320) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253401) (lf 524323) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 1008916274136809500) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 14966423564) (lf 6241755165) (lf 6241755165)) (node (lf 17047716064) (lf 13960151120) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 927820693310242832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928551661581) (lf 11275272232) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 81373255860236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136196747268) (lf 3342703) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 1143997876691763224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750363153) (lf 7379535397975390371892) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 12349243412) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674566190327676371080) (lf 1335324) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702322458773) (lf 1134993975837704220) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 927843783054721082) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 107763145932836) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007061) (lf 15033172003) (lf 119309428007061) (lf 119309428007061)) (node (lf 125908377247941) (lf 1144030862041055260) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 14161428530) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 134153170223166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760533807327459983364) (lf 3260741) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 7600815242275805528080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301325) (lf 98967589650476) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541313192) (lf 7674593209172499939340) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 43432789794827) (lf 3449251) (lf 43432789794827) (lf 43432789794827)) (node (lf 15906218125) (lf 810731503863889944) (lf 15906218125) (lf 15906218125)) (node (lf 1008921229322190992) (lf 1135006070466347060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577896691) (lf 1071946882005975076) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 139651063988252) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957843482) (lf 1135001672419213340) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564270233) (lf 927851479636181056) (lf 14564270233) (lf 14564270233)) (node (lf 16846315707) (lf 1044936279760633894) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579283) (lf 900827140340645946) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 7600869293167915466782) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1071972722542493758) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 8560172060188781084734) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p40360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d42b6913d038a464e461919191fe20528c7d10b043945a61cc9168a31b17741d1901ea2d3174c2da9168a31717748c4c3a321fd453e8a78828a30f1dec3bc861aa30b14343bc8708a30718c433d51818bb61df41d387b8a2ff0454259517d8a121724293517b8a12149a8bcc3d30a4545de2758449091945d631886bea2e7149c0b881c4a2e31424291516f9192231a8b6c68d21d545ae0b48336a2d315b48b3d1470bc945960fd8210a2c708448b0d10f102544160fb81ab220a08721c5c38b0389457e0d5912ea2bb0e541d940a783760fdc2ae40a5814a001c053515b8d921bd28acc5330bc9455e43b88caa2ab1b6436f861aa2a705f488bc505222d45463b2878ca29b174c8a6514f923622fa88cc5d3223145362f288bf1236446641489192231446e2e0911aa29723244128210a2930804084822ca23f159c282911ea28f0ec48a2c8c7119221ca8a1c8bf2283246c48c513f8256083a891c1852245446e1cd911aa27b15b42f2513b8f4a44e648c9137923644d643583b0a2670fcc21e5131921e2432897c5d5072e07f410e512d922222b428c512b91824062894c0cf0d4a39ca455c8ab224f243c44351258f1a410480c48ad91fe22b2891c5bb224314142b0851920a24062883c5d30ec2441c3d2890d121e247288fc519038a4476455890f1025446e2e98761220e2434487882b123a446610e853f0f49445e28c88ad11fe44564108210a2271e342f29041a0822432888c58d0f1920c64648830a21f243c40f510d918e2324481510b87624426414891b10d5441e3b0878ca20b0844881c8292203246c40e50ff836a407a363c5d70d8d43f6100822e84c700e413150fb8b920f4c29250f98ae6071a87bc451205d21060408841120e1f7232ec65d0cb61572034c2550cba01a287ac90321e7232440c50f190ba20d2877c63f0a421d0285fc635217d43ae31886c0a1c704fc07540f5817a16aa078c0f1001203d2864c2590e0a432414948518c62195415686788bef096487545f58c7e1cea143c68b21d1098602c824b0bee0a1c2fa85f904c2438c87445f7849621044218907121220d442882610bee43a2876c0630ab943ae0b48357210d43a605682cc9077202c46e883aa1cf170c29350e58ca610da871c4951069438612c83510e060cea440c8bd1101437e8538834a1bb03cc86dc477091216aa86cc3f50879435e0b490d58086066a869c64b0ce1434634486aca19f0bcc16f50cd87ee008a865c3b90a260f3a864c013067d431e1cb8bf6a027096480950c58aee1572861c6310cf143060258521034542fe830867aa17b18cc33c50bb86820dba034c0690525415e0259056a1731a3435f50b7840e081401147e992121fa285ac6db0c351f1e3e38004a16708141c647cb8f960012858c63d0d7d236647b88d887db0ef424383eca15f0ee4315851307a142b62bb8526a157120c23985aa90bb241c42e481b838e1f6e3ed881a91eb169424847d38fa623d2854c0650ab923ce1de83ec91b70ee41e8872910fe1f2646e88f2865b1bec12888790f92217419647d78fae236a853c90710814296129804d0c8609f2422c64f0cf11f3e3e7884491ab17f43eb88d4895f0efc03284af0cb20ff2851c6bd21431a3c34885aaa13f1c0c39d509d84a61c0c320827f00160cea84dc84321332424428509782c60caa84ac4950fcd424e1de804d0c860fa2848c7b70f85213e1de804d0c860faa142c24d050920360c487d38fa6203224ac907109d123e24a8593091d423e2268490a11b15fc21e47ed917a1fb2845c7eb211323dc43e50878e060cf2842c253009a190c13d483991ee20e2841c629006a099a840c69b017e0b7a468c7cf11a217f2363c5c30aea17ca361c6c30c021b1a83fc24f00b20a1a83ec7fb20f7246c41450798c6a19da83bc70306aa1cfa564c35106e12b1e56484e109a62b1a564d077158e1304564507789b6133c6d34ac7959a131c56350759ec60d24773443f80aa10fa625cc4b0cda32aa839c0bf0b5541c63a3875b17d70ed447e88ff10dd1a063408beb0cd630e2837c90120db23a4445506b8bae15ec27c85f297db2ff43348c008d0319b43348bec8cff1a042ff867ea0d3175c28485750ab9419e2eb84e9089212ca832c5d92061418e05982f301d5418621384170ab9417e34a86e4a0bb1e043bf861aa0b740a411a90598402008a21fc64b051110e621f85470871415e1de85210c7e0fb234bc7b50f851a5634b86950b5541562bf81eea0a715fc0f850519182413e48788aaa09b0804060504b8b76145c824c20f208f22b447f8820a08b16d410785e32087207c820c90f118140fe2218462a07b114425c4e638566398a452c25304aa0b1a3ecc7d9114940ee1b5819703dd40e62ec83f30892139c25950378eee40d6168838ea067175c276903187e612da817c3f30bae13b4259502d8eee1e7a815c319071d0e2e414891b102107ce3d288311192248a0f4c1f30a9607a21c4c38b0b520e22814c1b903fe08d2813c6330ced409635786b50c35408e26d80cf0269408635886b70c35407e101822ea03b1bac3748ff0a03707ac0f6809706dd40662e785610b5e179280bc5cf09c615b42f45015816202d42d5501382d20cea710c24b04c53816710803100563812710ce79004e3882808c04301d9403e313862f1eed) (q (ReplayFast.packedGroup 6 0x1dac1cc91d715ee0eb4901886f0a7e14c447f927f102a32048dc81c5197a05c42934af399422bcc2b99249194524666438ca71892459c48c857d0afe4a4248ccc87254607ec8b38c4b1232330c2e39269064944ee1cb918f0a6649e248cc5d30ed60e648eb913b0bae171c1db920310d614fc48d918f12322fcc3d382390da617cc2768cb49897312494785c7192e175c33f876b0732475c901853f231e2fcc11c85f3189613c4192513b8ba633043a3913aa547329c6425167990e329c6428c970b9e1dac1cc9167076614c443a87a510ee2492950c7750ee6186a94fc4eb0915328e651866b0e8e1d6a94ec5970b521e7a444c8ff1111145e282817d22ca411c28b529ba32607028b4d16919854a662e785b522ce331c57c8cbf236a05f494bc8cb22ca209e43b8826995b15d465691d715ee468665591a1197932b657c8cad197e468603d8c9d8b7605f40e0916122c93266943855f1942328c5798c99193e1d1c03d866f0aea1d6c64e890302fa232440c81c0a2d3475c6604c83990a45a42da85cf236a475c4608af9121e207c8b291fb02e205f464191a1197d4a469488ca8a51f4a3c6545287a50e4a5c8b4caf722d2331a94bc5cf0ad646d48b388c711862be465688c911fe01ec3378903102a4a5693b81c6a50f4a1c64c5293836a08dc04c81eaa3af174c8eb5291a51e327a8ebc76b23ad4a3e6608cc30cde15bc946c7470ed60e64945c75b11f24a2648d85d312321e928b3c5b50b9e0e648b352878ad2173c6508ca3236a19bc3a39285a21a1d6a8a6c5b50ed607ec1ce914d250714cc29881f2a503033c737527580f249d28bfc5dd07e613bc8bf52458bba49128d9c579236549161d4822ea0631774818522781ca008a818c1252061488e2828516994f329c9138c87244607dc62487bb248a325a1ecc52322f20f64360527f82f649f691e83b6a48f491c40a52458736463c29981ab248a2bda653d2230f76329c64b527b8b3e157293cc5d5076a21ac437891b11fe20a447e821d24ef14fc3ad51f1a21e21b2653d223244e321c2e38325073615f42eb85d5189208f493485f30cfe12ec2788c4b0e8e49dc299856f23e2329c48d86d31e5f19ac47086f4989732d462586d31e5e0c547a152778736491293ad235026e49ce44488ff0ffd49c62dd9214a4df0fc4208526d913a1fea8fbc5bf23ed49ae37b88fd11fe2392934c23d20d5445e2dd9116a4cf094c1b15265878a1022931c185042149561b1925506c949860c29116a447488c648513787361d1c2ea81ab226e47c23e8c005117a1f42911d223192546662da81f70baa46628d9c7352365488e9138c870eee312491187c2a4bf06ac0e251c58a12172c8e252238bb617548da88c7119223ac481856b0cd6485c3ad83950e861ee436486e324454976103844d0b55496e03a81c6a4b32a040678c8aa4af2304487881f04254956024827aa4a70dbc0f452518ab207aa927d10f0ff94936208924ba0da205a924c8fd248f23fc9155243822e40ba913d22724862fba917c75b0da648bc48048b1919222c2402c877100938ae40088e910e20eda711ce4f1c460a64715489d92362272921c3a3248608ec19252458cd641c2921c2030bae08c40898324839300ec07541c1839214cc0e051898bae08e48c452418b1a160c108523f868e084291ec1c52477464443752398a0a15940c2871f0b7614628bcc50922f148de06784c3026943ee28490faa46b19bc2b7807907e213242085233a3820eda918c3d5091d48be37a88e791d2239a90bc5cf242d489e9138c90a45b0f64291522b90de0eda914c7330f3d489e6439221192548961f1804ea4471bd42658c8ca443173c90d50ad8a12172c39a90aca43f0edc43988c9118e138c2f3521d8ace46e28d9c5090b9646ca90dd1b52433231c4648873076d485e8a391b4a42b05f4108518f8baa463a909c509236548463ac91eba3d62432907c39703560ec4884912ea41b44c4436520b8b8205ec8d39209a2c20712903c39d03e7174c0f951ef8ae647ba902d1cd0eb1480e2e9913aa3bb14140be91dca40306640c88022a3ff1c6488951fd8cd210428fdc1fb234d47e62e5879ea3ef033c10751f5889216aa8f9c5a7092547c64148919043a16343d251ef838a43d43ac51ed830a16ec38f9116a3d7243c47d51e9904a232448a51e78eca479638c878ca35346a43aa41f383e608728f1c67f1e4947862bc81eca3bf14148eec7170a31149e28487350a4d476e2248502a3b317042b9871722a5475e3a3839922754756460890f103e16d48e9c17104214746487881f0421473e04c9052a39b413c47d4085811e021401151078e8e441a889c5cf0ad616cc88951cb91f61d628e4d14111f1471e3a787510c3547162bc8526a38719a478c51c190ee21d28dfc921114723a445151bd8b16084a8ddc077038d46e60be81c4a36f033c73951a18a121cd48d051b58ad616d42f2501f8bba0e9c80f51b3832e149a8d8c56f235f19a43ad45e18ad213742f051ad8caa19ea8d5d015004546a629d8410a34f05ec10851a580ee070a88cc63704f1440610891012231468e8808918a343172c293519f822e40e28cec5b52279466e0898246a2b321ac439891b119220a446391590439439e28490e6a33344f40d588cb043a20ce43b8832a32f171427b85f2a32b) (ReplayFast.packedGroup 6 0x4a96373849aa4ef464445d857324ee487294ac5c122a1447688e81c2a51f4a543aa5275917649d494783c30e1614aa951c7c7100d4a66026864304fd4a5629d8408a51f19a43ae5275911222ec33484090a761d6a930c443093546d62da928ea34f227424d51a1a2e245ec0cc83e8a32b11842c4878ea2b3012c1f45105a20a03728a9c4490965449634f849088df11bc2d551218da6126a88cc63507c944163e687eaa1d302043e587dea19f05c48be5097807a0104292508380c2157282dc89d1125412e2e891a0a08b15e488c43d98a120f6281dc4c924e9246e2dd9260921f16cc89249098b9e4652483c5d5220923fe2dd915291fb173c8ac48db8c56236a47bc5dd20b523be282904a91d3173c82248df8b5e448246ec5c1234d098e317826291af173c8da40a78bba029a469c257219d233e12690e8919b094484b443f853610fa464c24b210522f62bc903a90ef08e45a8421f8baa087a141c24d050517a62e785e8865f0944197432b84a20caa145c24d05150b3612782cc8597093c16542cf849e0b3a1e6c3b907990f3e1dc83ce87970ee41e543d187720f42133c24b04cd12762e8849c8a33141428c45158a0a145228dc5050a35179e2e785e68f4b174c3d2421b8baa086a110c5d504411e9e2e987a68f47174c3d147ab8ba61eaa251c5d1094512862e884a08937174424d449f8ba2127a132c24b04c9097e125825e909b21dc426458f9192163a401c8c9100520964648824911b232444647cd91ee1f323f0c8f70fc122d648488b48f9724243e5487b921221ea404c909101120de4848836913323a444c485b91d2216a400c8e91001212e474884a8a8323fc2a048bb91fe23f23eac90f0fa92256487889490b3243c42c46fd92361bf2448c91b1121218e48d886290d321a446f48b990d2235a453c869114d220e43488828fef22f43fb47e3917a1f8a433c8dd10cd202e46e880a8bfb241c2fe47c7920e1f1a3f7c9070fdd1bf647786fc8bfb23342fe48b791a617f245ac8cf0bf9163e45d858e912322dc2c747d59172163a2a0c8b50a81111e4488446800b1f5400247cd8f9a0012949c747240f1dac0fe9206a523192c144c24d051117862e785e0843b175410e528f8ada178e2e785e282d70d44381816b067545e62bb85c922f14a1e0da822e8f53174c3d4512d8b9644b28cbc5d7232d48b62bf9292a1fb177487e516b84b245aa864c65b219142be01b90ae850f093c14350778c8241da843c259210d42761aa909ca07b176481e427f84a609fa13ec25304f90f961de83e487d70ef41f547098a1a1c220b7c50f02dd09e6129827884f7094c13d427784a609da149c255052517ce2eb85f28a57142429545258a121492294c5090a51114e1e0845287cf0ef41f3521f816240421f4c3bd07d112ce2ec84b287fb0efc1fe42df84ae0b7a25ac5d9096912c62ec84b0896f176425b44b98bb212e23dcc5db0f710cf612c833c867f096419f433b84b20cea19bc259066d0ce612c833884671774119422d8bba08b2117c5dd045d08c62ee8230998315ec66051858e9e4612840c257210140a62ee9028a43706cc0f551dd822e419a8dcc041013d08d62ee8234a343086c2c5849ca33b110c2305173889212428b4c03b013d459e3cc848ea2af13d421b51498c661ce489ec60b0cf144b628487312459148e3378522a24f0d247ab511983da07c40c78084a1ff17748a44cc7883e1572661c69f091d22ae39188aa9983175c2e284f30be523662e08ca690fb236443e4cbf8b82459265ec0c3091932663918c989977245444dc8c9113522ae28285c1115532b645889149957449c44a4ca783ee0842625c6370cf5231e3b085c10f1922ae3c681852259222e4558408902b173c89e88c71186232447f8903102a329a40cc5cf2339148e284807b0ae6312c29f853b038e205c40c88e91192222c481840f0eba0f0c3858522821304240868022995315cc2e091dc994f15cc03d866f2529328e2798c9f887210dc31986530cf132662e09260990706d480f45e58b9e1792640c7652225312e28485730cde2fcc3ad853d1202240c47488c91116206420781c1078605c42924bf38ae601ec33781c721ea1d6a57ac23903d92466224890d8b8a13a424548758bae08e487f48298e8e1d842e087190eb223ec40fc90f121a1e322afc8fb0ea90eb643a8829075a321c6538c4912322fcc2af8af5189619ac1db886d10de243c47f881f11fa205457b875b0a7e1eec87c8cbb00f615dc6544c4b998215ec2ba91a097e7321c6248ca7075a20a443a8919076e21b4437890f11fe207c47e881515ea2bdc3dd8cc1197619ac2b985090b961d6c3ae853f0e1645ca57ac7bb15e92be62ea81ab04392bde2dd817d22c921d64148c870b9e48841db8af710ea455c8ce4829990e20a42af857d1922173c2da92190bc92bce12991189053321c65383ad10521eec64849198f76327a414c5b50b9e2464910921f076e2a24435886d10e6246c48788c91052207c46391650bc217940b88cab0a664a4c8978bf29233173c90d8ca0875b321c48c8c49194e0eb45798af922d215ec6564af9993e15ec64c4af38abe4a1c9108577253232821d6cc8315e645a42e383ad198e2be43358573076e21bc47f88fd102a1d6c3ae853f0e1646e40e28cbf0a4f05c48bd43ad8b8e))) (q (ReplayFast.packedGroup 6 0x50460229410a7cb136c9f2544f8b4a122aa26c2030461512e2a58559087551261e6887b0fe104461fd81110965511e7888ecf06863bdaa22c1ff037208ba965c5af25954aae0ff92aaa8871d648f58792a88306ac9f6543f8d76124a002c0cb000948260bd85b5241247eaa1ec03b01d950ee221849ea37b46f423354398aca47b2a1bc2d1071150d63bb838ca8671b4c3d452c9840a0cea960c1bb25814486269844307e24482952c4d308864a9496454319aaa1c8c66b4b378aca15bc59b542f8e8e2e6aa16c1130465481638b9204a85713e404d857b087950a63348cf4a84f07dc57c54238d4a508aa12c0cf0b7e084aa11c7650f1d48169028514a8431844360541f88a616aa9d2c5b7078a4e922c7c58f122950763bd87b8a83720e43f554198d561e3a0dec1650379505e02494158c8209fa216c56b08590e2e0d5838b15f12d1602588f2885b15942b98b44883710b420d855ca827194c328855c9b6b16bc28c4b47968e15b46da52c78b6e119c9638518a803500479554118c7a0c0413f540f8e3e16dc99c540d878a488aa05c7471a9950263ac910d0bc5501e3a38b14a80b15cc45d91910eb614fc0e2540383563042165c0ad0595500678883451ded0b6616c861aa7ff335c38b8cd8a7fb07ec2e08212a7f7138c2f34ca78b6a329a9ead3d508694fe60fd8212a0a3414491c512b80ea07020d2d10f2255067e0d2800b033d4fde26c80cf11d14fd60be8908a7e7049481c53f18e2e1d629edc5bb27b6406289fc7170f1944760d581f70ace05f42dd911d0a3222a4459907b104e44fc10d53ef8ac64b229f6c17b1211001606780c5079a220c00253eb808a03aa468c08d0045111e4688446a7d3112409284b8a7cf23540378004a7cb1a9423353e38bfa21e2858c69321614f8665f93dfa08620629eec17d0b7620649edc8c1221e329a9ecd31f09414f5e8c881c2a7ab010447953d3878216aa9e8c6410e714f3e03c8136a79b16bc2f153cb8892124a9e4c55b04694f1e022827ea78b1d1c3ac53c3811a025401146758ce619d430d48b7916e22041e653c18cea0f5421a53bf8efa0e329dec66b0eb94d3607e934d093d4eee07e821aa77342241e653b78d4a2de29dac655000e0a4a9d9c2672763220c41f46dd8dba1b5c30d53af8c760fa29d6c201023608b29d5c6690ade1d1c22183f10da6126c9cf88a0a75307dc10e53a787fa15729d2c515258e11aa9d1c5b7207e4b1c28a505ba0b6119a9d0c515239b47343aa53039142247c981539f91761d6a08cc201023208b29cec723030a3bb29cdc81d20f622749a8d35104354e661fd812320cd4bd610d83c325ea20aa813c633204e4e5e305873aa72b329c9c9d0430bc94e46380873aa71f02bc075538d91761d629c5c77d0f714e262ab843ca70f13bc9c2c3f309614e0e04481b703d54e0646092bba21e44c495d537f8b9245f4292870b07864a3a9bec58908cd4dee45d8889251d4cc6352933108c14de62218890a6ef15242ad81eaa6eb156c0f653738b4e12429b8c04726df18fc1f5536d87e24982962c5af0ac213441e292c4a6d7044401152cba59614629b4c3eb0c7612429b3c23526cb046408f8022a6c74cb43cf46878d0e22428d4c0790cde46a29b0c28d00d54d7e34f86f6a6bb025c0f4535b8a8e15640f75359889212e29abc64311e53c1679d8f0505323be29aac55b03e14d4e0da81f0a6a314f424e534f897e49829a6c58b04354d2e1f984fea6930e549a3c6c90f714d1634686c0a6870f0c3859170a683443c107533f8aae12e2986c0cf26194cf61e18462a677228c49087a8a673481428c5337808e0fa299ac49b237e1e8a999d19125d103be05780eea23b447428c53318b121e22997c3c302e21492973c5710e1614ac1e1840ba5ce102a996c5a509254cae2f88246a653030c249532788ce2264411532580b6028298bc747262d412e07e904aa6470284990c01303354c7e451882ea63b4a842d5531b838a4c6629f8758a62f1b4c3d15315808200ec24753138916011c1f55311a2822212986c5bf221e2254986530f83ea083a986c20f2617162c2315309808603aa983c44b0c354c16812844b09154c0e24d93018b121e8a97fc58d0f494bf616d838ea5f7405407748298ae620a297cc7470f454bde1c385aaa5eb413c28a52f3840608d2978c03d01414bbe00c819aa5db18cc81392eb8c161ce2974c82d1142412a973c53d038d4b962898754a5c71dac34ac7470f49149e3858526895b1a542568452a5c30fcc25952df8ee21f0a96ec44d09194b6e02083e6a5b319a48d452d7875208d296ac6390d7d4b4e22585aaa2cf045c25a5049a2f20f4c8b34ca98b8205f48248ca8a5a306ac0fb821aa59f16d42f281f7117e4b3683d821aa207440c10d5143a2861792965d04f11821792964c3c524461184963c899115d4ab62d7871f25594b16911904f1182178a445c5b7078a222c91152c389361bbc3ecc7d911d532ae2048cab08c14ae695c87b8a3fb0fc48fe52c18372008a95fc7610f494af62d384b8a57749043c652b98d92128295bc7350a554ad631f83e8a567473428a4741889212c239ec7410c061cf28e5c5670e2e16e428c911f209e14fc8e552b18b161272957c6251c414ab62f190510a314aae0dc816ea49b49340e352a98fa222da953c63507d1) (q (ReplayFast.packedGroup 6 0x565e2ea8a9b15462aaca11876503fa110c2c75595872e2a6aac9c1b7011607aaac8c3a32899563e08b92e189de4b82ac6c7470ed61b4c99a558b8e9e0ceaac4c6a50cd2134c22183f12585503e2bd84ed0be54d1e2b9817f281d22161f884430a0a16dc1e28409110a2274448849b0ebe4d1aac3c2330462152c2cb85f2ab0b0e645cd55838b7a1c5c1e29151195a1452ac0c4f12afa55fe2a385f2aafb045c37184b6aaf745eca9b870b078655e63ae906f081155de36984c10de555d627885f30a8e152c25985a7045955ce2db940ca9370e6460a4a83a9362a0aab8c5bd2845496e2b9925aa77b15cc9de52ad8ad64ab2445c5631115243e391890eaa7b1a4ca9e551784aa545a6d4c4cb1b51529e3198844968f00f4a5346fd885a2d1a283c5070df9446e0fb911a8a4318fc290556f8c9e430a8a5c03f22952cde2b98b3684c7092c13155378aea54daa0bc35f282d44b62bb912caadb1dac1cc8694a30b0ccc8c248ab8aca22aaab5c6d328e61e9a9edc18527b555a6885821ea8b712dc25a83fb28b5559e2f084dd118a559647386f6a18b14248625563a0f617543b2912f03fa14e444844ad8b5602ec2565533aa660da2455cc990b1a22aaab0c2030bba1ddc2e685aaaabf080c116555d846e06d40f890ff0109556e22194d49c9f0ef41df860d0c0a15dc72755598c1a181433c5557a2621e22486c3bd07822432aaac5750b8645c2aa9c3c1077e13c408b84b2aaa30ef41e085c509ee122a7a7c3bd077e1834302857b09f2393e21a8437013619e2711ce4f1c460a6c14e8f4eaa8313d4aa0554f877a185c30285790a4a45c40cb873aaa9b32b43c5554b839a15727ccc2b504f53dd64a786691291393e7278f99052e3dd2aa4c3bd077e15fc21d54b1a9623e92aa3c39d0f4a551629f821ca74b13549d255438eee16aaaa0c3bd077e02642bf8436a4af16bc92b93ccaa7f0adca9351b5a36a410c8fd553d85ea1b02a9dc2e505d23e6c74388d38166234aa9cc10b08a212ca952c3f10b7e15c41e2817d2446222c454889d254954de2e1852491ff03340678bf08a4314841f547938ace23fa3c5c78b0b061e4aa9ac3690c7254ce1b087030e710fb6023863b07d952a62ec85d7295154c6182865eaa5f096412b8390887f093421f552d9b72374414b8dd6aa57437c1325521aa420e32a51c045294554a60a98242aa4f18dca92c04504f50cbe37d832eaa4707f457c550d8c6e0af401f827a85630ac4a865521860e0e42a8fc0810fc620f2a8ec6090d81546e32a90c2aa3310c405155178c1a0a4401155158caa0a4aa89c1fb23b129de53b8397156d54466028d212a1f0e74680550d8caa017c149550b8d120b32a84d0f104cd541e46490f11199541601e80a2aa0704ac029807caa03437ca7954ff87360e64601541ba8360362a7ec5db0bae1efa142c7cf050953ee02a94f0a9f3175c2ee8159048553de2ed85d70f8553d609480eca9e70164a78c64d051153be359861aa9db02bc093529180b24a42a75c1f70b6a083a9e6c561279953a692b85e6a9cf175c2ee8242a9cb016c09354e386c614841b054e180563882a6fc0311c4153762129092a9b70204a6cc8830fc9535e2be823d232d53561f884c50939534e381833aa8ff00ec09d947e9b4f135c6d34da98982131c6d44da7899613746d354d18d1a1af298ec5cd2639533e215863500820faa9d2c563274953360b380b70045532e2b485e8a29f14bc29e85e3229e0872a64c56f0cd24dea047c579011e06540f554c78b6a451c2f254c5808218d421583e8a9871a4c31e82f90d8153063348966a97f0be4a4554bd9eb638cc14b8f7ea8ef15ac2f49477118952ee2e585cd11e552e61ff8676a96f003400d80eaa96b19ac5b44f078c820d6c39f4efb9c2e3c1c14b8efaa967075c16354b19ec20b8c74954af86d205a419f5495a95e525474082e51ced52561739494a95f3a5c7b282e31f5152b61738feaa957001c009819c96ef26e44de91c695072a0c5bb80cf1935289651b8669144952a624084fea94f075c04f54a5807e528e31e827a9cc300d401c80311cc128be51784dd09ae2882517ca25098e28ba92cd25916e9528640288caa93f033c09c549d8c8209e2a4dd497171152663358c50a92f035c0668aa0a92b0ba47a85493808a09daa48d0152611523e0fd891aa7bf022401152858ad619ac94285e4a4134f7c8fd514b856a09da430c56d24110d2e385834b22962182a46d01528a203aaa45c63d04f1522602181a2a90f003400791c6842f16fc06b8214841b08342c28216a90b19443a954838b62178aa40c5b109ae178aa3fc0af01d951f63859178a8971984a25547b8092013429254798c0e003430c819b0e7645eaa3bc8e70de551d62d985e29357096412b83891355492e2b9866900ee071c9258412a68320ac06785bf268107162b981c4a8e7162424d547199823332a37c8bb236151b649088a3224151ae2ba85c328c61c0c8099464a8d318e439d54678aea170ca30d17128c245eaa32c73b0c7e1492a31d17b22e205a4a30c04b0335517e2ca8597071d5176814945d046a23dc2d383fb096551762ac81bb0966516e2288022a8b312dc25a855928af169c11a50fb8aee43eaa2ac69108a5514e3048676a8a3010c0238524821351140849059a88a08cc11881bb20b1) (ReplayFast.packedGroup 6 0x5bde06492a8add7159438f96eaa64f033c9939424adeb458c0e256f382fa2beab74d6e919a65a3cb748d4aade305c4ad856e9add21c5cb76c73d1e555ba6b7496ecaddf0b44a2f56ed99b215945cc96eb83ee246ab74c71f27fd5b9e1cb83b0adcb0e5c66456b98d4a19a4b5c51a78886469ab71c80511d95b86335866918d529ee53d84432dbf19ac8d356dd8d920e943dc564b86d6592ab6dc5650b6e1452b6cc1b721895b5eb6085aaadab14f410e56d385c24beab68c63b07c922be2b788aea71b0e6c3a395db076214cc9c6886ea83316f4a0c56cf8e661cb430d56cd8e161a7c81656cb8cd25792b5bc1fd072e5adc299918ead6f0e5c0fe83b1231e5af443753d587e613b42bd93d5086a18fcb50879ea74315949d0528fad6e2ca2457c515115e413c83688fb251d5b263358756ad8f2fac3ac56c5872e5b0eaf39150ad831df4afc838f2d7f1a6c229503f898640fab44c1fd072e4544485907b2ac61104b44821ead7b22ec98c55e9872e57a2b53c6f72d4e238ab5dc6a50b7a5ae6b579422ad6f0f143ea56b587e232aab59c6c927155ac607e813488d34c7c23456af89a65592b56c57521cd5aae2bd83f309da10dab54c6ab2bd757ac1db50cd877e4332b53d1310f15503626a8138911716dc334940d1116413c29d88fb23615a963fd8134ad4715d4a28963ca7ab13b41f9857b27aa44cab50c63b0c6210d2b4fc66100da44cab4ec66919c95a6e1608376ad331fa43ef5697917622243ae934308115a5633486f6ad27200409b56918cc244ca97fc5730e8e0e6c97f560987e65822b47d5e32bb15a3626d80d122331aa4233507da0fa04d23eacf3322323cea29ac5350fa95a2e2788110ad1303dc8175557a496071c98fc3c3259b1c2caaa47898b7a06ac2b980fd263e14ec3c487590b1a4b3447c531f81fa110c2de931f093a1634aab889e838f15cc03b8669038e43d43ab568789e21b1ab42ccdd252633cab41c6310ced5a06335913aacff0e6c6a9567d887e0154420567b872e342ab3cc70b277959deaf583b0aceb1ccc3969154ace71cc48bd567189de4192b37c09b087959b630386190e7559ae022960ea72f17fc9cb56699eae3ec41a18edeaccf181430b873aaccb17fc30187528cbb1974149562d8bfe58b2b31c60d0c2e1d4cae156618c0e183c33b565f8c0a183433b565da82619dab2dc6070c1e19e299cc56526714d5e0269356acb31d1c3b5839d2515595e30086090cf159561ac9653809209f2b28c6392a79593e35486f6a5ff1d6447c907b22824bfc57c564d886219fa1c0c24f04a20e029b5c04926d5592e1348368a95f52bc1b156498cd63c62b23c1690679591630386150d81590e33f8f18ac831c143a9563fa54e409caaa563d8aea439c95a9536ac77109484b83e8a18b0fdc86254218c065082235c69305bd1196232858108d547268e491b0aacb559448952a788464a9ab1cc169069e0ceab1bc169071958d62b291deac6718c4b1690c2ac6318ec34886bcac5f22ec3ae562d8c121af2b15c3f7011a10ea8f7c1ab23dd58a62788452ac4f1804308873aac2b5854a34562580b6027ab11c6010c221ce2b10c64105f65492b0fc63f008e23cab0ed6152c19586e2a285aaac331c0cafd56178c7218ec29556158c06184435e561389b63cf2b08c3f70879520e25f9482a6d718f413f47898f121d62085c10b26d50b5e16b838eac1f190413e560d8c721ce2b05c3fb0971481e3a39206ac13566c25b96078246008ab02cd2d00ee2aaab01d04122a13b8639e8ee0ac031c5c38c8cd2a69710ec9a58438abff18ec5a2553987e654e2afec05f014557ee320873aa9a312d425c83f30a055076a68941d0d7957e62ed877d20e60e3aafbc661087957d6330843887b315dc1ec55f38e161e7aaf8d09703d547ae8f58756abdf1c5cad052078356481a9cfc669273d53fe1cb8d10a93753fca4d8c20abdb0ec48c7886d0b1a44c48f255eba41a1e2aaf4c5bd2846579e90683b2a26715ec27691329fb33c7c2f88fd8abcb0e6caee853320e144ee0fe913aa63f110c07e821b263e1272935d26b0eb55736ae68f12abc748341db55e1a6fa1e3aae8d5d11e35574eae98f26abbf23844719141112a1e949bec58326f957763a395db87360ed48c7886b0b1a4a22468c57b09da0fcc21a843d00822342aecc7192baf1a943c555d5a27255b2ae9c5f11fd557462f88fcc8d2b41ec8a0821f0b1a1a52ae7c5730eb557362f88fbeab9707f4ae4c3972ad1571e37b889b11d51e268f587889b3b110c1f8958c99e31d1c6904ceb99e21c6438b8cea99e333c438f8d9cab8b3f6c7d4837b1f6d570e1df850b0ab9570635486f2a43715e40c7921aa567159495955bfa18618c4a8e55bd86220c343dc55bb866206cc0b753758a924dd2adcc1b700d5043e087936187ee4d82928c54724a156de1fb806aaa930264aac9548a9370e5ca4d55b58c6a23caad9c05b0076028aad8c57f03d607b404e836eab5f14142db87d4ab5b25bc4b88022ab57258c4af8022a96b19a4a5a51a78da648bc37a852f234e2382ad4d43b2b4f1f6437a522f8e8e48baad2c1972b3d1d5e3ab85310eb9568e3a386d30f5246fca1d55a18b6e159433483c525674acc3ae544b8786512aacfc36b26b956761b483610e060cfaacdc11d207956664c189850045)))) (q (q (ReplayFast.packedGroup 6 0x4bb479d4d258b8a56024a2c9451a4a06ac36384f70976330452a9557171934964a285730d8e13a427b84bb0aea33042e0950702e2439c38581f703565c44aab971d1a49251656b86c709d213dc66081f70b8225145208b0b1606572607e95c8928b13a427b84bb0efa251c4a28a41160e2c2c2b7866901fa0fc43ec83a50d924e2c3a194230e165554b8f846d08f25c3c8e354238eaa23e447d889d226212742c4878c8f13081c85b920107c2425ca11445788ae1ef23c3c6a70f15115e3c38457171d1e1e3c3920f08ae2e243c384572bd657bcb4a86a51726295438b83a509b65aa43c48b7517220b44a2f940ead2b115caf595ef09f241ac2c992431e4613045c855efabde2e4aaf5d5eb0d8d59dea2880ecabd712ec35296fb2df957861ed909728a2508ea3d804e8f0f2b5c22bc1f708ae1e1ca1191d91a65508e3c38b08a83b1a942e080cf09b6084c9b6c823104e226448b95e08f0f115c3c381f723b24db4b7c8aa4a6db07dc8ec86a5167a483690684f920d63c8c2c984c12497490c69e520da41a13c479184d31a4d483690684d3098236aa906d6951a4d2cf691988ec963b12f49b6478788ae17043528787167a2c7438b95ea967b5b9c90694228f0f1a9422b85c103ee2c342b287172cee1e2ca218395121624543a1853b113a2094458938b0dc6084cb6d86c91616116c930445788ae1e1c2e185750ae6541c0b886c7035607dc87385c1167a492ca07870b15425c74698524b8b8615d429283c309fa12ecb8b924b1a452cf625d84f109f25c223c3c6c70976170c2ba85c103ee1e1c52483b710da21bc887938d11b22ccc0b8940f21ce2cf4385971c8f0f12ec27884f92e0d115e36384bb0aea17044438457072a1e1c2b9950702e2439c38587372e665074abdc6a52ba51e1e3c381f72df229023c3c6c709f212ec2ba85c1110e115c1ca83972af615cca83817121ce1c2c3c397338e861a94a21478782e23c4c2ba90e706a21e1aa83d25f22c223623c3c5c30aea0d0487396a30e6e0d6c734941d1dee3c4476780d72a0e3c9a22bc5c103ee17548c783b10a7221ac436886f221e44c4b7d88bb04264c643c38456aaf707dc2e086c7097613c427c8b0b2af62c1ab1ac5b92c695cc63378756910f221c3de572f8e2e1d5c2dc856f11f62404827906d2c6a49bc0b8806d03d55cb626386f4ae5715342d5572987a615dc8668087086d5a3e1e9843897d72fac3ab4f318b72454278ec66b0cd231e2443cf1d19b23c744438f312dca33240fe8cd50b6623f4b734f31910e3c74b4796e5199e5ca439e96011e621edcabf8cc903fa483c6688afb29ae5c9c54757298d8e13dc2748cc903fa2a3cb938cd0aaff1714274957f0e815c9e07e9568ae4b13a42f9572389f21b1aa38c57d0be5221e3e2877d1e3a176cb4794710e16333cb008cc10b8a142436385752aaa45f466684bb09d20f0c23681710ade19a466885ab07e207d42048b83110e17048e8572188da42dc2d55479803e51e2b8fc3df2aa951c6a38856f0cd249243ae54719e3a5a3ca388cceae3b03f41db886b10de41ec45d931904355c66225970f85ba1a729c8c73d0b4a16549c883df0c72122ab85c5b30bc9502692487589e3b3c743e2504b8ad6502278ed04b1e3a15f4b858cc10b8a17cc25d970f2e315c6e43788bb0ead5c666968669076e21bc45d8d4b0e3e1d5ab87d70d1a591f6637a87d909413c76825970b2e1e1cf41b88f1d0e3e352ab8ac2c10cfd5c3e66086c7097613dc6968aab162606acaab570ba0965a3c69c56f18cd2340ab5ed2492d91412e38c904b2dd958a6b1484cf09c22cd2b14ca47098e292aaf6c4f72c51412e825968f2bda1b1c25d85c30aea5c345c655ed99822e3a2c2c719076221bc45d93192bda16148c753198a664c62825c7192d1e412cb765109ad7a463a825c1f70b825c2c363970f2e2a412c27984ed1a6203f41db886b10da41ec887821b0422069cb78504b83ee1704b8597150d8e12ec2e18575209613a4b868d22a09707dc82585330ade349407e83b72212086a825c719076e21ac437907b113a22ec9c687591a4a14fc29d904aae2b1b1c2e097172e2a13cc550571789d22a82b8ac6c72e2712ecb88ca9f2af62a8ab87d20b0d8e12ec2e1857516123304583970d876e4e34437570b8d8e12ec2e184f720d613c4b84cd232af634c2b83cb332af62cf222bc5bd1122115c3c75705872e343a2fac5250bea45eab80c86f07615ba63528f26ad1f5ba4b478b82adf722548989195263e1e2ab74d68f2df65ba43e281f70b7a1b1c2ba84bb2e021c2c873955502e20f0c1088823104e226448b86a5232b16f48ca57018d8e07dc2de9701151e1a94067878b2e0747a4109570189f23334b57c6a50cd25abc3c5557b87e219a4abd56ff8bbe1efaabdc56f0b8615d4b4b957aadfb21b41db568fad1e5bea9cdc0fd08864e6c109520b83ee06ac2b9920aad7b21bc29996bcadf71c74b748d510d8e15d42e184bb173207dc2df96f9155613e42788d2d1a8615bc334938d07e255eeabd882123a55be62df80cf2def084caeed1f1076d4e36334856f11765a5c29d91b08303060429995dc8e3b177c3e241818b7e07dc3a3839b271a57741d892030e221c740d781b110d621b443787692282443c45d87a90422084c3ad864903025bdaaf7d5ef1719) (q (ReplayFast.packedGroup 6 0x465c2ba8d18abd7548c0fb91d92bd557be3528d14abd700a468c95a9005257ac36384f90976170c2ba95ef1a2619a49c688e50ded57be3528d7d0a460c8c63655eb8d8e12ec64386c30d4e574aaf4c31f190d57268b0925eab7718ec35f55a98e3a00a468d55a5a1f60d748bc5597a3d21e3aac1c8a90a29454e2759152ab0300a4582552380522e2a99ec443267954260d593f51a31531e06b8323190d508e592881518d94fc630486be9b5713742658daaa6eb185435f53698cd21d5a998c3e10919320638b8c80a5d313d41e9848ca1db0194876488b89a6222a925c57f09ea10f289dc56527e1341e2de933080531d740144b3d876647c41094887840a56ea014cb3d0f8a00a44438d070afa44ec1b5839703fa0ecc435886d20f6443c89781a703da2e640b88197042216ec6a5513b967a00a489d910b8cd63182683cb3d072e00a48858d06a43f4da424645818b02084a906c091032607a259ec7c500522cf46ac920d249600a444392e9192a0c741d2877d05a20e3c2be87890be620ec630866b26ea3c6418f867f086233040f4963306a6487c18153758afa1e242f984bb074a1df4168838f107627cc4f8834f063e2aac8f18cc1281e564c69c8d43216e03f404995a926ee5aca974c1f70afa0edc4368871221e20046618d3919821714a6b8d2d0be62aac27084e9019a04d407e8d42a49748340fb8029162606ac9258c950f120c74589837518c219ac18f8f19155619fc03a857b1c2210c42f9524b876e21b4437910f2322330c90e90f91a72352c66086c709ee5812906c0291a1d44268f88cc2a1e313dc36348f18bfa23c2661c5bf198541f60148d509e7f23f41d94d07872e548c5894cc381ae084a59ec02917312516070815e91b30e5ca6348c9a0fa087a42ec5b90e2e4542406d10907611e261d296ee86571cdc1ef852a805300a43e241c782e25012014c80d065600a45c487170b725b12014c80d0656071c2be888700521e242e285f309d221740fe839717225c9c52a4789901a1e2444381c7101a21740fe8397172615f42e181972a6e45ec31f963b03d6069c8c7485d865620345c4402980521e263638b92805313e4a6b80290f1216f4699480d865617040e3857d110e20342e294d70be613a442e87172d8a1c5c0fb8a9b2e3a341a42ec57d0b8a17cc27494d703ee23240cb917d0e162172464caa51a12572469e485d8afa17142f984e90976535c66085c12d8a2a6c6848d031a0e54dc2b7866907e203f41e19423299214fc974480d8b8207dc0e38887101a14142b28717222e05c4464885d283a565c54d96892b062a7a464d59f11921a94af4878b18a22444335962e9193170442ed6c51a0920360fb81c7110e2174464880d0d8d2326699941d154920362e0857d037e0d042e181972a6e45ec31f870b0e5e58ec90d833f2d8a203242ec5c10f121b1c68495e91a651e2627c80291a1234ccb5c8d26805315f40df83410b86065cad2963d22f619fc005909728f61cbc19f80288657071c3c4832b0afa217466085c529ae17cc3de84bb09d21df45c88b8d14aa19a4b9783f101fa156cb6e87d890bb1e2419585110e2e2324b748b8e86571e2438b8565038e221c0fb9117030605dc42e8cc129ae3cac19588d91e250cae1bc82e11e260d041b5835106b619fc7888ef71e4a0cac312950891b30dac192485d910e1e240fb885c919b0f0c959485d8a221c5c2b2911702ee217478948c9ac3a3caa42ec3791e560d04b0e835106b63c4477b8f270656217441a86a711911e263c48b930f12071c2be8887167a33042e294d70be612ec27487bd0efa349c5528d3d0ade19a41f880fd0fb240ec1d286c918b61ee41b5855b26ea07c40b8806d11b249bc83688228f13221c0e3857d29ee142436385c3032e251427987bd2a9e54dc3be83e108da16ac3c48205040e065c46681ed036e56aa466c36b11991e2610282070d8e065ca9b847908f615f42e1917b09e613a427b8379043217046618f3f03da06dc3c48127139259844e9866901fa3aaa79fc34121c20d6c7888ecf1e4e39a477b816306560ba487888c8998707d436384f309d213dcb894b3d928a1ef40fb81c70afa34cca0e8aa5167a17cc791859309a613049258d26967b34cc0fb941d154a1a9425d84f909e2349c69e856f0cd2110c1f892c30d920e949c58743273e23949064945838e221c1a081bf06f2065c36385c30afa54dc8bd863f2c7607a490d90e1101920ee1d2943680533c447098ecf1dee3c940b180290c4a0a740c4883b04c9233633f94b51e4920367888e131d9e23340b18029101a217a3aec7a10f79115e0618cc2838f115c3de8b3d1982251459b8ad70eba2e4c38b8a550356071c5c6475d8356330427b8b930b721c5c5c6866925661d7448190f321f2100c79f52478c5e099a59ec94503ee2cf4923920f23b23422923cb3d128a2c345818d258e2e0e5caf39294967b07dc4a28cc11a4a06ac8ec8b3d1a4e2a9403b924721f12cf60fb81ab231e0e548ec85c519822cf48cb854927161b2469386692b025cb469e4d25928a330469295eb161a2904583871709c219a479f55eb8b82330459b84bb09d22c345208b0716161c5c33483f101fa508c3ec9557874a1d0cb595507a21e4bb606682129a4b251466084f71a4a2c345838b0b0e2e19a42638f3f9e7e) (ReplayFast.packedGroup 6 0x5b5498285410302225c68984f521f645e472787350faa161c1bb8f128fab003400f819a8a83060444b88150b8e41ac2a08b251646134c33487bb16621f5459384f10d8e4a3a3eac7470ade19a4269844307e21b4c89092c3266a228434f875f117657cc3aa4541830234540c096d5112e20542e3906b2a12272c689857303561754269866918ee1d1c2a08d1709e21f541e28d1898ef134c6cf83c5254a1f542788d9693975b5440a95090356225c2e3906b030215d4b8e8c771b1e1d1c9498d5d1396508c67349cb8ae605ec4e5925e98ef5c7440a85752a12225c2e3906b1abe31dca11c7352aaa40b431d91a098ef17540c08897035615cc36384f10aea5b542e3852318ee5ccca118ce8ae6717540c08897035615cc36384f10aea5b542e3852318ee5cd4b998cf2ae6b15cca114d5f8d8e13c4a848573035606042ea8d5f19e215046904d5f9b2e4a4c6af4c7798ee31bcb99c7470a815c7640a88970b8e41acb3cc1811a2554263dd8896a49b0604582481583022c1440a87c2a3ab40540794815902a15ccb6a81f70302475492695091b1236640be83c5298e23baa84c1812a1157de0c08d1aa49b060468d88971032230c0d5890902e243d28eac8152daa06048ea8d1b2daa060440c88c1221e4934a758323190e035c68a51d58302475468d542382f6497c2df81f71026443ca63820ea3ab47540c088971a2606ac40c88c3117615cc48481712bed47560c091d5260b542468d524d82fa34628eac1811a360604b3c8897103223048878d13199616d40fb91d32159445638593c4902b06acb6a81f70302225c88a924d0b6a475440a942318e205f4962524d8cd215cc92651d58b9615cc40c84dd23aa49d44615115adaa07dc0c08897222a06ac0fb8d1b1032230c45d91d527da4c128ead1d5103149366398d8917e601ec269853b24994456a848c731b12366433585bf02fa4452b3cc573035605ec9f6925f1b12358c40985bf221e47ea982cd130aee172c856917b2cf2313a2c3c5cd09ea026c8bc83d30e5610e433993050ce9150626991210da6110c1f888a1266a161c2a05711a2f614ac2bb9092a6931d0c9a44d7d89ba135c6be48a5acc22292914c8f324525c1e31d88f2adab06045c556af85ca3c32aa6c579270614941f08022a517480c8e8d54d0761470e02481a283030c840c045218096148287ac4dd0ade172c93a4c7b89ba17a24e5d0f52361271e2a384b28303272c63d8181138e225c3e185c729ae15f42f984bb09e2316463193ab18ad31ee63d89cb112e1eec62e51a782e2459263dd22118f5348e29292b522f531ee4e58b6298f31d1c9454ba7872e0e6c5d349cb83020ffc33f866f1e49271e0c088d987fe19fc1ba91c28303225cb4488d90b8e535c3dd906b18f631e46978d231396271c0c08ccc98f3225cb4488d90afa1eec2e3906b18f2025c63d81f706d6567c0f88171034e34bc3a3839b043a07cc415858323a131ee46c88970b8e41ac5c64c7991b2225cb4494d70f76171c835857d0be612ec27891a703ee31e42e3906b0f765aba63ccc7d18f631e43a3839b0da61ea44908923114620c4b6a9260ad5f579469751a7978652d45dc91a71775236646c87c2910f063444348d986425a24b83971d11b25cccb5788972e22351cb758cd4ae231ddc896971118b95abe0fb8897074a46cc6a38c5d0aca19ac18f83ad076e3c94436886f221e22ec661875b1a6a1d0c2e696af27155cce5ca971dae3a1f0ab97c39b17355c76910971d172645161db914520315c76b449707112e23643bb91b3225a5c441908b62ae2f0c841b757138afe0654af0571181320a541b78e11239e07a42ad819504fa3bd414b95bd1e015c1eb838d28ae1f474c8bd5707a4422e32b7dc36b058d2366b4496fb11b2342c04c8b95072e07f42bf918f0762069c436886f03d6443c45d817122ca4c642dd85bf0e16351c8bc8d34aa9b21b447ed10f24812366b7d9689112e5c1c0fe839711b25c3cb5b96e7242e1c2c38f88fd172616c4aa6570fae1216d45c15709872e07f479f48d98ad646cc46c839703fa2e4c2d78f3eae0f48845c454ff873653faaf2c66b2bc95bee694856b1a0623645c656dda0d62c1ab62c1f7231d5ae639a96acad6b1eec69756b38e165ab2b57d56f294e40b2b54c18325515a563358beaad133c4cb1fc32106e958be33586f4abef0e943bb912d0b9615dc8bd85250e161cac1de87590e861ee48aa958184b2095c1c4554da2f22e3a8fcc73523f1548e9078d02a3bf0c4c3dc50e7a0de46c244bc0291a3e225cac094d70f892336460910f194d225e0148d150f8a560444b8717119a56848ef48cd8e2e15f42de84f901321a9487392512bee2332873c5650e2e439a466d251119a10da8efc0291a25439e0b8954d23bd225e44b80291a31225e0148d150052548c3e296890d8e12ec27c84f12c5e225c68986a50cd2439c0ca963f2d29439e2ba90e7204e5a5244bc6c709f212ec0cb95370786344ca6488971222341ab4acf452c2a3d02b44c6c7097613e4278962f2d5e2c8ab17c5bd0aea1c2c38c90e72aaa0f0cb44819719ca58bc67456898b7a2c8c593962f8d4a15bc33484432d69587690d8022ac0b18ec31c9170abd705c46535581aa46560288ad277222956a6021819caa4700a468f80292b52548caf581f723b2))) (q (ReplayFast.packedGroup 6 0xd7cb29576380a6009c0958080aec3188c21f975f879a21ec421575d857e5d6e0f0809eaeb31334ba256d7a47206144598827041957861d382030efa176cb6b44118a6614f4208502b84061df48159180a42715e49094dcd8aee578234cc69905bd372e6e58dcd0b554a263b0839b03ee463c1d9853f25115d5e2b585e8aeab22748a0849ead6716e4ba354658ae61d62980c5c1221e44c465f926d22a14a8e40e890b197e4a54936c1712d6548de2bc85c928ca45f276ac6930d1e0e3a73cc35b2c1d398605480dc9cbb398476a8e5d006e39e276ac02f00663b522d8c17b120d061e95181868a83227483d854089b316c426c85e6a37f49b491b513382ce066a250c09d2265127e250849f0a764c023d5c8cb23820e641d944a3822a55d411d85930b2e12cc2ac822c8443088410f853d0a7e162c2c684a3237e1eaa10dc0fd03ee086c4178801246d5d4e0da823904655d4620283ccae9f04a4b0084e11b055d360c28e5eaabb07fcaae574ba4324fea9e8d3d106c95d2607891b6ae8f05f4483560b8246582a941c1fd0ed64a0c2f45125913a41ec89257458b66179aba1c5b326b94d860469360821f026c087549ba9fe526aabac23b2ae936d62b08db4a73f15849cf563188e658c2ab9c5632ae556ce09d95b2a6ff15bc9bf53ab89824eaa93ac56f24e95236284948ca35315bc8d4531b8ae64c6a9bdc56f26f556eeadd848cac07112c34e55478b66580cb85500583fa450483d876b2a8d400e80290030dce4002ba0c39b1a995cfe3719738ae7b137ca65573b8dc212e2b9cc3a52715207e2c6881f10d94a26944886aaa8b41ec8a087a70f521634aa257378e161e1ab9ac3c1077a124ab99c7610f1d5cae287850d06755c7637195e8a46313d491848f191e21c9aab5c7a90a7655aab6dd039062e225ab05c4492c154b0e26e92c2a563227483d80fd0442087c29e92b0a69b0dac9a656d58cae1d4aa9cc4ef2a7148a60239228a7a7142c9e953d1a7a20d82b3cc4e30bd1581e26e94c8ac0313742718ab8abef124c24784490a0157ce286873eabd7022c82a55e9822e564e2759541889212d2a84c6bb0f3d531e0888022a89706ac0e250418eca16ccb8590410f1d508eb008d4b0e3e3362405c80b10fd4e7e2d78514a72b143c286833ea7271124b9584b8a6bb1d949aac6a70f1d4d4614695b8a69f03f468b534d813a41528fac5d923e94cee44e907b0b1a16249a8530587c21492981c6c907de4d620e3c56b0cd231ec26e88c3038e49d297ec11d2c0d4b66a6d83cca4a31b8c69e46ef8d3e1bba892c0fd2249493603b92d8a24b4d3429e84a0a0a3030c8924f918d4e1bda768c7170ea92fce3718896919b01e420848978892139c9c245878886150607e935088132fcc0c0854129ae346c2c384090302332c5c590511a31161e0c08b8b0302161c2b788971da205c426e85b5119a178a768c4dd1da216d45c54ed18ade178c87a88c29c97392c7b682971f2110262a08bf329ae060468d8541112e46cc2c3856f03025b540fb85b50bca2304461910f117622248e9856f07fe567c33f86690eb61d5c29d8d1909ba3b44204520d8cd2559a8e6c5b5272653aa4a2d1cd0a31161e2a08bf329ae060468d894517e659e427a85410b0e06042b58b8b241a16d42f288c1221e57ac2bf809926ba4944160843c928b2fcc2a094d70302346cb6a81f70a8259e404c8bf309ea06042b585b50bca22fc460907b221e25140b894eb0186057c07b821b034e14fc92691ce928b02642bf8d9f09ea5504acf959303d649440d3843d086e086cb2d83d701ee251401152c3899635fa906c57f01320dbc92991cf0ab206cc21b83d70345357e1b5920c8b0f15045f98181112e15e4b3c80992a8213d48bc83d3193e27042c34bf38a82060444b8d5f17e615bc9618d890b8e15f43dd85f31b1e12ec27887471b0e0fc4369939f26054b0e2a092fd0afa2fcc44b87bb0b8e17cc25d84f103024c146904bf38302225c5f985c7258546ae2a881b723554c169d58d16a5fb357cafb52c3a0d6344a8d7c217190d414682890189abf060468a85df17e615ac0c084d10b62178c46188bb1abe33c48d74d5f8ad616c42ef8bf309a2178c0c08897118622ec45f889d20f61dc45c581f70cd2357c3ad52a58da64cec9305293a82619e25f9c7c30302346c2a0818117e602646894bf3830234542b58bf3030216c495292c31a264a4c2f288c1221e4c140b892fca5272fcc0c084d7260a05c49498baea60b15ac2d884d70bc615040c095b1118622ec460904f1996346438f96db28961d5a961c181254a16c42b592c302e25b542f288c1221e4bf6a6394eaa587150444b85cb0af216c42b58771030245ec3858b8b03ee179445f88c320f6227445d8d5f0eb14a962a08bf306de07a40b885b10ad606049ca8b8aa5274ab45c3528f8a924d52768c5131da149361b5928518a52fce5f996d49c9f42dc97e802297e706045f98d1a9b3f06cc0c681ea97e715042b585b50bca23048878bf30302345462984d7030215ac2f288c511ce19acb2795e89abf1d0c29f853b043a34541ca87b918ef1b24371934f1a2d2fceaf5959e902b1b4c5d64541a49a20542a088970f76173483581ab0302344c6788bf30642314a598c17d0a31272e061820c91b31b7c3dc4815902a0c8446c48158302) (q (ReplayFast.packedGroup 6 0xab48d6584b87fe11ec99b432f82c60cbabcbc6352f2d438e05790e29e173bd41728f0ab07760ec7345849ad5e3c9ac23c0f11cd1611615f81dd06ed3e6601f8f98b08701049d74bc7978e60e678682e31ded2f1ec1d983926ae610c5e38f20b07f0d6c159948a978f60e4c1f8ecf178e3caa51dd84501a2035c51d58459492033456d5839b07260ecc21c79930830b843615839b07260fe170983b26d660f61ac8f12b0730b84c1c983b9e4e0b9c7865839ae22172c3614bc78a262a9406680d1178d60de17080f091b7144c01b86fb068e236a2c0c0fd03ee033409a87fb0ffa15048878580b06b08f4204583380ee138433483b5306321bc4449191082310448dd582fa6ca23daaa2cd5f0045472e0be91caa9d3065cb564925a60221b2451c39b2a8920ce2da81fb105f0334a74449f9066249441788a301fa1b4c24f582daf561b243d453e78c5e0f3c9d8d3b104c501ce03993e6939705c44e5581bb03655cac15c247048606d49795829a5821572c13c39b200a44d2c12c1f7231e0ecc29f886b10da450488792410f49608e2da80cd294160860be9222920f16fc483581f8b6a4592c0ec0f7259d606e454889d163907ce0d581f7073607ca256d01f074e1df42ad84ad046132ee65d878e88d3208c4138899122e1e3c3c5858908d15066661858d28314bde1c292f6873f1f34432839e966316ec5985819abc61e32c0ac17b302a605eaee820cb02b04c491dc3b724760702963c58b258d37360cc8dccb02703143e3887907a1604639a87c4b01f08fc2f9580d8b7605f4107503f8b7e033c81f580ba52e178a973d2e702e20702c04c5cb0b55601e83d93a8b00b2074887914111821e9429885e4b007177c3e15801836a0e8c97957ff8b9a4e4a8edd1db09714afe0fb839b0426207483d9141275214fc95f57fd8be6171c3de4091812207ba8e9d1d321f55fee1c497f9871e0814a694145836a08dc87f814501095fde90c85e6afeb5ebc3e254a1a942179abf9c0f722ba08d2bf8c6e32f554e6e0fb80cf09864e6abf7c58710395fb63c2871cafd7033409c57e98252090abf3c69d2d9d5f960899590afc71a7c34e5729900621ca974d76b0b4e165c27a90fb25d25dfc0b3913301c25ca4900576b8b4e165c27a83d701ca12329b1c5cd0d764d8aa1fc5cd287d5d460da976aa52718dc94956538c82594a83fc6232ea1233e101877d074e0e3a001c64d0d16000a2fcd0a7092a41fc2fc88ceafc30b0433d4e4bafc23d3414d8e4aafc3096c14e8e4aa37f110c8df849cafbf1d1c3d44e05805a3812beec5c907a6122abedc3a9024a1ee42d285a90972156411a57d986d6414e04e9052a5374a6c2f257d78e3e4ce207ad0810d2603d416f57d589fe45e428057d382e25ab2be8c3971a191a2634480ab01be425416657cf84b2095c1c957cd8ade49aaa82c05f2a0941be8379234af9706d411657c9af922a22621c02914d531066008c43188a1c8c6204c438e321c7c621508ba116037a9f8c1b721054b562ff93f09b47588c96a4d9b99d6368c6cd872319dd107620e806107f946ae0d991aaaf9300a453357c78ca2418433f57c3af865f1680e8fe90dce3faabe1cfed1fe61bb47fb57c1840208b2bdfc0eb2f7b03c42e69014af77002c19f5127a24e3b7abdccf57068a3ec2893d1271f8d2bce15b8af2af6f022c04982d7804642dc16b52638b76498a892c4cf22495ed611b8c82af6707940e9855c8287077401e82bf02865892aafc1b50472557ab99d191237546f62e080cf2e662454412889b23795ec60db9360ae4b1714b9253558b824d529f0c17b27c15ebe10197aea5a74b4c30d57af874640dabd6c1252f5713a4aa044ad895a1ee2bb5c2390afa5d4cbb5822ea28715ac8a1956caf5306dc0459052a5074a0c80288beaf4f072c0b281a0a7934f243dc57a58736551489a4d23a12e348abd1c5c3212e58f2bd0c0e301d2008a8cdc22f233608d245bc3b9116d585eb0b852b22f6121c2bb933688b3116420183cc82d719fc319816b06a21c0c33c94130aee1cfabcfc2e10d81106e20d867eaf3b3c7c1bd8f0caf37182433d57998c6e5e5e32a8678af2b1954033c0690526019c2ae579382ae0c92a80d50104c95e4616286510f6a5e427dcc0eb016208b27aac02914c53b7676e8ed31ed20d1c7aa4edd9f723b741a28eec9f730d241a18fb8af2352143018678af1f00dc405578d8dfe1c141b341e783ce10cc052418982c60622bc5c62d069200d41325789815a0a1c08287f710a95e1e312826480070a2400182ccaf0b0ea4371812528b1241e1cd89068cfb18d433e51bb8ae246eabc1c57f219a008c0458436828b0514bc0c1ff0459161e44e907b03ee161a251c4f109455dfe04c857f0b920f4c87d84f52e2610dc0c790cd01c24b72868c1e92c761b1a3e9c2e521a11ca60b185130df606243e987289017062440583d0a6974d2c281577d86ae404abbdc039106e21ec13186a907995de622784b8a54b130495255a38982568abbbc16704115dd67a789e4aee71b4cbaa54eb8f321c22a47c723291d440e0fb910329d55dc688788c10bcd5dbe11d906aa943528409a54d9a9b20f32bb6c74719b544368218cbe8eab44343aa576b83e207b402d803d29995da601f863704f95d9e2878509034557c62bc81952be15d963818338aca7) (ReplayFast.packedGroup 6 0x8400e80172b3149663b586d30f4d49560078021003a005cad552458e164c6a921c1f72477458c92f51e18eee46da8dfc241005146f62bc8524a36f177410193d2a317170caa74a678af2299a8bfc2bd2ed144e6c248ef69933158c64c513583ee4d049d451298b42166c2ae5053ab920832821c5cb22e105560aa80f09e5b42848ba4ed1903205ec9c04e6385e23e62700c2b91cf13316271883299732074a124cb78ac619a47684cb3832e4782657d26724a92356126864d11a9326e2e691f4992f08b42d3917e951708ecbf247118cd231e21d6cc9b192a324c6438b75075a32bc6448c97151608ec540857b04722bc45ba899d133e475c64283a30eee080c3888c7f071e0e342f882dd05b60ccc33a830925e61564960809508791c461d185730e2249fc09281a725e532be6438a8b04722bc411d8a8108221d1c64bc7bb192d2a2e6498181195e2a042518c8d0f76325c36997e5190a0e645454caf992606043dd8c970e8e1044578918b23ae321264dcbef192a32bc6438c9316ea07dc1db886b10da443ca128c8b0f76325c64d85eb2f4a1a5464686c901ee5eaa657ccb3195e2a0411e8af0996732545f78c8716ea324c2b98cb3191e1eec64b8c9b25fe49b4b574cb3ae8e1eec64d4cb1843644d2657cc95190e1eec0c08bef192e5b2c6494c9b8736325a5f8c17b24752e0621e843907ae43324d1c3f1098e1b4ca3992f8882301dc33484e123622404481906d21e610424d0c17b0b765f5a388c7472492519438895cf0c4205ec2b983b70cc649fc435886d10de06a48a0910f2322083492081c1018a4be436986cb134626840394b7f81ee408a5bec5ab08e24bea5bdc747251523c659898210c5623c25bcc76b1ce12a2e3a391c92fbd2a262d3848a950f6054ae644d9b0c21362542c0cf09b2410c1064a67832e14a2529c1b5046e46322f5c4cf225114d6b0994fa8437450444e86d3099e55aa0c0cc891cc615f46438181043614d452985eb0b8e503c2f984bb150244a464645eb998215f42f585c124b24afa2f5ccc101e22a2c2f5940f0be632dc25d91288bd733042f58b7c94a714d410d8c8724d2171c9448c948a6b086c6608b790a6a49a427c85930b8e2dfc36186a530c914d65298cc116f2321c1cd84db04422dec276940f1e5a164c18a938484372dd429a8a8114ce14d4660821b064a03c4643905317de080c54280cf1c012a1665791d71935299e660853501e22e042768a671cd22a3447f4a67950a299c54381b5045a08bc07b83952b462a225c0c7a10afa5ff25beca8b250232c2546c1b5045a0c4c117421b836a2fba0c0cc891cc6086c0c08535998249a42e3859717de462c29a8bf08437322466080f116fa1eec5c08cb304362a325becc891982322c5be8a8b0d865ba25beccc1191603c466086c304362dfc26d957a8437033c7344181990e33040c08cb30f7600a465741818432321c65c85930b8e086cbe48c87030213e466086c3198a1a9479e84c1248644e210dcc871972171c2c98cc1043613b41f984b3062e4e1210dc6c304362decba48cb68437130c24b812904362df45c04cb98afa503c93485f309762df45c08a8d043632e25bec2190f7644e4be4821b00522df210dc0fd043614f48df5139805232d2894c39b04412fd644984668b1f163cab84bf197e206d4089822c97e31b0c6438bf517e21a94a4d83ab1fb514d60da9244893f563429a891c84431b4c24f80fd0441437e35284db2379398e7318c889e370494ac84e639cc62bc2738d1390f4d398e66091b720d603c473186c31ce232545409129191539c636180f116f22dfc3528e73064a0a545be8f1b05820acc15482bf1e823bf47848e190cca537c732d0df087d398e0788c8b16ea0eb454080cf1cce380673182c11c0218947384e01852a398c16082a9057e39c47328e01087e584e86f94e0a36f171c8db8c94a503136c94051b7ac2633042e386c30b86619c0788c8b0d4a46dc55291cb1511619e6608c8b0bd633042e386c30b261a9479e84c124863232b09ccc10b8e1b0c2c98b7f16f21a942f5961314a6619679e84c124862deaba4c6a52e915fbe0d5821aa7b30fc436980fd27b24eea999c1f72fde47da8d2c5712349132607e84c907e206ac99991ba9ca3033c728544ba8f650528b0c17b0b7e08448b0944aae9304a4ba4586383ee1e4ac30d0432849616e2dc985aaefb1c0cbbe41c3a2c2070a991c03d2645617e0579010b0bb2bdc90ed161243941fe016907eb0b7158c28c41a1807a0682c2cc04b07cd077e0ef81cf0ab9615e00e802104124f4aba3c5bb2e8d5f862df939aad5f07dc1c54f178fee211a78ac4232fc13c2e23d92a6865b0cb4b578f0a865b5abc1968f152d5e3c3417082e730ae3c5cc2a8e66b0af0b8484282b70dda3c62c2ac15730a95abe19696af05c23bdc79082b32109615623d80f09017093c05680530f8d1aae28986270d551ca6170953e8d57058c39486ab1015614e2bc9170b0a30a6c780584f8f0a1ef2c1ec03b029e4e3a196d6af1dee0cb415a82b70542384c7928f032a4f101401686a92ec10cb634f96af1dee60ec02282e104ee549cb1083411e4a3cacc1e8ecf1e260d3478881630c4e0b84c27832d2195613e202984eb07b0b84022983d04ed613e709814f0649432e01b90cab09b01740ea809ea35b))))) (q (q (q (ReplayFast.packedGroup 6 0x17740e386130c0a281c2be95c316ee2652450c8a1123e268a4c8d17106be14924bdc35306aa14aa4b1d77d0a49256e1de800f0042066cb3385288a1705f496541498292499a25fc1b5136105264d985df029212fc3df85cb23c112fe0a496ff0782142cab0895b13a2152c4ea84bf0406177c0078021003a005cad583a3206e463411a919b133e08dc07b98231261256e0a489ed12c6277446b88c323221774b3181a7036a26444a3414982921c724a1c7170f1505261e0850b2ac227443be91b70b960e9c10189ed0ad6275425f9483118623148c888e702924bcc9e481a7036a1b244bd8943134a2644ae0895a934b57044d24943ab82250a4c8c17d038905264ea89ed0ad6520c45f889d097e0f0428595610bbe03dcaad943b0d9246042a4855b203e27341de83bf132205240a08436932313fc4ba8246918f1d1c90888c684172c7444f88950b7e110c2e883c5303656bc105846292af55444ab8990944f175c1e0850b0b8e550a110c4cf044128960fb821e9447034474f49b5b05656424d9c1c7137926a6336926e93230ef41e084f70b8a12324c4c5131dd125ee3be91b7074e5bba4bcc5b5242925d62bf83bd077e10d421b809d2ab125c63b5931692d705c438584fa92af039c35f44c58b960ef40078021098a149249dc2bb2ca9240e0618902838f27b40e389c5001e008400e80171276255cad5856b001e008400e801703f6235c2da88bf118241ec887821102e225ac8f68af7128e26a4aa4922d269a56640d3912e92d716d40fd88d71182443c108817122620ef44ee857721f614944e885cb2ae227ca4abc1c72eea24ea4a7c237036a26ca4a0c237036a473a49dc9ed038e27144ea8941127624c44f29255001e184c00e860512a2259c4ab89d1129e27ca4abc57b23ae175c4a387bb2c26255a4b3d5dd15ed24ee4a081c7138a275449d897112ea24a44a8896b08aa0ef4aaa95370c26185c302896712f61af439d86a506ba3f0a4b3c7bb12fe0e64658493b927627724a8c57b077a0efc2798435086e0b0caac494f8b821e140fd8455019e1a942c780ed0d7a370249dc9d5129e1f141de86170c0a54dcaaa81710e161cec1ae895109f624ea4a8c4cf2b99253e0e389c5128227b44ea800f0aee0ef42e58525004245c439a819b003a475c4a68a3912ae24fc4a592f90472033c0768e68929b1eec4f2494b94724be469d494193da071c4ea83bd1296495446b85b51182443c8b28171129a25042bb94de928325343c281fb0b6a235c460910f04262504552494d8b6a235c460910f22ca05c489889dd03f60ef42bb90fb0a521c2c94a893b284a28b24a5c9ed13aa003c010801d002e56ac2d781fb11ae3204460910f042624c44a0c0c3099a20cc0678903877a0f044f989d1287e267a27dc5c1197e209c48b9150898b5ba48b841c793aa0ef44a58989098a172c0e38a37144e132c2b48903129e31ec460910f12f216d48da916509f626d2481c569077a15e44bc85250b6a05c494b8c7a838f262426285cb077a071c2bc91710e16250448187570cd22732481c00f0042007400b890322de235cad54941929627920e3c9c51296262426285cb2cbe0ef40e38a25129a25d44a0852b0e6a25447734941929a05c42f4d4052455071e4ea856b099617a44ea84cb1182443c4c88171038e607c4a041c78b96071cc0f89669323230c2e583bd0a561c2c39a899124ea230c8c888bb0b964c6c4a88966932343d44a4495182f6254227dc171256d13164a584c5145e13ec4f6965f139a0ef4334900713a20f144ee44c592961f0c4e2894b131227b42e684c5146236ac4c885dd144619a41de800f0782008400e80170ee24f4cad681f511ae16d4460910f04263dd4994499194620de44c88397250628d42ed95a2898b27344a5898913da131451985af1e6217341de83c10cd23dd4906c49302ae122a7bac69f2acd3cc62e683bd001e0f0400e8501257d28ce4a58974945303f476544c59312252c26249b3875250b2262c9e50b7607ec2e689ed13aa131492b80c32e6a1a7c90649b1846e50b24c4c94b0f8925464d981c71361252eb2f89c513aa0ef4007802128e65b2c4a595372aaa066c1ae8951241e573478984cf098e24dc11d898892a33dd47e0494b8f7627b4b2f86170c0a1ce47988a2912923dd44a58951098e1c5c7a24a29946619a451491cb144528cea608a3315ee49dc41054c1a41e472c51189911e4a08ec552900d88220edc29f973310dd3d1680685f11e893cc6a60897b12e21c5c8f58f30ae930ef400780212a6e5554b74c73503355b2e30b86050f76462c39c96cb13d9163e3b285d10886163ab65c9cd0f76131c2b786692dd25b2c4ee56e98f7627cab65c57d0bae003c010801d002e1d9438b85b9201a157c2f887430052570c0da9598a8e75b2c4f649958bae51ca4abc957132a0e5c907972712aa60d449f56cb938a475c515866913aa131cb2f8f439e863fa2b09c1b52cc53d0e2f88f249d573d0c75586d301fa24faad1c77130ad563603c8e3aaad715e4a6fc5cb0a4951ce0da93818afa598a9a0c23b21e14beea9b94172aa9157e3c691310abd4be61de800f078200742e284f30f7a4afe246848b0d7603aa940d7b91f8d255e0fe81fb12ad394607e8e50a12b1d942e093fd197e1e3c01780ab01ba4254a855267801e) (q (ReplayFast.packedGroup 6 0x4be63be8861193234341b887191f8d32663be85a90ebe06d411782391a1647fc6864a218efa0e5c5c481f710c21de43b8859514422c0c97c8d03193234242bc85f503ee17043be875f02e20844413891723ca5f42293c5c10ebe165488791310422149c3c652f98afe07dc2e083970efa1d7c2ca83b710da443c898926304221e342938d0894431df41cb8b8924165f42430c8610ee2288460987710efa5c12510c7711aaa4be43b88861265207dc5108b13242e1dc46a896eb0ee2352c9c0857d0ef21dc42ca85f503b24c9a9c0c7b11e3d4ca63b88c12944305ec51053278f623eea361d5bb0d854c4e43683b290c30ea498992f9264e4ca41b88771162616a44308d5104762a1c55548618bbe21848cd53298ee208e411b8d51155616d4ba553278efa1dc468753138efa1dc468785a925f21dc498988610f6208ba430c1a7036a218458953138b521dc42ca8d510f6208bc2a581b50be60dc4982c4bb2b994be63b88b98a59b0a747a452cb89d211249899172a57f1a94ab29570a57b19b479252b787521f0a952c3690f3254d2941c50d0a121ce293ac45f1bcd499e0f080a4a4af109496d5255a94a36da926c1e106e9485634686390f321afa2fdc5fb0599484643c84952a15481601f82b92eb505060a09624a3db0104b834881907a220485751cf87fe02928dfc3492a0146d618a8234a28718d421b41a183ba0682197c379065d38062028e00a27b526ca8851058b3e14242c8921f07cd432e284850f2b5142c62a1961aa1371f3c145509580b21264815d4f3108e1fdc082501f84e60d8a4f1c9e32551402e1398302895717642a684ab0b553dd61a0836f224d3d3e319873e9e8f57dc2814f318d1653ec84d82cc9d5b05a40ce441d87ea106420e848a9d57080c9df4ea98b9245c2728c405079d38161d3902a9c0300b4bb04dc18c5e5dea50dc5b9143536ae01395028a1715842854d9d81124d42658c03927cd32062b3982098f715d4bd144598c4e1162598c1592eb91f4e31487d287a318bc1e842f985f242c2197c347065d2c760368e0495f3159c59841e7858a079a533c62b219500a63c280289473554c0a44a37822a55d251ac03f1c0128ce17d953e94630c04a514a2f817e5afa486c90d029122162b79696897b12f44424a2d8b925532515c56f249928a62c996c0944f171c9ea400587720012510c573071525162b28944911715944454a1f8982367250dc5652409281e2ec939293ab136cb2749d1840e57e24e6c5b727dd26f62b48c7a9367170cb5149b18736543a1e8c03907a126962df89a50b161624acb9424934b16fc0678467264e22642c689130f1d267e0fb92ec932b00ec9c7497f80920d6413b49578afa1f124aac6291c4125467ad829b1e8d25362e493048173095c004801d017241624a5c62929c1251e1ff83fc926f30bc6148717185924c6301913c8f57407c2ad91808bcf2e4c5868cd306e2067c0bd8ede899b16d40fd8947125224dc55285b5126235344a58d3d099a1eac2f3494b8b6a24c46a6876b073260140928929126e2a940fd94251a6640e469387ab2e7924c64948937154a2c3449889231a79252637197da926f2c340fd85b5126e251e60683971e7d24de49b894f1a9924de2da91431a9124d6ab890948f5b0ea437181252fb61eb49e44931899a16d4bfb4929a4322062491c6e3036a0ea409297db046a240e2ab92bc918f08ec27b9586906302a408091048c1b35248ff8cd2819716ec0658183041d05260a4860d0e39052630689f313da49544188149128e472c4ee414993da052492a85c10c1a20c446381f7077a54dcaaa81710e16084441088bb23224c6c4a348c7843246fc50d483193ca27544f681490c1a4954c1a893113e617049cd89d113e6185c302918b0e72133c4a8965f13ba273438b883090eb1c2c38b8a671549184e309860512ad20c63348f448c1b18340a48219106227b42048017003a049c4ea893101fa133c75484ff08aa133c07e8785001e008400e801713ca56ac2da858112065282306c8310c2618343dd86e510ea052410c89ed13aa007400b8a1f0da61024093893501fa3ab243ac14913da275443a897f081217ac49448758292184c30686e50bbe08644f689d5001e007400b8409024e21d497c80ed118e24fc728894a918f17ac49848758812597c7558669145617ac49b483190ea2534309860d0dca271443a89b3029227b44ea88310da628e42f889d513da05244d98875138a184c30686e510621b4c51c897f0432003c01089952cbe28ac2638669118e60d4ba48955033a28d40be8ef0918f052410c89d5003a005c0938a29127d20c610c8831147217c44638995145520c63a3839b0bd650cc49188310e8e08643e185f1144e231c0fa821d15f214f49528995129224dca6b8a20932b3d3c4ba823e918f0ffc26386692cbe402a43ac9c5001e008400e80172b5648844f641c7819a04d20a4c1c7137a05244f692670406289c4ca8875118d26564f6926710ea26544cf855b04060e9c9c583170461267e1018a27118e1df44cf48c7928e27cc4fc8573077a003c010801d002e56ac8e588c7259a27724cad267132a1df480f899f8bda46da4cad2670bba598c2f7918d24cd21d693385dd036a21d49c081498292279243ad267132a05241d3887513c9265693381b50292) (ReplayFast.packedGroup 6 0x17043b298190e1a45949fe878f02f205cc06286a10cce1c54ae7853f0e9201cc87c46678cca198c9548073035a43e2205c3b710e22004437919100ee568c8dd81c10272102c33381a9035a05e4c0955a380ee60c41db55999fe23d8c1748e949c4b0a6471249a98ae201ec4d455978c0e59b499355898ba61dac2df849f92e2110c24f55758aea5854b029326aae715f411c81b503d555c62e291f4a7634ec41e855599cbe3ba41738eda822304442249558a53715b494d55678af2077469155658a1251448ea555b8dfe1d4aaacc007002203caaa9c5470a92197aaa8c7770721553e3b9833eaa9b10147875549877e0f042588148aa870cc4859553f81660b7aa9dc3c32be954763bb83330e5a5e343845511807218bca80521d83ee06ac90e980caa1f1424c04550b801a007c0d14217830a48e48238216aa13004c00381a2aa074d9482c4fb989a60f142324995807626547dc54e1824a0522a6fc5cb2532512c82154c182da082286ec00b02da4372a52c019001603aaa51c1d7007a066aa4ec641278d520e06696d6a0a705ec2b990529e7b3d0479b84011e794bae2ff92eaa83f1dec899941ea8ef0d6ca4e54738c6e19e236fc6df0ea25ce2780cf011e320a6477a4e0f9c1a0a64707543f8b8a51c2a1dc6c928ed1de63bc86ff0f71266e101838e9257256449580cf133550b63bb93ef8b9a54229f3c915104a08329f0c1b72bd54f563bb8e4ea7a70ccc38453c98d761734afb5349aae24e344884cbb89b61a9465d529f91ae231447385b5250a58bc9a492168ec7112494f46878ec61a1c3c753bf83de07a40da8242a6171704b7a489b819e209444d930b284921f62e084db019e1a9465d94248d5b189c98d887d0d594e6ebe88c10a52f16d494b9018a727353c80c8d48a723067c7568362a7031ad424953298b9659ca048c36b01214ae63a1853b25714aee2e092baa64f55548ac96aca643411cab9440b8ae222248c8840a9d570e9c755531b8c4e00cc1e651058082441297cc63d05fa3e6423c82fd109e421415b843c9c43189414e8e20a5df0b8c6e752cd8bfe5472787c29b1e1d4a1e055829705c63cc291fc5cd09213c3e013967c9dfb0cb47398f0f05c63bf2904c5c7281d47fe31b82b70cf147ee2e6848ca3cf16d4bb8820c9977162c2c68cbb08cd47960fd941ca2871cdc8bd4b4989e2459a37ec669193110b637e842d0ac2159c5a4511383f61704b819294a1e7449cb239280a18f15d4a304fdfa28619fa788d79d1e213f1e40e8533300d3b460039320993347ac94a46a38d461c843c84b299da2389a3bdc00925dd0dee64c877b1f8e0dec5948ccb0b821de43b885951a3a479c4558915104a32fc0b8860d1a312ca664c877b1f8e07ec2e0837b0ebe43cc59490c70422209c48b91e71fbd2ca68798c990ef63f1c1bd87790ee2165468e85c123ce22ac48a882523f632fc5948171130543ce1bd8ccaa18f05ec59591ff16593f7e6d093e1165935e66bc92809fbb1704a1286a5019e4db27e3c37b0efa34026bcc1d91db9334e364958899330dec5c548618c6a18cc8b8477b86f61dc468f45b38b6a48222c2c00b01450dee3b8837b19b2161443085a90f624a1c11c823706f62a3c66a92190b664fea2c2c77d06f61dec3d8886106f632646698bf70ee21d7c0fb8cd519ae444c46b94230b0a2302669c37b170532661bd87af1fba1d7c7ec8b830b821ba4af3878e90c321843be837b0b52332466a8b8315f620640fd88bf118241ec887915f12f22fdc66983a92336152c29348618efa0dec1b893272dca16a45fb85e70f5a08ec66895cd099e2a3a3bdd0c72dca2fe22c2c5790a4d0dee1bd88610ee2161428887231af116161bd8fc70b0a32641bd88610ee21df43bc875f0b2a1dec9934d798e7a1ec47ef477b83b20ec4306886b10da35e45ed8863221e44c40fd837d0b8248fc94a458599320dec43087710ef21d7c2ca85850e320ec4436913123ca16e42e0932721e607640f285f50ef543ce1bd8fc786e24c9a768d2cd1f0d32c604281ea99330dec9c04a218e32479448a891121e622ec98d49838aea17d2487c65907f9129e25383fc8ef72d645ed823922262f62306c5790be90dee1ca88610ee21de42d4875f0b2a288464c837b0bce4a1c5a68c110e32444c45584fb181e30340b8857d0be9179e1b88f1286f71dc43be88610ef20ce41ca8c9914421dec2d4875f0b2a179c306851113060dc41208fb123360dec2a581b91f3617d40cd8ed1007a32c2306c90f1f8e18340c284fa8c1b18346a34fc78e321c8c6a449838ee21df443087790ef616a42ca85110af2553c4c185f5031e06540ec81cb03ae3f1c38c8cb09f8f4d9c6084cb19c623f1c877873b2bf618cc31c8fbd1eae3f047e18405053a54ec65845e790c228843af85e704722d3460885c10e3260622f3c7710efa21843bc8339072a326451085a90b2a0dc47d8837b1f36179c2ba85f502e23b447e384fb169a08ec3d68a551722573425d84c327222e3a768c5950e161c64a308c11061240a22f3c3710e7a179c3918fc6921f2e544878b92930716a44af898313c21eb425f81fb13a624b429388c12eb108be0da8239045d32663be83951442300c3be88611712326458185c125f21c2c9948ed11a154ca664c87790ee20dc439d8f130c7218cc3d785f12f85))) (q (ReplayFast.packedGroup 6 0x448e4a789a49ae71624a188cd72246353a2c4c5e50f7616246aa8d0d0eca07ec2f289a50b76141499f939b18224db455491e52e4e55a41d98d371a8203dc4358d730dc613a425a536d825224d299fc9e9129e2aa4928c2390afa0ea411785970be612ecba980f721f2064cab983b700da5a4c43845898b1217942dd877d074a0b441c781f51aaa0c7c554923b283a34da91dc31d18be48ec660867f257a34aa91dc6df074a560441d833313da223c3be82d1071e07d464180c32ded320e3be82d1074a0e3c2d387890be21242447c6b929dd1ff611c8c828b1317944d285bb192635544478c1103ee16249cd8d0d2bd624d22c4c88f182207dc91d8aa925da584c3ac88230b121ff444c968d1a6e494495cc4e1099e34ac5f98d40a4a3033409a858101ee4cfc6a0523b8d4e223c60881f729ae334c69b8d4101ae330c260936c911f46244478d0ca3e31cb48c251e9acea5f9a2f2cd4f0ac216ec90c85e48123064c0485181899e16028b9c17d0b762bdc10881f7183d3b8628887850e463b824d2c9a516211d6688791310eb126964d28c1103ee05f42b385bb247526964d289671a1935ce2208449112217446a049a5934a35ca7c8c4e922e526963dd820315161eb48dd817d0b7635545548d411926133c06686a7134a493c1068d3700da01dc41088231a5622b447384f3190254ec7c851098c7610e26b9cd731622353c9ee8c109ae744246b9515384060e9c3be830b071d44261d38203119e466c185855b13b935ce2888d0d162235cc57b50f987523f1ca2281492a053f1e1d48949024a156c1194daf9d9e3c842898f2a93bb27743dc4d7787521ee26b9d10f11824e4a1c9c3a704060e4a5fac4c317e935ae238847f0b55353600981b3274d352e0fb92631f8e246a693c6e302924552684c15b091d32b68f4878a926b1d940fd83b310d621b4431910f22620dfc9ae8934991f32b4c2d4c5b9aee35acc0d8d72981b0454ac94b49822a454a510c4410dc62d224c7d3ad0242008a1d7c5c102f62882039cd4900e657e468c83af131e46246069835154a316caf2866b1a9a34240fb840b076e34cc435886f20f622ec64787430a7e5ce49dd9250991f46c43ad8d270a662fcc9dd8d3c931f01ccafc83af1a32263c8c48c0c931f60d45528c8f1a9a5d042f58d3d03ee5e941d995690d9221b407b898e991f60d455283b710da443c898831d191e1d64684c7bb1a9530de26786d32c5d0ebeafc8d1900e60ebc5528d09186e475c6068d4d07521eec1db82390afa08bc2cb85f309765d4c07b886d10e2443c400813700da55cc0b88cbf1a950ebe61b8d09047a30340da894f022612fca05822d072a165c93483af10d621bc8a088bb2ada46c46d74c3783ee60d45528d09072e475cb9395690766353469e80f710da1b8c4c7d10f2f56263a586c1f7072e2cf2086c10d00d527763b887c493af0e9c4da498fa84a34ca039cb0d1a923464039898f0b8e1e142b989d70eee277410187bb1a9a2a2cbd783a3154a0eb41db80cd10da21bc42c88bb278a1c2c816869f071e0b2417649dd9a32263c0398c0d0f7644dc6a649dba2120eda4ebcd19131e275c03949d9824a515c81749d78f7630da4c7cb0d1a3224a46a3487d83f65be2408c81110264504887849fa4824c5a24dc76b0ba6127a039cd4900e62c32205c3b723e221f2039c0731a9504062bd84f3131d01ce68c87c502022a9438a83b710da443c43e840b093601ca3acc5c127f9126e1db886d221e21f469985c10f7a0e9c3be83b710de464445d91fd18b6080c4388801111221b4887886b113a1eb469e84cf1352349c2bd84f30eb21d0c29f853b2572460487c812b0d92084c2c5849a8eb327744ec85730eb2573c38594230cc2461418e898f191e01b4bf5407382022a9468489db13ae01ca080c1010f7930de68491d71a99040661b8cd3020234f2669c3a509e21b8cabe85572715040661b8a8b181a07dc4eb89db0202570261bcd09241e303411d84a30752044c69e88c70466561c1188d330ab613e42d487b919a6349a266cd09099a351a4c7c43d0872155c1ea91552e711b7644b83f327821b724c6c4e1114222244d4440b9a662a9411f898d131e330461b84e108151c5610c823f00511c36bb590b6820306ac985817902e617542e0866b076e21ac436886f20f644c445d92d1277a573c07f81010e2a1c3429b87490d0e4aa28fec66b24b614fcae749a98ae601dc8fe488f8b82578c9ae481b935201ec40d888eacfb113c34e5679836e07c2404c80903112fd606785bf0886161c5fa50b58dc242d2b39c801027132e68028cb8accf534427f51e781ae479ab2fc6a509b62692484c1711211593e2d285a707195066898910f2831446606b9118ac373f7c21e48c78226231a927c20d249e04e2b09c5c126aa57ee8f492ecabf355146a346678ad6199aafbc2d52c0557d6a22936504654fee2da93faabd7033459e55e78b2a169424655bb83f64bb2266c4cd1a315516add8b92a1fb06d487e9544ab870c2446755bbab763462ae0c32118b556ee9108d48ab5f12e40a4482f89c620ba99fc4490dc64cfcb9c5147872a451c10855ada4b614fc942522781c2489aad1c55925e54ff6976858d26a946ee16888cea28f07d48cd478f819a0832333d1472cf101ce1db886f232222ec4369131221e) (q (ReplayFast.packedGroup 6 0x353c0c7819502e20e942e5877d0bb614244f48c0105a220ec57f89d12b16534c301861730a650b401196d922b130064f48cff0dc627b46498d75180234da67fc5b51822350465384cb2ee133f61d3877d04065f3c49481b525e6176c02b80730af2142446586df02921e943e285cb265216ac8bd8a290e564c1a67bc92900ae01cc671d1b30f8932ee81091f89253353c4948b1088c31a9444a913108c24c7caeb4c458be23fa2298c3950a6130f69cc90b72ae130e611e9686983f34ec2798d2e8217042cb384c0189ae479a46ed5dd11b92fc638590ce96f316d4b84974b15352c7e0ca894c95ff0e24964838e95d31724b01888f289528268c289eb9a4e5ce2367c6cf2515279e78b828a933b4c04989482d84b220b2478c4e908920e8c09295a3096521fe887913122225092431c17b0a6120b6a1b899c8f93080c1d197cf26cd1e9e82e92d28f4b063c0ca93648a4f14242c584410a4e16aa3c9c0cf197650723a6c39928da49623a5c59703ea5c3a298d1d124060ec429f853124791c8e284960521451796026843886ff5064b7e437d89660522062d0a10d7d01be51c844680af49940378d7100ae0314932806f0bd633f4932806f073607dc06280570bca16ec8c783b3167a55a429f886b019e03dc8a0982d19ed01be93285e50e961d341bf85c700de15f411c85f326aa031402b92650bca16ec67181fb07322de459e86d3019e33f42748cf680df015c932837d267e2c7c504806e86fb03143c2837d15fd0dfe3a5874d018a49941bf872319fe4cfc6bd474d818a4994600933f183d1c8e2f280c50a221cf411c8f2b0e464ffa3a5c5e515d22fc2065d033108a289a062c0c5019630e493241f3a85a1be4399872d2169032e2dd80c50bca015c93280cb21be0e6c0fb85111aaa5e94ab48b3d0d9203f40678d410df234da065d265251203160f980c51822032c2f282390afa015c93285bb0e4e34346aa81fb0ed6171c73885f3167a1b4c0678d4109d234da062c1f300ae49940628d0c8e4f0e6468646f9a85a1aec44b87331a9507ce2f28ae901970d043a68b1124ca0e6c0fb80570b7605f488e81ab284e5acc89a882b105a443c8279191019632048d2862b079a21fc3e487270df21d2c0f9474d96220d045f8837f0f0a0df62b392650b7634344f589e706f90dfe5f88c3c86fb07ec3b5839915ee1e4c40e882110c64504456837f06fa1e943d3868b0df61d344784c3d80ae499468680c51aa92fc69bc805718221ddc2f285c70f0a080c1d197af071e2c4464982c902fa03346208821104622b442d8af92d9a0bb23d1c3b70da61e8c93f47258da65e92223c1b5047a15f4392950b2035015e223805717e22aa261cd8271a192fc62f294d724ca0e6c0fb85bb1a6e2cf406b831f1925082e1b5809726a5015e2238bf11552015c2f2823d29ae15f49329173183e30f4622876b0b8e49a42f98c39097613c41058c3ea2e7179493284a3097e0e5468687131a81015e02b984e97e317942238ae9a3123042223c44724ca0e6cba38b10888f2aa49328bf123464c44574844722e5468e2f284a3162249946868d4107322bdc8d19258a6f3015c3de4bf18bca2a2c60847258afa06d4190811306de5574116406f8ace06142dd83b717e249fc436807700de06a4887904f041a2be4640872500094db62e89378a6ab343499fc399030a16ec2239164a6430e6c608501f8e66407a988c3990736307a965c1f703f6307a932c0571aad13462689264a35b033c8d6527385d239a2937c5910b3e124a931c5a3046946b6990820ca2ef11c40785145836206bc95451238cb2417a86fc1f70736328281ac1fb24c51c8626787209aeb1ddc2e6960b216e008c08e8a068ff70614b794721838e1b4cbaa87fa8e271b4c5bc46cf87322a6a105c6d30415174e2e69176888f443c98943bb873660921c0c2392e49031686f87610ba616ec28281fb07322de4b618b3d07661b2c36786d30e261c84062886b10c622441c083bb088d35ce247849107aa4c1a6b8c39b030a60926a5c5c5259532d626d856300f219b41e2949f24e6104a650d5eb07591d0627487408f4714fc435886d2282443c92087a298831e3c1d64ad181c603a49609366950b17141818493092213cc42749a7819a4f9c9aa49a5824a550248dc203074640d2465c12530011626988926e893b18c48d641f9abc64d5209bc2030746466a02bc0570f764cfc0fc8589026e5f44a188d4a83f3015c3dd933f030a162409b8511093a162402b81f9134912766208c4509f6307a0fcc5110e7a08e4a188f2a826f015c3dd933f0b1212740fb9263104e245c0fc849d267e07dc9318821115a207483d8185026e1624a188aa91aaa246cc2d85331a562fcc9dd8d40893b269402b87fd182104de99f89a500ae1eeca6b87fd0b1204dc0fb9263104e245c0fccd552862575c69b41378a2216244d28057047a1eec39e8c411e55015e99f8d4f00ae4f6c6084057a67e06144d281b51ae616ec8918ad11a9e158480c88df150a22fc46088cb0e4a2274887904f238220149319165041a488c0fa858b03f2030c06683c32fe6269c6b88a0919421aec9e4848f07fe138c2738005026e35d402b849c934f06d4bf983a7019a248c81b8cb5134e138c09b94d5093a015c00243e387c6122a568d123228a2b4299fc58919ad) (ReplayFast.packedGroup 6 0x14e611f88dd106217044e981fb0eca4a8c5718b090a72558c5108b0a93a7092458148dd91ba08ec555824911ba08ec3928a9a91bb092446e823f04921c941a58927133b0c8462849278cd6206a418c83104762904418823b15560924418823b0b622a7c1a586690c2620844938c9924da32fa493c23b153520c64188b1304922376687920f182520c612488311606267457148318b6220b4a918c06905b0d2c415c6691037184c91545b1a1f645e40b8870b0b61184e45d940524da1d5a124c2490f790dfe9c688a084930924094837e849309243de44698ae22282230d29925f50926124837f847e149c415424984761184124837f182634e40fb89db063e32521bfc77d074a334c1de81f506fe2c243528469063e2bc21bfc3a50efa334c1de85a703ea05242e0834b0b8615d42b9837f03564c2c0b896ad22861c2c3978613105a276c4e746138dbe1df48aa89eb0c361d0c16e97e328850dfe11d8c0906fe0c7c5f745718b8615d4263938c84931d34309834b0efa170c2ba86df074a334c40d867711ba09246a185711a5909263be83a51036334c27b834b04922c2c5838669098e3fa2124c5c103ee1d3422a834b0ae606ac98581712d5a1c2c397895b0492249c4e98831076d256e36f877d22aa27ac30d87432e321a7ca2148dd8696170c2ba8c0b180e15c633484c707e222149154461869611840fb857111ba34e4589916119b123761b888dd15f62c24389817119a65ab458596151ae123761a581f7241606ac667930b02e25ab466996151ae23342393d0b71a911c4e1a587190b634aecb7e457188c215c45898cd902f606ac1a5857324f915c62ba85c328f2256c3be8cf706e215c458585b12b9a4ba42638b068ae307dc1a5920b03563344985817121f657342638ccc88c308ec2308c12898b19ac2f4446184762fdc571834b075f1c641d7817b0b1a4aec98588fb26310d2e1a58c00877b170c28485d70b5628bc1c7434b91ba0ef4262834b1a6e355c68685bf019e1c9c0fd8b3c877b0ef42308575098a15c43898d571a1a1c9c3b58e71304e1b4c60883811a811c4e1a58461098a15c41de81291aae3434393876b0e2639c436486d32f5a3502262c34b098a34dc1de85c30aea21ca4f6c7770a12175c39a91f913d342acaaa44c5877a11842ba88dd0eee0d2c28484c5163e46246ab89e913da304461e85eb1a811f2696087c8898b11841de8575098a23743bb8785069604a42e185090bae27a45888d57146e080cbd783a323ea0eb4a468d41019a1c8426780f72b224bcc81481bb12520dc44e54a379822500c99096c491bb11842b8c7bb077911866aa834b08c217042b8482b8406170c28487ad2bc11d3639b971e8a4f0e8c10185c30efa46dcbe7852688c335542308d0d077a1c9698096fc8b030d4cb564461877a11844f489ed0f7a149e1d191890406170c2ba85090bae1df42d885ab188e1134960936703221c92230c461069630446aa85c10a4e15c63c98d368a4f0d2c6aa92891aae27a41de918b0b8615d428485d7163e4ae44ce8d0d0efa30f46a080fd0b8207dc1db886b10da150499d910f0a4e6064385874a88c30ef41a58129047e1b1c25d85751822355458881f70b8220ac2308d0d1fba237469b8cd724765c9464985811a810d2e5548571077a0d2c3dd85c32ede28dc9a08a8b1a6e35046958d570e9a34322b8c34b0ae22aa4483c94f0f7912b610184ac8ae30d2c2b88aa88e4b0cc495545b1a8d635222b8c3bd04765a22230c3bd19fe35521a5c3bd08c20d2c6088aa918721eec6ab87251a810d2e2308571077a0d2cb5c87bb02e230445888d37120e355a1a5c3bd0b8615d469b85bf182207dc4ed8b1119ae324c90785b102f634341ca834a88c315c42308aa91aaa0ef42e187bd24d208f42ba8c1103ee353c90981970e6e1cbcb1e8d2326ee07ac00681a713d64e6c8c74d4f877a170c69b95750d8e12ecabd44618ae22aa43de8d551a9e0ef46698d410b820ef469b84c108861184b7e4cff9aae33fc6084d718d4a1304ae84571877a35c42b883bd0f76355c1db932110d641ec6089427162115c61de85711ae3535c55445719a9e15c45544d4f9aaa2c441de8c11105634322b8c3bd0c261ef41d2877d10365c746a08d2b098e15c240dd0fb22f25df4ac092e9071915c658887bd2e3a35042b8940310360c8462f4d498efa0e941c64c478332253244dc4f3113530fe7258e3a95a7170c28485d707a65c4c2799049202a5e0a4e5c5f11d11226e87d89cb209120c62e081f710d621b483d910f22624aec96882130f1605e40b986a710611c4e1de8575259608fcb928713072e609c44d8ad28e27311c61f93110e25226eb938db290e7033c26d85bf076e21b4439910f113533fe2e081f70736446c3b0870b2d5a05c4880489b91364cbc1064cfd8da6569c8904cc386960eb406b9816869750dc81b832728c607d41a544698b82035c2348cc2933b0e5c4ce482ba60220ac8af4cf789ee170c28484492ae25a2c1029227266242da29cd07b26da14e48974cb1836a08dc87f8cb09803015c6a449298b961cd49ea819922f50ef63e183bd12524b2c9cd8d4f0b6a3cfc60849299252253c6a785b52e962aa21dec05700e61f1467e8cf71252172c2bc8c01265245ec29283bd0e561b7c1d2877d13d2186c16e8afe9803)))) (q (q (ReplayFast.packedGroup 6 0x241c00d82490b86148c0da95f10f7a14b449c90f88a5b0924291834b23161ef43a685270036170c2e085b11982503c54d8aa115462a3c0fd86a50b1e1c642968537288516c612485230696462c3de874d0a4e006c54d8a9f151e1c6437e45238492170c2ba834b0b625c8c39287371a5a148c1908c608e6f2c4c392c2490b62149c363972321e212ec1a58737124e1c944ce47378b8615d41a58b0316124d2458345b18e6e006c12487bd0d8e170c2ba892d1f8e43e46238dcd09f9149e2d8852704920d2c47f8409182523fe00d8aaa8b63006c12486c70976170c2ba834b0b8200a429385b111fe2494b918c39180e3024605856f271a19a435283f10886244465593432bad24961a582490036149c62148ffa9ae310a2d8c249069600a429385392e460c8458545398492006c621834a8a4f092429387bc803714e41248cc10036092436384bb077a34b229cc01b0b8615d44398d38803704a412486c70976170c1a580290a72006c8c587bd0b62484c0cb870b2a6e0f0c3a688ff0696300c94a89112992301a3a6c1972a6e1b1c2e185750bae14240da95732be232cc212836b014600549f8805b0f6a41622d8c249069614e4014874d0b6223fe66088fe8b630d2c01486c7097616c23a6c2490f7a006c2e181b52be20ea487c825904a6095cb368f11280226aa00dc53904920d2c014801b0e9a23fe2e08793076e249460d474d84920d2c29c801b00521b1c25d8cc10b61060660c852317cd006e39b812904921b1c2e185750f7a1d347e384fd07fe373487c86070036094c12b86150d7a59dc77e8181063a183c303867904a6095409483751e0224ac733474d8d8e12ec2ba8cc1188e43e41de89c88e6f09242f3472791fe611a29cc249069600a42e086c70b8615d44d4918b231214e490981970e6e1cbca9b87bd0f261c9cb1d898b0e991c9e4d4834b231614e48c482490052065c2e192130e161ef43be9537110e1b1c25d85d70a12330423685ab24560ef410388bb130e28b434087568a7326a44ad824906961ef4014812915521c9c0b885c106961e4c1db8ccf0a7221b2554c7bd2312462c36385c30aea13f4acb8aa90dc65ce42ad85570e9e57c4acd85f5031e2c46011808902464d424adc24919820d2c3de877d2312462c0148aa9069600a42ba8b1f19821b1c25d85c30bae14244ad83bd02e2261ca9b93832e4126a64d4834b04921ef429380290b821e4c60449a984920d2c3de85752e4a330429380290d8e12ec58883b710de222460389a918152aa61b78aa88a4f170c2eb85090a4e12b2588c3bd15cd2c2e1ba8aa98d02590a51bc0fd11912886381860c93a74054b3b49cf86960edc436886f221e22ec620926d28c92376a83886c910b2c841cb8aea87170d2c2b981f725fe0e6c38597d307151d661cd834b16f60ec4b62817110de14ccb5688bb2229092612487bc8b630edc1de886d2602306229cc71925750ef61a585c30aea5c32124c249077a0d2c11e85c30aea2aac2d881f7076e21cc435886f1a7241ec3ac8d4317e61b8c3a08d2d07de14e23acc8bb0ae24eec696947d263116c611c8c128a73170c2ba866909c222121dec7250779103e334856f081d0ef61de85c1049208f42e185392426065ca9b83c315361e4c2d890fb1a0916c6385834b1a0619a4270937b245514e61de85c1049208f454d85390f26341229cc249047a0ef454d837b2316170c2ba85d70a122c7c29c90fb07a645e4279818f2cda5e0c2269015091914e61a582490b8615d42eb85091a0619a42708c4510c2409c33b96ad0396504a1dec5c10492462c29c87930b621d6446e89cf07791d660cb90fb0b86484c38585c106960edcc0c886d10de163488791310eb222ec109878b0eae030c34f8669190632222d8c5c1069614e43c982490b62333c38c83b710da4aec0b88727069617043c98ccf0e320edc43788bb0eae19a44368759194a0c7478e45b1849208e42d8817112b717041a583b710da443c95d82110e3207dc5fb45b18b82170cb5692370e161c0c6a485f103ea169c1db886d221e44c410990510f1514e6124823d231616c429c88dd125a0ef61d285c32e26065ca9b92130e5e1cdc443877d0aea1d3469384250116582485b83bc91bb065ca9b85c324261cbc39b8575256a31ec006874d8dbe0e944f5861b0ab60b740f7871386a20e2229cc249047a14e439381710e251c9e2e197132316175cb56860d2cda1d3c38196d90e4d14e6124823d0b861c4c0b895372d5a18341e1870b0e9e08f41a597390dc62a7c29c83f1154516c6124823d2316170c2f885b12426065c3a6870b0e5e43ec2e0834b125a2a7c2b7895a8b6309242ba8b1f047a462c2d890fb07a645e40eb84372cda5df41fb87268b6315d458f877d2316142438981712d5a48dcb3687031a9242dc0db8c3d0b611c4e3898a8e8b630d2ca9b96ad246e0f0c385874f20d20fbc29cca9f154619a42b784c72af111a6430965c849309243de440b956e2ac42348ab48493102c589824908161c94581440b869614e420585b110fa0edc43788bb2322184c3348d391a5a43ec8bc8171248916c620582491a1d102e29c824908160edc43693011a0a0d2c1db886f0c2619a44369301049216c4681453991ba14e411d8a408a73237429c8b1290630d2cb7396b710da1c2c88791a72d59) (q (ReplayFast.packedGroup 6 0x6640b887352e9215d42e187bb0f4634ec2df87d52ede08ec8d086c70c0e12ec0848395076a21b4437910f271a45946b647d580361eec3d18d3b0bd22ab443e8d108f47006c0c087bb0e6a45e49a08aad0d9f0ef469745e98302006cb5c81990b8615d439a91710f0a14242eb902d0f7617a469d93af0d9e0f661d683d913b607d485046cf863e060400d96b903321cd42e1902d0aea45c42f493af0f7634ec1bf823f2412184e60a8aad2fc235122f4c37f003606043dd834b093e5ae40b8873522f2184a298c23b0a62042224fc49f0bd215c64938b02893f1e8c1bfc01b0302170c2ba873522e25ae40cc85090bae080c3bb902d06fe42849d7891b07b10dfe10189ec8303127c0c0837f105a006c3dd849f19b50dfe00d849f03022b843dd88f08303127c0c0837f0aea170cbb785710d9e2604415892719911b3e1a585c32ede006c3c286cf0e8e206c54746cf8b86006c3dd976f0aea20aa16cc2d9071d127e00d837f093e1eec36787d5113e526c43148118e8e204244fc17b069615cc69d85bf248616fc0bd8a4318411f56367817b0036170c24f837f0f0a15d43ea8863072a29241a5913718111f56367817b069615cc00d849f0f7648ac8c8925f18291b3e3d1849f869606041bf85c32ede15c40bd87d5139e1d1c24f86ce9023110c36984c11022071429e9261266a23f444f449f8696218c1ca892702f615cc2ba85c310e60edc93f886b10da069c4ec9141221e127c6b749cf8faa15c42e181812ede006c4e787bb0aea170c43985bf02f62adc521d5dd22c9273e1bf801b130f1eec69d47d5869615c400d837f03021f5443183950e8e170c28485d70eee080c2d585752492519438594632c9d1f562e1801b0f765dbc2ba8d3b10e62ab22b8c5c303025dbc1bf85c30aea2c244398a4083031f540c08571130e20b61c58bf68fab0d2c0c085710faa261c3d08747124e2b3c20891b1152222ec25188a119c120ae67c887315311f561a587d50e8e2a2c00d8785105a2a5440dd7af139d1f5600d87bb103506062b8834b0aea170c3ea8a43226e249c4158c1903020ef41908a6c90570d2c2b88a4310c60e5489b87d502f60dfc00d87850aea170c4158c33149316fc661482b869620ac2b84a4380361eec1a587d50ae205ec309d22b0ae64644309925f0cd230ea3eac7d50476179a4c3c01b0f760d2c55485708fab15c41bf85750b8626043ea8927130e290c55888731acd290e4c08987077a2a8a4c3c57106fe05ec00d87852f5e0eb4a4b981693031eec00d47d5869615d42e18d3b10e620ac56545718ae21e8e2f4875915c515c61bf834b0ae2128c11d86c7097617a43d18b33166a16fc5458b1903f6126a3d1c23b0d8e12ec25185750b864e3448f88a12ada2a2c58d45e980361eec58a457186fe0d2c2ba85c30ae2292452384d32e1915c62ba85c3077a21cc599437f80365d242ba85c30a12175c1bf84f3225a43ec8bc83d320921dec76887d50e561e6424594510046112c0b28b1e86ff006c2f487bb150e5d241a5857106fe2c2c3d1881b124e0e2c5fc8bed13021ddc3098cf711422ffa40dc34b2852206a3d1ca6907162a621bfc571069615cc00d85e92e9205ec1bf8a43226e249c416898718321ddc67b87a31869290e1a585710ae6006c2f487bb105a30ec0d5927e86ff15c42ba85e9150e170c1a5823f0d8e5c9425d8a43226e29c41bf8a7494872a1c00d89538f762ab22b8c5e9150e15c2478c759160115c600d87bb11e215c459d875915cd15c61a58571110b1d1c92491b08ae30d2c00d87bb0cd215bcba48aeb12a607dc2b88b4324f222143bb8cf68ae30d2c2b8922a91e328f43ac8a4c8bd3006c3dd834b0b86006c543934111e214242f48a95153219a4493861315222284101877723ea2a5a2f4ca8726822a7c1a5801b150e4d04478817b0cd217a2478ca4711e21eec52648f18e8e46c447c88bb22822284ab68a4b11e2290a543c01b2e9215d42e185090bae04a45438cc109e644b487d917907a608fc824877b0faa1cac3cc848b28a2112c9608b1f8c360fd4a09843496172ff41c58cf4959f337c4938cf4877b13841de4a8782520dc4543823f260a1b1a554d22b0c2619a46974a879552006c3dd8acf150e249c1a5874724925bc4ae74a8780361eec66d801b0f762b3c1b88a86959f0d2ca0383b710de22ec8d88b069553006c2e1850904061ddc8fa8aa92f5e0d2c2b9801b0f761e144e7853f24fe5db2554c01b0eee0dc409487850aea170c2eb96292f5e0eb4066948d1396399a551ca9b124e2ab2550cacf124e2aca516c4c3266510761f9841c8a4f169c2934a2baa92516a105c23704151e063c09718945317349c049c98c4639424d5c6351e29145e2dd8516935348841a545878986161a1c9c77d0725267e0158e20933b117c98d498b8efe4f4a4adc6332505250e1aa961892730bf4c1f492ba3960d2a493d1d7069524962dd8c8088b300b422c48ffadd60d2a3a6d21706951cde2bc8b1e8e4b011c78546fd91ae0d2a2d8d5812f6d12f62b184bc8b1f133c9ec4539ab02393a29bc4e1145514b62aa91aa8a4f167c51440579286015a28bc5670a2d148e2ec97fe82ff05fcbeb42498b82267a00dc01b0a4e09241a5852308121b1cb9190f10976304c2e185750696300c60393491811148e29c801b8a46) (ReplayFast.packedGroup 6 0x7dc88b81710b762a3cb5e8a7906d60c7454086a70f1624544888913104a22c445d88e704261454a4b83c307e22a7c3348cb72aae1bc21f8c57d013a13cc9ad843687170d2c0fc81090e2a0d2c38b892b2d7a0c8457641f98212015c3de838b03020fc4a6b823d129e07e21f8c34b030229ac38b83a90ffa08e44919753288a052408f8a9b10ba244445d96c9125a2a3c87e8a7887171ef4084892b0696015c5208ae30e2e0ea411d8113118e561c27c8b072b422c220fcc34b0e2e30245fb95d7122a244445888bb2c6a5b240b8959f17c9015e02b81f9021216ec1c585d507e1189e18e8ca08bab07dc6879705161a55a406780f701fa34e4bf88d428717015c0fc810907160fc224fd1251e5d0e2e24f838b030233644f889f30afa221c18e8c952302350c37197390aae156cacd80911621127e0fb834b18c2442c0c08cd913e227cc36f85bb0aca5af41db870b10da21bc8c2910f1176509410992ed0eb634e406183ad0e86223c168900b14110fc66ac805783f204243de80570eb20d2c0fb87170baa26dc1f88c510d0e0c7464243f186961c5c2dd8627076e21fc436405786961c5c2dd87932d7a1a1c02b8c8b063a315a02bc34b0e2e1a1c2b281f7222e05c40948715005216ec0c080570f4617142be87170aca17c418e83f119122fcc9a6809d191a069c2ac843701fa4bd21f8c66909c2127c2208449191a03f41f885410fb223e43648cb70e865ce23d1c31d18fd015e2e2834b0e2e1a1cb5e802903ee175462485f100ad1a1e3538cad0491015e1a587172d7a265c2dd8793074a1df4168838f0b4e127c02b462786961c5c3d180578696159438b9117030616ec28283b7281221ac43687490e8a413c898851500ae1a1c31388b68f4719bcb8d83b68eb334941a546cf889a487a0fcc1090f7a07e46098181071627c49288cd88bd315ec205c67509e64f0c5c043bd82fa0ef21c5cb1313de00120fcc7bd02120e2c0fc840b06961c5c60196bd03f61d945f29613063a2fba1c5c1090f7a07e4205837906961c5c2dd856503025af45f2831d17de1a9c066878b0716245448983a1104a22c442d8865041a14541778839030618bc132449f8e2e19a427088af0786122c34f96a688170d2c38b801b04725bb43fe840b13724942205c34b0e2e16ec20541f992562b8c0fc834b0b7624ac38b8b0308171d94c0c41f992560d2c38b85bb23762bc435381f90f161634afd43bda23e14fc99c438b967a207c1d94005869605f42dd856524fa0edc29f81a9035a21b44379339221e413c8c892770e36083449281c1080a00121c0c23b2db906061a5801b00e648e491988b2821301cc00dc38b0eb20d2c1c591d70b8604241c092690036060454d438187020d2c1c5801b030204248eb83bd14da306c60c8c39275630721dec34b0716475c0c081090b8606d411c95f12c7a05c45bd8395097e2a6a1c0c34b0716006c3d081810212475ca6b857514da0e04205401b86960e2c3a381810212006c2ba85c323ae0ef4b8983b710e621ac4369141221e226c60d8a03140206d411c95f5281e0e54a198d6e877b0d2c1c591d7030204242ba85c3076e21cc1de886b13fe30644fe8d67036a08e439b97252bea35a41ca821a8717006c3dd834b0212127cc1a81810bd20e2c55b88312d6e16fc385917915410e2e2f4801b0aea170c1db887310da0e2c69d45e98696042424f983503021b3c5658ab7072e5b9cb62886f0a7e51ba24fc1090036170c24f85e924d229ac2e192692e2646cc11c87bb127e24f40da95b1031e1e941168201219a008c6ce836f2f5117a624f801b0bd21e8c3dd8c148f470d2c084801b0aea170c0da82390f761b1caf884bb2c7a063c3d184a3127a2b2c49f938d131e21bc8ae97528f47042411c86c709fa170c1a5801b0f7612ec2ba84bf072a5c049c68d2e8bd3127c00d810929ae254a24fc01b0aea170c1db8873077a21b4887849f0bd2226c60445e98aea170c43983bd180e127e084801b04721eec60f86c687b31b4c37a88e1113a45044d1418183021d6400d810906960604c1a895307b2006c2ba85c310e6261a1ecc01b076e0ef4436910f11365ad20c0c49f021206042e183d924d229aa1ecc5e9093e0f641a58109030229ac61c8c0b180e4eac60445e980361eec0c08c14893f06042e1857507b221cc60443d982120604a6b8a6b003606041db83bd10da443c44d8c068717443c44d437fa67a54da0e2d7dd0b4e54ba0c0d1890213127c084892707160dfc601837f0b8615d400d81812d7205c424f8109124e1cd48b883c303220664ba483d922f25dbc1a589b91a0a2a6c26d930d26ca21b447d8813076a07148fe8395034e3144298d361305d0f6624f81090302006cb5c819902e21cd4ba485e9264e181c298837f0696127c08489270e8e0f622f4c37f0696127c08489270e8e4d041eccd0308222a6a1bfc7a30036060439a85e922f20dfc2e1902d093e04241c587850a12175c604831f07b11e8e00d81810e6a17a48bc837f0b8640b434f849f02120e2c2ba917107865ae40b8823f0d8e482425d8a6b1812302c98688e32aed17a61bf849f069604241c58747076e21bc45d91b1180d042624f801b02121eec2f4920f182917a600d849f0bd204240c087bb069615ccb5c8171184253fcb5741098bd20d2c0c0801b2d72))) (q (ReplayFast.packedGroup 6 0x22ec44481050fe61fe43f088a700fa0fc427281591c7507060c08005069657940659835063a2bb20c0c0570f760d2c00280cb306a2c52084c01b000a01cc2dd81f70ba9032e00281f7003604241cd80cb154a16ec0e08181124e55a4bd28b3d01ee1b243698a832f562ad20e0c0050212006c0658aa507365d1c2dd834b0e8e07dc02b87850bbe0de4af28181075a0eccab4918f2f4a0eec59e886f0a7a06c436586d30306031c06b88bb111204143f987f10ff21f3c3f09099114e0a0c03e82cf07e213947ec830d060e3de20c0c10906960014af280cb063a29e2065c1090196015c3c280050696006c03985bb124e0e6c0fb95e50c4e3142065c18100ae1e1408480050696006c03985bb21be57942f581c1063a006c02b8005069617acaf280730e8e07dc2b285bb0f0a437c0f987770736171c62b80cf09b6232407b80cb205a1a7caef86f70cc219a45138c548197315c38587332b42032c62a41f38b8e1aeca16870b038213a422486f909161b241e188a32b05070618e8c588303015c3c28109000a0d2c00d80730b76437caf28181063a31320a2c5bb0b7e34ca084c0570f762ab402b87bb000a006c03985bb021207dc10c94ff075634445869569025a3f62084c0570f762ab402b8005003601cc2dd8785028a0eb43dd8108828b07dc46e83b6821300141a581f70212006c03985bb0432015c0a28b15038234ec309831d18c607cc65a84ed1a5d07ce02b85c7000a0d2c00d8073028a2c542be85f303ee16ec08481c11a76136c067888713f215943bb85d718c619ac65a92791a5e0e542d88a272d560fcc81b8931290a48a42d197b31d110706443857d13ee27e42b28777285a07cc3858d45063a03f4631866b207649e49598d2f072a0f0c27985b1193d05160028057243a4474067870b285a34ea084c1810a2e336a002c1c10212001402b85c7028a49a42238c06828b04240028145180e042400281c1069607e400d80730aca1d1c1db886f11761d6c335866117ca0dac25095cd14d6082e2678c0a8383082c02b8785075a070400d80730696042400283b710d621b48a0910f209e2b8c0be8925248208341e193170186035c60585d31811082e18f81c083f30424002838a83830424002823f003601cc1a580570b8e070410581f9147a29c4539817d281e204453a41f983820424002823f0e4e0424002801b00e60d2c571817d03f20c745f2420b83820424002834b003601cc1058a3d14e605f4445420b8e8e104457141c18212001411f8cc1180e05162238108800b015c2e3818100360d2c002857d047217cc03981c105da5dbc2518a3929ae05148eb84bb19be35a46b3820b08865b7c63341458aca19a494694d709461d1c8d888bb114228146b78145111605c4ab942ed830200140da823900ae171c0e082ed07020d2c8eb857d0be612ec5488ab1281e3304bec8ab514f62aca1c0c34b03820bb43a391b111f24504ab68a9a85db0d2c0c0800500ae171c11c857d0be612ec00d80730382249c17681b507020ef4a4c97d91a050ef61a58181000a015c2e382390afa17cc25d801b00e6070449382ed0aca1d1c91790710eb60e544809753100203dc09290231ad233046b74381924e07040c08cc885db15941ec866904721d1c8d8907112020e544009753288a03dc092811f279e05246708c69140a43f20e0d189000b111c02b85c7124e0014bb781c11a050016176801b00e6070400241f98e8e44ac33587db120a573a002c9271536249c00241c1803601cc1a582ed03f21c6c0be84470aca015c3c297af075a13141db927d10da21bc0d6910f209e4644620820d124a070406980d725b10bb622380570b8e0e042b8844700ae171c8f082032f5e0e8c02b87770f0a0eb41de838f05b6015c3bb838d06620ccc1c782c92f9e0d2c00d80730aca1d1c2e39409076e1c2c436886f10b222ec3ad866b205a1a7c76a82ed1476033452385e9147d1a1e26383d98cd20f62223c88506950ef60c08afa8213015c08483bd0f76305402b87bb0b8e49a4697801b00ae171c93494d70ba20d2c03987bb1a7628e42be8669078a111c105867f1fc5174696d98592ae50ef61de85178f76015a1decc1500ae04241de87bb00ae171cbb7801b00e60d2c58a817d15ee145c64e8d2f10421014a0243bd80ae1eec6888a8b0213015c3dd8108871706045fb4005936e0012084caad0036015c1c580730b7604243c28d11077a0eb425ed5dd2b75103eba994e12ea10ef60fd801b00e616ec60a834b04720c741de8cc11a76033ca128b3d10460e544008b7f2ea50ef633f8f250cd619a463e438b8212344400d807312ce2c520fcc5bb077a0d2a084c0570f7604248c48c148213015c3dd8109155a2c544fa800480af1d741a5838b0eb20e2c0fc8057120e304a1c5c1f9021216ec1c581f70d0d0fc62b2866925ca103a1c5c1f91826015c1c583f103f204241a584a304760ea408988c7046208ccac381f50b52069c2ad84f90f721b2425e817d30ba316a25ecb4116722cfc2e8866909790fc61a5871507e21d66c1a80568e2b0fc40fb81f9021216ec343cb130bab05f48b1834b0aca05f492f43f183f2015c5458c1280af07e402b8aaa871735640fcc05702120d2c0fc83f1071660d42dd9595126a2a6a1f8c34b030204242b280570e2e07e41c59835155a) (q (ReplayFast.packedGroup 6 0x26a40658057000a006c0df80c9043209040fb80c70696102490789e1192227945538d0b019a414c66a89db021234d2065c01b019206ac0fb80052cfe463a064c9a9000a303c06489a900ae032c063801b069600140d683a91922342c0fd83b713b621b443788711a6a443c45d88e715ee01cc39a91791a5246c433487431292277469f86c92e59032e00d81bf000a04dc0d3805701964fd422e80730b960ec2065c3a300ae080c00d81bf000a04dc0dc81bb034e152c3bb97cf00360d2c2b9800513ca24a4039817d24f903264d4800519aa006c0bd821f0f4206a40df800506e2179c0658edf048e0ea48b58129022603247dd8fb11d76528c0cd82511c620094021804b00a63a1c7de80a90772040c3f987f50f9a219c19483a0843f06a40d6c00507e2249c6a941a9800a335400d834b0ae606fc002927f034e04dc60740c79352031c00d81a912ce01ca0d4c0570352001406389271aa61dc439a93ef1a6a21f418f8aa68353001400d834b19aa05ec262831d18b903260dc81ff2335031e00d834b037e001410f8057018e0ef40648241180610245bc40c9843e031c02b8771077a0e5c664834b08ba4fbc68284d7253e26ec4db86fd1182413c88785b5003615cc0df800507520b3c03993f502fa249496281a7035206b494d83c9233607d4c0693f7019243a2167c21f0752015c06383bd072e33241a58005059d117600d83d98e161cd42858072872f006ca20839718050ef61a5801b0ae606fc00282d1074a5ebc81b945f2b0209042d383bd23e2071c30283bf0292261469384b9035660721dec01b037e179a063c057043e0b8400d834b0ae606fc0028d0b074a5ebc1de9037048206ac102851724fe031a1dec771000a0b441d297af28be0e3cac089930b4e032c8f881c68763006c2a581a7121245ea1cbc6fd1182443c2da801b037e00149f6874d02f6069c8a340cb800a006c0df80ca859f1dc439a91f927de1a7c35b86b11a0a2ddc26b943b13b9087e00287c2838f1b7c3bb82d1204212f20e0c70b0e2e484c039401b9352006c167834b073607dc3a3800524060ec4aed928b101a160c3b4876710d621b429981af0362228c34a910f24f2084c3108649005e02a44ef89e2818f001466a401b80ae031c00282cf07b2006c1908aa6821347c436f85cd204a40b4b3a87812d9d006e00d8109236600141a581c7000a0d2c0fb83a523e2560403985650b762a9c62e866b076e21b44378871221e22ec47382130eb6030c3a1973913d61b2437186f50de234fc263869f08ba34a49188d348213006c0848321000a0d2c0e081c798ba5a0468541c186de0d2c00286df19aa317433588ff00e615e42e581f91f8104260028aa6818f071c16780c7077a00141ec967b003600148d984cd0b761dc40fb81290766463caf581a70381031e1de8005018e04a4121801b069604241678cd51a1623fc26685790b960e5c0fb800506960ec4406886b10da21bc385907b221e45ec10f942502e234d41069179025a4e3469443bd80360ef406380050252090c25f81c68a2f0e94ac091f10dbe27946489021063a20ec3c4902d18ba42f48709648897f1ddc44394f7025200146e483d913ca12fc6488325019a357cbdf8e68897f0e94ac091f10dbe20ec3c49021205a438478944bda3d240b21dec1c70eee001406381290486006c1678d530bb6335447f8d470af2172c4398d35077a32441c080cd1cd10ef61d2877710760b44bfc942c859f00140638c0e838f0d2c00280c70252090c084d07d181d031e4d481090036031c25f839514a60d2c00295d51a15031e0638005154e249c68588cb300234fc07b8720818f031c00289271a15031e3d08005018e3242084c9a9003600141ec894f154e006c16783d90212015c8d980730b76071c00284bd1a15071e4918005300203dc0e38d3e8213006c16783d906f603344a782e10bba00143e28447077a145c039810919a9145e28885790b96537c1c08e691d0e39dc0f081d905820aa4701917b1cbe3a5473e802b2eca10fc7428843068620221dec005019a1f144919801077a03dc039810919f6071e2678e2b038d111e1708324859f26a416743bd8746080c3be97cf0dbe232c0a498010bba14242bc85cb0f4a0ef499485ab0e561e9c29343bd91960524c0085790b961e948bd42cf877a0f6400d894f000a2a9c00d8447129e0b3c3b885168a7b57dcb674517836a0edc0e0d1b300e616ec1a58565000a21b4437910f209e22ec68581fb27f24594a1280c302e2324469a93ef0e165b240e08514859f0edc00d844710da443c89883f103f65094002834b1aa234d42e0885d22a20b3c6a34447929e0014553800519220edc491886d10de443c444831d000a0d2c1f881fb284a111c039943919a9111e002834b1a7e317469a92352d7a51f469443f1800a342a167c70b059d0f660028d52877b0014bfa8c90877700dc355438b811e58721c0c0f10b925232176c1d71e010b3e2e4921283f3218433c41f380121b3a0e0cc5d07864d349e4418189c24e32084d6d70695032e12085e6818f5ebc3df401b9352006a02bc0050f89006e587800582120d2c00280cb081217c41a58005030257941cd87470196102400d805700e616ec09481f70f0a177c0e083ad07665e941dd9569231e2cf443786d3030614f40d880c701ae) (ReplayFast.packedGroup 6 0x3ee44ea806d2d223392128d49703ee00140c28215103a208441188ad1002226447392391582362c3548fb90b0e275426d949f1b0a5a7c6c94217800a2cb457e82171649084e2e3800504a2084c61c9269306a362c6c28d930d5216fc06b84d30886416c890421385c215d428485c703ee175c0028b250d5216fc06b8213103a401458b87772aca3a5c3cc96050d82428410290c684a3525c17080f11cd2525c17080f10aea171c00285f11d26094455d86a909a6130474b8ab9157a58149a286c1059f1a449c24251a92e0b840788e93000a136c68a420d841a00142c78cca841b083417084610aea08643de800504a21cdc1678221019a0d2c3638ef71cd2120483198488697001467785750b8e175c1a583810eee3374b429005034e20741d0889b19c90d2e2f890491d26138467242cf84321ef42ba82510a2e15d42eb82e1019a0b3c3638e6908f60d2c1c042cf819a0b8400282cf0be24124749839789c2344a167c5750bae17a2128c005165a08fc1cb420da9ae0322063c6a70d523632037c057038a0014064857d018e09442e386770be601cc25d820d00de2fec6168c25030a159438f80d7042e1aa4963406f838a015c064820d018e094433b806f00e60b8400280f1292e0b3c6778d8b2e9a1aa474b94210f324dac8c496470c2639dc1a28e84859f16ec00285d1241246241678ce719d233740fd849a8ba30b840789497000a174474882cf19ce0f14672420d84a215f4063867700e60b8400294d719825c9410681b50c1a52944ca94892ae51836a6b857d2e4a0014660860d019a1a546c986d31d320c5c18a97528d2b15f4b92800519820b3c674868719c90b3e8c482ce8cef001411c823d17f630b453794831851094606380051b361cf41288f2a8c270b8400280f11d36033406b8aba84a3001411c8bfb185a30bc4558c28818f001406387bd04a230e4b9186128c4f3d9c74c82e31f5509462be80c70f7a0b842e180050c4e03c41288a6f184a03343548e970f3258149a293271d3248243698c2684a309443de46278afa031c3de800519825c94309c20d04a34624128460d95822af43438ab8841b30b461386871845031e1708005047208f453780cd018e15f411c8005047a29bc5fd85d70be217a4749820d09b630922f4d4df294a0e043b987770f2a0cf46bc420d9d2641242708c22818f00146168bfb0b8630bc2e08761018e1c64889878d072a305c48a8825041a084c0b881f506521834b56870107190e5e6609725072e2c8a299d0a10d8113362ba85c70bae52941c08795218d0e5e3438b2686971e54aaa41c5869607141cb8c7f19220eb49058c92872f0d2c0e2800500ae346c0028ccb037e00140bd85331a3234742e185750ae6481c67891ef2d5e3404385839528c650da194c579144245ea0e2c1ad06961ef43c281c50759088667798351525087628489d2838b0014665858f038a015c002821d0baa13344d88005072e0884194421d8192071402b8005099a001468e857d0b8e175c0fb8005043a17a468a97e1065117a666085e6843b1d1c28483ff0cd23c9443086770c16504c0d381b3067646c447c907b043a0e54a1b41c58192015c28b81c50b1f01cc299c1f7000a50e468e4517800a13320e2c1f7000a07144d882210baa0e5c28b8d151972340228bc0050d76344c68b84f30a2d0e5e2b786692cb234020e2c509047a15f42e385d7000a1ddc0e285d50b1e34546898533019e136c27683968bab001468e458f89c20ffc2be85c7000a0e840e581d31366345406789ca838b1ddc2e386bb0be207142f381f7000a163c68e41c5921a1ddc0e285d48bcf0014689458f8e6e24342be89c10742069c296858f1f22345a2eacad3031e43ea2c1c66926fd15c606183c311dd14ce0028d152fc2345a266cb0507933474c1a8a9c869712f41e4834b099a06b2293c52714fa01ec55c452780ee01d4635449b8982126a22ec005158206fc6c284e100ee1172254c005158206fc2f884f3095201dc6c2451788925f72266c113037e0dc42e3817b037e001402b8de11dbe13340cf877b094608ecbb793410d8e145c6808d1d1a2e344c50f8d148a2f128c2e385d70eee080c2d595ed145e18448099550899b001454e8d1d19e2573420884cf09b6344c68b93f31a290b6682e82d8898b05f48d644bf8e8e268225ec0051995117622e85f10953384c9918ece88d31e4c68a445d9dca4c8c71d43f1800a34521e4c34b000a332c00280571a3a20a468f434b8f7a0d2c0d643bda0de5cc21d8c4a90ab90d2e064834b02250e8628485d707fe1384334846918890e5e4e98e9286971e141d680052f5e09440398d1d04721e141d697af00ae001466582cf8e8e16ec002818524721c7c45489451a0245043348971065109460028d1d0472171c002805704a20b3c194cd172412344a167c49702921b4c3a38239036a57c42be85f3097600140d495f5072a1ea448e910f0652356c1679269155d0ca600281fb1a263304ac48d14859f08e40da80051ab63304ad88d5d02e21e942df80cf261e08b2128c239036a57c42be87470bae598c0d495f5072a087c8e492e2843f001468041bb800a321a0d6c0051a3506a600289c08267001468f4113800a3012065c0f70265031e38c80c68193001458240c78b82441a02bc0051a41006e3528b24800b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27fe62384fc88d317042348a9c93fb00145c649f9800a2e0a4fbc4f32d1d0e6e002972e87330e6c1cc49f587862254898919493e70fe43a049f1899e4ac24f7c4cf2ee527b626d86a91445279656f8ad90d0e2b724f1c00514ca475c52b439d873a2aba4f0c02913bf00145a649db800a29524ecc005173527560028ad6842b03340be821493a700145cb49cf9c22614478c49cd80e62eba4e5c5b9227d27260978a54937326e475849bb800a2d8a4dcc12b1cf526de4db8e5902623b324dbc12f02563a824d9c9b31d0604bc72949b3825604c475c49b189ae2aea4c7c1ab0ada4b3a3a3c4810e8d21ce439898e93530644856436d869a0db24d1ceb705c63aba4c3c9871c05268670e8e09068638ba4b9c02d13910efe1df8972932f001453e49958cb210f24c9d4a50411263e7f48e3b080a3f82306cda70c19261e71682e31c39261673e8e951c06380474843c19f4e0b8c7b143bf800a28620dcc1b92f010df61df83c106f926060028d9092cf15440f749539c263c0c7908e011e49252e6ed92ef1b7903c6a5b902501e124fe7b18e9505c63e9a49ecf5d1f420b8c7474935b07239a2484c9091c251e8e73c804d06b6594c3d1492d800e004407545f985ca17e20a6c14d28790bde05982f727d524ae7d294ad1d2524a617d93ea924f0ffc2814925828e3c9a489c15d1e4d24360a98f268bf317e441a894a921339a40958ea4920f017484148ff83ce6134a0948fd807e583a47ac2e101d523c62cb8a8891c3384c73481311e452376852873526ad232e2ca88f4918f165499648b38b2e4dca457c1b50469228e12382309143090c89c47819c5a38fc1738e028c2f185c1e08d270f01227e0a7803b2bf9226e7cd8fc305ca3d5a445d4af067122167bd8e31052e3d5a43fc1532271218e4318fc090fb3d9c1728faa90e721cc7f184071c7121ce20084031c79216e42d8ff090db053c052486b8bfe1cfa433ce1d1c7e0b94716486390c63dea40dc81b1fd521967d08f5d05ca3f6a431c2991ead20ae4158b2890bb3b1c72a82e91d5d205640a8f8890b73d8c1728fa6905720ac14c829b1c3920c639e8644905b3abc1728eb690573d8c71e82971f0d20a67f58f6105d23a4a40fcf5f05ca3e8a40dcfa505ca3d8240acf4905ca3de237cc0a90df1204e0f181d10ab920461a68708901b172443045178a2e2ed2404cfb31ec20d0c77247f58c6e21123edc5dd30511f6696082348fab195c2ae47bf8e0e0cfa3d4c045009a124a031c12700c642a23d2cf8d1f06144c76b47a39e0e55ac1bb406380c6049a217cdf51bce144c6e34003892a000a0a8c05f00760544217479387fe13f23c6c1e11e4d1e061df95ae8ef70ffc1f4476984ae417434c47678076053cc2647618c5e00e414b805508065d7ca78453580a604bc0824431852e14d215ec43105791d7601380a92ec65a6406d475983c2091a3a6c02b2836267a3a3c15705fe03c2393c42321251b3e21886ce885f6134051842f0cb91c8601d81512a311c566e088428dfb18f417e8f988df300cc84583cc857b193c15e8c4a8d9f056c28146cb8c764cda360ca5115aa01dc5b446ab8e0a521206cc0a90256036234ac03b2c4919de40a8bb68c272e2cac28b888c1b36a46d684d31b6117465228b2300f22bba2c6cba7173a0e745db453394ca03445e6451797661c5c5d744cd8e2e47aa1ccc39914d912fe61286a5185d0eb625f83ad0d522f2a25fc6a7276d126e72d8e6d0a2639d2230d55508f21b1a22ec6030c221afa05cc0b908d50e8600285bf0b82363210ac5bb2c6a22cc4568827122208542c6913e838b15f40e24221aa6e15d42e190d0838b06d457a405780ae12f2069c19b226658da037c32d1e4d015e0e2806f0f7a015c3e181bf05c2034c0cf8533037e067c110815302ae1b1a110c221037e11747434221837e067c170846104420ba422e8f56844311747e140d3825205ec0df82e1000a088403983a12e9a034c06b87991dda1c7c6c584f71dca126c94c8af322963b8c21c8e090806361224dd12708bb0c841bb43a182f6054c76740d385c25d341d0955901a6035c94c8af322960c147718ee71c123b5c202907f00aa0a6ca6d422185c21184a9b851730aa054c3634057838a01bc3de805704410c967438f5705c63e6a110c1bf02f6088202bc17b037e13340cf8057037e126a02bc2e1064a06fc2668073033e05ec00280570f323bb438f8ac1019a1174767974d0be203c477293f30953133c6c94057837e067c0bd82e11dd2015c94c8af30542452c7718ee71dae549c7044057837e067c0bd8ee900e60b8476983a105ca03c476d830b1dd61ba477284a9097e015a266c17b037e0b8423084cd0a2e14cc2e845e99e4e49cc77b45338aea14242e385d70f2e1e64b029555218e059c85585328ba30b840df8461099a0dc42c7ce871eae0ba47e14517ad5a1e641d0422185c2001455f8247019a3b3c1108e68893708fc76743a19da63ba41748e5e869700141098e6884a3581406242218ef64c2210bc00518a5084e0668a9c841b15e494c944b30a501be0d68057038a01bc3de85c703ee00141068213028a01cc10b857d04a204a49349835047a08846c28d8b0be6061435484d3139a13c42218d9284a307dc002949704a2088467386a92fc2509426d8ce91046200444c88e7293e) (q (ReplayFast.packedGroup 6 0x74008800900320b5a2f3c4cb09c6297a2f1c5af25091786a3190b328c10b5eac082d6871756043be838b2a8614e22eac72f23090e2e0a48117071514a626b86a52e8a23048879131194e1e2c385817113ea14a22e7d54717e22a6a2c2c0130b090f1e89487b88717181430b40ed824603b2116c03f007a0da209bc4f50cfd046e1e3871b273d025e2bc88bd01224f7a042c137012e046c2ef80852f6a275c07b80050b6a1c74bd78c87019a138ca5041a586ae0d449f0418583261eaa08dc005023634820c1c6b9262a28f2090c0051529046e3d0980281db0fec6ce4097810a04dc0028a531539021600280851a01023e0bb96a8810b17542b581fb026e16d40028085011e03b404b85e31182443c08d8aa3011e291a08dc5b523a503b6076800500e60614665409789c614f487d8737031e046a047c08501da17542b581fb026e06d42ee85b5000a08dc87f922d128224140b8814906de025c03981150bc62304887812120961c2c8bc808f14220c8c8d7408fa45a063c0da8237011e24140a48099128243fc154822c824302643a190c513820e2a08ac4d709962854bbf8d86812f17540768085026e48b40b881b5046e2414002809709964ab46654097800a345a042c5d50ad616d400280852c02178c460910f012e05c4c0f40978baa025c03980850bce16d42b580052c02178c46185df21ea1f1204bc5d5010a16d407680050ad6580408a408581da17542b58137036a16d42ef8005046e43fc3e28183012e02140398579011e172c90d81210bc6230c9c68d12824312ec9618d7d09ba11245078a0d298d02162ea80ed0ad616d40028511010a045609085e2810b04dc00284bb258635f426e8115089212d45a48a0f141a151c0424183826e06d411b90ff000a0dbc0c18073138a27048224183800a16d40c185e11a25060e00281219182413c91c8cca81db04dc0fd871d23660694076411b9266132c29e811b157a048481c40ed8baa04dc38e818301da06d4002934d153a280c9fd88c511ce230c45d84e30ad600143ad874319e21dc462989fb2c5d046e25d84e3099614f44ba8abd0046046c81c453d89c626c2076c0ed02e2060c2ea85b50ad60014b00980a830704dc2ef894f0f8503b62ea8137151e46cc039850530061dc451c836b052a16d42b580050a7a58042f188c3117623048278895117e07ec1bc85dd0bbe173c54c870b1b6a4e7c0c18a471066321c13483612b3a4e5400c800b03fe03b444884410f3616aa076c3b9000a1db43b787570cc619a43328a0b0bfa22dc41a8455019e4df44aa850301da39ea54cc1371472001429e964b190e331454e4a8f947216d42ea856b000a14f4b0085e3118244c409b8005151e321cb25870b252a347a547c005198a5d0c5614a398b6a17542b580050a7a58042f188c511ce230c44488bb3006177c33f96e10f8a1dc451c870b1a262a748d48c52947328e42818fe8947317349af879e8a7b175409b8005046e567cb7091e2895f424454c44a78ea21d3c810877127de1ecc29e41a582e216d410881a52a8908b601190cd021902160da823721fe1964257822d03fe021465894892a12129c0af4905822a325a25ec67f0afe4a4a09bc4bd0192177c00281368b6715243a785f4830b061494b41378b664fb40d381371a0112f625e85df120a04dc2ad899330052416c0180c90e3a00146808819118a239c460910f07b21dc41d480050b6a177c0fd8905042201cc0b885cb23f245ec856869f0a9225244ee92c30d921bca4c9d1532e711eae137836886331eac18c88ce873b1704547439987320e723aec0b113250abe095875c82a30abc0a843bb868e0eea1bec37d28b917e614b85f881b3009c06c4111822224b244fc23914711a56155889e827704ec34a4767857e1d9a365c4870d952b163048ae8956f5d9ca0f4ab5ae6a35ca36ec4e70db92ace2e195749563006486e4aaf898233f2556c50f1a992aae1a08ee0895b177425646ada5f24d5a22fc45f0d59260e2e18982955304940a493648a6306d49a6818d03264d94298482f83ee20ba4bcc9791a352a9e5b0800518612a8e26c8d14954330ac0028b5a953f165c8f94a9ba21a5c2a4fdc6c91aed25e60028b948727096412b839313f524160fd8978909b2134482432b832e0caa54cc11516921564119432b8b920caa29bc4e100ee22ec444919125ce14da54bd69d19dd2a5666592391a392a462ab85492c352a3e3b281fb11212a2654486c100f22b62544c1bf00ea1b02543d36d112640fa541c07728192a060fe8b9c94f72f540028d9494f330bc0028b5e838707dc0d581c281432454401813880c315d484b80a100ba01848344a758cd22e320e1c56724e205f40e14a7387665ca409c4a718e2e5af2537c4cf177529b64e98d1c94d7136c95f4a69800a2e224b4ca11000a25a252bcc29000a2d62527caaf000a295a526ca6f000a293a525cc23000a2d4a524ca55148f001454e4a459572001452d42218afa170c0cb91430441290e07e8c04947f31d42048be8947b03a49124a3b83ee305a51cc57d26a5289e7198fd31d163e7c7ad92871efd133626689ca94471804a29401b80362cba510c313143f3844733812b1d4528661ce8ac484a31424128439d873a29ba502c17d16090c6618c944c8e2315bc3884a038cd6314a500d4452a05) (ReplayFast.packedGroup 6 0x36442678abe98a3138c2658abc977f2b9c0028bbe989b135c2658d8698971ee43e14c49831e008a5e0c0051781310e33686f6988305f457c90470f1d2e0e0428b82970b2e140028cdc9747358c0028ba2821b2ca40868022987b0b7c10187d8978718f460f47638ba628c43b14bbb97861b4c5dd4bbf987a2f442638bbe987b13742658bba987718f413d4c39864209ea61ac60908962c7a619c08512f130c632f861a985f094c0118b33009a1232615c2d301810b8618d80f505e903ae17080ea96870b845a14b3f85c22cfa611c2e128ed3086170953e863f0b8418f4c1f85c242e2583c2e1160d0b66170949283770b640dd4183830606ea59dcb3b037517f62fe81ba85af0b5c0dd44a7894e06ea077c2e101dd307617092d483930b840e4425185c2094260dc2e1296d24b6170892c81e30b84078475d85c21d7260cc2e122ed305e170916c88bb0b8422e420d85c2083260ac2e126111da6170876881730b8405c43ad85c20eb2609c2e12ac90e061708380838f071c0dd4b39967206ea542ca850375223e44781ba95a32b440dd40c585c20312608d01f0375246e48d81ba981f46ec0dd4c0b85c24752088c2e10221302617092cc980f0b84bde4c0385c25242600c2e129392ffe17093ea97fb0b84a524ab185c22ac207ac2e101e92fe6170917497ef0b8492a4bf3a01606ea5f8c2e124291b0e17086c288d70b84235497f85c225fa5f7c2e11e590556170815497db0b848754be985c2438a5f3c2e126892f961708f9897c70b84c1e4bd585c25e4a5e6c2e130a92f2e170929897934d8c0dd4af385c22bca5e2c2e11b452ed617093c68b6316c40dd469985c21a625d9c2e128292e9ea1b81ba8f131e240dd4ba585c24daa5cdc2e128412dfe170964496fb0b84adf4b7b85c254325bcc2e1271d2dde170914a96eb0b84a454b6985c2505a5b0c2e121092d7e170908096b70b8484e4b59a06e06ea585cb0b03751ace35981ba8d631ac40dd4301860206ea17ec2fd037509ae13581ba84ff0b8413f42fb85f606ea17fc2ff037503a607481ba85e30bc40dd42f585ea06ea179c2f303750b5616a81ba85a70b4c0dd40e381c606ea134c269037509e6170827884f70b8413d427785c209da362c2e10d8903ce17080f285bf0b8416f46b98d7206ea35bc6b7037509b613681ba84eb09d40dd427384e606ea35fc2e10d7d0c8e19181ba96ab4fbc0dd46bb8d7606ea073c0e703752d4ebd781ba81d724b40758b1901660e3a5a5c1b506d602440f6888d031a2aa4be08022969301cc5ed866917792d0e0a781c89683171c3cf4b3f88722df496f87c48007429c00147c9aa3e0992007c00f0f910b6600782d8967b003c97e4817801e205a419c00f10652cee00797a0812f003c04b42d7801e0b5a253c00f094d14c600785309403003c50040f1801e03c23b4c00f0ed11f6e00787da8fb3003c3ec4109801e04220e3c00f038d1e9e00787a6958b003c5624b39801e32ea205c00f08152cd6007982e911f003c4474ad1801e2b42080c00f02011c36007870c8dbb003c36e4b33801e489a597c00f26cd2cb600796ce9653003c96045b1801e16c2296c00f0a5914e600785389647003cbc14b21801e59d2468c00f11a12c7e007931c9637003ca664b19801e42da33ac00f0ce92c5e00792a0962b003c9004b13801e471a588c00f230d2c3e007905c91ef003c47b4b0d801e4092585c00f2041186e007861a8047003c0114b099c761bac71e4b078c0e4dd2581c29d1de91e2e007878a8c1b1834a584b01829e342257dc295296a19b45e04af78336067c025904295eb15642a5915685a30b440dd4af18682015a574c341224e4a040b48ae903352bbe185830295db57bc68f4ae995d2449a575cc25000a2d5233dc3ff0cf52ba60e58f1295cf4b0c6c184c71b212b8e007855d0fb608a48264ae1842e2d8a56fc9eb0f812b66b00974f157d154e2a7855321b52b5617d908495a70bec1509524959f15242ab843b08f210f241dc83b037525de002897695972b2c4e0431d863a06ea565c00512bd2a8ea1681ba95371654a2749c58bee591c383879e863f52bc65797bb04f500862408934803b0c7c0dd401788023922007c00f0042007400b89c5000a56aa54cc5a70b2e13cc2464303860652540dd4a95a6ae587c1b441bb83762dd2547d7850be23f1a3e4c2db0f910c661d3831894a71064214855c948f1aa451c4115822a28f651c84c1130326045e84a399b1200145e441158996045426b8a0f800a2f12505c5cb0e6221841ef8644940735940028ba492fb475c4be499996d22dac5b8868716e525664cc800512b127ee553968117c527d637586e91ee63e5c14b8e4c93630384226923e92eb2fa40028b4a92ab05742f8850292830cb479e49338b92614a2c4c66d0b1249620a4d27b0971042e085814909de5522482d0bd28e60da245bc579214a51ecb07985291234a048b59126866b0234b0842d9a0ba42dc011838d066a0b62446c0892cf1160e48a891102e2223445d858290970da40b48362906720cc2ac83fb11ed20ce81e84b90b4e1f6240bc11d024648023d5c4e1279d1e2e3be90b7071d1dbe69387b88edb177c02b472f9096205a38dd017232656b2332c9311e9d198e1ac97108c2f180c19d45678ace1462302c7052c71034e01e80d28bfb))) (q (ReplayFast.packedGroup 6 0x15f45a54893910e0dac4468d5f0a71161e16f801c86ff16fc0678a2d0b0e05c4449837e94ef237caa245e5807e179252cd49714b11b06544852714822914002807b0d8128661ba8a6087330e6453b8a188cfb56dc03586530cf91a663bb86988f071e543c14c259b0e03f46124cdd86ea0c9266dc5a901e9296652c80d117553366121893496e300145b84cd79fae3f443758fcc93bf0e6c4ef4cd384ae0b7462b47b18f620c6a667d435060e5542644d5330e7929865308f9a98e331c47c782971c9131c614e8c88980330047b54c6785363bca610c309060530067a5829b1c3d21f643e8ff697ef090c2f44be9848e17a25f2d13d1e3d2f6e1b18c9c8c43090c6338c72814b02942938e3a83c7078c0e8865c8c3f188c310861f20112ef69cd8d1c97430274b7d4b779fe238047f24b6d9dca3e147618fef1ec246fc7f648819ec63f8c7fa8ee711025e2a56dc157306d290e5218d16933b1a949d2486d9bbe373c1a18dc69017016c01146ad856e19fa217c07317b50eee60082fa86bf0c74b2942d987e22e3a0c3cadb000a2c92038cde100e20acc17d804514622fa46f7807105f60acc022827b0c020b641a681871842376c4bf96211466142415c884f085e37d46ef8dc71bd637140b18de707760c040df886d1b6d0c061dc803712e6202c43c41878b461684a90407180e2142428783012386061a180c50d0a12190439f4187856601c41808b7505f901c615985090572213c1a08359069a0d6c18082fd030e376c03880051bea379c2178dbd1bbe371c5fb862b18e2035c0b18d8100f65e3a0c3c63d05fa09ec00485a30b4211ac183838c80e318f413d80250a120ae4427824f1bce10bc6de8ddf1b8e2fdc1dc8bbd16da02ac0b1807100f6061a180c5910a120ae4427859f0926336215cc2b906be2e84180435f8602108c35642b98a9a150c15c843d0602190c5f283010d5a0ae615c8301084a26742a88b7706be4154180850926ae13cc27a8cce96ef142418086432be52676284850d1e0d0ae61808de10572108c15d8b610d590ae61808de10a124d5c2a68543133a2f2c5b0836b05722ddc21e8dc909e6091a4cec3010a124d5c2d08b55133a1094356c50926ae167c2a685910a861ab45eec2fb09212676180850926ae15342a1899c97430adc5b04b778a9a150c27a966e95bf08fca158240933b334c21e4729863a4292180c72906020d646f043018e520c041ad8551133a41542a1854d086e2ddc6e4499d8dfa0c043208be5060219041ff8de71bde0bec7318dbd1bb62674055921086032b7c180854d0a8628cc17d843b029e60da56fc42f0a1216442a1854d19b610dc21d83011a6612ec31b866104a61684286854f19ae33743cf8dc902ba2a940678bdd257e2e842f88ade99bb0adc66e4cd7856e335c66ecb7d05f9335e66b8dc299b71bf466d4cd78a12335c2178d3299b70c0466cc509085e34cc6f78cd7a4ea36f2394c5090a1e470c180854d0a861ca421b8dc902ba2ddc66b85f10485335e2d1859f0aa255cc27f8125236a53425bbc15d26551ca62a6854322fe10d40ad872926563722394c03f0b462ddc178859f0e52094c287808b0046030418b85a10a9e0c4c55482d70f72334689e8de48e5315342a18a3305f62ddc21d430199a20c0427a859f0a9a16442a187290926335c37e843a99af0adc223472999a21ca41808cd109ea15342a1843b19ab0ad42234cd389e61f12668c30109e6167c2c882fb09261aec3e24ccf848e3722180c59f0a9a16442a1848b091a10dc21a8b7b06012bf64fc8afc999b3b6c1718ed294bb135c2718a5c999305b40b3836498d72c6405b8b1b18d60822662c1972379330e3ae90da818b122485080c52f3e1e5c86d44898f3a1224c204cbb886e0b0c21a4cb9acba0b1a5e8c6ed0dd63fda530cfc305ce3a1a2f3ca610bce133c5e84cb79d161b9c7464a618bce298205cc309289a02e265ac907013d320e2a8854d0a1e320a658c5470a9601aa657c67f2f8532b66609836905b20b476349a393463952655d83711ea12240589015194f1e5c0624b878c7a012413d461793f22e1a13cc67f0b8e41ac223427784ee09e40058616994b1204c1b4b8397063352650c9f900ae2e1a64ec9f9199516ce3a790130b652246349979e80c3170c030456990962242268c56909a130d63008c34801f095c0074c99868243ca64bc34111211a8e2dc86a287170e941c54c958132492a505c6b51415060e13a8182827b04f4c2f40398072491a0c2c36b03092b1612c87030c352a1e30a8ac4881715ec20548ff8b7e2a1a162c2c511fd2ac62878ab09927504c86c4c918916011c47a4c8d9afe01dc5934c8b833a0d9a644c2991c51321e98a8140990b095c30486110d262ad2544c1290a4e00145444bc197823612641c06b004532061a98ba498ff40545ff4c7da24e4a040cf816928cd17462488b5f2929149e29385d098f7376c6f782e51b9d28ae832858514550ca60ec96ad06a20ca2635c16d06c931a635d848e98cf02145b34c6396320e424b3c54312cd318668d80851715317602c902a8e9b00143a6451d8a3a1cf262dc4790a0511f6329888e88df11f42374c59957e316456c4abf89ae136c55f4c5998b2314444b853c98b3362444b8c5098af2c4cb9c4c55800a2e42626c4d70996283c6264c5198a2) (q (ReplayFast.packedGroup 6 0x141e2be81f0817f08fc2e185090bae5ab4aaa8b41009618ec50690a121565e7c1f48b53017e141c565861b295e2adc09286e12065141eaaa8b410c765e7c5f040bfaaaa2d0431d85090bae283485585c321425e7c5f08619047e2d04aaa863b0bae14242e18a0d214242acbcf96ad00960fa42ba821d2a1e17c405f8ab7024a0df418a9032817f186430583ff009615d428485d706820644a718aa90e0a029c01190f7017e1b9418e893100ce32d421e8a270a0e1bac71b8f811d1a26dc7874a0d8be25554b56804b168208fc2ba85c30a12175c8998203044a089c1008a0d0c161864308837d162a1b94170828d06ea019c38294e2941b08fc1118201044e080caaa85f1168218ec5c88a0d17c30c741ba4a0d8aea175c1c0846b29622f8449e8be70d1a412430996d5000a41a454e865909c2283430d4be1a9622e5e31386eb127e1a041924b91ad5a5554025823f2266003ca574b7189f213dc1f44b6fa8d62e9a573cae702ba072c0e881d30ab615642aa85510a960074190979516de10dc5b0912706d227e44428c4e96df2b9c57dc3210cfd2b9e19081d302ba07442ac908d047a2bec5e08b7113fa5b845738fca95f7074c0ae81d10ab2423411e8b6f16e22e4400289bb15f63f025c8d6e115ce3fa25b8d57d0f852dbe5b78da118ea13743368fe896df00144dd8afb17c213747e54b6383a6504a5a8d13d15f330cc3094ac7a9ce30d48084017802e391c7fe84052001005e00b8e45080e3ffa00bc403002d1cc639587310c352aeeb278b5e868b0d147db4ab99e823cdc70c8e011e1125ee9ab8cc1109d17262e4897a952316a42ce85a30b2e0e1407a4a8981664b72540c3491ec929f60ca85791119132e2658c6e9487290c7e986e91f95290e37686e71f9d28fe2a6850d186128ee0ec90d6941301c463f499d857e111a4aec129088d21ae43586ed0dd63dda435cf6f0dce3dc23bcc77903f628ea3bcca8116a11b1618e90bc832b065462446818582111a302c60526ed179e55084d715d50ec637285d9076216aa28fc3950edd0a9e15397988a3b0b041b74329998219fc79296e106510ff63408409178219b45b88a3e801f080c1d19543001e0e3a1bfc4c306fd0d7e2f3800518a10a8e5948b2e84ef0a8c13b40edaab61bfc435406586ba0dbc4ae835d0e7a147c1bd85090bb6267403280ed202a010c19088f5063903b61818b6906bd01964ae835d0e7a147c28493972c4e0dec28e85db159618e45898779074a0ea41b7837103ba073c0ec818f032a1574076832114121b144848b3d00ca0ff466087c48d8b589c31c86c5063903b680a9777004616ac86d80ed28a91de61ae895d28d21de45f884c09413293454e80051ea926761ae84c106ba5c5c1ae837b12ba176c565873d0a12147c18483070616111c3dc83710aae063c0ca8d9d1327008c05e907292bb176c1ae877112ba0c7415983210f32264c184830706161ee41b887bb0f36156c2a781d9180608cc5fb4993860631ec6038c1492bb0d741b748e58026143c0b2865c90eb31cc0028b6e9007522449990d48f13033c4ce472f8e5e0a7a36cc259001a007c64546a395f2411cc06460d9f5a0b8c74d44c1863a0dba24fd02d138911166388c0087c71204c2043ad8ab615240e48c1503dd0d4e7b48fad1f1a390c9438e9a84e30e94ac0827106a6349c669838883070e94ac086df2e721b640c18a09158a0c2c1c441c78b724aca063c0c7000a0eb20c1c1c7030617c42f785ed074a1eecb9c86d9006e1df42ed844713260c2c138823f071e0dac2d185a707c658143618c032a690f8e1c785a72b020c0cc1b83e301d5071e19081c6879301cc5c941c7830608f42f885ed074a1eecb9c86d9006e1df41858153071e28642d386c283075ce4b9f8037074a56043e281091642060c223830b02b205740a9945f205a305c31e863b087218320c1c3211326090a01bc01d074a2e9c1999581006e349c37187890efa0b441c785a7038e1b7c2ed83c9063a246c16886c9174e060c4e989db065600145a68b63093e2e42195c005099e2e420c1c38f066617f4ac095430b46090c11f857d00ce17c403182730b4e060c2ac81d103a6072c7ef914306d24a9421e863f09162b1c71d8f7d1eb23af47ce85f92ba1060e121823f0afa169c2d1855d088a060c55e84c709822ae455d90cd111e0cac0748a8483070c9c26784db219a361c0c98182895312a456045b1953a15062678d16888b090c11f857d0b461574033806304e61b241a0850703c2111461f8c52888b198485f90c30606030c37a88eb11ca200c45d8445148604d2283cf7d1eb23af47ce826105320a5c7e58e3b083e19fa222ca7d15822b0c43a96c887931ecc01b432998ea19b46c24327899e13846bf4037806e0e9400e877d1236090c11f85f107920b441c785a72716155c2588a431a2e34742ab8549074a1df4aa186df063a314c81d8d130b622a4433c843c806f0e94ac0801d0efa246c121823f0be20f24168838f0b4e4e2c2ab84b10e86156c2a48ba706661e240e381f50bfa550c36f800517222d342678b97173225744b08327006e2e4c04b832903f22a245b1403781fa133c2dc8717267244ec50d803711f223ec83d91250a824cec89893bb0d9a1b4422285070d464512544c66b1f950f264ed877d12360f245264a2d8472) (ReplayFast.packedGroup 6 0x126412b80310152092c36482c3060a3e2402c81051f861fcc3f890890f9a1fa40c48fe5091e116c56683d101b628ac0bb803d1dd10626215971481d73b1c7f58e97025a02a47f580eb052e0372075cec7212a03761828f8880f7100c22d94d92ec5012603d89251d8e24340248303060a3e241858ff71eca3a5c0548129052e42541064049841a03ac71f84bb0092243474b89251d8e00741908b611fca123c22d840318da00141574049809201ee0758e3e80930a544928ec7121a3a5c0548053004e06ac7f8863700f63ea4178830506162d84579827b1f123fdc7f280090092093432683b91dd23f0c611834d1ff23edc31581630df64aa43e8868310be0cbc16f407b83563fc431b890d1d2e009c4928ec700a60a5405481291f8624ec774807b0a2206247fc85131fca42949ab834d08aa3edc0b18b61049e03720c4c35b0cc901ee00e81ab1fe218dc14a8fc312763ba4127890d1d2e009c4928ec700a602a45b08af318463f941a0834d1ff20ee47db81630f8e201c43c818900f6299a0d5c295124a3b1c14d8fc31f120c147d481ab0039037606e87eb0fce1f3424a85fa841b244c7f541ab96c2308c4bf8fe51ff23ba4289830102c63edc1a68276830753cc7c4417b885619fa0b0c161033505ce1a08a8114763ba2080c005177103e651a835913123fe2075c1591e4d025e07581730afa111c04b80f9110e1df41d2830b06125ce42ad85570122367429c40f981f200140b98d1f0202025c12b844701d60b6c18583092e72155c3a78d9d02f6366c39e86a71ff105ee2be81950b8617d2080c097020205cc07c800505f205ecc208a270c325c7c0d5417b81d603e40b9809702f6111c1b5857d2a6a111c1b586930efa2fe41d283052966224a0bdca2729d1025e223810101d605cc2be80f90efa176c0bd85c303060c0cb028b0708ba09441d289eb040a081c57f855b012d060e2e1820d032e060a0bdc447020203ac0b9857d01f200140bd830300e20acc10982151b363eb47fc82e71d350856223810102f60c0c15980f902e603ac2be8071042646141388183888e0acc15a857d03de07a42ad81828427094c3be85db2c461cf4320894316d209bc5898ce118c505ee07c8bc5020203e4002817b0357366c1098e9a82f7111c08080eb02e615f407c80050bb60dac0c29185159605ec1e1970708f211cc2e29471243e01cc0c186dd013a30c42dd855b0a9e1d0c0f78661056e2fbc0b894b103ea12a42b293a111de1c5c0668ac282f7111c075836b15960614080817301f215f43be83a50dbe61043c5838f071206dc1468089153207bcb418c81058d040607581730afa03e43be85db17fa24b4c1b838102f6111c1d285390be2011c080838f11e211745e2818515fd04065fe8173306e0e943be892d0a72011c00484470bb603e4075857d07021714504830b2e72334c2ad854f075a02440808681106104060bd80b3182a07242ed877d01f205cc075857d070260dc2e28a091836001422e90db178a1a4c1c28bf9020235e41b38a971b363fd20bdc5db01d605cc2be877d070203e40028447074a224c6cd96ec82e703e43e240fb81d600143fe8c6081f31eec07580050efa176c07c98370b9a03ec1218dc9180e300c5ff81c926ee5ce4b9f8c51061644e46528f2281f760dc60d8bfd13ae3aac70281092b1503e63dd80f92b86275a07cc7bb04860d2a075c0f90f7603ec10c823f01f2001407585c514b260dc73440eb81f603e4002877d0bb603ac2a18575139a347c0fb821902e6033411f82491cd2209c601901511ea245c02397371b5d05ce0028a411582476456140eb81f6086411f80f9000a03ac5208ac1158605cc9058a9281d703ec07c877d074a560407541738be612ec0028a4115822b0c35395d3239661041f18479154a39a4aaa8991144e60e2075c219047e033407580c7306e610473940eb819a086411f80052e4a3304734892d01d653b401d8ea51c2603f464640fb81f605cc07c800506f208fc1c985ef0bda05e40bd8005139a347c3fd8371193a067c555417b919e0e9c0c1855b06124bca0bcc8cf1d56080c1d3877d0bb61424a3589d10b56550c34d82a3151e311c229417381f603e4002877d0bb60c645268ae5185a29e4066821514ae39a42ba838081f71eec07cc2470632044c52480f9000a2cac2da882e81f3292406687c5048e00143be80f902f205cc0b8817d02f6366467685cb23f21cd407d41798ae636820b9d5c90f1e292207cc1ab03ee292406685b50ada03e4107910311d2208409793d681f32924066800506f21e840bd8173135a26bc07c4173949203343e2877d02fa05c41238005139a0f642e591f901f742b4295961715b2316c73740f98ada00148e6898f233205cc0bc80f901f60e7a67bc54f147d33d66e78de71b8a37cca888dd499cf04fc0a78cb08ed318cc3b48ac5071933860db890703dd29162038a4497b74a045ed4cdf867e184416f4c8b8af251442964c7f9c163bbc7788e011db131ce225920c8daf1b5cb3e4c719626241a4a8d4bd12a2389470d4951853a2542581cf1916063842499c19b1266068a627c6572c81202e01d80af101531260a784469867182c3018b1716a930c62a49388980317c42f44bf19af232825c8d561047d2ade8938ca0944f18e430c4a0d819a3a5a30cc6930d7d)))) (q (q (ReplayFast.packedGroup 6 0x3f3c314843082a338ec71b86e91c69040e2eb816502ce143c009823f29da0eac2be88e506361b9489187d481d7037c3dd816702d2554406c80dc81bf059c28786bb060603a407387c30bb61dc45aa8d6b01be03aa07cc87506be237c77c93b11e6503ae12180651e25037e18e8167003e43e41d48247115e06340c783170cca5f0a06ec3ab17c903660dc831328890296b74819c80a30c74052404989d21124abf9725062e271a01ac977143900be312829921a5000e73e82e71ef100060008049149100060008ff7005e00d40018e9700023fdc024812d02563fac7938e3f00a20bc415a82bd1f523fc418a8fc303c2499c51a920507fe109430f80131fca00cc06c8879092a0b2c1b695c481b328d47fc8a67079e3ba428880f9034101460008aef1fed00d600180011fee012422380351c7e0ad4577403580063a5c0008ff7025600be18b8ec680073f0c01a8e3f1e4e00047fb830b1f52000c7c4804900763d9402882970c9e0b0422383170d8a3b1c7fc802f04c1014601a8e3f009200ec7b280031f123fc40289837006a38fc0018f8900023fdc22a83171d8e2ddc097847b1fd50146732899e80770acc0a840359e4e058418e924d1f8500be7b281730689000e00083111fed00060178049088e00047f58003056e4072017c03b000600bc74b805105e200d47d4868b01560b341878853050a3e22028c02f1d2e00047f5803b00061b240248ec7015212640968c5d1f12014471f80532f120552028c253007e0a940d5402f85f6000a000c00300020bc4024802f088d00060018fa9000200be1598fc280033c9c345803b0006012422382fb1d2e02ac2f882cd10a621543e787ed00a238fc000802f08aa037c0028620805f3c9c02480511c7e1a2c001844705f63a5c05582cd10ae21a42f886cf09fe3fc424b86490daa1e843e1400180760124000802f006653c47748fe51f121094a8240518d16000c024844705f63a5c05582cd10aa1fb401d80511f120c3c763812b132e0362028c03b00060bec79880ab1d2d00ee06e8f27007601243ac8fc2807700ec7638003052a03740a18e9700a204b4ae940519e4e0a5402480dd088e00ec763800305e23ea414388550fee050c74b80a900a25e240818499043203aa028c03b1d8e000c14a804901ba3c9c01f8def1be2014402c809f03c63e2206ec003031203740aac2f11f510376001829500763b1c0aa81891c7e3a5c013812b00a6012405682872f12214c42a849709321f843f687f71fd639840818455043213f41ff807f037e03720c4c2950092111a0bfd3b504f500ee001803b02fe0a5402484471c7e0c3c7c48055006a3a5c1848fa90d1602ac1668183a136214a0bfc29502ab01240a8c44705f5050e62482fa8077000c14a8049007e58943c68fc28063504c36240039eca00c401d8003028638fc02d8c21052a37bc6f887211fe20a640a84143852e084a077c15517fa35ac1c39086806b193410940039f863d940018e3f00620c3c7c494fb108620dc024803b06120c0c0c18035109222e442387e31f521a2c3268fe5077221ec41b80550056092c02486811fe21894bc38b77080a25cc2db88b5010619c43a2817e806b11ec02380ee80073f0c01d80311eca01240a182bf133a3ba401a830f06123e247d480032c9a20d49578ff0807700c436481e71c7e3f0c15f97c31eca050c7748035009226746f78df103123f943178309060600ecad982c507fe42f47fc8a812766299a109c30f1f11079ebe28fc303ce3fac0188f65061e3e2410983091f51084e14b802b000601f441a81bf04be0d04b4d41e783ce01243408fc280fb53ec42387e300aa020c270807c83cf3fac3758ff08307267c1318ff10e4a3f92075d5d3048500c60188ec71eca37bc6f880eb1c7e084c1798fa9050e214c3e781e71fd6060c12481519f1205447e14183852a0aac0c14249a9e60a64b268ff083cf03ac71f803104260bcc3758ff105621b240248def1be20c6c7e1876703ce5c54bc88cc6842703ac71f81618092084a075c0311d8e3d940248161088e60dc14a8455049203ac5e68ff11fca41fc43c90a729e63e241548fc284933b1c36480491fd655040978499157a001452f416185e63ea4056828710a6215441c87f7133e3fc40b082631fca1c947f58215893214d20b0c2f31f520a1c4298839133e3fc401582971f1219540b082670c5a1b147fc41619f860a5485d40eb85823f0a018cec71eca3a5c18180eb006238fc029812b015201241828f89052e53cc42387e30fee36ac08181bf0432037611f8f26806300c4161964c80630c0c7b28ff100620a6406e403182c23f947f88e97060600c471f84052ec61f7485394f301b900c618183051eca3fc474b803100923e24a798843106e4abc109c99d1f8505867f880491f86058471f8425057e499c79341619eca012414e81610fba1f7c853883729e6267c7c481758552111a0b0c0491d2e04ac4978f65053a014c3128031015202046d583ff037e058477481751f120aa4223821282eb00c4054824b29e6540442181750f9505867b2829d1d2e36ac0df812b00a600c4024892f0c4a02a4125804b042a3e24a79950110860d040b087ca842b0c1418142138e9a149a106c3ff0a4103ae36480eb2f8506ae5158a7e81d703ac71f80491d8e3a5c7f5812d125e) (q (ReplayFast.packedGroup 6 0xc401c830301c603b40f187710f6e1b5c5aa83130b9a4d6450383f90412007c59641e38f8613a418983152a8103b635d80310606039c07683ab0ef20c5407380c30f7631646028a9d072a4d3c46440ed872a0c0c061800501da29345a78b5d23ae2a9c33387bb154103b6002839501da078c5319681063a29420f1c1fd000a06e418e8b6b2d022f4a0dcc4cf146d03b65278b9f099e03f44f896a4807300c403286bb060600e407681a52a5103b607681a58f760eaa076c7c30ee22d540d28c9c80732b2c1ca803100ca1aec18180e70186173401c81b90f86036459d81e301da019401c803101b20cdca2341e3838a15f49c1836e83731eec3b88b8316aa0696bb294468073177401880650d760c0c0738313044e00e43dd87710f6e2e0c5aa97650a4621b41af8d6b101100e635d8303072a00c403280e7018617343e1823901da06e401c40ed8c2e27e45498b8515fa07ec6798cef25c6247448f910f301a01cc87d853719c900e63e1823918fa5d94b3440318d760c0c076803900622a8c39a877701d2039c35d954307120b5c1c785a30b4e080c5c881a1034a4dbc478403180721aec18180e703ce03b455181e306a2019401888cf038a1f0a018caa301da1cd435d830301d2078c1988259167606949b785cd0eee14b401c94f72a5206842f7848b062a167c01897c283c700e455180ed0e661cd4032951d29ee1ddc35d830301ce17341b095510b46169c1018b912a5206842be836b03a60784245831526e2580c1868c930c3642f44ac81739c4627d461f403981da2a8c7898351007220ec3e1403981da2a8c78983512aa20e2439a83410d760c0c07484550f0a1eec660936f062a23c425d803917c201241ca830301ce030c1b581e280733ce477f81730071078e6608329000a0ed44ed8999177621c403c967282e720fc3eb80010fa63c32076c0f9041e05cc3bb8acb0d760c0c074801318c62a8c38185cd0a1e08148fa838f00ca039ca738d6b0b5611d48de81e303ca1474598873f087217fc55687b501d9078e10785cd00ca1aec1818173040a1ddc28780e729ce16ac23a91bd1ad60e3c56580e90026318c55187030e7e0c5431981e2841f1ddc0b98acb0d760c0c074801318c62a8c0738ac91e26079e5a9823e83c7290c66b41b9863a0dda0d0c5f12a5105ce551806529a60c740b0c36f2cd2327206fcee7014b1bb4000406580ca029455182030341029605286bb00ca0c0c06f816117060c7405280650d760c0c07480df03462b2c86a836f0b9a27140b0857914164a0439581730ee2349c1d4960303572c4c4ee4173814a1aec18180df00ca1f0c0b0d0d5047203e62608f12814b019406f86bb060603e456580a506ba4a740b98be0814b03a40d580a5154605820d5c6bb0f762cec2ee81710b9a15f411c889f28e2065c207888d19820124036880b00be12ec33f83952abe5f2c2d1929d120e1c2c3a181ab000a3c044cc41ab83562f04501842f18ea364c6d285630b1106aeb7081ab175e2d9c5ce8bb7175a2ea42b28588835701cc2dd89448207040c4e0417384722a32081c0350f7600144be896481f305c40b9870b0e6a29dc4bc40658d760c0c0738103048601945aa8aa30ee20372032c6bb0606037c5658b3b01ce040c12180e9014a06dc07c81a32ece15e4505872b0356176c3b88d2700ca580c63881f08357040c3e140f98d760c0c07480df014a1c2c5658b3b01ce040c121835d0e661cb41ab97a90a420c74a7b86bb0606037c5658b3b01ce040c121817101c6115433f87c30ee220ec69384a72b7a5ddcb01960b147e3c046b580f882e74b7c5aa410381be1aec18180e90b9a175c0818aa3014a15f40b9847b21821484a38835d06ae072c0eb95510b46324c0d582550d8a2e840dc41ab81c61b145c041738d76040c55181730be223c40d0d77d2aa105ce35d8919060603a406f810315460294660817329120d741ab955103422cec12a9661035622940dcc95112b106ae35d830301d2039c18e80a28343168c5518733198215f43dd85d7036e2234b2e81f10d2a3c040c4c217133105ce35d830301be03a40818aa3014a05cc0ee8f1282e71aec18180e901be040c55180a50eee1734565852d0a0e0c748d9836e82c305841b1410382061eec06e41038d760c0c073823f03b2040c12c85f702c330cc445410381be1aec18180e32eee0c74073823f020652242be81d703b21eec0b880c318220d8c396816102e619fc0c48d4b1331062635d830301d2038c4a8879504aa0c44a8b96030c3505ce2be87bb0bae17342798c9f0f2a11d42d5854d211a529c1d5913d01d50586385800500e61de42dd820f104222b428c851b0ac615941e18ca31781040e2be81d703b2072c35d87bb0bbe175c07180e70b9a14248d98c9d159627149408b3b158e1cc41489399282625444fb810282ab1b1ca3895a881d737fc6fc86e91bf9037e35d830301ce037c2ef87bb01d613a448c804902ca059cb6d852102aa269409291b482ab05a411f818d17e1040e02b899881d703ac0b3801f0a1e037c2eb8c350d761eec0b4955100260c0c07385cd063a2d1c081823906ea38c435d831d01be03ac2e6830301ce059c0b495510f76007c28785d7186a040c11c8013168e17c41ba81650d8215ec64988e520be05547e186e91f8905567e68f591efa) (ReplayFast.packedGroup 6 0x40543e18031075203b443241519a4e06aa076cc1b11ea349c28f9603290d037e0098c7b06060294a7b85cd02a2079407681530be208e42238a9d18362ff440d8327099e06845d68b270f3e45e4039817d0eea1dccad4867501bd07960a8801300622a742238303125a0794a76882d227217c440d8327025e027443341518606004c43f81510f7600140098c7b06060294a7b85cd088e24b4a76882d03ca15f41b591390be2206c0fa8795202a300c5a188f526b6219c023812f086e299452f8a5b0d0e298a0fac36b0b9a1e7c8168773295d079611f913882a3001418180a5002603b40a985f10472306c496881b02a25ae439a8b1522f24bc40578867139220b20a8c01306062ff42238c1b18f60294a7b85cd2b5205440d0879f205a553c1b341a18b9a1cb43ca90150342112c205415180260c0c5fe95a90f7631ec05285cd02a22a6c3cf870b000a274ca178b372d8e226c1ca87130c25054623a804726e20facab083670c060cfa081d13d075624f2052c0a5193a004c08194d702a2226c3cc8c7c82a30294a6b8370814b004c0f28065193a0544052899d0d0207d424387c30bbe2bc421c8873171907d603287c303ea07940098681133a02943cb87990d6a1abc0a88c9d00ca2b2c2e685df2d5a2bc40fe893f29621bac3138315062e24f4107921f07d607cc2d3838f0fb221cc2c68a4a841f5b6c2bd89950dc907f600981f503ca1a0449f81512962267402783d70dd6189c18b8987037229120fac1e500261a0449f81512962252c4ce80a50f2e1e6403286eb0c4e0c5418b893d03fa07d40b39029071e06e41cc41fd8b9a001c02591fb087216642d38449121e417c1af86572aaa077c0cf41f58336068c0ec84610f85079eaaa87c283cb02943cc8c9d224e4a040b481e3090e200a0f1c325002506e64c3812f1345029600980a510b61a0444d41a18bba405464840a580260544052881a83130c9c54e41518026040c2f88151227105be00088151c02207a0a8c013020600862f88020820701943e140eda272004a032c0652e2e03b2032c0650026115422380ed133a0b041549139126a121c4a940ed9e2601963dd8065119e03b4081815306062e0c3cc8371192d040e07680f98f76091a076c065119e1eec3b88acb17060ea407686af0d6a1e645898d790f720cdc18b902881db0194009823712460ea446787bb1706111c0da87710bb62b2c2e68455060631ec3cf800117fa24b46038c032eca2cd40e4835f2cd22684023881b0d020aa46b5885b102a0894700882d1f4617e47af40658f76019412140eb86262772032c01302a65c5c19240399346261c15784991d0239f40568c5c806321fc181401f82b224d2009c6bb06060194018803900261eec3b88b55003e54a40758b832eca1304b3440eb80c60efc042895e80c71dc45aa872d0e66129c3b7401f8d760c0c03280310072004c3dd877116aa03e439980ed0a1e007c03185db01c603ac1b094c1186a2c4c46c8b2c81db5674075c3511e22037610f8b8880c75114ace83511e222e8c0428b88802700e401886bb060603a4565801314020372009c06500c61aec18e8b550ee6166c2d0929d007200c418180e301ce173407582430342177c54d8013156e173435d830301ce038c03280310072018c94e8b550b42166c3b9831d01d6068454d836f0027090c11f857d06d20d9c0e981e1067e44f4009865d01da0c6c62797b3224619641f99079088a078c62f8c53000a475c5b940ed862e049cb6d8cae81d71aec94e87c3045e177c1ba836918fa3282031c31d02a20dd43e1803900ca1aec18180632ae65d4c11c8cc12b65018e3e18031020603b4018913d0f8615f4396873329ee1aec18180e70f2a1c2c01c80e901c6030c2e6852d00c607d42d185a70412004c32e80eb294e5b542ae8659165a1b6c487841d088a317c4ba81e32d6e2a740dc8c6e81d7580c18d861b13e653b2031c5cd0d760c0c07487950a5a054407683510e5a53dc01c803100ca038c0b780630622545cb018b2c80c70c0c07387c301d214b40b78b3b273244f4071818900c60c5c07581e101b903ae641912300d5018e2be831b1016018c0f585f101d50626181854f2daa52146b597c282a303b43e1873329ee1aec18180e70f2a00e4018806501c62b2c1b081510a92156c2a790c90312103c0f794c1193630d4a728ac50cae0c6a0c4cf1300620194076836102a21f0c39686bb0606039c2f88189047d078e632800516c907160008fc10dda57320c4d0c9067e313ca428013134a45a4618818882a30194076836115961f0c396873329ee1aec18180e7007200c407480e303c62ca450081c50bde17c419f9395196a07fc8148c35062e2b140a88c930d81078e03280ed06c21f0ca7b86bb060600c47898acb0e5a1ccc3ca80e901ce17342f7823f0a5a07bc19f939502da16142ae8c3507ea2b12076c03100ca1f0c2ef836f2eca59a465040498cd615ac3aa9756807303b41d480ed0f86012411c8be101da1aec18180e700ca00c401c87c3009208e42f885ef045653dc565836106d21e5418e8315061a2694ace93952c06004c59691692826324c0c4c9510311012603280390d760c0c073803101da1f0c06185cd0092330406c959d072a2f84ab9947100da12ec0f18a7313b5078e6898d1d1a2e1a1c69040ed8d76))) (q (ReplayFast.packedGroup 6 0x7240aa8a75201a133452a8b93047615d42e193410d8e2e3c25d934883c717c471d41db800a06145cc410f8392061400e810e839306143e2419da3b612da0c4c8af114506163dd8c610f7625e40aa9219137905e634f879e81f719a40aa409781f61eec04b800502f22e5207dc097000a03ec5cc417982f2025c0aa9219299505e626e8154812f025c54e8d011516318204bcd01119e04a404b40fb81f6340453480fb830a5fb407d81890ffa274c0aa856f074e56044678785063217bc2f683b702f221bc45d830b27161d0c3ad913b1691062646780979716025c16840fb919e0b4407d8b94830b03743c28a8b0f89057e092815e82eb0c74570415f92921eb4371890282ab27f4689410f8aea1b1c3de8fc713fe43e2084c66d09c22332081cbab010a28e2080c1531e4503c60ae893481d706cc0c681ee81cb35f426b84dd02010386002942e81bf1e6451340c584a6095c00940918c025e6a018d105215500863548b8e803f1a9c000401380621ad4052801300421e643cb801f01be120424380e501c2024406291790872026404386d90045031600980a500621ad43cc879701be024407580210902054c0788f2302062ccc0888bbe812353dc28780910189040e01a83bf0812137452540f189023c8c5df84af181903ae01080df0062121c23b84810f2e1e6405280130b9a535caaa81530be642c404881552c7e4a9206fc0df003e004c49f8021064203aca6b87c32e3a253c1fe815d177e52c2075c0210642337400940df8042004c19080df29ae337206fc0210642004c66e87c30042467c190801309ea52c400f893f014a325404c894f07ee10e41eb838b01be0c5449e8bbd0cd621d44dd84ca81bf13d4a5886eb0c4d02fe1208934803f00c4010801f064255ba00fc0310042007c19090c2803f008401880a50026183c06f867f017e007c00980a50062008430780df0cfe02fc328865301e213d4660815f01d61f0a078c013014a00c4010867f017e252c27a87970f3253dc07885a723f641845738cdc81e3252c85584370afe337205fc4f510a21ad4a7b80e501c2053c09f80bf1906031206fc321004102fe3cc80e515961e5c0488b33090e45e405f95a9010e4a9457a810f06e90246a7b8167012102fea7b8b23031a02465588366804300c435a80a50026005c3cc87c300420226223894b29ee336446783a9126a091c0da818506d6212cace8acb166a075c0ed8531051a32e2010c0170f8600c43cb87990d6a1abc05294f7002612040108243183637240848cc280431f0c1d49785088e53dc60d81510a1a32ac0c2824706be3c8a00bc031002600842e680310f2e02243dd8799014a004c0488017133a08b41b1884b03ea17cc11c80bf0339005e0488013002e111c018879701121eec3cc80a501be169c0ff91fb009603c40ce80bf08c103c61b5889e81bf004c00b94b101be0c545cb40df8f7600c4009801712961e5c2e691f50112037ca58893d0c2600142d840df84060e8c1c740918026005ca5887bb00621e5c04487990d5e02941b48681133a24fc3758627062a083c49e899b0c2600141cb8a9c802f1eec00985cd00621e5c04487990d6a1abc05294f708ee121c5fe81e701220da406f90db202a55840e4957308aa111c34082a9087203c44d28017072a089c081800513a627944f1983314de3c8a00bc31b044a005c081c43903123c8a078c4392ae60c5400b8a9d139a0e5c5c58a0518fd005e21c80050c26005c5c640df8aa2153c2d18103062e46d2048cc0302aa08e4865408981be00c43cb87990d6a1abc05294f70682004c0448487012203142a9850d088e0a54081804316f203c41478cf48207111c1b48acb0d020aa451f40918062022406f80910f2e1e6405294f7002617342d18c0306d20d9c3ae8383125a53b40ba831a81131eec01887970f321ad435780a529ee004c2e6894b088e040c92e81e30b4e08140fe857d030a0dac565836300460ccc14681b70112102c65c41fd8026252c5c8893483c7173405294f700621e5c009894b0f76040c22380df0d6a11bca97838f2aa20c3419987a703c61a041b59553301d07d62be85751d59037e3dd80310f2e004c06f831503ea169c1c7810283eb037c00980910f760c5449e8447129600c435786e50c1e182c3cb80a529ee17342d581f508f252c40819543040e102c4ef818883eb004c06f91fb03cb17c449a40df8f760244018879701be168c18a838f19a1037e00980a529ee00c43cb848709021eec35786e50c9e1e642e6901518060da40e48439088e0dac11f8f2303120cac4ed409181be00c405280130dc202440f2831720cd0796a7b879717fa1eec3cc86af0b9a151c2ac85570a9a0ec480a8c0306ce082419980f081234e6427484490f7600c43cb80a50026252c2238317062a12cc2a385592e4a040c5c89543012214e206fc4e900621e5c35a80a529ee004c2e697ab112e55fc3a085ef0ab215341fc84ab2cba047406f81a1a962189c076c6eb127d037ea7b8bfd18060824a8e80f080630294009830301be00c407687bb12324e6402381a103ca2de4bd541e5862a219489e87772a8614e20d0c4e9134a049460d831506f903b600980df00621f0c37188a11292155c9f440df8606029400985cd01be1f0c3b8879f0e661cb4076887f114103b6a7b8c7b0606) (q (ReplayFast.packedGroup 6 0xd265e5807d014a2b2c2848575264e5ab41ed8b1b0ea643b21a1c1e529610abe4d183510be2599a032ca49042e0cdc31d8bcb00ca261c4d18be72f3e0d4434887bb2ccd085e01c83370c760c24a9e847907a6055410b827f149106ae3dd81aa842f00e431d953d07a60c141908b61055d00e619b863b0072055442783e508f2120c239821706120c1413f8a4906420abe57082af105509fe270827f1c750abe5709715110909fe1a884e11d8509161908ae0842f0554a588013130e101c3618a23127d06967bc82e31cf900e619b863b07fe00e423c8423308230245bf979f2a7a5c1caff9357127e1e7458b86911296261c0038009004a01f42d581a51cee085c524844702560a544d18ef7061e08947a48127087e01542768847048a1f8c0df8082842f057477b41a5b08254f44c3893f07fe189414e81a51cbe085c094814b13461e64029860d06921f2210bd53d127e261c14e979f0d2261045f381b9061e39f421f8843106e1e64bc5860c83732924b3385f11211069649f898730820ffc66682e3034a1e647d641a585c60a74bc58835107a429c3f197631d6e052c7cd8447055210fc7bc407d9b7e37741718dd080730cdc31d834309060c9c01c821700fa2b840d283052a5a0abc85541a5842e0d2c00994fc80fb0c84241863b064e11cc85883371492111c47094e7069642ac12b8693068900e61a183d708e6120c19b863b034a00e4524844711c20a540dc831706120c3c11286272962261c11f8131037e39dc73e802b00f906e652488e1088e0c9c13f8619037252c213fc59d0b46004c12b80f516325ec45c84039834a16742d1863b0686120c193827f00721e640098257152203d4386830506420fdcadc94ab15c20d9c1b9888480730cdc31d83430906069413f9039025211cc22a83ff0d86186460f94b11346189c24c86eb14f624fcb2b8295055a2f14536835300720d5e38b807284ff0c240a3801320d61f120d2c63b0686120c19383d7066e09ec13f82b7159e06945e1835706261ee43de435785660c845248ebb06a2380c0968e3a86a304bc0958e928657008c6588b80834b0adc56782b30542094c3cc8cc906a2084c5868709131632041958023016e0804190859d0b46292448482e1034a090a195c011066a0cac08f8cb086a31abc1ab835106690d5e01180b704020c84524890904861eec1074351862e32c2193c5a10b360c9a1a5c217129642aa1a2c54d0a1a19d421e4343866e18ec5f3984118125e7ca9e95ff26ae1a4431394b1270a1e64375893f065e177c3dd90c30582449c1b48ca0866f18ec24386cb07da15dcc208c0916fe1e7458b94f718250cce21d8154865f313451e432b8f322c341b2833329810ca6635827e864f16a465343198b9a1a643cf43018be21f120b7c129306d010e3a38bcd15b611540b7830b000211fc238815717fa418c0128043060220ac6f68e3d1bd63e1c7f98f631dce2204a7d8629108620dc132834106863ed497b908682df216c0b7886685ef055c038803b05f6011418c8001179a24a417b80b1064e0c541808fc0864f2de403785f10312090a18cc3e309021224a5487972da50c063738e411f16549c7f342df8f860b5e3b8879e859f384c79284051e410b361ad866285970dd4a5742c7825e3aea162c63111210af62048aea8573054c0a78e1315c20ac400081571e461ba4794830b00de0072158ca311dee0a7414b8f252a363c0a157cdcf1b6e0a5c6ea42a59c0e3acc14b8eae85231e643e2428f9f7a3efc2008fc0851b1b1c4bd4285850a111c5b08e9502ae053c0a9843902aa0a3414784031e690a3e14284471d2a055c0a98f3a851b0a142238e95029e054c70b428585f63a5213bccc104e3055453686691e4907ce53687970b8e41ac204815504e2004c27b919703e6151c2a5846b231a47745538687048109c6536906b02aa19a420485d718125b44b41893f04ee5f94138427795d6295c55384d3078a2abc80384f1048109c607a8307017244f46fd426f9d4e04ac73542678a1227a2131c37504d20dc20bcc75f02f10236046815484c30bf4247425f87e60552128c57b02a9093e55f853d1b1109365f382cf17d9092635d87bc8483309c0028b56846f2f5c0028d96846715ec21a422d99e208b2117d5731b3e064c011422da74225141e28b2502fa2eaa115c23928e1087e77d829d18cd085e10494f72155084eaa990d88413142415c884e840f02640aa41fd8e021c1c1b241f590e6079e21c815483b702740aa41c9998205520c2c7bd198200d2087c4c71e45025e39a955480a311249c28154806b076c5c5818503b6347c04b81db00a200d40308d1c80ef323c94a406180e6544c582403580a201cc04b876502aa00d438b89cb122222ec9b4403582aa072402880730ac6025ca47823903b633bc01a8ae10cfe4af201ac035145901460ed81c900a2170c0da82392be2270487c405180a2076c234805103b634540e4823b00a2170c2ba81850d4a0004c208ab32c0a1af430a810e80a3025c0e481db26822a7403b876503f6055427096130b8615d41d480510be2384c03090970ab64c9411940778392076c9a08a9d02aa01dc58241db93a600140e4809703b61d940f3823912be29d40fa90f90e6e13341e441f5800a29d40aa96bb171d079e0028ad7012e076c3b289d3000a) (ReplayFast.packedGroup 6 0x9e05380d7006a04ac524802703ea05740bb8f0302563c3c792417783fe2922013c0a7025629240018027026f0adc09b8b7c804f000c15b8b7d0006029c0958a49015205fc06b817701ee0c6c1ca8af3056e2e1c330869f006a009c7f08ee50dee23b47df91c112725c54ad283b303163fba013c0f706360e5415b8b870cc21a7c01a80270de223b48e08fe71dd6100c1d981551f8a43ec49c8ffb0317144c4e64177800618f415b8844804f11540958a490152014c01386c9042a1264af487f30fe21f3c84487e901b6001450b8a130f9a05dc326828a82ef3e0c76b840302ee0f2a0bfc0a700a6000c31e869f01ae096c01a82c905f254f417585d310b2238c1838321297e2e1c570814703ea47ec33086791576191c5ad85c90dee1bc424c82150fe61f3c69e828b0f49051e25d84f518860552001c0d7014e00d40008003028e07d410c827b031605fa13dc0a701ae00d40a38001000607d410c8e910316085a10cc2191d223e0c7f1821702523c3a10cc17f0252057410c8f252a9a3c0a10cce952a4e39f20bfc30b02fe3a643738e9482ff0c24524817f0256549c759403b8076292210bca4902560c2476041ff806a07d40c5c15d059d05fe524812b06123b120a3c2b7088e00d40a38167856e19fc8ff84f90af643920a3c003056e0c1c31b8253020f24c43e1965702a1000e00080d7014e00d40018055020e00b40a382b7088e04a40b3892b08b2100c44187e500fe06fc50c4167856e059c2234147806a000408380d70006029ca938146820f3a441738fa281af0a84182844701ae041c0b3c15d00dd058e3358a6c828f3e9c1738e94820f0a8401a81f50c6e05fa082c4032892085206bc2a10c7a09ec003803501ae0a8431e827b000e041c223815d15c213d40828154820f302414941058cda127479240d7aa2a07d2053c035014e261c08380d71c4e384c0ae82a703e9035e08380a71c5a1e044c38e03028e38bc0b380d71c122e941ac8e3081af390c37d80351c7218ac31e83b90066058c1a381050a26115406b818b17ce203c720868b11a9059e05389870f0224e47184147820e029c4c38035028e0d5457981fe828f029c4c387811902382414081070c7a38b401a8e391c0636e46db810508aa116c5f38e3b029661045cd979f0f3a4284190831b16ea0e0c1a6831e820b00d471c8e43025202ac85788790fde384c0ae814703ea38ec70382b700b2041424c87f51c81041e0538987088e0acc71840a7814e041c08ac447058238c2083c3091c0e0c147138059061639043268e03015204a408a8e3b0932279c08240a7806a07d40b38321052a00d471c8e3d0c46380c1848e07015200cc52480d112120c1471380a7108621ec1e683ff006a07d471e8295060a389c05388470fee0c2470380590be2140424b81070432090a0ffc11503e9059e223811582ba384a053c3092522381a01dc30b0612242408a85f1021900d601d80a7088e00d40b381c586060acc53041678076029c2238a49006a0004185830902ce07140958e990dce3a5415b82c10b1d071601d80a7088e00d4000885d1d920adc3738ec482cf00ec0538447006a00047018e4105d2387415b86e71c79045608a86e91c81045609781311ca9043671d83511d8500ee01d80a7022a11ec023803520c62924433881b025e2de4416410b8bde4364086403b822a11ec24280a704a628cc32194f70076042c65685ef21b22824086cb170219042e01d811508f6011c24294f70c862b4c5e58a3300e2094c053810b18621f143e187950e5a349c5fe901513ba0c4c195403b9796213c01d9811021500ee053803b146600d40e2411f8f5e1ec208ac0a7306d04362f887bd21b22c42085c035017e1f1207cc0012f860c2c40d86ed10b5029e01c80a681db0c2c03e40bf809a190ca5d82de814f024401a800115de01f43748829011305742f4407d9d320ba47b3403986420ae201ac0a70c760224bcf821700720cdc01a83db02aa288c032ca6d0cd224fa01ac0350c760224bcf80390a1201943ce8337042e029c03e90a117ce189c5bf8c0917364ebc2bb879922f6059c08580ed017e2bdc08a80f181e252c205fd1b3017e080c07c94af05520b2a076c63b16e252c419090c301d903e610090cd0219029e01a809186422d82044c065006a085c01c863b07c230e40094065806a085c01c83370c76610460f86bf08f20f4c1f0808906420192044c9871c8209ec15b8b0880cb05545b080912962101c49f403580ca1ef419b8a4900ca610423c88e100720f4c31d86bf0d1e120c60f845d088e00d411f80890f720c4c13f40898ab622f45e5873b0b6635e464e4065842e00e428483370c761e7405385db0ee2019418b83130f721e643dd85490ab645ec025808915962f2c0d58cd92142047c0ff8b3481131eec52491b30112091c129834a80cb029c5248039066e242403291b301f1019603280a78f3a292410b8039066e18ec1a4890904fe2f9cbcf80a70d222f2c1578986814f2dfc31d91b30e6a091c11f96b90aea029a13fc47907a609fc0aa40a78a1230245cd979f23421d4c34880a7209a2c521a4c79d042e00e419b834923661cd43e196b9009606445658aa9047e39a42308bc68697238440b97d486930c4c284863b1796029403e893d18122e6cbcf90a10f320d2466c820315f1))))) (q (q (q (ReplayFast.packedGroup 6 0x119c7dc86f3088605543649387175902a606b85c70b96173452386a91a66172c2e685ad0ac204c43ce879b02e202a424d93570bd104c604293cd239a23a44608aeb0b16225488c4113813a000a010c79d0b9a0084c1b85c70b26044c4148303022b13fc184830b29a1044e0108105888e03be15a800281db171c2e685950b2613fc9a587c30dc653442a491de804300840a981571e45036e1598a3081af035c3ce815d1d3d035e3ce8e728043001405485cd0f3a008473940a982ba3a4a053c1331731020e8178154810313b40aa407f847a292203ecc551a2d01ee5898a5280df27743e140538afe0552021c3a5037500e62ba80388077136c2678d308073175c2e1821c806b194c32784b6805f044c5a6402d94da10242f3402b8cd229b2013c56b0aca2f62001c027000600d451981f502ae111c15082f6804f009c1888003004e0c2c015802d00de054c0018027061600b44338a49062e20b4097881b00de60dc0098300805b18c4076402b800600d4016402780560c14013402b800600d4015802d808607d2015c039088e0b047188039088e0ab41608295004e000c01a8309005a1d1c01d8f671fce3b248078f8b0056014c7948283005e54aa01dc44705823d5c22382c11e26111c14a82c1055a0c240168747000218a40158ebb005e33d4a808447058200bc0598c15055a375c22382c1306e306423f803b06c2327201dcbfd01664bdc66f402f816630541a091272cd21c0c6f08de317fa03bc1c2833c805b29241638fbe804f00bc0018035004e00b408a800302a6384a013c027000600d401d81f50072111c16082ad306e115404140398072000a01dc02f0e8e000a017c0270006000443e82e5005e01ec3738fa6805f000417286e91f49009e7b38027005e000c01d881b00f72f54160889a80ab004c3e2403b8dd20002017c02700021b9c42d4027806a3d7c70e8003004e00b63a381f4804f009c3a38f60804f00b47a88403004e3abc09f844705823d5a013c053015a04bc10a8a490fe6054c3f08081052a0ac2001c035014e000c58e8027005e00ec03d8f5f1d5e01f402a81f5296218c4076862708b6100c05480530256126410a87f30fe21fe484487e10fd2229c1e683cb00fe036c272862b0a15015603d800300fa00bc053803b1d5e04ac02a8a4880fb00bc053803b000601ec757812b1492009c03e869f05920bac42c88e30d260c841828ae11056051c5f6407d804e1a4c01780a70076000c03d8eaf015200d47af8b1d03ea3d845fc840308b60c2c7b38799042a3da43f9862b277101ee03e807b15c1020e7df8fbd1f8a1d847bd407b864201ec01d802f014e29240958eba80f701ec01d802f014e00d40418a49088e085c09580d105820aa47598e011d89020e122807d804e01ec349803b005e029c01a8003163a0a5414b825d088e0c14185888510560a947c18f8b17da02a422a807d020a3e1203ec4f52e2901ee01780270006029c03d829d052e0f0442881a480f700bc053803b0006268c0958a4905c600d47d1862f163a01eca58805582ba60e201dc02f014e00d40018309061e00ec0a58a49088e034403e82e3034a01547d1407d81a23d7c7a480559c020f0416083248077000c0138309005e029c01a81f5296218c40988a4906422df433c8013183900be01d8e55061e00ec72a83091d0200d474880031cee18bc12583b9014e2c7473e8055052e01f474a84050c960c5c74c94fb130a1a2c4218847109220dc43d88b50fc622e41328973010600bc3a2934680fb029c0018e771cfa0a5c02a803b1caa00d47488b1d062e3a643268289108e1f8c03e80d7088d01f6094814b0102100c749403b806a3a44053803b0252111c03e8155080a035c74a40ed97ce004c60f407d807604a422383ff00fa035e1608e8680fb00ec0948447014e3a5403e80d710f101f601380a7006a000c58e8e911cee00ec09484471d2a01f474d863906a203dc83f84552f3e2f9c34881b880fb0a54317807d04ca20d406bd0a7087e39f41548e8680fb0a5474382a91cfa4a44421884910f622e44b9871f005d00ee52481371492029c0018e77006a009c0fa832115c20a5c4288e7c804f000c013882900020c0c37480ec804f000c053802701120c0c524812b06122172013c0d7006a000c0008027014e2c7401d83ff02ee04a40a5885d00a639dc1818001060a0c2c73e807d052e2104a7d41779cee0c0c0008447052a0ab41858e7d00fa1c54a7d403b8076000c1818035026e29242808f47060e0c2c184819d0b2e24242ac8235048500ee06b803b09f22bea01dc003060600ec00040d7806a000cacc80a70002009c20280d7060504de0ae8e6881af0c1410c40279d220ba47af4003800600d40138e91026e035c0fa82b715e62e1c72f8e8712720d3474d8b7d02ce1f1474284550f0a236a09bc027088e0acc74340d78976096c001869f004e0bbc42c88e3014e035c73e8055006a3a4401681290296395409b8e95080a0a6c04087dd214e53cc3794027806a029c06b8003004e05dc15b844702fe059c148417f8006029c06b802702ee0adc5be8035014e035c001802702ee1ab457994f7056e111c31e807104a62bd40b38931097a041c3e183a506ea0c7a0bbc03503ea05dc22382b31ef63f0452480d11c023ef20bbc12902963b04762954d1d65) (q (ReplayFast.packedGroup 6 0x55c1908ae10062005c40d8c090262460c0aa866d034900fe0328321006203ec0bb8c090262460c032832115c203ec0bb803102620554336802d007e24fa098c11709de04c207dc02d01f600fe01f800281f701941908117061659c457d8ae102aa19b418280171fd2056c0ae8efa80cb00b422380170062019407d8095000503eec1b84470a0603ec07794b081f70c2c183830928b2090c7914065888e00b4005800d0012005c53680651e8603ce22380db8586000a032c66111a203ea016c031002e00b406d818b306e03cc018802d01b6062cc1b8155181206e4b4180648373036c018802d020a062e0aa801706422b84336818b1812460c0d28c3b127d06963a38fe88317005c0bb80c302ae206c33f828482ef005c079c92b02060c0a06dc02d0062005c06d811709de54e409880f31255036e0168031002e60dc06d94b109da3364088c15f0f85036e01880db16fe111c1f985d9004201c431e82b317ce5e7c8509779024a048c3cc832881b700c4c1b8447038a00b601885d9002e008412b830b060e0c24419802d0b3e169455d8c0b01b61e7c088882902ee13bc8198bf682ef005c0108c0b0f3e044441489550bd104461aa8bb281b700b40188307089e1144184830b058a036c25b800302b6111c4ce811112aa09c2088c00304ae051c78940e58056055206dc0312a7a18ec30e802d058a5944a6180210bb216942cf8c0b060e2aec5af830906160c1400b83fb094a0fcc29c815502d239747f4866d16d900b61848307060a0c2c12b85d9004212e42a683fb005a02a63cb808982ee16aa016c031005a2b6c184830b015202240188adb18025342054c103005900c62ec8021018a1124b6d80a909d213ac06d830b060a0c1c184960b0972155c2a683f90222418c41980e502fe3d1c01880be82ff031435a8b17163e05de58c82e081cb03145fb86b5162e039458f411189d2002434c8c4a81cb03145868a9129d5036e0548103002502a62248021005a004c054832116c21d8a054c449005a0414009402d86160c2425a4017802e055401684e1149100b6016801702aa134c26380e50122000c2518a6d02b20af2048ca0f1b0d00b6016809101b60c2c08880a917a25662088c4bb005a26c406d8319002e00840188641091e31cc4788bb511a60d5466740db812212ec016801702aa004c06d82b50222054c4a08017097600c414680be8223004c0aa802110e6232c018879e81b7004c5b08b0103e9024600b8afa805b005c57d86b500420c9c3cc802c8063213c39a8bca805b00b400180170976053c0ac86fd00622efc3dd90f103e500c62ec80310ba500b635a80170976169c016814f02b21bf48fd801300820c2c1f591670d8e2efa016c5a7002e055425d802d00260c2c1909167060a2b845df866d297a535c1ba402d805a169c35a801709760084048815301b650445698cc9185e04446739197177d02462d384bb012247ea016c5a70b3a168c01084bb202a02f48fd80910025005e016801706422b84536866b031605fc49881770005062e1908b6100061bf4580417f802e0c84570802d018a12ec010801306160c140bf8b0d13622ad418c814f217a27d4711417f805a004c185801706422b84536866b09760084304817f0ca2062c54485872e72000c0cec15920d61f0a0c5c017005a0c8400984bb15c229b4335817f07a6533c001417f860a0c2c109817782b23c92085c30b2a61005e01684bb018a005c00184470042025404e82b500260c2c1839063190a1eec0d586b517d1005e01680c5088e12ec01096db06be175c2bd8cc102ee0c2c00b807102660ad415b8643087a042c107912314121a344594177805a031422380ef005a5b6c1af8cc10bae111c0098305060e0c240bb86af0f2e03d416d8003028f025404e8c3d047d03d635a86af00422d7c23580f5017a153c0a38a3e82ef00b400984bb004205dc5af85d10916011c8314177805a004c18396db06be111c25d8021205a0b6c16e817707ae418c5e888b32b3219cc3b44177891e122c5fe8abb0e06102a0a5c5430a9a32ea0a3c6750ce6143458f413f81da28ba09bd79f17da4422098c3f320ca2f9c60b86e30c7608cc3e140ed86120c2c832402d897600840168a49306e111c07681310af617cc26d803b12d2044c11f812520620c543708aef06fa47fc2f24131805a0452076c02d022a00b42238a49097600842bd85f300760fccb508be7049a40c42508ade805b00b401080ed20d500b601680ed82b2000a016c32f097603b497090650b4e0c54118802c81db045c19740218b2617342e3802101da0cbcac780e481db172c2e680ed26ae008425d85c7149204c40aa8133888e0ad415b84388263137c26a8a3881db1e7401085c70b9a03b408aca49049e136c0028a5d147103b601085c70b9a164c25d832f01ca4e14970813f15dd03960aa80e509a628e2010c5c70b9a164c01080c301da1e74098830301120452098c0ed0207000c0ad8cd481db1e7401080c3125620a40018b7b01af0c2cbe140218b9a0084c1b80a9829e000a010c5c70b96173405484470042090c737879d17ee4d5c15a82b701d9008601085cd0b8e040c05485970b26035c27f812529a20c540c440d7815229243ce89ec815300842e385cb0b9a16b42c980a9175e2eac5d893cd0d522304462889511ce) (ReplayFast.packedGroup 6 0xfaa10ac3ff07cd084e1ff867e82ab10f40aa420f886a05520ffc43702a907d61ed815483e7139c0aa41dd884605520eac42502a907361e98154838b0f5c0aa41c189ea05520ddc42702a906e620c81548357105c0aa41a5882a055204ac09502a9068e3398154833b0f540aa418b87ba05520c4c41f02a905fe219815482ef10ac0aa4167884205520abc42902a9022e04581548127024c0aa414b8aee05520a3c3f702a904fe1fa8154826f27545824133964e001456e413193b2348208aca15000a25b2089c9c3000a2582085c9fb176d041e3088a86820b0fe4b9d410185a20e4207dca6d0bbe039407d98030efa0e9436f85d52b021c7400b8b3881f7600c2ef88d7118222542da80050efa0e946659441160a15e438e8017174e0b445ac816d2ff64a74ac58aa320861a7cb9f8d15065e0f0c8ce8d1681eb29b4068835681e729b40028bfb014e0ebc5724077800a1e246ae818702fa01da078c0051a6647946b040ed82aa13e452440e5800a318401740d18b8600140e08719199502fe3858717014e02e600b85cd0d760b5a054c4f302a90276bd994ae803b0074524409b861620ca04cc55b0ab2042a022c099002e01141314099802e0bc417d82fd008a4d5c8498577009a190ca5d820904a600e403888dd04fa4a743cf94f7135216943b88b1707ea026439386510f860a34571801d047d026657090d90f8617c44e7830f0182545a043c5db0ea21572032d4f72a1d01169ab91b3009a190ca5d8071116d00e602080450072190c9ab9093297646cc04e88b680730114020806520ae18fc95a94bb11e6109421487950f3246cc565808b0072021cad885090aaa322c0d989930605021e04c8acb0a12022ca738243043a00b4181813f0b5500e68d98099002e51c401c8c9d03c20c0cb34807b85a25d92032c04500ca46cc8f6807b0b2216843cf407b808a01940438041236623cc30185ff07ce53dc529807b01231eec3a9408783aa07341b4407b808a010403291b307ce027404c84290116495ca628ae129ee045432e807b03c23c1203dc2ed06d1019602280171596019435886b723da610c28491c5084a075c0e686c729ee01ec3e14065808a53140488065010e0264a1e80d70605021e02292db0b96559c04391c481230114020842524ae0fa42e595670c0640b464c8c9c80cb010400c804500ca068c0ee85cb010f127c5ed40658082006402291c511e6180c64e833b1db901160228017003901160388ae1008a0194a6291b900be0ddc4314071802e0c72022c065008201144798071010d022643582991f261b9c7ca40878e660d8c7568368808b011403291f90e6a1ddc3b98071295d01160228071857e0dd2022d1ed308601c42128041002e1adca5d8065298a538c5368acb215a011404d808715c22c5433595391f960cbc3dd819c808b1e5c4d48089067e3efc08a80450d8d0226a7b85770a12005c382831d196901c6c218041002e1adca5d91ed00ca1e641b8857728c64a0464e4065802e0bf4849841926ae010432194bb29ba531415a88dd04fa1e7c16685a50ee22b84536819d14925894259866b00763f2a022c00f047d00fe20084051c7500b61118090804309bc70a4017802e00fc044802d0042004c56d881a8043005c03281031fd20084072402d811200fc0bb4021811200fc022844700420adc0099837060500860228089007e00b40548071004213fc2f8983a80430114223803f011201c418182b3056a02a401084f3017215fc9df8b690f3e02fc46340b9848e60ea038c0a9008a111c044803f00422b6c2388bcd08aa004c27987a900e20ad41508929016202e4a738b3e81730cb455c40a9808a111c044803f002e0084495881b0266179460d983711ea01c415a82a10c8653dc23a901501622c7c3ba87710426083c3e14089807e0224054801281130224054c6fd00050246112822711ed022601f802d002e022404880a90e8e0402054c017005a00fc04480f1012360dc27f94b08113302401f8017011260dc1a1408994da0c8457090c3011219ac27c8fe881132b840aa91830cda069449f403f81da02a4022802d01e613f42bd803f2a7a18ec517874704ae0c1c3dd85d700ca111c5248309060a0c2c01087970be202e4044949714b2034429980910bd62baa044d62b000602546dd808881e702a40768a6d00ca13cc0aa8669002e311413b40a981da29b40328045007e0c2c054953d0bae111c3498309060e0c1412b8017004209dc7f4866902aa15ec19a879701ea0b6c0a38439068a084c23983d702fd02a612b830701da175c5368065008a111c01f869306120c14185802d002e008435a863b145e3fa43348155026e15ecb15814b012a02a2076c045007e0c241838017004203b41218f23008a0c1c01f86930616095c01684ff0d6a06ac3e140ed8bba26d40c48cdb01c3154493140b381c233c2032c0f3008b000c00b804502b23c8a022c15b000500fe01f8105007e0c1c185832115c22d8402280652f86095c31b810680cb005c536866b1fd22dec0b34045820600fe183830504ae005c0108031105200fc190815b02ba2b844158279020e1f0c31982d6807f005c0188829005a111c600850102262fa2018c0b31686000a016c03f00ca0c84570802d002e053c0ab804500620c140768afb187d00c6016804500ca))) (q (ReplayFast.packedGroup 6 0x1c02485750b8645ecaaa8199009215d42e1877b10c20c7457082a70cda01e417b4061801e001c03080dd014203fc053807701e103fe00780a1000e003c0a28049000a1eec0158a6d045a01ca050c4e1009215d42e180a10e6a5ae4aaa81990ef621840158f44814307ec05383a10eca04c43c88915104a509416c4061863a1384007800700922b8415380791c760abc2f88f1a8023000c066878700da0282007c1190226029c07f80490b8a175c03080730a1215d4623811b0e165ab40b8819102fa080c1d1800f2b020a8c597875f0b4a004416d85590ab6269c59d8ae282fb0124b5681710aea29b406e8cbf0302208208dc04900c201cc2ba8113014e29b408c856f0cd2138408d80dd252a160c27d411b809215d46238a6d014e1704002800f0ebe1df40d34061800e044c0538a6d0a221c5c08d806101ba05f4353827b000101860538511000a01820d3ccf10abd05f61d1958104064bac48d82d1174e1dfc58783312c1a2b445f9411b81fe01242f8811909c23fba08cc113014e012408d814914da01cc38b811882930734aaa411b8092044c053870b0236052406e84fb02e201cc0a9c1cd2a6d052608d8049022601cc0e687bd2a6e5df4755411b8e16046453640c9800e032208cc113014e001c00287bd160a544c6208c0f01b9044e11e804914da001c089811900e602a400280dd160a07ec2dd800500921eec10e857302fa046c22482ab0e16159c45491411a4225c403e411b809217142458571092104660e680968227001402487bb14da33c40038411160903fe0248007000a03fc3dd8a6d160a01242e282eb000a039469084e9131a345a07fc1850091001e0248239000e17142be8a8d0b4e03fc5a5895d02260b7c0748493043a0612089c04904722a3407f85a721f228041838185049246cc00982fb150903fe11c80c50309001e00289c1036a012411c81190afa03fc06c8007012608ba06cc0d9036a0464500802315520c34045814700d50426045802281ff01242be823916962b840028a6d0ade2a342cb85a704560abc092815f2ea633c418a84b907de439c08440fb85a20372072c5f31e461384128404980921f1206ac50f0b3e168c6158022811f01e47094049800a012468d4085836a4b5a024c7c30ee2005c0248265074a1b7c1688259049e169c0e191f1049a4a74590869d1659012607d90191182443c06e9035000a332c07287c314da03ec80c88bf20f606a446188bb00920b6403180bf072a4c649d44049802e0c740a987c314da03ec80c88c1209e046c26b88bf20f6044c00289bf059206a404287791186222444e85db0b762b84335832704e627741ca93a9144a453c0d3853f036206bc07b84d10092014c387808f1a2e097c0a4408f89ae03ec2b092610d9a03fc368808f255203548e642738ee2005c3a187510e9e0124126870b055652bc1398b1305aa1a72193c66b09ae406446288e722b50b2653680fb2032230c45d88bf113a41ec0a9800506d62b842f196c901ca1d0c29f853b017e4ea468a839518ee2772155c5930b4a1e7a0e1c0fb20322304827812081f703ec0a9c153026d06b60db82c881f706b400280fb0af23462098c00515d903ee042800514da15ac09880a701f603748208073038612fc29482d881f7001407d4131800a04c406e80fb81f63462098ca6d02620fc40fd801709b20072098d5f901ca03ec06e85cd11ae230488788c30b6a453409880b922ca1c2c0b885250786581c0e641c381f603742e7856b14d9054e14881ad02a62b8400e85b50e3629b20a9c31d035a000c036815301ba03ecafc81c301c9054e40c88c1221e16d4add829a82870764123411f8e2e4aca05ac2bf06d102c609f81548063005c3de8291000617c40a9816f052217bc2e285db006225740a18b4305860aac5f180b50162047c2d5854d18f6121c10784e11bd10c8e3ed90ed024d0c8623c877a863f152c2ac820e8633051c483815483db06340d981ec860319bc53642f99e220e2406e42f783c6385a177c66d0212086498186f485db083c01c815485d7094405485f28253112409442e984660002173c13f0ab90b96a288199212e51ec0fa804e85c722ec8c891fc85c3017c05142df8082012cab941e380f213840f142dd83b6000a16bc9070aba028c0dc407f80fe0a94a1f42cf802e039c12e42cb8c7e085a164c1470ab90b1e00b801c858b097c25b42bd8296073429242b9818a018a158c1552b6a07fa094c25f0965028e09480a2855f04a43c942ad8252249a10cc1290431027e094809e855304a427f41278252049a153c129239d091e0948246847f04a411f41c183822922103c2071491039e0738a48854b13dc524415d82ba29220a9c153149105660ac8a4882b7056c524414f829e292208bc117149108ee11d8a4885430c8c524429b86422922133c5d704cd087e036821e8523005c3e24063802e018a145c2e70d110a2600b84a6818f005c06342838e021e0a140c615186909feac0878a84f7005c5e24279802e30ca13bc605251d09c600b861884df005c6344265802e20ea131c0171791097610e923e849f005c5ac424d802e2c2a122c0170d7d050e15a81428487005c551423d802e2d4a119c0173081089e00b8b54844b005c5834223802e117210ec0170d75028e1ff80a284330ffc280421787fe) (q (ReplayFast.packedGroup 6 0x3c2ba85110b8a1154334856f01061874b02971f101a0f7c32080010e163f8c7b186a10abe0ee412583d10e921d149f14083800e018406e8049001e029c2ba85090b8a175c04194b92826182c9cb898302e20594a3080d109f5020e024800f0cd2001c041809381fe01fa041c3711f8101de02480070ed9003e0308049001e170c2ba80070bae001405383a107e21a945368ccb2bb2000448a87232c2a20943a54069a8f65144181400f801e01a40028a6d00e648e445689112bb23452034c0a700c3012400385df0f76015a007c005000e332a005c061002e029c2e0800700921a9c00082230016003c03f80f303ee01a448a8825042205c43fd898300e501a6024800b00fe005c00380a70d4e000411194690bbe015c1bd85c50b8200149ae878701ba366c2ba8011874a1782005c017014e1a9c536800300da03340058049019a005c00380a70d4e0004111946914da171400282eb029233ac0188e9a8017138433481392dc61bda003c0770016005c0668003014e01b400386a709c20004008924f0e16257437e81710169001e00580610016000c03b800700921714175823f03b6257201ac093021100be2ac81d102a9006e32e806901160552005c01b005e00d404180c7019e002c1b58ae114da05141e1804900e619ac3dd8a6d0aca141403b803b0092171c003800519e24acc3ad926b0e1623e434f879f205a1d7c3bc913d1a2e23fc10d8d8e8017031c017801b010601240678039001603d482b85f103d1031e04180c7000a044c59240f58092171c9ab836906c62d14aff8603205a222a005c02f0106033c01c80490b8e006c01a83c3021e094400581712bfe415c07a40cf94da020c01a802f0786006c03b8007000a0fc406781171852309c49b856509864e8a07aca6d028a01dc0038049000a1eec81680730ef200ec2b28e3b244623bc45480cf0256361c4f78d8e80174d5c03b80070092175c54a836906c218fc4799533001601042e387990be60c0c11f8a2f12ce4bdcace4083863a2b8403b8007021e01242e282eb047e00bc1e1801b01060bcc56a8013014e1704536807301ea19ac95940bf897a0552041c31d15c2043c02480a9005e0f0c00d8a6d00e619ac2dd92b30e1602fc3de82490556097201ac049021e04c4017801b26ae043c12f80490102094418e803501060554023818b0096046442282c48233012403b80070bae0c5c18484b10606164c2cf85f3047e19e45b192a4806b4d5c8f6803528fe308201ac25f0092020412884b3058a164c228830b0be60534181402f8092043c12880c7000a00bc08c808104be07fc10782c30262061c5088093026a12cc01a859328e2075c09941358586175c18b8b3d0962143c0d9818d0b26504ca38813383c22412098c25f010204a418b874082372004473813508ae1bda08cc07d009200bc08c83f10b8a043c05482eb00ee133c0ba80a7009201dc003823f01ea29b400d82950cd63fbc8a48c44823300bc0878077000e0124002831d0f762b8408c8d87184a00ec6c797730da63cbc5364119815209bc078c2f305f6004a017c02f02260124087825100ee03c408b808104be07fc10784db00da0744a4f880511da012403b866103b6136c12f808108aa175c37b86f50d3e1b2416284b128fe0c242cf84bd0605045e03b97e100f903c603b97e10092043c078807c8227043c0638077000e0124002823f15ca5f8407881328037043c0638077000e012400285c302263314aaa823f15ca1cd436381c9003602040c38bf5164d044e08780c700ee001c0248005039a044c11f8ae5030e1b1c1bf80810265044e08781cd078601dc00291b314da029c18e8ae10cd6345406784db0d4a571c232410f80ee0124536831d15c219bc10980ff89c23d0a064c2131e49031e03b8005018e03242628d1900ee01242e180c70192033c53685370ffe2a0a064c0c7019201dcbf7802e8193012403b8007037e08fc06380f1000a032461340f18102136c79140c98092094403b80c7019e001c0df823f03ee0324040807c819329b402486c70be601cc2e38ca9014d031e03b8007037e08fc06480c70091032603b81bf000e08fc2708f23005e1324024807d09d20b62063c1c905b102861d280dc812f1df43de4077812e056403b408384a2097c158402f800e00ba03bc04900ee0a9404140978006007203bc0770107018400e4077858e01242e285f30a8e01dc363807305d629b403f80a7021e1c5c0038005184e618c5934077822e419a003c007003a003e00b800f00c3012406382e8801f012411d8184800f01240078007018e08cc0b78a0c800f003c16c80830f7a01dc0248005000e05c4b5c8d18800f001c26d804900c20f0c04b807700e5018606785bf0092001411e80dd03f647dc4118899207e118c0308d16810701dc024800704a2003c03985c305ca020c05087bb014d028606784db0f0a1a9405091e501b9028602485c30a12175c10184ad074e274439185f129ea3a7a041c00f05b101de00782d90192033c26d85bb0a0a01240038251001e001403b80dd03f64794c0686a3014e2074411870b0b8e226447380831a2e0494040825f05da12dc25986610d921bbc155408388864db40bc846680ef08f4b2f80a680c311040928082800f01840078007000a01cc16c84c516090186030870b001e) (ReplayFast.packedGroup 6 0x7b407a403784d2025c00e80f1110e0bec17880370b26165c2e2945f12360c4cbf480c101e900de13480f1110e53dc04b820924ba03d4129804d0c8600dc05f8035042e46cc3de40bf84d203c444394f7012e082492e80f5003a246cbf48253009a008c0db86430056034410b8147015202fa07ac643009a00ac1298023036e03d401a821701a632ca07ac1eb2caa07c2078c097003a09a40788ae1123608fc70980f380ea04da078c01d012e09a415381d502ee0bec17e82f111660e3c18a97c281af08fc0e440d39cf259548be40d1809a190c01581b72426065c1ad81ee819f2c4c3de40cd85fa22ca065c4e3099e260204bc777012d009e02f809e800b001401340c7800a0a2a05cc0050a2d02d6002810a814b00143094093800a21da041c005179d01ee002896e80ef00145c54073800a2f7a038c63b048901a6184831703420c72030c7c5000e0aa2024c2510aea085a007c00515c2001c05386170092123c852939714da53dc38c866b0f8a1714248859f001e084c0dd9413038a07340e497a71ee9003e0078fd506ee0764a384049800e012402bc01f014d012600286170bfe03a413e860b000e1ef49cb86df06de3262008d7e91e45001e003821d002e0c74021826f04ba0aac008821d000e010c00b831d04de429406b80128087005c07840118cca084c0e6400b848e3c8a003c00b002e0bc4002800700e22b84008870b001612ec00b8acb08aa0b1c536866b0f2a5b24480906d1002239cb1786f70d92010c024830706120b4416a80dd00ae08643e1836f0f721d4458990bd0c3a18fc65b8ebf0df23f2202bc00509765b2448088e72c5e1eec0548677077a475c11b40498016005c1794043897613a40f98079008615bc06180cb05dd001e038800702c1010e2e6821d043208349e5402b80a615e410b4011804a0014038800b002e0a9405482130c2e2b8401580791c7a3f047fa82f1308a41d2005c5cd043a005c00980110016010c15587a9009209b410b82fb04c501262e6821d0026010c15587a9002e09f485282fb1451010e00880130b9a087400b80712ca659ac47e90a5092611240218ae10cda17c4929821306ee3f02005c0130a12002c2a285490a9615d42bc80490836015c15d82471e25012600580610e56004400980490f46019657083011f8101262bc85750026015c123804880c3002c2ba80248017004c00b800b0e52410a005c013043a1734034800a80af005c1504011800e02a40e0801102960734821872b002619042e682bd043a01a428487c329ee015c0a581cd20861e5400985cd057a594c284821d002e2b2c0ed818f00c21cc4083844b0f66124c0d68b3a80c304fc0d1833280af53dc5658247033644cc17c816505021a5c173861a80930acc789401181520044012c0b90f85004600280130976005c3c284550e160044012804d04d62b843328a6d2d9219ac480828511ce58bc37b86850516117c7d740118026002e00b831d2c1d001e0058011002e001c0a5907700ad001e02480070021015e03d80a480930044030804900ad018600885cd08da258c83b405780221e54032907680170044005804982da534a005c01100161ddcbb2400bae56002c64d8219058d010e10c801c80232b2c008400b9596002c008c27904860ce2007d0751fe9002e3dd85d70b9a08740058509001e2714843953702da11b414082832a1d003e0058509001e5df4a9b400f802e175c2e6846d25ee1ca4052400ba0ee001e052801700f5001602485df000e015c00580dd0022012400785c5000e00143dd8a6d1b361cf403980a70aca4a5428285bb1bee242c48a839d1162110428a83c3008617c465e91128087012400880070f761cf40028d9b1e55002e0088049001e0184053800704861ddc10e804300160b4408080a50b4e0eec5424061b09e010c005883a808701843de800b05a2003c00880070085018602487bb014e0044039800714da01841bd800b074a0b441c782052b1622acb9c86c92e7e001c024800f002201cc00287fd00fe2fec674912511520482030c0110092001c002819f00ee1eec39e8073014e4e746654043848641dc052401194da0184024800b000e01dc04180112d5a260c381883a8023012400780430cd215d4008880d0126003c00883df009215d42e29605123217fc021808300ee0184284800b000e175c768894716de0e9c3da80cc802301240078083000e01dc1bd85750b8a02d40638011016a031c041807700c201242ba800f0b8a002c0038acb2c4e4e5c877909f16263aac06784e908925c94246823f01cd033e0038ed1008601242ba85090bae251c066c1bd0ab9031e024800f008619a404940b580861424024800f0b8a175c003807706f6020c92e80610aea2b2c10994b928264e5c0b294610396073c53e40438a12012400785c50bae001c03b837b010649740308575159605240a99627272e02d484f8b131d56010c0fc80c7035a0652063c00f00921714175800b047e0a82021c08300ee001c024800f0292018405a8acb2c4e2c4c9cb8153039a02a42e285090bae0dec92e85750016079c18c803d008502d6024800f02a6073405485c505d6020c003807706f615d40059605101a123c0f380e703ae034c1d3823e810701240078061014e0374041814912d6054a041c061014e03743b285c10092)))) (q (q (ReplayFast.packedGroup 6 0xc0a022c31d003a00340158ae1008230fc27084db09c6071401d825f02aa094451c4037843a00e2012c04701ce0124191400d801a05d2011cb19049d003601580230be2003401281dd03aa0a541ba8b0280433c9401b8000801b008c18e8ae1004a02a40ee81a503aa059c015805500ca011403587bb00ce07ac92996b9004218fc3cc872d2c3e23cc181800d05aa026430d402180460154015802502ce07540ee80a9063a2b84032804500d61eec53681a50cd6019c0f580b324a65ae4ab985c701da12ec5658367011e01341828303061a0c3c34f802124d601dc1cd856514ad0136015802503aa077418e80550099023e0d9804707da14b481687be80cf01142eb81df20ae0dbca7496651689011657085d712a2141c0f4928f00ce17fc022406b8046029c012831d15c202a425d83c300d61c2c53696c911f622548988d0705b101ae02a802503aa01ac0119573063a2b841e196ad14da01ee053866b13c2025a035c023014e00940ee80a9063a2b8402a80650bae06941e1804b20ae077c3a18a6d0cd6286c85d8c9d29d2025c03d802901b2295a032ca6d0cd637aa02ac5f10045011602581cb20ae2d141108ae91939008e0ba8023004a07740ea802b00aa0074bf48044804700ac00e806b00460c2c0328111055101ae18481250552019623c847b0605008e95b802503aa015400e81a5063640a412b82d302220aa40e28023165201aa02ac01d004a06940158255061e0c44182830d00ca023c12388af0b4e12e402a82a8811f06941188a010b4e071425c82a880cb00ac01281d503ba0074186831100ca5fa4047809b012203cc70b409bafd203cc7064091853a384a047d37700dd0196025801d004a07740d281d502ce00ac03282472fd2050c0e585dd12a20954188830f060a0c3441980e1046a0aa42ae85a908f206740099603019d0196012802b03aa0774025804506220c1418682f902d201940cd834f1605019613b806e809b2b84022cefb043e383a012c02502ba0094022802b2fd202440478065042a085c23d8607009a0c0a047c08f004a0114bf482470056011c025809b08f211b418182d1060e0c24185831d04324d64570815f020a4d6c336807913562d44724409b808a0ab2048c04501220f841564091808a0ab40328025008a5fa4015847b0606095c026c3090099023e0128045048e00ac02081d703c20194036863f30960c0c184804100560114012824703ae0784036863f00ca612c1818acb2fd20136026821880db449c1b48c9c809b0c1c04d402594da19a40368025254e3c92012c06d008a25e45368669097600942b783c30e1601349bd80a7118651d2036c041003a0c740478ae080cb18ec190404d8c7e0b2c3bd8735000d011618e85f115c219b4064402b80561ca201bc6e71e5100ae01b802b008a1f1201bc02b26ae00dc0cb82692d5a2b84536870b2d7a01da01bc02b26ae0114134825b003a2b840268247047e00dc0538a6d0f7a19ac0588eab030e29ac06e404d84d200ac0228a6d0f8a2b849ab85c3051a0b343939648806f0d542c0402b805600dc1348374806f01b401b80dd04d20f0c03281cd015201340488ae114da19ac05f80a7012e5a045388a56817f29b4335821d0f760b3c05a82ab0e161d5c47c9141200a55b460240b180ea19ac2b980b10a7e02fa058c0750cd61cbc92d409794da029c68c80b9038d0136015806d00ca0724026826915c204dc03a95cd1c620bec0a08e87025a3aea032c269042609a40324091854a08ec146408786ea3f02036c01d05e200ac17d806d048e021c189826906ea287a043c2f9069a3c4a036c26900560a9ca7b820902ae013404f8907039a10b4036825b0e862b840668a6c80570bec02680b10122081c0e6808700da190c015826929ee082412d8097036a0b5c3a18ae114da0014066c66b017f0a7c426875a812f02fc0588091040e075404397e9012e0bf4465879f0f89025e058809104d202fc0ea8a35020e025a060c40d0a5e104a048c643009a085c8d987c5010f02c4321804d005609a403f8ae1010e085c05184e10cda034c0db8213188a32ca043c26915c201fc05880bf0c860134015803729ee082412981cd03aa07240dc8177045600bc0f0881303ae021c04881fd111e0342043c0dd010e195c05283ab049202d453687412006475c2a04091a9ee094c04883650e0a223c30d844b0b56124407194c081231bfc1aa809127a102c605f8643009a00ac01b8269019a01fc078810101fe02a40588155028e155c075826904a60304447861b08962f72075c25301d62cec011810785fa423a07fcae10c86013401580fe8203084c026810129ee082412981cd039202a425e8931036e14b40d981d3067e008c9e8844d04b90406a7b8209032e04044bd40f185f603c2080c1cb097903c613480cd15c201fc321804d005603c407fc21700f2034c71840f181520bf446540cd819a169407881cd0c860134015826904a600941ad96530e0203ac0f481ef036e06d459d97e90382232c12e960c804b00943e240cd85f603c405f8643009a00ac134820901fe03340db81ef2ca603d207fce7901eb089c3e240cda9ee094c0758023089a16ac05b8201019a5fa448440cd83820332078c643009a338c10b40d185f6232a060ce79102102fe2e685c50f89025e321804d0056) (q (ReplayFast.packedGroup 6 0x5600a80cf120d015e05480192c9a17c495e8ae080330c74004c10300321204004802712ba005c02b87c100b20b7410c815f2fd224d202cc2471269015e00c84810012079200cc009060600c489c400980ae005c3de801708f2002406e869f061612ec3e2973901521d0c53686692f99002606f8223004e25741bc800308d60afc004801900da52bc4994057802e015a013c01d004e056c001404b84e252c2023c48f08fa07fa01dc02b04c1009e01d807f14da009c14d8ae10cd6021a01dc291003900e62c8859f0919009e013801c805b4e440364027804e18c414d96570489009e00e829b004e053c0014027891e05ec00140258ca219e2008c0751c6100160168039003a0c740138011061200ec09881c9039a00ac009800d07862b840538025099e020c0028303015e011c0258172800b00e400e831d00220c24016803b039a04c401284cf010600ac00980a707860014025c6610b72047c5364005863a00140138011005a175c00e8309007200ec0e4819d0262009426781150d6600ac00980cf009601564158ae0809705dc0dc814119ee204a012c31d15c200e400e8005004e0044184802d007606740e482510056004c2eb802506061acc02581770282074456580cf19ee0b5a025c03900560044184831d15c2009418186b3005a00740138313007606740e481cd04a2004c2eb800d187e06acb2d89310e7209240678c570f720f1c2d0837b0452027411f4025805a00e400e831d004e00441898309007604c40ce81c90056004c2eb800d05fe02bc02381730356596cb2b87bd019e1ee42d08024808f016c6438239024d010602d80a2807703dc1e18ae109c21eac3ff80790cda22240604039805a00441848005001a00ac01c877b042a18ec31f86c7060604f4b564039805a00441848027000a0c7400e800d0056010412885d715c200ec0238c3f00b6027c01c947f06065c1c36385c30e4608e405b8126808f09442eb86352b6a142436385c30cf21944be390ed0452049c05780bb016e0c0c2d587970e450106016825100220c24002831d003a0034015811d0246049412f84b10b2617cca7a823f060658c4b83879905da596c0ca96ac805b0074006802d09c2136c26784e3006f28e40288980805b0034008830906261f0c01b8027063a00ac0168ae0806f003431d8040805b27743e28751002619e401c8c3e80230074006804b005a011c008402d809600740068059003a0c74002802d00ba01540258027001a00ac791805f16622b2c57088f7075200da02fc00d003a0c74025802d00aa017c79140379f96022401b87c080bf2b8412381e1011619b47e5405d80ba06d404f40558bba18d40bb94cf0cf60a9c28481b52f8d00b60258027008e00b418d92b7001a004400e402d801a011c02a804b004e001418e801d04ae0b4c18380110fb22ca4500867d005901560258027003a0034015805505fe0bd402c8e3b187e26dc4d9805f1e6202b40558e5680b3138426784e3058a260202ac027063a0034015817315c1012e02385d7004e0c74006802b00aa2b8402582ff0112019402c8f6c80cb00ac006801d063a009c023805515c2012c179831b07520bfc2eb80651c7605cc03c82970c6a09446ec8f7d0cf20dd4bfe81d32f8d019602a804b063a003417f817b2f85012e18e800d15c2011c013804b00ce019475a8297053238ec0bd8eca80cf39fc14b82991c7605ec74e4065863a00340238027003a00ac0958e3b1e4608e4153817700ca0bd4be1406586360c0c1d480370f79012e18e800d008e00ac7918239009501560238027063a0074006802b00aa0c6c17a82f302ea5f0c0bd8e3b00be0a5c4dc405f9d6a04ac73f40599ba618d433c97c71e463d640e9837480ab0c1c0238027001a00ac0ba80551ee23ac47a68f530c9a01640c1828680ab011c2eb8027063a003402a86350cf2084c0d5865102ee38ec14b8dd91efa0dd4bd98f2280ab058c0158027001a011c61f831d07863f2c1ba857d03c229b42f986c70b8e01ea025c3751eb1011e00680470039012627080d70075009e187800d003a009c023c4e1058a0116267807c804f009c17f831d001a5e5cbe140418c6a5f0a013c005063a0074006802705c20102013c30f001a00ac182830304aa001418e801d008a120c239804100be06e406a80270b361674a7c8dca804f009c02f82930cb6204c7914045801a0104015830506060c7401b805f00950106187810d0039001618e801d001a00ac0238041000a0c3c1828303009238ec0228ae0809758b4149404989c20714162803a808b2144536866b1d9604ac74e40058082011c18e801d001a00ac022866100922b840258e3b00f229b40e281f5000a015403283030d3e1bdc475916f290225e2032c045063a18d402486790ca20c1c03740559a66345451c85af2e95012e27084db09c6071451c4049863a2b840068049008a0c7410987bb038a007402584db1a7600ec162812514da3454af28aea8097003402485c7008a0c7410981bb0be618d433c86510356175c0258047003a00ac02a830906061e640368de928265ecc114823e80ab00740068041008e0432026ca6d23ae02d2024c041063a00740068ae100920714270958c809300ac006801d063a01140208047009258cc181830902190126270803b03560b1425883092c62) (ReplayFast.packedGroup 6 0x2c00782410d4a16f495f84430dee01ac07d88e323fe0c0c44a80c327c900062f681d914e25af4000870b0d4a45ec0084005802a0e543dd800b00ea596c3dd821304a2175c03d804101f601643558079001200cc0d6803502d6008c5a0956f2186001432982ff05fa077c0274017ab9a00564bc84e300262b84536866b0cce0e54bab88c511ce230c45d856b0dea1d6c364874300dd004e18e800b802e002c0534003800658ca008c0031a65003e0018aea8017000c119801e800f136c00340098b42168c009400785b2000e0038003001200ec01280110016001ca1f8019002a076c007857d005e175c00480210072006a012c0110016005400c81db15c2001ca1f81e1001e218a010c00b0022001ca1f801903ae078403680150b8a0af4021819d1911006600a8003001e001c0f38005063a0c4402a40158022002c003943f0006009c00a81e302e90056008800b000e50fc0f0802709c23efa005c00b002a0042005c0430f8a000c005802b000a0c745708311001e20ac0058043030a000c18e8ae1047200840e285ef00560024002830b06061acc35c8317062a03842ee8057004d002e02187c50006001c00495e7001e010c2e28185047212342d3831d15c2008400c831f0016155c1d487b9062e08d2010c027054e078a005c003000e0024124848e8013000c17f800b00060bec0088009000e0c4418e8ae1287e003c01081e110c50086007882a8013000c00382ff001e5f0c0088015062a002200ac5c5000e005401340098006002417d800f01c20c741888ae1105600442eb800301d2003c0218007004e027c153825106321ecc3de400b800e003cbe14009861e000c17f82fb001e001c18e831715c204ec0b94003800e009c0108003001200c40e4800b17c600f2005c009006200da004c025044a0084013895d0006023404a82b5057e001c01f94b100960c1c06f863b2bce002c02e8061001205a4036400b800e0094013895d00060ad401f804b0c76579ca5880df004202540ed82bf00ca02f40168267001500fe013895d00060ad415f8325000e0084013895d00060ad4007806902520094112808d012a076c18382710c760c7c47b8049000e0084013895d00060ad40078069007b04a40654025800e009c4ae8003056a003c07c4021804e2574077802709c2003c0038fe9004e25740038021007e0afc1e1800f051d008601384e100420c2c00780071fc25f0c34980708043001ca58881b090e3f8200cc00f0086001c00c87c4801f003c010802506e900de0038f22804b00dc012802700422b84021800f0cc2001c1098a6d00a600f40ec80110126054c04b80b907865b240ff890104be345c2a080fd023500f60218007287e1f1201bc025004e003c00381e1287e346c2718f22804b001c012943f0021009601282390021009602180a7001e078400181d9004e008457097e9042629b40a980470262030c1db8a7110e2295c0418801099e5ac2010c2c1001d005611f80e48023010c3e2400f80ee001c7df8043004e001c22a84e3099e138400787c101961b8c01b400f801e38c42e28011000e08ac01384e1004204bcae581310415004600a800f004e2b840088136802b003c001831c801f0b0c109804500a2010ca7e800702ee062400a800f0072123c318803d00da0094aa5403d804e257402186c50f8a452402d9396801f05dc00a802712ba01140108043000e038c17f803d0d8a1f148a4800f00b71714662403d959600d403f884b19390056013895d008a0144003803d05e603a417f809f15360054754802c802b014402194fd0c66529c4ad9603002900f6013895d008a014402194fd000e00e424786310d66005404f803d00da25346444057802a027a028c043004e05fc4ab82a6808f010c00387c51262596c12880470c6a015a022c007004e28cc15b895d007500860228089010e022c01080430f79008601384e1000e176c0318021010a0284371825900b6004c06585a30b4e00cc12880490f6606b403e8b3b038a1232022c027010e13840038051010e0114013408b81f6022601380db12b9021e0038fbe80af21140024043843a001c021826f002e00ec181830b00090066128820e800f006402b800700861f12011c02301b9021641d80dc80ff0de42b4407d84fe037203dcba701b901e62fe80dc80eb0de4052406b8dbe0372033d18901b901961bc846a80c7233c06e40618a72037202fd02d01b9017658c80dc80b7517c06e4059849e0372020c77701b900ce10280dc80431df406e4013871e0372004c38d01b9001e00380090026008435c802706120c0c18e863704ea2b8403c866d008238f2010c0a90f86001c02f87c4800f0164010800900261ae4019800d118e016c32287c50e66001a02dc63301e9008600480a900420c7410940218012004c35c803306060c2c0104033806601662f88009001a004c35c8a9f004e091cbf480850f8500ce0098009001a1ae417884551e4239a40008f0d0066031a009c05b00b20024006802700ba031410e800704c6231c54f926f29ee1cb464d82810c361f0c0a8821905122c8409f831d061a0c1c32f80132c9a0d6c510405f800e0314189806280bb01643e2405b80b2009cbf487c302be018401380592fd21f0c1d482b90f89016600c805781522b84336802700f2015c10985f11c2d))) (q (ReplayFast.packedGroup 3 0x8e403387bb0456000c006800500e65a542b2870b01661d6c48088e7001100465708a6d0cd6003c00a800700020ed443788711176239cb6486f70e161c6438b86a5193a53a4008400f94da003c335801315c1003e003813714da005400783b715c20b8c437400fab9a0b047a140098cd61bdc34f929d15190016aaa870b17d5000e536866b002a002c3d0956d0ed65ff448f89210e2231e400688bb11ce02042b296c9186e1c2caaa8082800300045368ae10cd63c945368ae10cd6311400a4001802e0dd400a821304a2596c00b8a6d15c219ac00280a70f7a000c0008f2300525934040800901b255cc0c9836e8013) (q (ReplayFast.packedGroup 1 0x2b8400880a7000e000400180150b8e001c536866b076a21bc43888bb11ce5b2437b870b0d3e1eec026805e8007005400785c7000e29b4335857d0016) (ReplayFast.packedGroup 0 0x100160072000c0770026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40360 : (runProg 6 (evenMask 217) (s40360,get4 s40360 0) p40360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h64 h78 h87 h88 h91 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7803,(R u1 Z3 1)⟩,⟨(R u109 Z659 109),Z4522,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1849,(R Z5244 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2507 113),(R Z6715 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,Z3639,Z164,Z164⟩,⟨Z936,(R (R Z4801 u27 27) u91 91),Z936,Z936⟩,⟨Z1985,(R Z5440 u124 124),Z1985,Z1985⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6962 u30 30) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z318,Z3862,Z318,Z318⟩,⟨Z1140,Z4990,Z1140,Z1140⟩,⟨(R Z2100 u120 120),(R (R (R Z5653 u27 27) u91 91) u96 96),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u113 Z2924 113),(R (R Z7310 u16 16) u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z476,Z4202,Z476,Z476⟩,⟨Z1492,(R Z5101 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2299 45),(R Z5755 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z7528 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z4592,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1874,Z5267,Z1874,Z1874⟩,⟨(R u49 Z2524 49),Z6786,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3683,Z189,Z189⟩,⟨(R u88 Z1016 88),(R (R Z4841 u27 27) u91 91),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2021,(R Z5461 u124 124),Z2021,Z2021⟩,⟨(R u56 Z2736 56),Z7024,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z344,Z3884,Z344,Z344⟩,⟨(R u88 (R u87 Z1233 87) 88),Z5011,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2201,(R (R (R Z5671 u27 27) u91 91) u96 96),Z2201,Z2201⟩,⟨Z2963,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z509,Z4341,Z509,Z509⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5142 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2323 109),(R (R Z5780 u96 96) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R (R Z7597 u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4739 u27 27) u91 91),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1890,(R Z5300 u124 124),Z1890,Z1890⟩,⟨(R u113 Z2557 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨(R u88 Z1033 88),(R (R Z4865 u96 96) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u56 Z2052 56),(R Z5500 u124 124),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2783 u120 120),(R (R Z7138 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z384,(R Z4052 u78 78),Z384,Z384⟩,⟨Z1307,Z5040,Z1307,Z1307⟩,⟨(R u43 Z2225 43),(R (R (R Z5690 u27 27) u91 91) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2998 u124 124),(R Z7388 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z4474 u27 27) u91 91) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5162 u78 78) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2339 45),Z6085,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z905,(R Z4763 u78 78),Z905,Z905⟩,⟨Z1964,(R (R Z5361 u27 27) u91 91),Z1964,Z1964⟩,⟨Z2628,Z6910,Z2628,Z2628⟩⟩,⟨⟨Z277,Z3826,Z277,Z277⟩,⟨Z1095,Z4924,Z1095,Z1095⟩,⟨(R u56 Z2068 56),Z5601,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u87 Z2832 87),(R Z7255 u28 28),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z406,(R (R (R Z4143 u27 27) u78 78) u91 91),Z406,Z406⟩,⟨(R Z1354 u94 94),(R Z5072 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2243 43),(R Z5711 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3108 45),(R (R Z7455 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z608,(R (R Z4494 u27 27) u91 91),Z608,Z608⟩,⟨Z1775,(R (R Z5184 u78 78) u124 124),Z1775,Z1775⟩,⟨(R Z2456 u64 64),(R (R (R Z6534 u28 28) u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3353,(R (R Z7776 u30 30) u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7828,(R u65 Z20 65)⟩,⟨(R Z665 u78 78),(R Z4541 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1858,(R (R Z5250 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2511 113),(R (R Z6755 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3654,Z175,Z175⟩,⟨(R Z960 u27 27),(R Z4810 u124 124),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1989,(R (R Z5445 u27 27) u91 91),Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R Z6995 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4994 u27 27) u91 91),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5657 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R Z7316 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z483,Z4220,Z483,Z483⟩,⟨(R Z1513 u94 94),(R (R (R Z5127 u27 27) u78 78) u91 91),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2309 45),(R Z5763 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3179 u64 64),(R (R Z7535 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z755,Z4616,Z755,Z755⟩,⟨Z1878,(R Z5271 u96 96),Z1878,Z1878⟩,⟨(R u49 Z2529 49),Z6798,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1020 88),(R (R (R Z4846 u27 27) u91 91) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2034,Z5476,Z2034,Z2034⟩,⟨(R u56 Z2750 56),(R Z7062 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z353,(R Z3980 u78 78),Z353,Z353⟩,⟨Z1260,(R Z5015 u96 96),Z1260,Z1260⟩,⟨Z2205,(R (R Z5675 u27 27) u91 91),Z2205,Z2205⟩,⟨Z2971,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4424 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u87 Z1618 87),(R (R Z5148 u78 78) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),Z5791,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),(R (R Z7601 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z830,Z4743,Z830,Z830⟩,⟨(R u109 Z1918 109),(R (R Z5315 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),Z6858,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3763,Z256,Z256⟩,⟨Z1042,Z4869,Z1042,Z1042⟩,⟨Z2056,(R (R Z5587 u27 27) u91 91),Z2056,Z2056⟩,⟨Z2787,(R (R Z7142 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z388,Z4088,Z388,Z388⟩,⟨Z1327,(R Z5048 u124 124),Z1327,Z1327⟩,⟨(R u107 Z2229 107),(R (R (R Z5695 u27 27) u91 91) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3007 43),(R (R Z7402 u30 30) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4478 u27 27) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1749,(R Z5167 u78 78),Z1749,Z1749⟩,⟨(R u109 Z2360 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,(R Z7749 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z4771,Z920,Z920⟩,⟨Z1968,Z5366,Z1968,Z1968⟩,⟨(R u56 Z2645 56),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1114,(R Z4934 u124 124),Z1114,Z1114⟩,⟨Z2077,(R Z5610 u96 96),Z2077,Z2077⟩,⟨(R u56 Z2843 56),(R (R Z7261 u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4158 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1359 u94 94),(R Z5079 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2247 43),Z5718,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3119 45),(R (R Z7459 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z612,(R (R (R Z4502 u27 27) u91 91) u124 124),Z612,Z612⟩,⟨Z1780,(R Z5198 u96 96),Z1780,Z1780⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6578 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3373,(R (R Z7782 u30 30) u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4558 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1862,(R (R (R Z5255 u27 27) u91 91) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2515 113),(R (R Z6769 u16 16) u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z3665,Z181,Z181⟩,⟨(R u87 Z981 87),Z4827,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1993,(R (R Z5449 u27 27) u91 91),Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R (R Z4999 u27 27) u91 91) u124 124),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2155,(R (R Z5662 u27 27) u91 91),Z2155,Z2155⟩,⟨Z2950,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2950,Z2950⟩⟩,⟨⟨Z495,Z4232,Z495,Z495⟩,⟨(R Z1517 u94 94),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2314 109),(R Z5769 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3183 u30 30),Z7552,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z774,Z4676,Z774,Z774⟩,⟨Z1882,(R Z5276 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2549 113),(R (R (R Z6839 u28 28) u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,Z4850,Z1025,Z1025⟩,⟨Z2043,Z5486,Z2043,Z2043⟩,⟨Z2769,Z7076,Z2769,Z2769⟩⟩,⟨⟨Z366,(R (R Z4004 u27 27) u91 91),Z366,Z366⟩,⟨Z1286,(R Z5020 u96 96),Z1286,Z1286⟩,⟨(R u43 Z2213 43),(R (R Z5680 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2989,(R Z7375 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z530 43),Z4436,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5152 u78 78) u96 96),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2331 45),Z5818,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3241 128),(R (R (R Z7688 u28 28) u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1931 109),(R (R Z5352 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),(R Z6885 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3769,Z263,Z263⟩,⟨(R u87 Z1070 87),(R Z4895 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2060,(R (R Z5591 u27 27) u91 91),Z2060,Z2060⟩,⟨(R u56 Z2793 56),(R Z7183 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z392,Z4116,Z392,Z392⟩,⟨Z1337,(R (R Z5063 u78 78) u96 96),Z1337,Z1337⟩,⟨(R u107 Z2234 107),(R (R Z5700 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),(R (R Z7414 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z596,(R (R Z4484 u27 27) u91 91),Z596,Z596⟩,⟨Z1756,(R Z5173 u78 78),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6316 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3325,(R Z7759 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z151,Z3617,Z151,Z151⟩,⟨Z924,Z4775,Z924,Z924⟩,⟨Z1973,(R Z5376 u96 96),Z1973,Z1973⟩,⟨Z2652,(R Z6927 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z297 u78 78),Z3842,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1122 88),(R (R Z4954 u27 27) u91 91),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2084,(R Z5615 u96 96),Z2084,Z2084⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7278,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4168 u78 78),Z459,Z459⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R Z5085 u78 78) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u43 Z2251 43),(R Z5729 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3134 109),Z7476,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z616,(R (R Z4506 u27 27) u91 91),Z616,Z616⟩,⟨(R u43 Z1789 43),Z5214,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u128 Z2481 128),(R (R Z6588 u30 30) u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3384,(R (R Z7787 u30 30) u94 94),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,(R Z4570 u96 96),Z724,Z724⟩,⟨Z1867,Z5259,Z1867,Z1867⟩,⟨(R u113 Z2519 113),(R Z6775 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3675,Z185,Z185⟩,⟨Z993,Z4837,Z993,Z993⟩,⟨Z2006,Z5455,Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3880,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1190 87),Z5003,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R (R (R Z5666 u27 27) u91 91) u96 96),Z2178,Z2178⟩,⟨Z2959,(R (R Z7357 u16 16) u28 28),Z2959,Z2959⟩⟩,⟨⟨Z505,(R Z4274 u96 96),Z505,Z505⟩,⟨Z1576,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R Z5774 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3195 128),Z7558,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z810,Z4708,Z810,Z810⟩,⟨Z1886,(R Z5282 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2553 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,(R Z4859 u96 96),Z1029,Z1029⟩,⟨Z2048,Z5493,Z2048,Z2048⟩,⟨Z2779,Z7101,Z2779,Z2779⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4042,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1302 u91 91),Z5027,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2218 43),(R (R Z5685 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2993 u124 124),(R Z7380 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4470 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5157 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2335 45),(R (R Z5996 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R (R Z7703 u30 30) u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4758 u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1955,(R (R Z5356 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z6898,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,Z3813,Z268,Z268⟩,⟨Z1077,(R Z4912 u78 78),Z1077,Z1077⟩,⟨Z2064,(R (R Z5596 u27 27) u91 91),Z2064,Z2064⟩,⟨(R u87 Z2828 87),Z7209,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4126 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1347,(R Z5067 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2239 107),(R (R Z5707 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7447 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4490 u27 27) u91 91),Z603,Z603⟩,⟨Z1771,(R Z5178 u78 78),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6378,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3337,(R (R Z7770 u30 30) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z160,Z3632,Z160,Z160⟩,⟨Z931,(R (R Z4787 u27 27) u91 91),Z931,Z931⟩,⟨Z1981,Z5382,Z1981,Z1981⟩,⟨(R (R Z2676 u120 120) u124 124),Z6939,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z302,Z3858,Z302,Z302⟩,⟨Z1128,Z4965,Z1128,Z1128⟩,⟨Z2093,Z5631,Z2093,Z2093⟩,⟨(R u49 Z2898 49),(R Z7301 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z470,(R (R Z4180 u78 78) u124 124),Z470,Z470⟩,⟨Z1466,(R Z5094 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2272 107),(R Z5740 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),(R (R Z7492 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4512 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1827 107),Z5236,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2495 49),Z6606,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3390,(R (R Z7792 u30 30) u94 94),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3397,Z7804,(R u1 Z8 1)⟩,⟨(R u109 Z660 109),Z4524,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1850,(R (R Z5247 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2508 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z165,Z3641,Z165,Z165⟩,⟨(R (R Z957 u23 23) u27 27),Z4802,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1986,Z5442,Z1986,Z1986⟩,⟨Z2681,Z6965,Z2681,Z2681⟩⟩,⟨⟨(R Z321 u23 23),Z3863,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1146 u94 94),(R (R Z4991 u27 27) u91 91),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2101 u120 120),(R (R Z5654 u27 27) u91 91),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z477,(R (R Z4206 u27 27) u91 91),Z477,Z477⟩,⟨Z1504,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1504,Z1504⟩,⟨(R u45 Z2300 45),(R Z5756 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3153,(R (R Z7532 u30 30) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z751,Z4600,Z751,Z751⟩,⟨Z1875,(R Z5268 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2525 49),Z6790,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3684,Z190,Z190⟩,⟨Z1017,(R (R Z4842 u27 27) u91 91),Z1017,Z1017⟩,⟨Z2022,Z5463,Z2022,Z2022⟩,⟨(R u56 Z2745 56),(R (R Z7058 u16 16) u28 28),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u87 Z345 87),Z3885,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u88 Z1239 88),(R Z5012 u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2202,(R (R Z5672 u27 27) u91 91),Z2202,Z2202⟩,⟨Z2965,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),Z4343,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1612 87),(R Z5143 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2324 109),(R (R Z5786 u96 96) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),(R (R Z7598 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4740,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u45 Z1892 45),Z5301,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u88 Z1034 88),(R Z4866 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2053,Z5502,Z2053,Z2053⟩,⟨(R Z2784 u120 120),(R (R Z7139 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),Z4064,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1315,Z5041,Z1315,Z1315⟩,⟨(R u107 Z2226 107),(R (R Z5691 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,(R Z7389 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4475 u27 27) u91 91) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,(R Z5164 u78 78),Z1731,Z1731⟩,⟨(R u109 Z2356 109),Z6086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128),(R (R (R Z7737 u28 28) u30 30) u94 94),(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128),(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,(R (R Z4765 u78 78) u124 124),Z906,Z906⟩,⟨Z1965,(R (R Z5362 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u56 Z2633 56),(R Z6917 u16 16),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z283,Z3827,Z283,Z283⟩,⟨Z1101,(R (R Z4925 u27 27) u91 91),Z1101,Z1101⟩,⟨(R u56 Z2069 56),(R Z5605 u124 124),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u87 Z2833 87),(R (R Z7258 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1355 u94 94),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2244 43),(R Z5712 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3113 45),(R (R Z7456 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z609,(R (R Z4495 u27 27) u91 91),Z609,Z609⟩,⟨Z1776,(R (R Z5191 u78 78) u124 124),Z1776,Z1776⟩,⟨(R Z2457 u16 16),(R (R (R Z6536 u28 28) u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R (R Z7777 u30 30) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7834,(R u65 Z21 65)⟩,⟨Z676,(R Z4553 u96 96),Z676,Z676⟩,⟨Z1859,(R (R Z5251 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2512 113),Z6758,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3656,Z176,Z176⟩,⟨(R (R Z962 u23 23) u27 27),Z4811,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1990,(R (R Z5446 u27 27) u91 91),Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z6996 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z4995 u27 27) u91 91),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5658 u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R (R Z7322 u16 16) u28 28),Z2946,Z2946⟩⟩,⟨⟨Z484,Z4222,Z484,Z484⟩,⟨(R Z1514 u94 94),(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z5765 u96 96) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7536 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z756,Z4620,Z756,Z756⟩,⟨Z1879,(R Z5272 u96 96),Z1879,Z1879⟩,⟨(R u49 Z2530 49),Z6803,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1021 88),(R (R Z4847 u27 27) u91 91),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2035,(R Z5478 u124 124),Z2035,Z2035⟩,⟨Z2754,(R Z7063 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z354,Z3986,Z354,Z354⟩,⟨(R Z1275 u27 27),(R Z5016 u96 96),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2206,(R (R (R Z5677 u27 27) u91 91) u124 124),Z2206,Z2206⟩,⟨Z2978,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z519 43),Z4426,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5149 u78 78) u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2328 109),Z5796,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,(R (R Z7602 u30 30) u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4744,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1924 109),(R Z5324 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z6869,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z258,Z3764,Z258,Z258⟩,⟨(R Z1063 u23 23),Z4875,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u56 Z2057 56),(R (R (R Z5588 u27 27) u91 91) u96 96),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2789 56),Z7158,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u88 Z389 88),Z4100,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5057 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z5696 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3011 43),Z7403,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z592,(R (R Z4479 u27 27) u91 91),Z592,Z592⟩,⟨Z1753,(R Z5170 u78 78),Z1753,Z1753⟩,⟨(R u109 Z2361 109),(R Z6270 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R Z7754 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨Z921,(R (R Z4772 u27 27) u91 91),Z921,Z921⟩,⟨Z1969,(R Z5373 u96 96),Z1969,Z1969⟩,⟨(R u56 Z2646 56),(R Z6924 u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z294 u78 78),Z3831,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4936,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2079,(R Z5611 u96 96),Z2079,Z2079⟩,⟨(R u56 Z2846 56),(R (R Z7262 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4160 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1453,(R Z5081 u78 78),Z1453,Z1453⟩,⟨(R u43 Z2248 43),Z5723,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3121 45),Z7463,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z613,(R (R (R Z4503 u27 27) u91 91) u124 124),Z613,Z613⟩,⟨Z1781,Z5199,Z1781,Z1781⟩,⟨(R u128 Z2475 128),(R (R Z6582 u30 30) u94 94),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3375,(R (R Z7783 u30 30) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4561 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1863,(R (R Z5256 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2516 113),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3671,Z182,Z182⟩,⟨(R Z986 u91 91),(R Z4828 u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1994,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3877,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5000 u27 27) u91 91),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2175,(R (R (R Z5663 u27 27) u91 91) u96 96),Z2175,Z2175⟩,⟨Z2952,(R (R (R (R Z7353 u16 16) u28 28) u30 30) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z499,Z4236,Z499,Z499⟩,⟨Z1518,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1518,Z1518⟩,⟨(R u109 Z2315 109),(R (R Z5771 u96 96) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7553,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z775,Z4688,Z775,Z775⟩,⟨Z1883,Z5277,Z1883,Z1883⟩,⟨(R u113 Z2550 113),(R Z6843 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1026 88),Z4851,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2044,Z5487,Z2044,Z2044⟩,⟨Z2770,(R (R Z7086 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R Z376 u24 24),(R Z4010 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1287,Z5021,Z1287,Z1287⟩,⟨(R u43 Z2214 43),(R (R Z5681 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2990,(R Z7377 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z542 107),Z4452,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R Z5154 u78 78) u96 96) u124 124),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2332 45),(R Z5851 u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3242 128),(R (R Z7699 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4753 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1939,(R (R (R Z5353 u27 27) u91 91) u96 96),Z1939,Z1939⟩,⟨(R u113 Z2604 113),Z6888,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z264,Z3773,Z264,Z264⟩,⟨(R u87 Z1071 87),(R Z4902 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u56 Z2061 56),(R (R Z5592 u27 27) u91 91),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2795 56),(R (R Z7193 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u88 Z393 88),Z4118,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R Z5064 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2236 107),(R (R Z5701 u27 27) u91 91),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7417,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z597,(R (R Z4486 u27 27) u91 91),Z597,Z597⟩,⟨Z1768,(R (R Z5175 u78 78) u124 124),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6326,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3326,(R Z7760 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨Z927,Z4776,Z927,Z927⟩,⟨Z1975,(R Z5377 u96 96),Z1975,Z1975⟩,⟨Z2664,(R Z6928 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z298 u78 78),Z3847,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1124 88),Z4955,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2086,(R Z5616 u96 96),Z2086,Z2086⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7293 u16 16),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4170 u78 78),Z460,Z460⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5087 u78 78),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u43 Z2252 43),Z5730,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3137 109),Z7479,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z617,(R (R Z4508 u27 27) u91 91),Z617,Z617⟩,⟨(R u107 Z1815 107),(R Z5219 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2483,(R (R Z6590 u30 30) u94 94),Z2483,Z2483⟩,⟨Z3385,(R (R Z7788 u30 30) u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R Z4572 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1869,Z5260,Z1869,Z1869⟩,⟨(R u113 Z2521 113),(R Z6783 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3677,Z186,Z186⟩,⟨Z999,(R (R Z4838 u27 27) u91 91),Z999,Z999⟩,⟨Z2017,Z5456,Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,⟨(R u87 Z1200 87),Z5005,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2180,(R (R (R Z5667 u27 27) u91 91) u96 96),Z2180,Z2180⟩,⟨Z2960,(R (R Z7358 u16 16) u28 28),Z2960,Z2960⟩⟩,⟨⟨(R Z506 u78 78),Z4282,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1582,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R (R Z5776 u96 96) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3196 128),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z812,(R Z4733 u78 78),Z812,Z812⟩,⟨Z1887,Z5284,Z1887,Z1887⟩,⟨(R u113 Z2554 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1030,(R Z4860 u96 96),Z1030,Z1030⟩,⟨Z2049,Z5494,Z2049,Z2049⟩,⟨Z2780,(R (R (R Z7128 u28 28) u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z380,Z4044,Z380,Z380⟩,⟨(R Z1304 u91 91),Z5028,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2222 43),(R (R Z5686 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2994 u124 124),(R Z7383 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4471 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2336 45),(R Z6038 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3293 128),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,(R Z4759 u78 78),Z883,Z883⟩,⟨Z1956,(R (R Z5357 u27 27) u91 91),Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R Z6901 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z3817,Z269,Z269⟩,⟨(R u87 Z1082 87),(R Z4913 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u56 Z2065 56),(R (R Z5597 u27 27) u91 91),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u87 Z2829 87),(R (R Z7218 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4132 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1348,(R Z5068 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2240 107),(R Z5708 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7448 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z604,(R (R Z4491 u27 27) u91 91),Z604,Z604⟩,⟨Z1772,(R (R Z5180 u78 78) u124 124),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6414 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3339,(R (R Z7772 u30 30) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z161,Z3633,Z161,Z161⟩,⟨Z932,Z4788,Z932,Z932⟩,⟨Z1982,Z5383,Z1982,Z1982⟩,⟨(R Z2677 u120 120),Z6940,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z305,Z3859,Z305,Z305⟩,⟨(R u88 Z1133 88),(R (R Z4979 u27 27) u91 91),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2096 u120 120),Z5633,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u49 Z2902 49),(R Z7302 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z471,(R Z4184 u78 78),Z471,Z471⟩,⟨Z1477,(R Z5095 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R Z5750 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3145 109),(R (R (R Z7522 u28 28) u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4514 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1828 107),(R Z5237 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2500 49),Z6610,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3392,(R (R Z7794 u30 30) u94 94),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3399,Z7805,(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z4526,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1853,(R (R (R Z5248 u27 27) u91 91) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2509 113),Z6724,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3652,Z172,Z172⟩,⟨(R (R Z958 u23 23) u27 27),Z4805,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1987,(R (R Z5443 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u49 Z2682 49),(R (R Z6983 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3864,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z4992 u27 27) u91 91) u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5655 u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),(R Z7314 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R (R Z4208 u27 27) u91 91),Z478,Z478⟩,⟨Z1509,(R Z5116 u78 78),Z1509,Z1509⟩,⟨(R u45 Z2301 45),(R (R Z5758 u96 96) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R (R Z7533 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨Z752,Z4604,Z752,Z752⟩,⟨Z1876,(R Z5269 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2526 49),(R Z6796 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z192,Z3686,Z192,Z192⟩,⟨Z1018,(R (R Z4843 u27 27) u91 91),Z1018,Z1018⟩,⟨Z2023,Z5473,Z2023,Z2023⟩,⟨(R u56 Z2748 56),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u87 Z346 87),Z3886,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z5013 u96 96),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2203,(R (R Z5673 u27 27) u91 91),Z2203,Z2203⟩,⟨Z2966,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R Z511 u78 78),Z4348,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u87 Z1613 87),(R (R Z5145 u78 78) u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2325 109),(R (R Z5787 u96 96) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R (R Z7599 u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z828 u96 96),(R Z4741 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u45 Z1905 45),(R Z5310 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2574,Z6856,Z2574,Z2574⟩⟩,⟨⟨Z249,Z3761,Z249,Z249⟩,⟨Z1035,(R Z4867 u96 96),Z1035,Z1035⟩,⟨Z2054,(R Z5506 u124 124),Z2054,Z2054⟩,⟨Z2785,(R (R Z7140 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z386,(R (R Z4074 u27 27) u91 91),Z386,Z386⟩,⟨Z1316,Z5042,Z1316,Z1316⟩,⟨(R u107 Z2227 107),(R (R Z5692 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3002 43),(R Z7390 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4476 u27 27) u91 91) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1742,(R Z5165 u78 78),Z1742,Z1742⟩,⟨(R u109 Z2357 109),(R (R Z6134 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R (R (R Z7738 u28 28) u30 30) u94 94),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3609,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z907,(R Z4767 u78 78),Z907,Z907⟩,⟨Z1966,(R Z5363 u96 96),Z1966,Z1966⟩,⟨(R u56 Z2639 56),(R Z6918 u16 16),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z286,Z3828,Z286,Z286⟩,⟨Z1102,(R Z4927 u96 96),Z1102,Z1102⟩,⟨Z2071,(R Z5608 u96 96),Z2071,Z2071⟩,⟨(R Z2834 u120 120),(R (R Z7259 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4146 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u94 94),(R Z5077 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z5714 u96 96) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3115 45),(R (R Z7457 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z610,(R (R Z4496 u27 27) u91 91),Z610,Z610⟩,⟨Z1778,(R (R Z5196 u27 27) u91 91),Z1778,Z1778⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6570 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7778 u30 30) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7835,(R u65 Z22 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4554 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1860,(R (R Z5252 u27 27) u91 91),Z1860,Z1860⟩,⟨(R u113 Z2513 113),(R Z6764 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z177,Z3658,Z177,Z177⟩,⟨(R u87 Z968 87),Z4812,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1991,(R (R Z5447 u27 27) u91 91),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R Z6998 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4996 u27 27) u91 91),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5660 u27 27) u91 91) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2947,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2947,Z2947⟩⟩,⟨⟨Z488,Z4229,Z488,Z488⟩,⟨(R Z1515 u94 94),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2311 45),(R Z5766 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7537 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z772,Z4644,Z772,Z772⟩,⟨Z1880,(R (R Z5274 u96 96) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2531 49),(R (R Z6809 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1022 88),(R (R Z4848 u27 27) u91 91),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2038,Z5480,Z2038,Z2038⟩,⟨Z2759,(R Z7065 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z357,(R (R Z4002 u27 27) u91 91),Z357,Z357⟩,⟨(R Z1278 u27 27),(R (R Z5018 u96 96) u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2210 43),(R (R Z5678 u27 27) u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2979,(R Z7371 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u43 Z521 43),(R Z4429 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),(R (R Z5150 u78 78) u96 96),(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30)⟩,⟨Z2329,Z5797,Z2329,Z2329⟩,⟨(R u128 Z3238 128),(R (R Z7603 u30 30) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3515,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4750,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1925 109),(R (R Z5340 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),Z6874,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z3765,Z261,Z261⟩,⟨(R Z1065 u23 23),Z4876,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2058,(R (R Z5589 u27 27) u91 91),Z2058,Z2058⟩,⟨(R u56 Z2790 56),Z7160,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z390,Z4104,Z390,Z390⟩,⟨Z1335,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1335,Z1335⟩,⟨(R u107 Z2232 107),(R (R Z5697 u27 27) u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3016 43),Z7405,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z593,(R (R Z4480 u27 27) u91 91),Z593,Z593⟩,⟨Z1754,(R Z5171 u78 78),Z1754,Z1754⟩,⟨(R u109 Z2363 109),(R Z6272 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3321,(R Z7755 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z922,Z4773,Z922,Z922⟩,⟨Z1970,(R Z5374 u96 96),Z1970,Z1970⟩,⟨(R u56 Z2647 56),(R Z6925 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z295 u78 78),Z3832,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z4940 u27 27) u91 91),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2080,(R Z5612 u96 96),Z2080,Z2080⟩,⟨(R u56 Z2852 56),(R (R Z7263 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4162 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z5082 u78 78),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u43 Z2249 43),Z5724,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3124 45),Z7474,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z614,(R (R (R Z4504 u27 27) u91 91) u124 124),Z614,Z614⟩,⟨Z1782,(R Z5205 u124 124),Z1782,Z1782⟩,⟨(R u128 Z2477 128),(R (R Z6584 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3378,(R (R Z7784 u30 30) u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z696 u30 30),(R Z4562 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1864,(R (R Z5257 u27 27) u91 91),Z1864,Z1864⟩,⟨(R u113 Z2517 113),(R Z6771 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3672,Z183,Z183⟩,⟨Z989,Z4829,Z989,Z989⟩,⟨Z1995,(R (R Z5452 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z3878,Z335,Z335⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5001 u27 27) u91 91),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2176,(R (R (R Z5664 u27 27) u91 91) u96 96),Z2176,Z2176⟩,⟨Z2957,(R (R Z7355 u16 16) u28 28),Z2957,Z2957⟩⟩,⟨⟨Z500,Z4252,Z500,Z500⟩,⟨Z1572,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z5772 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3185 128),Z7554,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,Z4692,Z776,Z776⟩,⟨Z1884,Z5278,Z1884,Z1884⟩,⟨(R u113 Z2551 113),(R Z6844 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1027 88),Z4852,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2046,(R Z5491 u124 124),Z2046,Z2046⟩,⟨Z2777,Z7089,Z2777,Z2777⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4012 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1299,Z5022,Z1299,Z1299⟩,⟨(R u43 Z2216 43),(R (R Z5682 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2991,(R Z7378 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z545 107),(R Z4460 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R Z5155 u78 78) u96 96),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2333 45),(R Z5854 u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3244 128),(R (R Z7700 u30 30) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,(R (R Z5354 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z265,Z3774,Z265,Z265⟩,⟨(R u87 Z1072 87),(R Z4905 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2062,(R (R Z5593 u27 27) u91 91),Z2062,Z2062⟩,⟨(R Z2813 u23 23),Z7195,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z394,Z4120,Z394,Z394⟩,⟨Z1342,(R Z5065 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2237 107),(R (R (R Z5705 u27 27) u91 91) u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3073 u64 64),(R (R Z7435 u30 30) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4488 u27 27) u91 91),Z599,Z599⟩,⟨Z1769,(R Z5176 u78 78),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6366 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3327,(R Z7761 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3619,Z158,Z158⟩,⟨Z928,Z4777,Z928,Z928⟩,⟨Z1976,(R (R Z5379 u96 96) u124 124),Z1976,Z1976⟩,⟨Z2670,(R Z6930 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z299 u78 78),Z3848,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1125 88),Z4961,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2088,Z5624,Z2088,Z2088⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7297 u16 16) u28 28),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z462,(R Z4172 u78 78),Z462,Z462⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z5090 u27 27) u78 78) u91 91),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u107 Z2269 107),(R Z5735 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3139 109),Z7480,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z618,(R (R Z4509 u27 27) u91 91),Z618,Z618⟩,⟨(R u107 Z1818 107),Z5220,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3386,(R (R Z7789 u30 30) u94 94),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R (R Z4578 u96 96) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1870,Z5261,Z1870,Z1870⟩,⟨Z2522,(R (R Z6784 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z187,Z3680,Z187,Z187⟩,⟨Z1005,(R (R (R Z4839 u27 27) u91 91) u96 96),Z1005,Z1005⟩,⟨Z2018,Z5458,Z2018,Z2018⟩,⟨Z2731,Z7022,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z342 87),Z3882,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5006,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2197,(R (R (R (R Z5669 u27 27) u91 91) u96 96) u124 124),Z2197,Z2197⟩,⟨Z2961,(R (R Z7360 u16 16) u28 28),Z2961,Z2961⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4322 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1588,(R (R Z5138 u78 78) u96 96),Z1588,Z1588⟩,⟨(R u109 Z2321 109),(R Z5777 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3198 128),(R Z7591 u28 28),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,Z4734,Z821,Z821⟩,⟨Z1888,(R Z5289 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2555 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1031,(R Z4861 u96 96),Z1031,Z1031⟩,⟨Z2050,(R Z5496 u124 124),Z2050,Z2050⟩,⟨(R Z2781 u120 120),(R Z7131 u28 28),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z381,Z4046,Z381,Z381⟩,⟨Z1305,Z5029,Z1305,Z1305⟩,⟨(R u43 Z2223 43),(R (R Z5687 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2995 u124 124),(R Z7384 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4472 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5159 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2337 45),(R (R Z6066 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z896,(R Z4760 u78 78),Z896,Z896⟩,⟨Z1959,(R (R Z5358 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u113 Z2617 113),Z6902,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨(R u87 Z1083 87),(R Z4914 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u56 Z2066 56),(R Z5598 u96 96),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2830,(R (R Z7239 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u88 Z399 88),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1349,(R (R Z5070 u78 78) u124 124),Z1349,Z1349⟩,⟨(R u107 Z2241 107),(R Z5709 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7453 u30 30) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4492 u27 27) u91 91),Z605,Z605⟩,⟨Z1773,(R Z5181 u78 78),Z1773,Z1773⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6416 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,(R (R Z7773 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3635,Z162,Z162⟩,⟨Z933,(R Z4789 u96 96),Z933,Z933⟩,⟨Z1983,Z5389,Z1983,Z1983⟩,⟨(R Z2678 u124 124),(R (R Z6950 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z309,Z3860,Z309,Z309⟩,⟨(R u88 Z1134 88),(R Z4981 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2098 u120 120),(R Z5635 u124 124),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2916,(R Z7303 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z472,(R Z4186 u78 78),Z472,Z472⟩,⟨(R Z1489 u30 30),(R (R Z5099 u78 78) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2275 107),(R Z5753 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3147 109),(R Z7525 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4518,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,Z5238,Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z6614,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3393,Z7797,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z7818,(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z4536,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1856,(R (R Z5249 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2510 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3653,Z174,Z174⟩,⟨(R Z959 u23 23),Z4806,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1988,(R (R (R Z5444 u27 27) u91 91) u96 96),Z1988,Z1988⟩,⟨(R u49 Z2687 49),(R (R (R Z6992 u28 28) u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3866,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4993 u27 27) u91 91),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5656 u27 27) u91 91),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7315 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z481,Z4218,Z481,Z481⟩,⟨Z1510,(R (R Z5117 u78 78) u96 96),Z1510,Z1510⟩,⟨(R u45 Z2307 45),(R Z5761 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3163,(R (R Z7534 u30 30) u94 94),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z753,(R Z4612 u124 124),Z753,Z753⟩,⟨Z1877,(R Z5270 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2528 49),(R (R Z6797 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3696,Z193,Z193⟩,⟨Z1019,(R (R Z4844 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2028,Z5474,Z2028,Z2028⟩,⟨(R u56 Z2749 56),(R Z7060 u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z348,(R (R Z3927 u27 27) u91 91),Z348,Z348⟩,⟨Z1254,(R Z5014 u96 96),Z1254,Z1254⟩,⟨Z2204,(R (R Z5674 u27 27) u91 91),Z2204,Z2204⟩,⟨Z2968,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z512,(R Z4357 u124 124),Z512,Z512⟩,⟨Z1614,(R Z5147 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z5789,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R (R Z7600 u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4742,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1913,(R Z5311 u124 124),Z1913,Z1913⟩,⟨Z2575,Z6857,Z2575,Z2575⟩⟩,⟨⟨Z255,Z3762,Z255,Z255⟩,⟨Z1039,Z4868,Z1039,Z1039⟩,⟨(R u56 Z2055 56),(R Z5507 u124 124),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2786 u120 120),(R (R Z7141 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u88 Z387 88),(R (R Z4076 u27 27) u91 91),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1317,(R Z5044 u124 124),Z1317,Z1317⟩,⟨(R u107 Z2228 107),(R (R Z5693 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3005 43),(R Z7401 u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4477 u27 27) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1748,(R Z5166 u78 78),Z1748,Z1748⟩,⟨(R u109 Z2358 109),(R (R Z6198 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R (R (R Z7739 u28 28) u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3610,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z908,Z4769,Z908,Z908⟩,⟨Z1967,Z5364,Z1967,Z1967⟩,⟨(R u56 Z2640 56),(R (R Z6922 u16 16) u28 28),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨Z2076,(R Z5609 u96 96),Z2076,Z2076⟩,⟨(R u56 Z2841 56),(R (R Z7260 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1358 u94 94),(R (R Z5078 u78 78) u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2246 43),Z5717,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3117 45),(R (R Z7458 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z611,(R (R (R Z4501 u27 27) u91 91) u124 124),Z611,Z611⟩,⟨Z1779,Z5197,Z1779,Z1779⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6574 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3372,(R (R Z7779 u30 30) u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),(R Z4556 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1861,(R (R Z5253 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2514 113),(R Z6765 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z3660,Z178,Z178⟩,⟨(R u87 Z969 87),(R (R Z4826 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1992,(R (R Z5448 u27 27) u91 91),Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3875,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4997 u27 27) u91 91),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5661 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2949,(R Z7328 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z489,Z4231,Z489,Z489⟩,⟨(R Z1516 u94 94),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(R Z5767 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7541,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z773,Z4656,Z773,Z773⟩,⟨Z1881,(R Z5275 u96 96),Z1881,Z1881⟩,⟨(R u49 Z2532 49),(R (R Z6830 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R Z4849 u96 96),Z1023,Z1023⟩,⟨Z2041,(R Z5485 u124 124),Z2041,Z2041⟩,⟨Z2768,(R (R Z7073 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z360,(R (R Z4003 u27 27) u91 91),Z360,Z360⟩,⟨Z1279,(R Z5019 u96 96),Z1279,Z1279⟩,⟨(R u43 Z2212 43),(R (R Z5679 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2982,(R Z7372 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z525 43),(R Z4431 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64),(R (R Z5151 u78 78) u96 96),(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),Z5806,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3239 128),Z7613,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z87,Z3517,Z87,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1930 109),(R Z5342 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),Z6875,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3767,Z262,Z262⟩,⟨(R Z1068 u23 23),Z4882,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u56 Z2059 56),(R (R Z5590 u27 27) u91 91),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2792 56),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4112 u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1336,(R Z5062 u78 78),Z1336,Z1336⟩,⟨(R u107 Z2233 107),(R (R (R Z5699 u27 27) u91 91) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),Z7408,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z594,(R (R Z4482 u27 27) u91 91),Z594,Z594⟩,⟨Z1755,(R Z5172 u78 78),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6314 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,(R Z7756 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z146,Z3616,Z146,Z146⟩,⟨Z923,(R Z4774 u96 96),Z923,Z923⟩,⟨Z1972,(R Z5375 u96 96),Z1972,Z1972⟩,⟨Z2648,(R Z6926 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z296,Z3833,Z296,Z296⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z4942 u96 96),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2082,(R (R Z5614 u96 96) u124 124),Z2082,Z2082⟩,⟨(R (R u56 Z2861 56) u64 64),Z7272,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z455,(R Z4166 u78 78),Z455,Z455⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R Z5083 u78 78),(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u43 Z2250 43),Z5725,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3125 45),Z7475,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z615,(R (R Z4505 u27 27) u91 91),Z615,Z615⟩,⟨Z1784,(R (R Z5210 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u128 Z2480 128),(R (R Z6586 u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3382,(R (R Z7785 u30 30) u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4563 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1866,(R Z5258 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2518 113),(R Z6774 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z184,Z3674,Z184,Z184⟩,⟨Z992,Z4831,Z992,Z992⟩,⟨Z1996,(R (R Z5453 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3879,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5002 u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2177,(R (R (R Z5665 u27 27) u91 91) u96 96),Z2177,Z2177⟩,⟨Z2958,(R (R Z7356 u16 16) u28 28),Z2958,Z2958⟩⟩,⟨⟨Z501,(R (R Z4265 u27 27) u91 91),Z501,Z501⟩,⟨Z1575,(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R Z5773 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3186 128),Z7557,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,(R Z4700 u124 124),Z808,Z808⟩,⟨Z1885,Z5279,Z1885,Z1885⟩,⟨(R u113 Z2552 113),(R Z6845 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3733,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1028 88),Z4858,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2047,Z5492,Z2047,Z2047⟩,⟨Z2778,(R (R Z7098 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4016,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1301 u91 91),Z5023,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2217 43),(R (R (R Z5684 u27 27) u91 91) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2992,(R Z7379 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4469 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R Z5156 u78 78) u96 96),(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z5994 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3246 128),(R (R Z7701 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1953,(R (R Z5355 u27 27) u91 91),Z1953,Z1953⟩,⟨(R u113 Z2612 113),Z6895,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1076,(R (R (R Z4909 u27 27) u78 78) u91 91),Z1076,Z1076⟩,⟨(R u56 Z2063 56),(R (R (R Z5595 u27 27) u91 91) u124 124),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2827,(R (R Z7206 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u88 Z395 88),(R Z4124 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1343,(R Z5066 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2238 107),(R (R (R Z5706 u27 27) u91 91) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7444 u28 28) u30 30) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4489 u27 27) u91 91),Z602,Z602⟩,⟨Z1770,(R Z5177 u78 78),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6368 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3328,(R Z7763 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z930,Z4783,Z930,Z930⟩,⟨Z1979,(R Z5381 u96 96),Z1979,Z1979⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6937 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1127,(R Z4963 u124 124),Z1127,Z1127⟩,⟨Z2090,(R Z5629 u124 124),Z2090,Z2090⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7298 u16 16) u30 30) u94 94),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4178 u78 78) u124 124),Z466,Z466⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5091 u78 78),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u107 Z2270 107),Z5736,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3141 109),Z7483,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4510 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1819 107),(R (R Z5235 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),(R (R Z6595 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3388,(R (R Z7791 u30 30) u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),(R Z4588 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,(R Z5265 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2523 49),Z6785,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3682,Z188,Z188⟩,⟨(R (R Z1015 u24 24) u28 28),(R (R Z4840 u27 27) u91 91),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z2020,Z5459,Z2020,Z2020⟩,⟨Z2734,Z7023,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z343 87),Z3883,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z5009 u124 124),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2200,(R (R (R Z5670 u27 27) u91 91) u96 96),Z2200,Z2200⟩,⟨Z2962,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4324 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5141 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2322 109),(R Z5778 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3209 u94 94),(R Z7592 u28 28),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4735,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1889,(R Z5295 u124 124),Z1889,Z1889⟩,⟨(R u113 Z2556 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1032 88),(R Z4863 u96 96),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2051,Z5498,Z2051,Z2051⟩,⟨(R Z2782 u120 120),(R Z7132 u28 28),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u88 Z382 88),Z4048,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1306 u91 91),Z5034,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2224 43),(R (R Z5688 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2996 u124 124),(R Z7386 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z565,(R (R (R Z4473 u27 27) u91 91) u96 96),Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5160 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2338 45),(R (R Z6068 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R (R (R Z7735 u28 28) u30 30) u94 94),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,(R Z4761 u78 78),Z904,Z904⟩,⟨Z1962,(R (R (R Z5360 u27 27) u91 91) u124 124),Z1962,Z1962⟩,⟨Z2626,(R (R Z6908 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z272,Z3825,Z272,Z272⟩,⟨Z1093,(R Z4920 u78 78),Z1093,Z1093⟩,⟨Z2067,Z5599,Z2067,Z2067⟩,⟨(R u87 Z2831 87),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z401,(R (R (R Z4142 u27 27) u78 78) u91 91),Z401,Z401⟩,⟨Z1353,(R Z5071 u78 78),Z1353,Z1353⟩,⟨Z2242,(R Z5710 u96 96),Z2242,Z2242⟩,⟨Z3105,(R (R Z7454 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z607,(R (R Z4493 u27 27) u91 91),Z607,Z607⟩,⟨Z1774,(R Z5182 u78 78),Z1774,Z1774⟩,⟨Z2435,(R (R Z6498 u30 30) u94 94),Z2435,Z2435⟩,⟨Z3352,(R (R Z7774 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z163,Z3637,Z163,Z163⟩,⟨Z934,Z4792,Z934,Z934⟩,⟨Z1984,(R (R Z5431 u27 27) u91 91),Z1984,Z1984⟩,⟨(R (R Z2679 u120 120) u124 124),Z6953,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z315,Z3861,Z315,Z315⟩,⟨(R u88 Z1137 88),(R Z4988 u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z2099 u120 120),(R Z5650 u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2921 113),(R Z7304 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,(R Z4188 u78 78),Z475,Z475⟩,⟨(R Z1490 u30 30),(R Z5100 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2277 107),(R Z5754 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3150 109),(R Z7526 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4520,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z5240,Z1837,Z1837⟩,⟨(R u113 Z2506 113),Z6618,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3394,Z7798,Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40360 ok40360)
