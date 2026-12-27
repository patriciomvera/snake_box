import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s12428 : Store4 := (node (node (node (node (node (lf 1106053) (lf 105565935583414) (lf 8523800631) (lf 13691781196)) (node (lf 7600770206283894702214) (lf 100949364644900102929432590) (lf 3416479) (lf 138551887904840)) (node (lf 10671579283) (lf 15101272217) (lf 112163273834572) (lf 87970862792724)) (node (lf 133603213615283) (lf 7047258181) (lf 927847086555775000) (lf 133603213615283))) (node (node (lf 10000343173) (lf 125908377215173) (lf 14093884496544902529118) (lf 837768495193604148)) (node (lf 7674566190327676371080) (lf 6510223437) (lf 123158389719136) (lf 1004396184787566604)) (node (lf 88521357598865) (lf 1810587) (lf 138553499082848) (lf 130852622024760)) (node (lf 7852171285) (lf 15503777959) (lf 138550545121308) (lf 7852171285))) (node (node (lf 13356032135) (lf 99135754527527676485877768) (lf 3473695) (lf 954868686333313078)) (node (lf 810731505810817156) (lf 9003002018649834406084) (lf 13087260700) (lf 1071979316391034894)) (node (lf 125906229502117) (lf 14832804045) (lf 138550680092726) (lf 125906229502117)) (node (lf 1107986125593821334) (lf 1135037413930598604) (lf 102265185058846) (lf 1107986125593821334))) (node (node (lf 95117487743115) (lf 1679437) (lf 3424599) (lf 1135023666812846138)) (node (lf 12282224791) (lf 2023635) (lf 107215270101046) (lf 130856849883192)) (node (lf 129753983303844) (lf 942183) (lf 138548665876504) (lf 129753983303844)) (node (lf 3959857181) (lf 893009) (lf 1135023664933797918) (lf 3959857181)))) (node (node (node (lf 1597573) (lf 12953575585) (lf 16577880247) (lf 2064576)) (node (lf 927828394254614662) (lf 8191291231262545068174) (lf 3441023) (lf 1135030265627541588)) (node (lf 12550627467) (lf 761931) (lf 116561320345684) (lf 1071938082557067284)) (node (lf 8929061900174174208146) (lf 15638241477) (lf 7822347312344609701912) (lf 8929061900174174208146))) (node (node (lf 13221601413) (lf 8412634141899923931268) (lf 115457101795695841518534718) (lf 954868686199095348)) (node (lf 12013707411) (lf 114912858284177) (lf 878301993096364056) (lf 1004407179904008204)) (node (lf 123708011454609) (lf 1728667) (lf 138548666826776) (lf 8781505956480817807402)) (node (lf 134702322458773) (lf 16040960235) (lf 138550947823644) (lf 134702322458773))) (node (node (lf 110511187370119) (lf 128106595131529) (lf 3277113) (lf 1135030263614275638)) (node (lf 954862087250813060) (lf 729159) (lf 138549405138974) (lf 122606956314666)) (node (lf 126456052375714) (lf 794719) (lf 112163072114764) (lf 126456052375714)) (node (lf 171527639564312) (lf 1040495) (lf 16912728094) (lf 171527639564312))) (node (node (lf 112709673787525) (lf 130306155323589) (lf 3440993) (lf 954873085050912840)) (node (lf 10330573011789929414664) (lf 1826967) (lf 138551552819254) (lf 1071979320820219984)) (node (lf 516139) (lf 1876163) (lf 12886147096) (lf 516139)) (node (lf 69823216705591) (lf 2007157) (lf 2064556) (lf 69823216705591)))) (node (node (node (lf 1204363) (lf 1614019) (lf 8523833403) (lf 13825458254)) (node (lf 88520417992841) (lf 1712209) (lf 107212585435160) (lf 1004393985495842824)) (node (lf 10551960982613777399822) (lf 679963) (lf 13087801470) (lf 801730904363253796)) (node (lf 3557187621) (lf 15906676901) (lf 138548666679320) (lf 3557187621))) (node (node (lf 7231862348606289805445) (lf 13893181639) (lf 16913268928) (lf 1135030263480057908)) (node (lf 46732801187861) (lf 696403) (lf 107214597963804) (lf 1071979316256817164)) (node (lf 1008911880453030032) (lf 9224371956932425629850) (lf 1573008) (lf 1008911880453030032)) (node (lf 134152566636692) (lf 16040943819) (lf 138552290164764) (lf 134152566636692))) (node (node (lf 900803497552822404) (lf 8560262142083443769480) (lf 3260741) (lf 927847088837476410)) (node (lf 3691241495) (lf 974919) (lf 1597632) (lf 1004396186398179364)) (node (lf 129205167038635) (lf 1843423) (lf 16913006736) (lf 129205167038635)) (node (lf 105015911211163) (lf 16040935654) (lf 7822257243650597011486) (lf 105015911211163))) (node (node (lf 87420906365067) (lf 8117504253868195217548) (lf 3539297) (lf 112163071967308)) (node (lf 7969714099905612644488) (lf 6510288981) (lf 918841538850160698) (lf 1071944681774759950)) (node (lf 319503) (lf 1892547) (lf 864790094702608408) (lf 319503)) (node (lf 4228309023) (lf 16980549845) (lf 12214845494) (lf 4228309023)))) (node (node (node (lf 7158066364012550996100) (lf 46734412161093) (lf 16846315707) (lf 2064510)) (node (lf 114908697043081) (lf 5436465225) (lf 107214598701110) (lf 1004384090159480844)) (node (lf 8191210140627843104918) (lf 104576584825608356753915930) (lf 138552291123278) (lf 1071950180540858410)) (node (lf 3825639445) (lf 16577798375) (lf 1572892) (lf 3825639445))) (node (node (lf 13355786375) (lf 8486430125394151096454) (lf 3424537) (lf 1135009372893036598)) (node (lf 99516071190661) (lf 1728659) (lf 116559171977244) (lf 1004396184921784334)) (node (lf 1400995) (lf 6510321693) (lf 2064528) (lf 1400995)) (node (lf 105015642841239) (lf 1941613) (lf 138553498271772) (lf 105015642841239))) (node (node (lf 13624270987) (lf 15772262603) (lf 3359055) (lf 1135017069742981178)) (node (lf 12282175639) (lf 1827033) (lf 105565197197364) (lf 1004407181917274154)) (node (lf 130303739125925) (lf 12986944728738600517712) (lf 900803493189877784) (lf 130303739125925)) (node (lf 1126004372998078634) (lf 131407344877774) (lf 900806795349000222) (lf 1126004372998078634))) (node (node (lf 113810124972175) (lf 8707854109071898083468) (lf 3277173) (lf 116561118478420)) (node (lf 972865490711117960) (lf 6510288921) (lf 138551552852026) (lf 1071934784022183950)) (node (lf 909327) (lf 1990851) (lf 864793393237540888) (lf 909327)) (node (lf 106115691405495) (lf 139104664461525) (lf 123157785346106) (lf 106115691405495))))) (node (node (node (node (lf 1138821) (lf 105565935583390) (lf 2023667) (lf 13825998926)) (node (lf 927820697673220230) (lf 100949364644899552838074382) (lf 3359103) (lf 8265069198701746569292)) (node (lf 10671579275) (lf 1777865) (lf 113262583898190) (lf 1098966279941685268)) (node (lf 102816619585683) (lf 7315693605) (lf 954868684320047128) (lf 102816619585683))) (node (node (lf 11074084997) (lf 117111478853765) (lf 14093884496544902398014) (lf 900825490670551092)) (node (lf 936836693155233932) (lf 6510223433) (lf 16913031312) (lf 1004400582834143244)) (node (lf 106113677910169) (lf 1827019) (lf 123158389571680) (lf 134151156957240)) (node (lf 99517816152213) (lf 1908841) (lf 138550679355420) (lf 99517816152213))) (node (node (lf 1122313) (lf 128106595147973) (lf 3490079) (lf 138551351492662)) (node (lf 954846693886673028) (lf 8117540287063797563540) (lf 107215269904414) (lf 1071972719723921428)) (node (lf 810742502000967812) (lf 16980353237) (lf 105565599694906) (lf 810742502000967812)) (node (lf 1107989974220062870) (lf 1135037413930598572) (lf 12886196254) (lf 1107989974220062870))) (node (node (lf 112709673787531) (lf 100344827939109294114947140) (lf 3391835) (lf 954865384040333370)) (node (lf 12282159239) (lf 1728663) (lf 900827140072210486) (lf 1071979319612260414)) (node (lf 129753983303820) (lf 1892581) (lf 86871619387416) (lf 129753983303820)) (node (lf 21206876212) (lf 1990771) (lf 1135030262003662878) (lf 21206876212)))) (node (node (node (lf 1138823) (lf 12953567392) (lf 16577781943) (lf 1572990)) (node (lf 79724190736521) (lf 8781650092566125297806) (lf 3473791) (lf 138552693211220)) (node (lf 10478164980977407000588) (lf 1007709) (lf 123158390112352) (lf 8781505944386189901844)) (node (lf 8929061901273685835922) (lf 15638241445) (lf 1135023664531144728) (lf 8929061901273685835922))) (node (node (lf 11074183301) (lf 8412670170696942895236) (lf 2072801) (lf 138551351476276)) (node (lf 1220629) (lf 114912724066449) (lf 107215269855256) (lf 1004410478438940684)) (node (lf 1008894837821472912) (lf 2056395) (lf 10604380190) (lf 1008894837821472912)) (node (lf 99517749035156) (lf 16846266603) (lf 116561118134300) (lf 99517749035156))) (node (node (lf 84122371432581) (lf 128107132035209) (lf 3277117) (lf 138550679945270)) (node (lf 1237015) (lf 974937) (lf 138551552622622) (lf 122608298491966)) (node (lf 126455045701766) (lf 778319) (lf 113262583742542) (lf 126455045701766)) (node (lf 1531963) (lf 909391) (lf 10604232734) (lf 1531963))) (node (node (lf 112711552868493) (lf 130306960662733) (lf 3473761) (lf 927853686309896268)) (node (lf 10330573028832560988180) (lf 2023575) (lf 107214598553654) (lf 1071984269629177960)) (node (lf 352271) (lf 1876131) (lf 123155503644696) (lf 352271)) (node (lf 4228341791) (lf 1675403390463279156) (lf 102266795671606) (lf 4228341791)))) (node (node (node (lf 1597579) (lf 1630403) (lf 16980599027) (lf 14228111444)) (node (lf 114908697059465) (lf 53331750412365) (lf 13087408156) (lf 1004396184519131144)) (node (lf 10551960982613777367054) (lf 1007691) (lf 954873085252239432) (lf 90170691354660)) (node (lf 3557187605) (lf 16443547813) (lf 1008893184392282140) (lf 3557187605))) (node (node (lf 4764803079) (lf 15503794375) (lf 3178761) (lf 138550545727540)) (node (lf 99516071190675) (lf 1745107) (lf 13087801372) (lf 122606285078542)) (node (lf 303139) (lf 1810525) (lf 13691387980) (lf 303139)) (node (lf 1499191) (lf 16040943787) (lf 1008922871206674460) (lf 1499191))) (node (node (lf 9597722763) (lf 1663051) (lf 3162439) (lf 954868686601748538)) (node (lf 10268893331) (lf 581655) (lf 1597566) (lf 1071979317867429924)) (node (lf 1053936882281627786) (lf 1827023) (lf 138552693358676) (lf 1053936882281627786)) (node (lf 138001528610987) (lf 131407344877774) (lf 1135009371282423838) (lf 138001528610987))) (node (node (lf 113809185431691) (lf 8707800064226900869260) (lf 3285391) (lf 954876383585796174)) (node (lf 972865490711134356) (lf 5973385289) (lf 954865386523361338) (lf 8781397854696597929998)) (node (lf 909351) (lf 1892515) (lf 864791194214252568) (lf 909351)) (node (lf 8523341879) (lf 16980549813) (lf 12886425658) (lf 8523341879)))) (node (node (node (lf 2483101701) (lf 97926681079912863791333380) (lf 16846250171) (lf 6863008549512073887796)) (node (lf 114909770817677) (lf 6510223439) (lf 107214867136570) (lf 122606285062156)) (node (lf 8191210140627843104910) (lf 1827037) (lf 1008922877850550356) (lf 97867272749106)) (node (lf 7852204085) (lf 15638257863) (lf 13825064988) (lf 7852204085))) (node (node (lf 11208351879) (lf 1646665) (lf 3391773) (lf 900825490804768822)) (node (lf 117108257235077) (lf 1744981) (lf 116561319460892) (lf 1004407180038225934)) (node (lf 1466531) (lf 6241820749) (lf 105565197041716) (lf 1466531)) (node (lf 855784546461073558) (lf 139104127639725) (lf 123153758814236) (lf 855784546461073558))) (node (node (lf 13624500363) (lf 13758980235) (lf 3457359) (lf 1135019268766269498)) (node (lf 10671546515) (lf 2023641) (lf 900818892459933748) (lf 1004417077522071594)) (node (lf 130303739125901) (lf 12986944728738600517712) (lf 918817891967795224) (lf 130303739125901)) (node (lf 1126004372998078618) (lf 909421) (lf 1135019266887221278) (lf 1126004372998078618))) (node (node (lf 113810124955787) (lf 44535523139599) (lf 3449251) (lf 7600977402648716738632)) (node (lf 2080612379) (lf 14564368585) (lf 107214866989114) (lf 8781505941087655018510)) (node (lf 2886000655) (lf 1990819) (lf 1135009370879770648) (lf 2886000655)) (node (lf 106115691405471) (lf 139104664330421) (lf 16912957498) (lf 106115691405471))))) (node (node (node (node (lf 1204357) (lf 105565935550622) (lf 2023655) (lf 14228652116)) (node (lf 927828394321764490) (lf 113813078204559) (lf 3383707) (lf 1135023668020805708)) (node (lf 12550660251) (lf 14564270233) (lf 113262785462350) (lf 765693304271880212)) (node (lf 133603213631667) (lf 7852564549) (lf 138551351246872) (lf 133603213631667))) (node (node (lf 13221568645) (lf 125908377247941) (lf 14093884496544365527102) (lf 918839889180065844)) (node (lf 936836693155217544) (lf 114912858317001) (lf 13087408254) (lf 122604942196748)) (node (lf 106113677910161) (lf 2056415) (lf 16913031294) (lf 1071961175657136190)) (node (lf 134702322573477) (lf 15638257865) (lf 954865381221548060) (lf 134702322573477))) (node (node (lf 1188989884648439812) (lf 114912455598217) (lf 3522847) (lf 105565331111990)) (node (lf 954862087250813074) (lf 9003002018649834406036) (lf 900827138461597726) (lf 122606553661476)) (node (lf 1026915284114751620) (lf 16980353229) (lf 138550948528186) (lf 1026915284114751620)) (node (lf 31339772813337) (lf 1957999) (lf 113260301500446) (lf 31339772813337))) (node (node (lf 112711552835723) (lf 114912724082885) (lf 3375457) (lf 1135030263882711098)) (node (lf 1253401) (lf 1827015) (lf 918841538581725238) (lf 1062972121565462608)) (node (lf 129753983254668) (lf 1925349) (lf 1134993977716752408) (lf 129753983254668)) (node (lf 1564735) (lf 16443662515) (lf 138549069332510) (lf 1564735)))) (node (node (node (lf 1204359) (lf 565315) (lf 2007273) (lf 123158724870216)) (node (lf 88520417992845) (lf 8781650092566125265038) (lf 3506559) (lf 138553498517600)) (node (lf 10551960965571011592206) (lf 761883) (lf 16913006755) (lf 8781587009179482718228)) (node (lf 1482805) (lf 16443613413) (lf 954846692342661144) (lf 1482805))) (node (node (lf 13221666949) (lf 5302198343) (lf 2072769) (lf 105565196894260)) (node (lf 29139004497941) (lf 1008921229322190992) (lf 107212585287704) (lf 1004417075508805644)) (node (lf 1008911880453079192) (lf 1663131) (lf 138549069479966) (lf 1008911880453079192)) (node (lf 134152566751396) (lf 15906726091) (lf 138551887462428) (lf 134152566751396))) (node (node (lf 110511187370117) (lf 8560262142083443769540) (lf 3547567) (lf 900825491073204282)) (node (lf 2080579607) (lf 729111) (lf 107212987940894) (lf 130856850292846)) (node (lf 1035927981061849222) (lf 1040479) (lf 116561118625876) (lf 1035927981061849222)) (node (lf 3959840811) (lf 8523735119) (lf 1135006072747491358) (lf 3959840811))) (node (node (lf 1171471) (lf 130306960629957) (lf 3490145) (lf 954875284074168396)) (node (lf 88520954912905) (lf 9076798002143725928598) (lf 105565599850554) (lf 1071986468652433516)) (node (lf 909355) (lf 1925351) (lf 16912678936) (lf 909355)) (node (lf 8523341883) (lf 16980549875) (lf 12886392886) (lf 8523341883)))) (node (node (node (lf 1335443) (lf 1663171) (lf 16980599019) (lf 16913268832)) (node (lf 114909770817679) (lf 5436465229) (lf 107212988088350) (lf 1071979315988381704)) (node (lf 86441664369572064459407374) (lf 614427) (lf 138551888470088) (lf 1098968479770247204)) (node (lf 7852171315) (lf 15369543845) (lf 138549068546076) (lf 7852171315))) (node (node (lf 9597689991) (lf 13490512007) (lf 3211529) (lf 864793395250806838)) (node (lf 117108257235091) (lf 1728707) (lf 109964249595932) (lf 1004392886386851854)) (node (lf 1351843) (lf 6510321749) (lf 13825605710) (lf 1351843)) (node (lf 31339772796967) (lf 16846250155) (lf 138552692867100) (lf 31339772796967))) (node (node (lf 10403045515) (lf 5302231115) (lf 3424585) (lf 105565599547450)) (node (lf 10671562903) (lf 974871) (lf 819754099167117364) (lf 1004396186532397094)) (node (lf 1053944578863022218) (lf 1826975) (lf 16912613502) (lf 1053944578863022218)) (node (lf 102816351084699) (lf 16040935630) (lf 954868684722700318) (lf 102816351084699))) (node (node (lf 87420906365063) (lf 8707854109071898132620) (lf 3482023) (lf 113262583595086)) (node (lf 972861642219094152) (lf 5973385241) (lf 954870335869190202) (lf 8781415869095107444750)) (node (lf 516111) (lf 1925315) (lf 7822239225953552613400) (lf 516111)) (node (lf 69823216672799) (lf 16443547861) (lf 112162668904506) (lf 69823216672799)))) (node (node (node (lf 4630585349) (lf 117111747322053) (lf 1135045111048913082) (lf 864791196093300788)) (node (lf 114909770817673) (lf 53331750395977) (lf 12886237328) (lf 1004392886252634124)) (node (lf 8191210140627843072142) (lf 1810635) (lf 138552693514324) (lf 1071954578587369522)) (node (lf 3557072917) (lf 15638257831) (lf 15033171996) (lf 3557072917))) (node (node (lf 13355835527) (lf 40136939708425) (lf 3359007) (lf 918839889314283574)) (node (lf 117110136316053) (lf 102762089264516544363790356) (lf 123158389325852) (lf 1004417075643023374)) (node (lf 1315079680977813508) (lf 6241820701) (lf 138550545874996) (lf 1315079680977813508)) (node (lf 1107989974220161190) (lf 139104127590573) (lf 16912465948) (lf 1107989974220161190))) (node (node (lf 7453250302387237781643) (lf 13893197963) (lf 3391829) (lf 7822347331036307374138)) (node (lf 12282159251) (lf 1777815) (lf 927840490224205876) (lf 1062972119015325738)) (node (lf 130303739076749) (lf 1585320401457348696) (lf 954846689523630104) (lf 130303739076749)) (node (lf 1126004372998013082) (lf 909393) (lf 1135020366398865438) (lf 1126004372998013082))) (node (node (lf 113810124955783) (lf 100949364644900102929465414) (lf 3187075) (lf 8265060189303468556360)) (node (lf 3959660571) (lf 1777877) (lf 109964049014856) (lf 738678309751390228)) (node (lf 102816619602099) (lf 1597603) (lf 900825488791502872) (lf 102816619602099)) (node (lf 106115691372703) (lf 9298262528114529304756) (lf 12483280954) (lf 106115691372703))))) (node (node (node (node (lf 1335429) (lf 105015844192414) (lf 2023607) (lf 15033958496)) (node (lf 927828394321764486) (lf 8781650092566125297862) (lf 3408255) (lf 138552156340300)) (node (lf 12550627475) (lf 1777817) (lf 116561118781524) (lf 855765297222058004)) (node (lf 8929043885775664726162) (lf 16443580645) (lf 105563317846040) (lf 8929043885775664726162))) (node (node (lf 10000375941) (lf 117111747289221) (lf 14093884494345342271550) (lf 927847088434823220)) (node (lf 10403094675) (lf 114912858316945) (lf 13087473688) (lf 950363984375562252)) (node (lf 106113677861009) (lf 1826971) (lf 105563317993496) (lf 8781505954281794551846)) (node (lf 134702322573461) (lf 128108541542600) (lf 1008908577555300380) (lf 134702322573461))) (node (node (lf 84122371432583) (lf 128107668906181) (lf 3260709) (lf 1135023666544410678)) (node (lf 954862087049461892) (lf 9002984002601856041108) (lf 954870333990141982) (lf 122606687879206)) (node (lf 1026919682161262724) (lf 1135030266232471756) (lf 109964048859208) (lf 1026919682161262724)) (node (lf 171527639580724) (lf 8523735119) (lf 123155906297886) (lf 171527639580724))) (node (node (lf 95117487743109) (lf 130305886871749) (lf 3408225) (lf 138550948380730)) (node (lf 31337759285257) (lf 2023647) (lf 1008913531129298998) (lf 1071972723750453328)) (node (lf 352295) (lf 1990885) (lf 102264782405656) (lf 352295)) (node (lf 34638576148511) (lf 9224480056519836713138) (lf 1573036) (lf 34638576148511)))) (node (node (node (lf 1597575) (lf 581699) (lf 135256306680024) (lf 123159127523406)) (node (lf 114908697059469) (lf 8781650092016033906830) (lf 3539327) (lf 1004379691844468744)) (node (lf 10551960982613777399830) (lf 1007699) (lf 16913031360) (lf 8781713109969049321492)) (node (lf 3825639475) (lf 15906676933) (lf 1135030261601009688) (lf 3825639475))) (node (node (lf 13221798021) (lf 98531217785703672605851654) (lf 1843393) (lf 1135023666410192948)) (node (lf 46731190542357) (lf 1008921229322158224) (lf 100066497314844) (lf 1044957718492545036)) (node (lf 1008911880453079184) (lf 2056347) (lf 12483428410) (lf 1008911880453079184)) (node (lf 134152566751380) (lf 15906726059) (lf 1008919572671741980) (lf 134152566751380))) (node (node (lf 110511187435657) (lf 7969930299079227113608) (lf 3195205) (lf 918839889582719034)) (node (lf 3691192343) (lf 680007) (lf 1573027) (lf 1004393987374891044)) (node (lf 102815948431499) (lf 778271) (lf 123158188392544) (lf 102815948431499)) (node (lf 105015911276715) (lf 131407344877774) (lf 1135007172259135518) (lf 105015911276715))) (node (node (lf 5301854223) (lf 8707854109071898132676) (lf 3514795) (lf 1008918479602712652)) (node (lf 720660063086346376) (lf 1777753) (lf 107215270133818) (lf 1099009165928333422)) (node (lf 516135) (lf 1990887) (lf 10201579544) (lf 516135)) (node (lf 69823216705567) (lf 139104664576181) (lf 16912924726) (lf 69823216705567)))) (node (node (node (lf 1597587) (lf 1613893) (lf 16980598971) (lf 15033417824)) (node (lf 88520417976457) (lf 53331750412361) (lf 107214464483380) (lf 1004380791624548364)) (node (lf 8191075032088930599054) (lf 1007643) (lf 112163273293900) (lf 1071947981517602854)) (node (lf 3825639461) (lf 16040927463) (lf 12482723868) (lf 3825639461))) (node (node (lf 11208302727) (lf 13893165191) (lf 3408153) (lf 7822257256844736544822)) (node (lf 117110136283283) (lf 1990867) (lf 112163272884252) (lf 1004393985898496014)) (node (lf 1368227) (lf 6510321741) (lf 15033565280) (lf 1368227)) (node (lf 105015642841255) (lf 15772246187) (lf 116556688949276) (lf 105015642841255))) (node (node (lf 11476787339) (lf 13893214411) (lf 3391821) (lf 7822320309438543102010)) (node (lf 10268893319) (lf 103367511432038938879508502) (lf 837768497676632116) (lf 1004407181648838694)) (node (lf 95119232770189) (lf 1843297) (lf 10200776728) (lf 95119232770189)) (node (lf 855786745484361882) (lf 16040902862) (lf 1135017067863932958) (lf 855786745484361882))) (node (node (lf 113809185431687) (lf 8707854107422429315212) (lf 3195253) (lf 138552693751892)) (node (lf 972865490711134344) (lf 6510288969) (lf 138550948683834) (lf 8781451897892126474254)) (node (lf 909375) (lf 1925283) (lf 1135007171856482328) (lf 909375)) (node (lf 8523341855) (lf 16443416757) (lf 113262180548666) (lf 8523341855)))) (node (node (node (lf 4630683653) (lf 112713432342661) (lf 1139548161054703836) (lf 864793395116589108)) (node (lf 720655664502898824) (lf 5436448841) (lf 13087801488) (lf 1004393985764278284)) (node (lf 8191210140077751713934) (lf 2056413) (lf 138552693776468) (lf 1098976176351641650)) (node (lf 7852171301) (lf 16040911015) (lf 2064412) (lf 7852171301))) (node (node (lf 11208417415) (lf 57729796874249) (lf 3440927) (lf 927847088569040950)) (node (lf 117110136283269) (lf 102762974726248130400632852) (lf 16913031196) (lf 1062972117136277518)) (node (lf 99517413499013) (lf 6241755165) (lf 105565331259446) (lf 99517413499013)) (node (lf 1107989974220161174) (lf 139104127393965) (lf 100066161770526) (lf 1107989974220161174))) (node (node (lf 1155085) (lf 8634004080183119200394) (lf 3359063) (lf 8265096210403906191418)) (node (lf 10671546503) (lf 1728711) (lf 98966986276916) (lf 1071979318270083114)) (node (lf 95119165653132) (lf 1585320401457348688) (lf 1008889885857382424) (lf 95119165653132)) (node (lf 1126002723126591642) (lf 893033) (lf 927828393113272350) (lf 1126002723126591642))) (node (node (lf 711647915559436422) (lf 100949364644900102929465358) (lf 3219847) (lf 8265069196502723313736)) (node (lf 3959676955) (lf 14564368537) (lf 109964250579016) (lf 801728704534691860)) (node (lf 133602945179827) (lf 8929278100447367282850) (lf 918839887301017624) (lf 133602945179827)) (node (lf 105015911309471) (lf 2023543) (lf 13423345736) (lf 105015911309471))))))
set_option maxRecDepth 524288 in
private def p12428 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xafe19a82be8f97095409e47c982be0ea40b2439b884e1d641ad439987360e6417640c981920d6a3e3c079022d1f1610c82bc82a7000c0a9448382a20dfa214c0ad085103ae05680ea8193120c23240c58192001406247c3815e10a23cac1f70f2907163968443091a07d4200876a81d7071407547c18ea211923dfc21506611ef6037810c8f77032c0df47b9866a0d6a3dbc43d0e5d1ed607c842685bb0b7416d81f90ea51d8e08287628f6703fc0f784110e8d1ec61c782288e5b03ec39647af81f6043a11cc23905d91dfe068877e8f5b036407b47ab84620a1a3d4c46d06bd0bae17580f2853b0cd4178829d04321e723cfc07700310afe3cf82be86570cac20f479b845a1e6a235c45b08d51e6606a80f683cf079c07f879686570cac13b477f81fe1e621d1c3e90efd090620783a3048105fe204817f056d1e9e18984208ea30ebc3ab87510e59047e082811e8f4b08c414447a384b609c21e1c38d0785096612c833081bb038c06e47a183ee1e023cfc45d08ce0d723cec2bd08ba119c1ad479b879609fa3ccc41103ce076239dc35b0e760afa3cac4850f27110c246876b8792109a3a4c25504f91ce619c8794890305f40dd447f88de1d9405f822888fb095c144447b879207cc2134477880e103a239c05100420094163446380420094161403981c600e41764225844a11ba06ec0dd0031118617f879288530d243b5434f86921ce210dc3350e9104461a78110841b083410d42bf85620afa1afc34906bd108e1a68422822b0d3c08a410d869e0432089c34f022510961a6842488430d342104283869a10a2140c34b050509fe1a5828084fb0d2c13e413d869609fa099c1330279115e23f8476889f11fc22742d788f60b5a18cc4810631114e2408456889311cc224422f88fa08ba18cc46306310b5e23082d6845f114c117435986920d623cbc0d1021f0d3c087479585f20d6e1a4835a8e830bec1a08740887f035408c4427869a109a110c34304410f9e09b843e875304e41d443d3873e0f4a1ebc13907ad051e09a81468457084411542b7856e0f9a0a2c1350289053609b814c829704dc0a54149826e0522161c2b305850b1e15982c684bf085412f4229842208a2144c353051108e6109823882ab04e40aa41538272054a145c35305150a1e1a98286851f0d4c1474189827606220c5c13b0315061e09d81868e5704ec395473381b21cca08ec3550239045e1aa811682330d5408c411b86aa046a3bcc1ff0ef10ef61aa83bc823f0d5408f423384660bb21fcc75b0031088615983f904411e4e07980f7016a1dc23adc3550eb51e460ff80e1037d11c61a4847080e301c403a801886bb0d241ae478f81f61dba242c34f019a043a20ac41508260dfa22ac47b08a9120e242834d0906108a3c6c34908e21e2e2328789890a120c3a5c41103da0d343a5478788220d340f4840108451e1619c841101fa07bc3a3c747059a0b2c0ec476986aa08c41548768858b0bfc16242bd85620af23a6c2fd0e991e0e09a81ac8f030ce407d844d869e1132162c3fb05891cb61a781f50e591dfe15880ab057d1dbe1a7876e88b3121422c4763882e1d823a6c2b30e991d06159876285830acc3a0422184420b023a6c3f10e990b16159834305891df606a83550242045c07b80f300e202cc3b8477b85660b120ecc34d03b11de61aa80e1020a047a3bbc343083d06f612b8330837706ec17581bc83b30764087477585fe03ca3a7c3550e9d1dce027873c8ee3012c023801888bf121422f82d68ea30c5c3a8419183221c4a23ac48b08b711d422d476f83e21cb2162c0bd05891db61a681f70e950d6617b82a306b117a603c87368bcf179c21685e88e630d540fd87308e9b0d0c162447186721d32226c74d019a11c40878445889a11123b5c33905f21d340758469087311ec21c475d880a100c1bf443d8eba10f23b4c07905111d9e159834105891d9615982c48ec70874160446f85660b02236c46f08d91d860be81da8ebf0c1c0794747869a1d1a3aec48508c91d1e1ae8465090a10f424187468e870c1c3a1475b820601c408b475988ca1d5e24284828eab101c070875382fa06fa3a8c34d080207d4211474f83fe0384398474d85f20d723a5c3c908491d1618387448e930ac417882bf0e761cba3a3c10f05aa108a3a2c12301aa03ca3a1c0d901e5110e23784428877120421d47418682087416143b387660f42084c4050211112e18182ec874311cc2254235846a0062136c2fb05d904261d082ec820f0424083801884cf09b413383308d4f01041764479872e0e9a1d6c47308f10eae1e0839587560eb4198431d842200bc1ca822884f3084401783950455050e09a814284e709e418e8272887f00ec0a543af890a10f2043c2d7087e11ec2304085810a002c04343a980ae0ebc0aa428d873e0ea41ec424786a60a32121c24704860bb21e9c3b307a5106e35386a905d9106620d841906fd1cfe08180188e7b0c1407b473b88ce1176240845c8e730ce4085835b08761204233473786a608c412b82a505110a36118828c8e6b105c20f43d7876605521eac3d706da0f52399c30701ed076621180f9888611bc24640ef81f20b7407741d783b20cbc0eb43bd81b6040408f43bb87760ef41bf4731820a0462397c34905e20cd41ae472d81a2043a395c0a9030d) (ReplayFast.packedGroup 6 0x7e02b83d700761b8a00dc01b00be058c046801f0db102361a9816902de05dc36a828d0dbd0216200877e81030d4c1a883550c1e17142fb80810c2100ee0bb803a80cb0194042801b00be057a032c3550b86182c0fb808d011e1b2c0e78064811f042c047408d810a006c02f8353064e0c9417382e906aa170c301853102be01940ed808d01da042e1a986030c160f341aa85c300de0d4430383d505361b0404a86e881db070403787df0d65039e0b886d681230f24308408f86a20d54097408d86aa0812042c06506a60c9c19282e705d20d542e1860b0c0602140d281df03b6081403783cd03821f7c04e86c0810b1664032808506a2181c18d82d90eca1814178833906aa170c30581af02fa1cfc2f6408589a20d4c301860b06aa170c0328141026a0c9c19282e705d2068c0ef81db056e0544102837f038201bc1e687df073e1b02032c5f306a2181c30583550b861e142cc403b82f205cc35d87df0dad007e0b683530dc6059c14686d680370d4c047809106a60f5404780e7031a019400d8133003e00ec0ad8447075a0e8422486ed07060f7c375840d0dde1b840d881ad03c602a40e383eb039606cc1f1818a807705840af835306aa042c0298089010a00ec04686c702ce1b22073c08f003e0d4c1aa80ed02c2057c085805301ce0224349803b02ce1a42085c35302160a3409586b902ce1ada095c16b0fc5042e36f816b0d81039e1a9835501cd03b6047810b02b61ac4347835306aa0a3434f81710d2e015c076410b811e007c1a9835102ca1f8434a86ed07be0f8437586e90496026415740ed806a0222047c0ed0216056c1a9835502f204b4042808f025504b61ed86be82570f741ed86e4821703b41a9835502da05cc0bc86d50d7200ec029808881db007c0af817302f21a7c3ef869681cf022c04240e581ca039c0fb85f081cf03941aa85be81cb0d540f981f10b9502ae05585fd03ee02ac1aa85c0815707b40f583550b95019600f80650da21f840b686d280cb007c34e80650fbe1ad404e81790da502761a983d280cb0d4c1aa80650d6a021404686c480cb05c4367401f803e055c03281cb013a0d4c30883550b9601bc34b80570fbe0f5c34f81730d61027600f815700ca072c1f382e505ce0ba41aa82d9013a07bc20d8209040502761a983550b8a0f34048c3d50d61019600f815707ce0d4c172835106aa0b6403286170c1e171c2fc8151079a01bc358869707b202141cb8091012a1abc34782510d5a08fc3064065803e055c0ac83e700ca0c9419380ab03b60d44174835506360b6407281f90c12107c0d4809d0be903961aa8209040902ae1928355063606940e7817d083e1aa430c85c903ea17ba032c06506a617dc1aa85c10a5e0254037869680cb0d4c2fb832306361ab413a815c803f0f9c193832506aa019435080e70086007c05581a301da077c3518533039a17042b380cd05f203a421b843b0b2e03ec19c810a803f019407386a107ce0d441aa801f025602440b58696803f0f9c03280e70636027434c818d06a60c8c1a880e5024e04b4356801f055a0abc1228276803f1a941a98351055a0abc13082690476092c35586af003e0e04106845108920722096c35306a214d414d8536813b0d4c1a88355025a04bc027809d0d5a181c07ac603052e17fa073c0650d420f9c193832501ce068c0ef86a3039a17ec21685f281cf1a94347835105d20b6434c80f501ce155c2b583390d4a1a84193832505ce0ba41aa85630346077c3518533039a17042fe85670be60be4104873f037e17aa2b1c327064a0d441aa8699025a039c10485630ade15ac0ee87b30acd17d607a812c8a671a84193832506a2077c35181cd0bf1057614985f481371194295406587ce01940ae835106aa18041a98351013614cc156835306aa021435e460180d604bc2cdc42d0a71026e04d808d0d7e0f8435e424987ee0922295c2f10f7101960b5806481031e142cd406582ba0f9c1a9835106aa1a6c0328081025e026c03586db0c0e025e30182930c01020619282e906360b6409380f50352107c29c406586a60d5404b86dd00ca14ac04086b88fc705c436a452b86a60d54295806f0a691b7604b86dd0a661b6a36ec35106a60ab2040c035010114ce1a983510a6e14d414985328d37057436e835106aa04ac04d83e10db50f9e34d81570d9205b41f386cc8fc30d4c1ea43e782d6059c35986c7073e0f9a3efc35306aa015c01d8088877b0ef410481168fbb0f34212467d87960a6c09e418787ca061a33dc2a10cf50a6614a82990cf919ee14d82a30cf51f6e17e834307e211ba124c307017a1d9c12482c6814f0bdc14b835a80ab029c02a80188fb315f43a0857e8faf0a6c1e387d508420b2c168835b08d609f23eac48b091a116c236827d05920d6a3e9c2ff009602ec07847d185ee0a8c0644249880e036420780f5045300941c4824904511f360d880a903151cee178873a8f8300b400c4309827a0c241ad47b5866e0a841ad402f805600bc161473f8f820d72396c31304f91c663b2846f015200b4060431f863e0c840ee42c183ea1ed439640df85f60b02014c16b02f21c62013c02700520b0a038c7cd00e21f3408e811b01be1cfa3e7c2f906b91f0e14d80c88f6f041408d47978f6e1e5a11bc0cd0f8501de11b807705111f3608080db0231)) (q (ReplayFast.packedGroup 6 0x4b429585048137026c28c8522825b14bc232835108f5026e29784650a3211ec04d8127060e14cc14d852b0a0a0d640ae82d304aa04b406c83cb0ee613143c284b4825b138c09684e485a71e1c14d852b078e0df41ac87d504aa0b4c25d84b700c612d2169c7850a26013c09682d3085a176a289c2110a261f6c28a4533885a1482297c7890a3211ec04d851b885a149204dc2110a16143c3ed8509066a026c27f812d0a0209540ae85108137142c108850f0fb6142419a809b0eae14bc28d84c28a5f0c1c1e584e10f0e144204dc50b052e026c284451b8f66144228cc42f0856143a282c339044112e619c8335044112c610885210fb6146a110c2110012005c009800f04421f6c25f40c187ee030223ec41708f912be17e8407047d12261dc872e88a30fdc228447b88f6141223ec355020a0baa228c2ff08a111ee21685188797101c1aa80e1047d0c3e1e586748003031c000830e88eb02f43ba44138536104a231c40103e609721f7c117065a1da20bfc3ef02fd114605e82c6881707e406c83db03060f7a1c7c17d090206fc205838e889b02f421e43e580da1de208cc0d50402046216ac6a705a9069e1f281a68323064438d4049809e1dcc02480ef01a61f02097c2f901d5047e098812f01aa047a225c3cd08221092209c3cd062f0c5c2954173880205ca0bfc41302fd05ce05383cd08ca11643ab87a702e5112605782bc849f0c0c1274447824a082a220c2fd08dd10f61fb830888770d0c198416f81aa04840b7443786ae10c2211c30707210b5e1fb82d6883f0cb419082ab043e01a4138432b83da0f34208828283770d141df832a83530e4c0d44137827604dc0dd40f983ee1db407c87ae8167034c059875e8837057c2f3405980b2020a206c1ff0ea90ff61d3840708950fee054872b03f206221f3c345077e1cd21f1c4590eae1d24168842087bf101c0df43dd85420d7a1edc7430e66008406343d786c60e741fe840e87a700d408e4323864612343a543bd8aa610b42a643b984ee11921dbc25906fd0ece2038752875b01040a543a1878e0e7e14d831784fe11920d0c3c90265012606b80490e79037e06f870103361c0a06fc19903421c8a03ac0d7024201d408b4063809e0c141a0821d01be0aac013824f016a08d403187a2834f069c3954147801a004404140038006015c193409d81f6027201ac30701ee03cc01a802100a900c609a8031028d0c5615c82b3018d06a60d4828c80571f240158269028e058c1b2831180ae0552187c00301050b5e17f877a84ff11643ab827e85ab042411c42d381aa048c39e427f84fe04f416887a6810f021c2118489091a0b5c22183110229021e18b830f010e0452140c42708ea0a02089c11302220b4c16a8315062e0a0423a828284c7098c0f143918efa04040b6438f806e03da1c6c33906b90bce06c8407045d0b9e22082e708b60b2413f422587ea0bf4112420585e6081206dc10101b5016e1db805a87070fc43a0433b83ee0f2419d4381873e0eca18dc0d106350da63a8832486a30a6c1af433b88ca04ce1d78757084a109c18b8132864f058c134815e864b11941af41a585a20692048c1f707920244212848d064711b422187cf061a12120ecc2f9019a07d4200873f01220c340ec431b88020762184c2fd0ecd098e3d4848c84b70ee413140e78552039a02ec25b00b90bae15a87be858b0a8c2a342c38aa20b142a641bd86a606f2113c22705850ba612b82a50f550b9e22083af08b6119418442e583c6187212ec33704b90916122846485b70efc2f341eb83d61e0216cc0a90056031a017c34500d60efc0174027860a02ec013429985560a62167c3fb0eed0abe1c7838d08dd091622c8244855b0a9c23e403186d20062017c257054e09d2013c22308c6009c0178030853301ac0524233881608ca11ac2130469098e10b8262848f0aa41234245852a01bc122428f859e1d220a4c37104260dd410a814880ff014c01a807e851b00ac0a3427d8f9a06b213bc75703c5016e02d815484db04d409c815e84d30e440a3425d84aa0a4c1e687d5084d01ce039879e84a30e4c0a3424b86a608c40bb40e78462039a122c3cb0f9508fe10982b505d9019e0308067003108ee16d82ea845f04ec09b81c0844312e425d8018843312c42578018841f13242658018840b0cec3e2420386721cfa075c0cf01d507c614d829883c7100423d41df866a1cea06dc0db0779076e107822e8287008c0a141cf83fe1d8a0e4c2f1066a1e720bcc0d502f1071e17d8220834b0f1c396842482f3048c3984177856609b20b9c297045a09f20b8c10506aa105c1a2833082df041408b416d8242035407b875b0ee1057620887d682b710043e8412d855604b20acc41109f105261e8828e82670b54087412d8422084c0278305049d04ae17e82c282170c1c15a8213080e036417640ed8a02086428440e780e6097414440e588e21d643c340ab81f61d1a04ec35f087a0442048c30b062e1132047c60b0b8607d42f6408d8036179a040c13b0272077a028c24b00a101961ce814880770c9c1928760806f00dc0a5401f873a052a00dc06500360d4c10483d50d9a0d4c1e5809080370c94193801b03b605f407281dd06a600ec1ea86e28037006c055835306aa007c35d80810b8a172c1e686e3013a039a040c06f0101) (q (ReplayFast.packedGroup 6 0x1a2a024c0490331043e090874e8093043c0c9865300921744099c4f509e60ce403481fd0cc618dc0f1848d08da0d640d086568093194c19c80490c6e198c1e481f7026611941ac865702b20ef2024c3390f1e0ebc23284f509e60d7c1ac82910536195c1de865d009e049c11880e70092093a087c1930306043c0d385d50e9e04841de41a78baa19e4320833903c6123423683590cd2068604183bc821f060c0874149871605220cec19d0d15043e07d867903ee0f240998465071a0b341658793021d060e0c981a103f203641d983df0306069c1ed41b5885a1a2a0d3c12707790686216868b085a05e42f0842d033b07143234193832606662d5842d0b69064e0ce8653033a06640c9835703421d3c3bc813100da01e433c847108ca03b433941a18cf21e842ea419d885a067433040ed879a03b20cec193033a04963a78125077906760cc842d03371a2c3d085e08333160c0cbc42d0b15064e0cb86470b6a162c0c9861281f303e42ae83390aea098c2c640f985360ef42c4812501f1065e21685ab0b06190433c8193877211c2097c439025d014e029866c80b307dc0d04053885a1a1201ec03d05be0cc402980588323003c1a982ea82a7084c10a8287001d05160a98144802b0acc21d4007800e0054063418f80aa0cc20c3c2e305c206fa0a3c2dd01b20e3a06fc18f028e067406f8005030d051e0c783fb034e0d9c1468146831f06440c78199032e066c38881a90e3d064638d81910326065438081a90e45066638d81990dfd067606f8251036a1c4c0ce8700836b065c0cc86fc828f051c0cf819b0e25051e39181970e29012e093804b01dd02861a0844080d3048c06a83d3087d00060a38000804b0cb41908069054e01e41388025014106ce16a81c083170fb415b4189868a09d20bdc07507f105ae1c4838708dd059e03583c282b3049c06c877281e31dc407841558336066410d41498726103a096c36306ca0f42029c35305be0a14198400380a6000a046c2f1011904ae17a844880ff022c03f411f8292003a08dc341044901c606a87d300e104461a0822680a3028c028809e813b0ce404e40f983f601e43db40c3860e048c3cc40c1819a03e2046c0af057d017e1a1847c806f047c3db402981f60442007c029006e023402f80c30182003c082847b04aa1444092817903f6046c256806d05f219f423587b4801f003c27d40c3806e023402f80c1025611ec007829309de0f34061842d02b104ae01b808d00be030423d8293066e0f34095825d03ca07cc096806d029b09fc192412d8ef21edc09284e082570a4c19b82cb05a20d6c2358748822701b40b740c18a2e003c278847b06ea0dc41e383cf01821402064c06d04fd030609281fb0e9e1c940f984e480bf00dc02f80c908f60a6c06040c988f60a4c19b805f048a0d7a060c0c10a2d030e19b82550faa0f8c210846505960d6a060c06f079a07dc1738112811b128c216849e806f00dc10884a30fb60ef4046849508f601bc20984a4811b023401b8215056a05c4251408d806e003c24d4037801e00dc046842d09f1023601b800f09dd00de061808d01b20c1c203837109a207e409387ad006e070a046c47b06ae04b4060812b06a211941d780c9011904ae1ab80c1025a11ec14d84c106be1194064c3cd03ee04ca046c08d0959030e060847b01861494216851081870d5c09680c901861382064c75108ca0d42061c42d09d10306061805f80be130a004c2110012005c17e834108de03041a0812a818711ec1ba837101860f643a78215056a05c425f80c909d613840bc81fb079a12a43db847100da0e7a076c29b04fd032610a82b502e2134c28781fb03e60f3439240c3824a0d5c10a82b502e210c2046c0cd01f61ef2041c12101aa1dca02fc42d099500a628c85330a15003e007851b0a22003e041851908f61044007850b09560be401484c300be138420081e9025a1f0a02fc3550a1603841e584af060613fc14b84b30a120be410880fd015e0d3c0e481df00be03b41f4850f0376179a014c083001e12ac0f780ff090a1114247844b08f5003e041808d094e0dc41ba83d90396004c0aa847b079a07b428c800f018602240648029029a1bec37a81cd02ce1bdc0db86f2829b0dd40e5801302aa05ac104872881930dd4009815506e2003c0a682070df61c9c0bd872880530f341ba81cb0026055401486f081870f340f68125018607f439240c3824a0f340e58379002e0dc4007818b029a030c390871d036a1c5a061c1ed0822002400b8013001e139c3ee848d08da11c410c408d8186023424a40c38a3212840418491013707b4191408d81060dc41ba83d908f60f340f6808d06aa1244004801701c207f42578493077a030c057870a811b14642508083092211ec24c840106561234236849308f60a6c39c40838a32072c23d834b04220dd41bc801700260dc40078307013602340d9818b025a06241aa80d5047e0ffc2508493094a03f420881e906fa0a0c0f08487092e11441de82b105e20c640a6808307b20b4c13d80c886fb12941e6847a85a71bdc37c81b50de5062604d84950a32026c25084930f0a1292046c09b039612641bc801706e2003c06c810b080e052c0e0808d0311083e1088009002e004c00784c70fb6083a096c4b9097a0cf4258409b88f614bc232809b0536) (ReplayFast.packedGroup 6 0x2e417c810300be11c42348439012a005431680eb0c89005604a80b908e211a421c84650eae0be4081805f0f1a038417280ad01d6190c20b810508e2119c22e845306aa0ce4072863f00f203b407c863d025a19041a1801507e21f6c39a825304b504b60958205042e18ec154824704620c0c096824c81f30d1407c82df037903b615182a10c761cdc31e40e588e211943ab84590536056407640e188e211a421c82f90376039204ac05f020602e421b80e108e2119422c814d0ef207fc3a7806d012a01e41ea81dd02ea0a6c3e580ed027a1b9c338825302e105d60ee83d50c4e02b40ba870d018a0bf41f883430e320f7a0bac2a101ea19ac1c180c507c20b6c387414d8206017c0a6805f020602e423884650eae04340f085f282b305d40d2876a829b18b40f08654821b1d2c30f40b98206161c19c80b9035a15cc0f1848d08da0d642be8585070605642bf40b98206161c1e48339029a02e42bc877900da01e40868580817303842c383390e96101c246846d03de0d64178857d0b060e0c125857f017216020a6c437020710b408140e588e211943ab817f01ca05320bfc74b0c3505360f18620821b0a6c0a6405f82fe073c02f847108ca1d5c0df405f821a161402f817f821a05fc0ef8227044a18d20dac31d0369077e0bf81cf07e6043419c81df03de0d6417881f10b05077e232875703be161a0bfc1cf021a05fc2f94229853a193a0bfc0e1080e08bc0bf810d044f1e34305417f81c2179c0868355067212ac2c3874b091a11b40f7835905e215f40bf8582844b11c4232875703c619520f7c35903dd07ee0db849e835b0ce40d68572839f0d5c0868430837f073c08685ed03c6182a02fc1cf021a0ce42b9805f035b160c2c382f103c607cc20083c9091a0e6c23682a303dd00f6070803c80eb11f403a416b85c205aa06fc18d01bd066e06c819a81ef0bcc07b400d857200320d5c4050359020617e808082ff0acc0bf81aa821b10b4081852908e211943ab855500ee1d2c2068544820706fc22381e503f615b423884650eae18641e4810c80ef15040f18554804b095c1538077037a040c08080250031087e15880af0256117c11e80e88433104415183590fa211a41ff82d108aa09020f7c7b503dd08563d0857a842703641d9420186761cba0fec75b036e1dc20fac0490f161cba0f7c57f03de15f20f8c35f05421f62099c2b305fa04ca0f7c35b0a4e0a6c2f4858083db0fdc17e8476821b10942138411080218e2014c0fb005204340f287ba83bf15e43c3857283bb0f2418741c9843e093a0cbc2a10a91019633d81c88083084c10a8196807f0e2c032839d003e010401f41cd8046094201fc03f07f904b61cb83d507a204b41d887a508f1070606e81c0839307c433f829f0d05071e1da841c837f07f4223413783ee01bc09b41b383ea0c6a0c2c419036504260e18185056604220ddc0eb0c69061620481850f2104de1e6828080a707f409b835500a506ae0e382fb046606aa0dbc00f00f2047a0dac7b102c906ae20a81aa8367120c0ee412b867a04aa088c2ff022106b61b783d6810f0d3404340f181aa04843ad80f083570eec16741a780e6091a0cec75d0339062e18383f7017a113422880ef0476062a01cc2b3007211ca042c649010a1992088c0bb022100f608283550079062e114840e807b101c01e410982120acc08d834108320eda0b5c4050eba106412c408187ee11fc0b5847680e30484100807080bf017c1fb810505660d5420b80810686062a0acc2a104c5036e15982af075501d606a81210eb60d54082841702da01d419880db04bd020620b810501020d541a1810505661d343ed802d07e20bf40ac87350f620e54157875d06fe06761d2840e83370bcc0858460832f0a24007418b8fb6099c39a4147828e06b20c1c08d07d2103a01ec03d0ef105b603c816e81fb053c19340f781aa0d54183812102da03f408087c681af1004160404781ae011c07b4159882e100c0c0818a828f0e8c0d5413385da04241d640fd81aa0c1c20381890e860f6c04182b9015206ca006c00d01a608e207cc079055902e612a8295067e0f241a680fd0e9610440c1403d807a0bb2024c42d0b6a10b41de804901f205e42f0819d01f2012405c8127081502e60bc85e1024e051c0ce40698172012a029c10b00d10126024819701f210bc099865e80930ef421680f9032e0124029851f0a3a05640f0848d0c5e11b41c882ef06021ed43444197885a19840da85e1085e1e143444183890e122c18c845b051d0496011815e81f310bc07c40c18822030207cc42d0b6a10b40928183032e1a2407c8689024a11c423287570c8e078c3454125830604940cbc58b03361a220c1c1830b66157417c85a50b6e16cc024805303271e2c3da4183885a19840cb81830325066607d8794828f07e40a34193885a1a22024c261009210b42178688809300ac0cc402f809e0a62015c04900a600ac017418986aa0bcc0858422805f19dc2f386790f160ce41ac8669077a0efc035802f05560624339825302b900ae02980490056064a06dc377003100ae1de842d005617843c2868a8057179c06187450042072c035802b0a3a147c211402b818e00ac06d41a1827e03720c9c0490326160c23884650eae1d2c33c41938092065c0c1c47108ca1d5c21681598e96)))) (q (q (ReplayFast.packedGroup 6 0x7619d8358802b1e1410a4005885a012400a872f08ca001402c8554802b000400e8005802a005c02482f1004602c410d8155033e065411b8005005210b40134029824e1c6c38982d90e01009e2c882030aed00162168049002a008c0aa82370e5e119400b800500b21642011c42d0092005400b82010c6500861ac85d6802b10b400b80490002005401085e500020ce42e685cf0162100417883c903e6078c1cd848705220a6c151845d0bba175c15e804f0462085c127402185e2000419c835d0aca11a421c85cd01d6173a00ac0070092005c00a800503f200041e480c50aca1734057840702aa10a43838709019605a40e183810e09005e00b804900421cbc2328059085a1552010c001003b10b42964017802e0054024833905e21cbc00e8465075e03ec100876f085a192a00ec46708ba009c23283af02fa07e416e8481080e075c0148147076601b40a480e3023e052c1b680210289005e00a804905e2000419c8023003a00ac018802d002d00c626483f300b500b62008127060e011c0598069079207cc1cd829105360a8c0128019005a039c21685dc805b10b42eb4027827604d40a3401d802a008c0c680490002009c015801708e2119c22e812b08d210e405782f1019e03a400e808d070a119415883490802087c22f8033008a10cc21a844f08ae08341f5836108c6076a015c42d0b9d009e2168564804701241788001067205f40fc8213085a0d74233845d028e15940fc817d030e00ec203848105ba00fc0c14021829e068200fc1a9039a03ba00bc42d0bc900460f085cc800b0c1c093804705e60f6c20387430022001400b80a9038206ac0a54015809200542168667040200042e94015885a07d430c40078bca000600080070c150006000801500420c1400f80070672008c1a18027005609841a1841705661d3405a8075007a065c131853e80570d0c01382b30e9a0e0c05a80750a910006010801501aa001c000849d02421dca012c37106ea0f440a94021803e001c00a802102da12742a3800100ee01c429f4021803e0054003833901ea008428184fd093a029c0b781dd01921192010c02100460d0c00f8417002a0bfc15980070fb61d34015802d016a01d42a3803d004900ae01080150222008c007801f020a001c3a68065016a01e42a3802580ee14fa010c01f000e005400085030a0e12740898412803f008400384ed002a000415d805e800300d40118007002a0ce40128105082e00040b681fb077a14ec17880b1005600dc00f853f080207cc0cb8030803f0c1c06a8779080e07fc0e1807d04360fa400f840e806f08c41a282a50e6e06f403e807b0572006402681c8805702c400a816d000e151c14e801502da001c2a480b104360fa41f385e68003008c01280350056001c2a583bd079a00042a4829308c60c5c1f2853e8003001c2a583cd077a14ec058801506720d14000853f080200da000c417060e1de401e800107aa1b0a015c025002a001c0b7806d0056104c301403187920e6a012c015060e00d4010800701aa0ce427785430ca6187c09080310162014c31a832106520cbc08080f1018e020c021802504521932041c65102e6193420f84630c9d01e606a812102f500d60108007002a00d42a182c3081a122429f403785e20d5c20983c7053601b41cd81e5006d01de19c83b906b100ae0038015077a043c015407181aa0d5420381ff012901961aa81050682046c0b5830701aa07fc084402b8c8200ac231867280bf07ec2a18653006201c201ac307036e0e42010c0210069016e09d8782806b001c2984023800e10da010c0210396001c00a8023026a0dec17981e109b20fcc13e40238042005406a8121000e0ce4011803103c200d2029c121023100d630e862d0f0e10040f48411091a1f442368623006a189c021c07907dd00d60ae829b04aa14ac31283830c5100c606a81210eb60d540cd810b01ed008e1838121031606241f984230a12020c3cc84e10a2213fc178804303d20862010c015000e14340f083070c56143c1c8400d804600c2003c42d002a00340bc8007015a14f2006c007002a014c09180d508ea012439784650eae01da003c01500a6048c06a8339000e003423a80650091001e00a8179031a030c09180d5000e045c08081fd03c213da003c015060e048c06a8047036e1d6c3a280c30042001c05a8461006204e402f400d818605e409180d50106003408e811703ca04040fe84df09ae136c26a841102b5003606a8123036e1d6c0418079000e118426f84db09aa05cc26e40078186022c0498079036e035409180830e8a00840bc835506ae001c0638035001a016c1a380b904e608ac13c83650622106a006c30706de100c006405b8116008418a80e1038e016c19840e180420c9c0a1841a817309a41d4805e80cb0bc409180d508ea02cc3a280c3004205e41ab808303fa10b409d836b06e604d409c837706f608ac0a3827d07a21174233852b0522017c08b8321065a0a2c032827102ce09ba02fc08b0835014e029801581ca017c07082f9002a02e42388469087203ac29f40e586ae005405c81310e9e017c0f0854281c3005405c852680bf017c05c857108e2119431680e10eae0b92070c0b900be15c42388465002a0d5c098874f0eae043205cc42d002a14e2056c1e10a89025609981c2802b) (ReplayFast.packedGroup 5 0xc1c2cd8047001a10bc00280bd016a02ec0188021000600dc290804080070c1c023806b04da006400f82a700060222010c0bb016a02f415d859b04160c1c02381e5004200dc0208025023e0a44036809d041d008619c806b005e09b400f806d0052006414882a7013a17741d08020803309b401280a50032053c013404b867202aa014c06d067200a404e82a30d0100a603684cd0bb201cc15183590052177a018c00d000a166c1838047085e012c018859c80970aec2cd80370442010605d80b5017a006403380fc8063003400280bb016a166c10581f9060e011c0f2806b005e09b400f806d0b7a165425f85a30b5a01cc20080d105ee16c411680868053119422c879a803f01ac020809e800b167c0028017885e1852006c20b085e005c17e800d003e001c014801b087a0fdc16381af03620c7401882b3080e07b40dc8242803f007c006842f006716e42b085a90b2a026c2de401f8066003600b820b085e07e4006801f0b7200d62b585e30d1a00d4324401f802e003410581f903ca167c00ec015002211c43c0846504ee173a00ac5910f021792008c577038a1592006c59b05fa004402580ef01e6011c006804f01a600dc00e81b5058e0fd400f8014802f005c026802d885e0114016842f008a16e2031c1930ab5017e2cd806b009200b6346802d0cca0176060858e809316ec2af85930b4e033407f874b091a110c08a806d00de012405140538f161f3a026c0170065012615385ae808b012419a80070b5200b4021c7b30b7900ce1058743040d005e019842f0c2a005c2cf4033885e082c0fc80df00650106035811f0ee2041c0a7805c801b166c035826d04160c1c02580ef01e6011c19380d3029e074c0e8800d0ee206440b2826b004900fe0d3800f801e0aa40a9403d81f61e043ca868c80770c2c0d9403786d604d409c83770782058201ac401033100ce2d080050c6100c634680850bc500b62f180050b2900ae00380298cca07843184027824a0c9a011c5950b4616f40ec8560802302f41fb818b05ae06c40d7820900220c7a00ec07f01320104033401582be05940a883c0802305440ea818107ee016c17e81a3027e05040ab8309058e06d4108819d0309001e00080110ba6001c32d866706720a8419d835e8023001c19c80110f0a1a1c00a864b03ce0ebc23283dc802b00443c2800503d616441248014802300042f28001000e176c19c82a10f160d7a003c0110cce0014008800706820b5c00ac1e10c65001e00880070cce07ac2c84011800a0ce40088785002a151427b8063003a196200ac015002300042e980050682000401182d70021008e000878d0ac9)) (q (ReplayFast.packedGroup 4 0x240478203000e0f143cb860905ee18143ed874d0bfe088c10e80b5007e025a006c0030016181c00085c30122182a005c00308561822004c5990c16035c2f6400786d20c3401d4005878a0012000c60700021662002c009000e0012004c2a10a9d001e004800705d2065a004c66f05d2001e2a7829b0a950016162854e8007179c216842f0006167c00086148007167c2cd8003025218542cd81270ada18643d085c88007166c1058005040e0044001800d085e002401683f700b6002c00385e30cca0174346400b8b7207b405f80b705fa006c00a800f0016004c030805100aa015c0b180db066616a40218594802b020419985bd002a16a2007c407046a0e940bb80dd06ea0f4400740098b36082c00282070022006c001800d03ca10bc035826d0012017c00380168013101c15982fd017e0fdc0048341023607b40508741074e00e41b6836f0732029404f841d01c609940c740178b3610bc0f2806b008a0122002c017000a082c0fc8003085e00d200bc005041607e400181e500390046001842f002200ac019401580a6156417b80628023082c0fc800303ca10bc00280110b1e1a342f18649080200f2008c005041607e400181e5002a0044238878108d2173409785ce800b10bc2dc8003041607e401140038006167c00380168007) (q (ReplayFast.packedGroup 1 0xc0fb804b06260ce406c840700b21194397835d0c0a0b2416582f7026e17fc1258602801f000c305800d0ad2166400580010b8603ec30384cf0bda) (ReplayFast.packedGroup 0 0xc00685690b32002c00085c30c0e182c00885ed0012003c00280068023)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12428 : (runProg 5 (evenMask 217) (s12428,get4 s12428 0) p12428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h62 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u56 (R u24 (R u23 Z1205 23) 24) 56)
  have u20 := (R u56 (R u24 (R u23 Z1208 23) 24) 56)
  have u32 := (R u56 (R u24 (R u23 Z1210 23) 24) 56)
  have u8 := (R u56 (R u24 (R u23 Z1211 23) 24) 56)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s12428 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1620 u87 87) u127 127),(R u43 Z3018 43),(R (R (R Z5374 u20 20) u32 32) u84 84)⟩,⟨Z348,Z2021,Z3875,(R (R Z5816 u62 62) u127 127)⟩,⟨(R u109 Z657 109),(R u107 Z2275 107),(R Z4560 u32 32),(R (R Z7178 u16 16) u92 92)⟩,⟨Z1287,(R u49 Z2525 49),(R Z5014 u32 32),Z1287⟩⟩,⟨⟨(R u65 Z63 65),Z1771,(R Z3232 u64 64),(R Z5607 u127 127)⟩,⟨Z401,(R u56 Z2063 56),(R Z4032 u8 8),Z6052⟩,⟨Z808,(R u109 Z2317 109),(R Z4704 u62 62),(R (R Z7359 u16 16) u92 92)⟩,⟨(R u30 Z1326 30),(R u113 Z2617 113),(R (R Z5125 u62 62) u78 78),(R u30 Z1326 30)⟩⟩,⟨⟨(R u65 Z130 65),Z1862,Z3464,(R Z5666 u32 32)⟩,⟨(R Z506 u78 78),Z2202,(R (R Z4188 u78 78) u127 127),Z6160⟩,⟨Z927,(R u109 Z2360 109),(R (R Z4847 u8 8) u62 62),Z927⟩,⟨(R Z1410 u92 92),(R Z2781 u120 120),(R (R Z5197 u20 20) u84 84),(R Z1410 u92 92)⟩⟩,⟨⟨Z276,Z1943,Z3719,(R Z5741 u62 62)⟩,⟨(R u107 Z557 107),(R u107 Z2233 107),(R Z4476 u32 32),(R Z6560 u92 92)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u49 Z2496 49),(R (R Z4919 u62 62) u78 78),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u30 Z1525 30),(R u56 (R u24 Z2856 24) 56),(R Z5301 u62 62),(R u30 Z1525 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u128 Z1661 128),(R u107 Z3041 107),(R (R (R (R Z5380 u20 20) u32 32) u62 62) u84 84)⟩,⟨(R Z352 u87 87),Z2044,Z3883,(R Z5855 u62 62)⟩,⟨(R u109 Z664 109),(R u45 Z2299 45),(R Z4568 u32 32),(R Z7254 u92 92)⟩,⟨Z1305,(R u113 Z2551 113),Z5036,Z1305⟩⟩,⟨⟨(R u65 Z68 65),Z1780,Z3237,(R Z5611 u32 32)⟩,⟨(R u65 Z440 65),Z2082,Z4076,Z6072⟩,⟨Z823,(R u109 Z2324 109),(R (R Z4749 u8 8) u62 62),Z7609⟩,⟨Z1353,(R u113 Z2708 113),(R (R Z5146 u62 62) u78 78),Z1353⟩⟩,⟨⟨Z176,Z1879,Z3585,(R Z5700 u62 62)⟩,⟨(R Z511 u78 78),(R u43 Z2212 43),(R Z4246 u62 62),(R Z6244 u16 16)⟩,⟨(R (R Z984 u84 84) u87 87),(R u45 (R u43 Z2383 43) 45),(R (R Z4860 u8 8) u32 32),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R u56 (R u23 Z2796 23) 56),(R (R (R Z5206 u20 20) u62 62) u84 84),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩⟩,⟨⟨Z286,Z1981,Z3760,(R Z5755 u32 32)⟩,⟨(R Z587 u16 16),(R u107 Z2237 107),(R Z4508 u62 62),Z6664⟩,⟨(R u24 (R u23 Z1150 23) 24),(R u113 Z2509 113),(R (R (R Z4942 u20 20) u32 32) u84 84),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z1585,Z2946,(R (R (R (R Z5325 u20 20) u22 22) u62 62) u84 84),Z1585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 (R u65 Z1714 65) 113),(R u45 Z3121 45),(R (R (R Z5402 u20 20) u84 84) u127 127)⟩,⟨Z384,Z2049,(R Z3976 u8 8),Z5976⟩,⟨(R Z748 u16 16),(R u45 Z2308 45),(R (R Z4588 u32 32) u127 127),(R Z7296 u16 16)⟩,⟨(R u30 Z1312 30),(R u113 Z2555 113),(R (R Z5056 u62 62) u127 127),(R u30 Z1312 30)⟩⟩,⟨⟨Z87,(R u107 Z1815 107),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R Z5645 u62 62)⟩,⟨Z478,(R u45 (R u43 Z2103 43) 45),(R Z4144 u78 78),Z6092⟩,⟨(R Z829 u78 78),(R u109 Z2328 109),(R (R (R (R Z4789 u8 8) u20 20) u32 32) u84 84),(R Z829 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),(R u113 Z2719 113),(R (R Z5176 u62 62) u78 78),(R (R Z1359 u92 92) u94 94)⟩⟩,⟨⟨(R Z191 u84 84),Z1888,Z3637,(R Z5710 u32 32)⟩,⟨(R u43 Z531 43),(R u43 Z2222 43),(R (R (R Z4276 u20 20) u32 32) u84 84),Z6300⟩,⟨Z1077,(R u109 (R u107 Z2409 107) 109),(R (R (R Z4866 u8 8) u32 32) u62 62),Z1077⟩,⟨Z1506,(R (R (R Z2835 u87 87) u120 120) u127 127),Z5262,Z1506⟩⟩,⟨⟨Z328,Z1991,Z3764,(R (R Z5767 u32 32) u127 127)⟩,⟨Z613,(R u43 Z2243 43),Z4524,(R Z7065 u16 16)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R u113 Z2513 113),(R Z4981 u32 32),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u23 Z1589 23),(R u124 Z2984 124),(R (R (R Z5362 u20 20) u84 84) u127 127),(R u23 Z1589 23)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1742,(R u109 Z3150 109),(R (R (R (R Z5417 u20 20) u62 62) u84 84) u127 127)⟩,⟨Z392,(R u56 Z2055 56),(R Z4004 u8 8),Z6036⟩,⟨Z773,(R u45 Z2312 45),(R Z4668 u62 62),(R Z7329 u16 16)⟩,⟨(R u30 Z1319 30),(R u113 Z2603 113),(R (R (R (R Z5078 u20 20) u32 32) u78 78) u84 84),(R u30 Z1319 30)⟩⟩,⟨⟨(R u65 Z118 65),Z1833,Z3434,(R Z5661 u62 62)⟩,⟨Z499,(R u109 (R u107 Z2141 107) 109),(R Z4166 u78 78),Z6120⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2333 45),(R (R (R (R Z4797 u8 8) u20 20) u62 62) u84 84),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1398,Z2734,(R (R Z5185 u62 62) u78 78),Z1398⟩⟩,⟨⟨(R u65 Z233 65),(R u109 Z1924 109),Z3680,(R Z5723 u62 62)⟩,⟨(R u107 Z548 107),(R u107 Z2227 107),(R Z4430 u32 32),Z6420⟩,⟨Z1128,(R Z2456 u64 64),(R Z4912 u78 78),Z1128⟩,⟨(R Z1514 u94 94),(R (R Z2839 u87 87) u127 127),(R Z5284 u127 127),(R Z1514 u94 94)⟩⟩,⟨⟨Z335,Z1995,Z3847,(R (R Z5778 u32 32) u127 127)⟩,⟨(R Z617 u92 92),(R u43 Z2249 43),(R Z4548 u62 62),(R Z7134 u92 92)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R u113 Z2518 113),(R Z5002 u32 32),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z1599,Z2989,(R (R Z5368 u20 20) u84 84),Z1599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z1622 u87 87) u127 127),(R u124 (R u107 Z3028 107) 124),(R (R (R Z5375 u20 20) u32 32) u84 84)⟩,⟨(R Z349 u87 87),Z2022,Z3880,Z5818⟩,⟨(R u109 Z659 109),(R u124 (R u107 Z2276 107) 124),(R Z4562 u32 32),(R Z7186 u16 16)⟩,⟨Z1292,(R u49 Z2529 49),(R Z5015 u32 32),Z1292⟩⟩,⟨⟨(R u65 Z64 65),Z1772,(R Z3234 u64 64),(R Z5608 u32 32)⟩,⟨(R Z403 u88 88),(R u56 Z2066 56),(R (R Z4044 u8 8) u62 62),Z6060⟩,⟨Z809,(R u109 Z2319 109),(R Z4708 u127 127),(R (R Z7360 u16 16) u92 92)⟩,⟨Z1341,Z2628,(R (R Z5136 u62 62) u78 78),Z1341⟩⟩,⟨⟨Z141,Z1866,Z3465,(R (R Z5670 u32 32) u62 62)⟩,⟨(R Z507 u78 78),Z2203,(R Z4216 u32 32),Z6222⟩,⟨(R Z930 u84 84),(R u109 Z2361 109),(R (R Z4849 u8 8) u32 32),(R Z930 u84 84)⟩,⟨(R Z1411 u92 92),(R Z2782 u120 120),(R (R (R Z5198 u20 20) u32 32) u84 84),(R Z1411 u92 92)⟩⟩,⟨⟨Z277,Z1964,Z3735,(R Z5742 u127 127)⟩,⟨(R u107 Z558 107),(R u107 Z2234 107),Z4480,Z6620⟩,⟨(R (R Z1145 u88 88) u94 94),(R u113 Z2506 113),(R (R Z4921 u20 20) u84 84),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R (R u30 (R Z1541 u22 22) 30) u32 32) u62 62),Z2893,(R Z5305 u62 62),(R (R (R u30 (R Z1541 u22 22) 30) u32 32) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z1672 u88 88) u92 92) u94 94),(R u107 Z3045 107),(R (R (R (R Z5381 u20 20) u32 32) u84 84) u127 127)⟩,⟨Z380,Z2046,Z3884,(R (R Z5862 u62 62) u127 127)⟩,⟨(R Z693 u16 16),(R u45 Z2300 45),(R Z4572 u32 32),Z7269⟩,⟨Z1306,(R u113 Z2552 113),(R Z5045 u62 62),Z1306⟩⟩,⟨⟨(R u65 Z69 65),Z1781,(R u128 (R u124 Z3302 124) 128),(R (R Z5615 u32 32) u62 62)⟩,⟨Z459,Z2088,(R Z4084 u32 32),Z6076⟩,⟨(R Z825 u78 78),(R u109 Z2325 109),(R (R (R Z4768 u8 8) u20 20) u84 84),(R Z825 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),(R u113 Z2712 113),(R (R Z5151 u32 32) u78 78),(R (R Z1354 u92 92) u94 94)⟩⟩,⟨⟨Z178,Z1882,Z3602,(R (R Z5707 u62 62) u127 127)⟩,⟨Z512,(R u43 Z2213 43),(R Z4248 u62 62),(R Z6264 u16 16)⟩,⟨(R (R Z985 u84 84) u87 87),(R u45 (R u43 Z2393 43) 45),(R (R Z4861 u8 8) u32 32),(R (R Z985 u84 84) u87 87)⟩,⟨Z1466,(R u56 (R u23 Z2797 23) 56),(R (R (R Z5207 u20 20) u84 84) u127 127),Z1466⟩⟩,⟨⟨Z289,Z1983,Z3761,(R Z5761 u32 32)⟩,⟨(R Z588 u16 16),(R u107 Z2240 107),(R Z4512 u127 127),Z6680⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u113 Z2510 113),(R (R Z4947 u20 20) u84 84),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u23 Z1586 23),(R (R Z2968 u60 60) u62 62),(R (R Z5352 u20 20) u84 84),(R u23 Z1586 23)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 (R u65 Z1720 65) 113),(R u109 Z3137 109),(R (R (R Z5407 u20 20) u84 84) u127 127)⟩,⟨Z386,Z2051,(R (R Z3980 u8 8) u78 78),Z5980⟩,⟨(R Z749 u16 16),(R u45 Z2309 45),Z4600,(R (R Z7297 u16 16) u92 92)⟩,⟨(R u30 Z1313 30),(R u113 Z2557 113),(R Z5068 u78 78),(R u30 Z1313 30)⟩⟩,⟨⟨(R u1 Z92 1),(R u107 Z1818 107),Z3351,(R (R Z5652 u62 62) u127 127)⟩,⟨Z488,(R u109 (R u107 Z2129 107) 109),(R (R Z4152 u32 32) u78 78),(R Z6108 u16 16)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2329,(R (R (R Z4791 u8 8) u20 20) u84 84),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1360,(R u113 Z2720 113),(R Z5178 u78 78),Z1360⟩⟩,⟨⟨(R u65 Z221 65),Z1890,Z3642,(R Z5711 u32 32)⟩,⟨(R u107 Z542 107),(R u43 Z2223 43),(R (R (R Z4312 u20 20) u84 84) u127 127),Z6340⟩,⟨(R Z1091 u87 87),(R u109 (R u107 Z2419 107) 109),(R (R Z4892 u8 8) u62 62),(R Z1091 u87 87)⟩,⟨Z1507,(R (R Z2836 u87 87) u120 120),(R Z5266 u62 62),Z1507⟩⟩,⟨⟨Z330,Z1992,Z3823,(R Z5768 u32 32)⟩,⟨(R Z614 u92 92),(R u43 Z2244 43),Z4530,Z7092⟩,⟨(R u24 (R u23 Z1155 23) 24),(R u113 Z2514 113),(R Z4992 u32 32),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u23 Z1590 23),(R u124 Z2985 124),(R (R (R Z5363 u20 20) u32 32) u84 84),(R u23 Z1590 23)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1754,(R u109 Z3151 109),Z5587⟩,⟨Z394,(R u56 Z2057 56),(R Z4008 u8 8),(R Z6040 u16 16)⟩,⟨Z774,(R u109 Z2313 109),Z4676,(R (R Z7343 u16 16) u92 92)⟩,⟨(R u30 Z1320 30),(R u113 Z2604 113),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u30 Z1320 30)⟩⟩,⟨⟨(R u65 Z126 65),Z1837,Z3452,(R Z5663 u32 32)⟩,⟨Z500,Z2155,(R Z4168 u78 78),Z6140⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2334 45),(R (R Z4828 u8 8) u32 32),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1407 u92 92),Z2769,(R (R Z5186 u78 78) u127 127),(R Z1407 u92 92)⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z1925 109),Z3684,(R Z5730 u62 62)⟩,⟨(R u107 Z551 107),(R u107 Z2229 107),Z4434,Z6428⟩,⟨Z1131,(R Z2457 u16 16),(R Z4913 u78 78),Z1131⟩,⟨(R Z1515 u94 94),(R u56 (R u24 Z2844 24) 56),(R Z5290 u62 62),(R Z1515 u94 94)⟩⟩,⟨⟨Z341,Z2000,Z3861,Z5789⟩,⟨(R u45 Z622 45),(R u107 Z2270 107),(R Z4552 u127 127),Z7149⟩,⟨(R u23 Z1160 23),(R u113 Z2519 113),(R Z5010 u62 62),(R u23 Z1160 23)⟩,⟨Z1601,Z2991,(R (R (R Z5371 u20 20) u62 62) u84 84),Z1601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1623 u87 87) u127 127),(R u124 (R u107 Z3033 107) 124),(R (R (R Z5376 u20 20) u32 32) u84 84)⟩,⟨(R Z350 u87 87),Z2035,Z3881,(R Z5826 u62 62)⟩,⟨(R u109 Z660 109),(R u107 Z2277 107),(R Z4564 u32 32),(R Z7217 u92 92)⟩,⟨Z1293,(R u49 Z2530 49),(R (R Z5019 u32 32) u62 62),Z1293⟩⟩,⟨⟨(R u65 Z65 65),Z1774,(R Z3235 u64 64),(R Z5609 u32 32)⟩,⟨(R Z405 u88 88),Z2076,(R (R Z4048 u8 8) u127 127),(R Z6064 u92 92)⟩,⟨Z811,(R u109 Z2320 109),(R (R Z4732 u62 62) u127 127),(R Z7374 u16 16)⟩,⟨Z1342,(R u124 Z2662 124),(R Z5142 u78 78),Z1342⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z1876,Z3467,(R (R Z5671 u32 32) u127 127)⟩,⟨(R Z508 u78 78),Z2204,Z4220,(R Z6236 u16 16)⟩,⟨(R Z932 u84 84),(R u109 Z2363 109),(R (R Z4857 u8 8) u62 62),(R Z932 u84 84)⟩,⟨Z1416,Z2787,(R (R Z5201 u20 20) u84 84),Z1416⟩⟩,⟨⟨Z283,Z1970,Z3758,(R Z5745 u62 62)⟩,⟨Z565,(R u107 Z2235 107),Z4484,Z6660⟩,⟨(R (R Z1147 u88 88) u94 94),(R u113 Z2507 113),(R Z4935 u62 62),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1572,(R u113 Z2928 113),(R (R Z5312 u62 62) u127 127),Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u49 (R u1 Z1688 1) 49),(R u128 (R u124 Z3089 124) 128),(R (R Z5385 u20 20) u84 84)⟩,⟨Z381,Z2047,Z3885,(R (R Z5868 u62 62) u127 127)⟩,⟨(R Z746 u16 16),(R u45 Z2301 45),(R (R Z4582 u32 32) u62 62),Z7280⟩,⟨Z1307,(R u113 Z2553 113),(R Z5046 u127 127),Z1307⟩⟩,⟨⟨(R u65 Z70 65),(R u43 Z1789 43),(R u128 (R u124 Z3303 124) 128),(R (R Z5616 u32 32) u127 127)⟩,⟨Z471,(R Z2099 u120 120),(R Z4120 u127 127),Z6080⟩,⟨(R Z826 u78 78),(R u109 Z2326 109),(R (R Z4782 u8 8) u62 62),(R Z826 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u113 Z2713 113),(R (R Z5163 u62 62) u78 78),(R (R Z1355 u92 92) u94 94)⟩⟩,⟨⟨Z182,Z1884,Z3620,(R Z5708 u32 32)⟩,⟨(R u43 Z519 43),(R u43 Z2214 43),(R Z4252 u127 127),(R Z6284 u16 16)⟩,⟨(R Z988 u87 87),(R u45 (R u43 Z2394 43) 45),(R (R Z4862 u8 8) u32 32),(R Z988 u87 87)⟩,⟨(R u30 Z1471 30),(R u23 Z2807 23),(R Z5245 u62 62),(R u30 Z1471 30)⟩⟩,⟨⟨Z300,Z1986,Z3762,(R Z5762 u32 32)⟩,⟨Z602,(R u107 Z2241 107),(R Z4514 u32 32),Z6692⟩,⟨(R u24 (R u23 Z1152 23) 24),(R u113 Z2511 113),(R (R (R Z4950 u20 20) u62 62) u84 84),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u23 Z1587 23),(R u124 Z2973 124),(R (R (R Z5353 u20 20) u32 32) u84 84),(R u23 Z1587 23)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 (R u65 Z1723 65) 113),(R u109 Z3139 109),(R (R (R Z5410 u20 20) u62 62) u84 84)⟩,⟨Z388,(R u56 Z2052 56),(R Z3984 u8 8),Z6020⟩,⟨Z750,(R u45 Z2310 45),(R Z4616 u62 62),(R Z7305 u16 16)⟩,⟨(R u30 Z1314 30),(R u113 Z2558 113),(R (R Z5071 u62 62) u78 78),(R u30 Z1314 30)⟩⟩,⟨⟨(R u65 Z115 65),(R u107 Z1819 107),Z3352,(R Z5653 u32 32)⟩,⟨Z489,(R u109 (R u107 Z2139 107) 109),(R Z4156 u78 78),Z6112⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2330 45),(R (R (R Z4792 u8 8) u20 20) u84 84),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1362,(R u113 Z2725 113),(R (R Z5181 u62 62) u78 78),Z1362⟩⟩,⟨⟨(R u65 Z231 65),(R u45 Z1892 45),Z3654,(R (R Z5716 u32 32) u127 127)⟩,⟨(R u107 Z545 107),(R u43 Z2224 43),Z4422,Z6352⟩,⟨(R Z1094 u87 87),(R u109 (R u107 Z2421 107) 109),(R (R (R Z4903 u8 8) u62 62) u127 127),(R Z1094 u87 87)⟩,⟨Z1509,(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z5271 u32 32),Z1509⟩⟩,⟨⟨Z331,Z1993,Z3830,(R (R Z5773 u32 32) u127 127)⟩,⟨(R Z615 u92 92),(R u43 Z2246 43),Z4532,Z7104⟩,⟨(R u24 (R u23 Z1156 23) 24),(R u113 Z2516 113),Z4996,(R u24 (R u23 Z1156 23) 24)⟩,⟨Z1591,(R u124 Z2986 124),(R (R Z5365 u20 20) u84 84),Z1591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1768,(R Z3153 u127 127),(R Z5588 u32 32)⟩,⟨Z397,Z2060,(R (R Z4010 u8 8) u32 32),Z6044⟩,⟨Z775,(R u109 Z2315 109),(R Z4686 u62 62),(R Z7350 u16 16)⟩,⟨(R u30 Z1324 30),(R u113 Z2605 113),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u30 Z1324 30)⟩⟩,⟨⟨(R u65 Z127 65),Z1841,Z3460,(R Z5664 u32 32)⟩,⟨Z501,Z2177,(R Z4172 u78 78),Z6148⟩,⟨(R (R Z904 u20 20) u22 22),(R u45 Z2336 45),(R (R Z4836 u8 8) u62 62),(R (R Z904 u20 20) u22 22)⟩,⟨(R Z1408 u92 92),Z2778,(R (R (R Z5192 u62 62) u78 78) u127 127),(R Z1408 u92 92)⟩⟩,⟨⟨Z244,(R u109 Z1931 109),Z3708,Z5732⟩,⟨(R u107 Z554 107),(R u107 Z2230 107),Z4442,Z6436⟩,⟨Z1140,(R (R Z2458 u16 16) u64 64),(R Z4915 u78 78),Z1140⟩,⟨(R Z1516 u94 94),(R u56 (R u24 Z2850 24) 56),(R Z5296 u62 62),(R Z1516 u94 94)⟩⟩,⟨⟨Z344,Z2017,Z3866,Z5791⟩,⟨(R u45 Z628 45),(R u124 (R u107 Z2271 107) 124),(R Z4554 u32 32),(R Z7173 u16 16)⟩,⟨Z1281,(R u113 Z2520 113),(R Z5012 u32 32),Z1281⟩,⟨Z1604,Z2997,(R (R (R Z5372 u20 20) u84 84) u127 127),Z1604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1624 u87 87) u127 127),(R u124 (R u107 Z3035 107) 124),(R (R (R Z5377 u20 20) u32 32) u84 84)⟩,⟨(R Z351 u87 87),Z2043,Z3882,(R (R Z5837 u62 62) u127 127)⟩,⟨(R u109 Z663 109),(R u124 (R u107 Z2278 107) 124),(R Z4566 u32 32),(R Z7249 u92 92)⟩,⟨Z1304,(R u113 Z2550 113),(R (R Z5020 u32 32) u127 127),Z1304⟩⟩,⟨⟨(R u65 Z66 65),Z1775,(R Z3236 u64 64),(R Z5610 u32 32)⟩,⟨(R u65 Z437 65),Z2079,(R (R Z4060 u20 20) u84 84),Z6070⟩,⟨Z820,(R u109 Z2321 109),(R (R Z4741 u8 8) u32 32),Z7543⟩,⟨Z1343,(R (R Z2677 u84 84) u120 120),(R Z5143 u78 78),Z1343⟩⟩,⟨⟨Z172,Z1877,Z3493,(R Z5696 u62 62)⟩,⟨(R Z510 u78 78),Z2205,Z4232,(R Z6240 u16 16)⟩,⟨(R Z933 u84 84),(R Z2381 u78 78),(R (R Z4859 u8 8) u32 32),(R Z933 u84 84)⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),(R u56 Z2795 56),(R (R Z5203 u20 20) u84 84),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩⟩,⟨⟨Z285,Z1975,Z3759,(R (R Z5752 u62 62) u127 127)⟩,⟨Z579,(R u107 Z2236 107),Z4496,Z6662⟩,⟨(R u24 (R u23 Z1149 23) 24),(R u113 Z2508 113),(R (R Z4941 u20 20) u84 84),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z1584,Z2942,(R (R (R (R Z5317 u20 20) u22 22) u32 32) u84 84),Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u49 (R u1 Z1694 1) 49),(R u124 (R Z3102 u92 92) 124),(R (R Z5398 u20 20) u84 84)⟩,⟨Z383,Z2048,Z3886,Z5956⟩,⟨(R Z747 u16 16),(R u45 Z2307 45),(R (R Z4584 u32 32) u62 62),Z7287⟩,⟨(R u30 Z1308 30),(R u113 Z2554 113),(R Z5049 u62 62),(R u30 Z1308 30)⟩⟩,⟨⟨(R u65 Z71 65),Z1807,(R u128 (R u124 Z3309 124) 128),(R Z5641 u62 62)⟩,⟨Z472,(R Z2100 u120 120),(R Z4142 u78 78),Z6084⟩,⟨(R Z827 u78 78),(R u109 Z2327 109),(R (R (R Z4788 u8 8) u20 20) u84 84),(R Z827 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R u113 Z2714 113),(R Z5173 u78 78),(R (R Z1356 u92 92) u94 94)⟩⟩,⟨⟨Z185,Z1885,Z3633,(R Z5709 u32 32)⟩,⟨(R u43 Z522 43),(R u43 Z2216 43),(R (R (R Z4274 u20 20) u32 32) u84 84),Z6296⟩,⟨Z1076,(R u45 (R u43 Z2395 43) 45),(R (R Z4863 u8 8) u32 32),Z1076⟩,⟨Z1503,(R (R Z2834 u120 120) u127 127),(R Z5256 u62 62),Z1503⟩⟩,⟨⟨(R u23 Z320 23),Z1990,Z3763,(R Z5763 u32 32)⟩,⟨(R Z612 u92 92),Z2242,(R Z4516 u32 32),Z6704⟩,⟨(R u24 (R u23 Z1153 23) 24),(R u113 Z2512 113),(R (R (R Z4951 u20 20) u84 84) u127 127),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z1588,Z2979,(R (R (R Z5361 u20 20) u62 62) u84 84),Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1731,(R u109 Z3141 109),(R (R (R Z5411 u20 20) u84 84) u127 127)⟩,⟨Z390,Z2054,(R Z4000 u8 8),Z6032⟩,⟨Z772,(R u45 Z2311 45),(R Z4648 u127 127),(R Z7317 u16 16)⟩,⟨(R u30 Z1318 30),(R u113 Z2602 113),(R (R (R Z5077 u20 20) u78 78) u84 84),(R u30 Z1318 30)⟩⟩,⟨⟨(R u65 Z117 65),(R u107 Z1828 107),Z3433,Z5657⟩,⟨Z495,(R u109 (R u107 Z2140 107) 109),(R Z4160 u78 78),Z6116⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2331 45),(R (R (R Z4794 u8 8) u20 20) u84 84),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1397,(R u113 Z2726 113),(R (R Z5182 u78 78) u127 127),Z1397⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z1918 109),Z3672,Z5719⟩,⟨(R u107 Z547 107),(R u43 Z2225 43),Z4426,Z6372⟩,⟨Z1127,Z2435,(R (R (R Z4905 u20 20) u78 78) u84 84),Z1127⟩,⟨(R Z1513 u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z5283 u62 62),(R Z1513 u94 94)⟩⟩,⟨⟨Z333,Z1994,Z3843,(R (R Z5777 u32 32) u62 62)⟩,⟨(R Z616 u92 92),(R u43 Z2247 43),(R Z4546 u62 62),Z7125⟩,⟨(R u24 (R u23 Z1157 23) 24),(R u113 Z2517 113),(R Z5000 u62 62),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u23 Z1592 23),(R u124 Z2988 124),(R (R Z5366 u20 20) u84 84),(R u23 Z1592 23)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1770,(R Z3209 u94 94),(R Z5598 u32 32)⟩,⟨(R Z400 u88 88),(R u56 Z2061 56),(R (R Z4012 u8 8) u32 32),Z6048⟩,⟨Z776,(R u109 Z2316 109),(R Z4688 u62 62),(R Z7351 u16 16)⟩,⟨(R u30 Z1325 30),(R u113 Z2614 113),(R (R (R (R Z5086 u20 20) u62 62) u78 78) u84 84),(R u30 Z1325 30)⟩⟩,⟨⟨(R u65 Z128 65),Z1856,Z3463,(R Z5665 u32 32)⟩,⟨Z505,Z2178,(R (R Z4184 u62 62) u78 78),Z6156⟩,⟨Z926,(R u45 Z2338 45),(R (R Z4839 u8 8) u32 32),Z926⟩,⟨(R Z1409 u92 92),Z2780,(R (R Z5196 u20 20) u84 84),(R Z1409 u92 92)⟩⟩,⟨⟨Z247,Z1939,Z3716,Z5738⟩,⟨(R u107 Z556 107),(R u107 Z2232 107),(R Z4466 u127 127),Z6440⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z2459 u16 16) u64 64),(R Z4916 u78 78),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z1517 u94 94),(R u56 (R u24 Z2853 24) 56),(R Z5297 u127 127),(R Z1517 u94 94)⟩⟩,⟨⟨(R Z347 u87 87),Z2020,Z3868,Z5797⟩,⟨(R u45 Z634 45),(R u107 Z2272 107),(R Z4556 u32 32),(R Z7177 u16 16)⟩,⟨Z1284,(R u113 Z2521 113),(R Z5013 u32 32),Z1284⟩,⟨Z1610,Z2999,(R (R (R Z5373 u20 20) u32 32) u84 84),Z1610⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12428 ok12428)
