import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288798956634136) (lf 57349) (lf 57349)) (node (lf 15637749897) (lf 1008906380142968886) (lf 15637749897) (lf 15637749897)) (node (lf 8117504253868195217548) (lf 6936615359831718608908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823949)) (node (node (lf 756688309476966532) (lf 6198817661073102192664) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4093943829) (lf 9371954901322555981888) (lf 4093943829) (lf 4093943829)) (node (lf 64327135043605) (lf 1153011674492731412) (lf 64327135043605) (lf 64327135043605)) (lf 7852679253)) (node (node (lf 2080579607) (lf 7527028273677414498334) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705567) (lf 1044957718224109576) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 1153049058962374692) (lf 1728667) (lf 1728667)) (lf 3195139)) (node (node (lf 10671579279) (lf 9371846801737359360040) (lf 10671579279) (lf 10671579279)) (node (lf 57729796874309) (lf 828740405888663560) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1071960077756121148) (lf 15906709733) (lf 15906709733)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684992683) (lf 900822188109135930) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967695) (lf 936849886958714892) (lf 131405666967695) (lf 131405666967695)) (lf 16175194347)) (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 8855446071655795523656) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 9002857866071852417044) (lf 581655) (lf 581655)) (lf 16577880247)) (node (node (lf 10330573011789929414664) (lf 7527109338470707314718) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 950373881590972452) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 7674701309857208188966) (lf 778319) (lf 778319)) (lf 3408145)) (node (node (lf 1351843) (lf 131952670539816) (lf 1351843) (lf 1351843)) (node (lf 128107132035269) (lf 1153011673687425032) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 140753461772398) (lf 15638257831) (lf 15638257831)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 864793393975787578) (lf 11074117765) (lf 11074117765)) (node (lf 1564839) (lf 116560715481146) (lf 1564839) (lf 1564839)) (node (lf 7583965263) (lf 1153051256375050252) (lf 7583965263) (lf 7583965263)) (lf 62129856913489)) (node (node (lf 10671480967) (lf 7527109335172172431384) (lf 10671480967) (lf 10671480967)) (node (lf 105565532782744) (lf 9371954907919625748556) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973385289) (lf 1153012775078117412) (lf 5973385289) (lf 5973385289)) (lf 16846250171)) (node (node (lf 14564139161) (lf 9371846796239801221150) (lf 14564139161) (lf 14564139161)) (node (lf 1614019) (lf 1098994318964588586) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 8707709972986590625834) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522847)) (node (node (lf 10847144912192639614982) (lf 14228488276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 1153019370268934152) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 8781713131959281877052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 13691805772) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 8855355995265201438784) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 1153024868229808142) (lf 132506252353743) (lf 132506252353743)) (lf 17248952557)) (node (node (lf 12013723795) (lf 918817894920978456) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 131955623329876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 7674692301558441803812) (lf 1007709) (lf 1007709)) (lf 9445881521099734106334)) (node (node (lf 1269909) (lf 1144001175227400222) (lf 1269909) (lf 1269909)) (node (lf 8412670172896167502018) (lf 1071972722542493758) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 936849889508851762) (lf 1925315) (lf 1925315)) (lf 3326251)) (node (node (lf 1333122667058069512) (lf 864791192066850870) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 100344237589254090412032012) (lf 1153025967338799112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 8560226106682844512324) (lf 15906726091) (lf 15906726091)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 10939990040) (lf 1138821) (lf 1138821)) (node (lf 1342130966965346338) (lf 12214796342) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898083468) (lf 1152999579327774732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080994218402152620)) (node (node (lf 900812294652502148) (lf 7379409281792660979736) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1499191) (lf 12885884992) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 828760197903564820) (lf 119311307415701) (lf 119311307415701)) (lf 16443654372)) (node (node (lf 10671562903) (lf 92369580261406) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117051) (lf 950373879980359692) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 8560054953404329705510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 918826691014000680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877828) (lf 1152999579059339272) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1044939579503476798) (lf 16443613413) (lf 16443613413)) (lf 3457353))) (node (node (node (lf 4630585349) (lf 900827139132686376) (lf 4630585349) (lf 4630585349)) (node (lf 12684992677) (lf 8265060181606887161914) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125265038) (lf 1153024868095590412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114734831)) (node (node (lf 11610988677) (lf 954857689203769368) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 9002947938064399990804) (lf 2023641) (lf 2023641)) (lf 1144050111280365750)) (node (node (lf 10268893333) (lf 102265185058846) (lf 10268893333) (lf 10268893333)) (node (lf 175926223028284) (lf 140752454975524) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827023) (lf 8560226090190170095654) (lf 1827023) (lf 1827023)) (lf 3522833)) (node (node (lf 1351717) (lf 12215222326) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 6936723444023752441864) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1153025970828460092) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 12482723875) (lf 13221798021) (lf 13221798021)) (node (lf 1958079) (lf 9371954898024021098554) (lf 1958079) (lf 1958079)) (node (lf 62128917192781) (lf 7674584203072756809742) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107241)) (node (node (lf 1006739465) (lf 102264782405656) (lf 1006739465) (lf 1006739465)) (node (lf 33539064487979) (lf 139651667968076) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 828760198977306660) (lf 8120967257) (lf 8120967257)) (lf 14093884496544902398014)) (node (node (lf 2080595987) (lf 8265069173412979130398) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 17181597880) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 7674728333653995716650) (lf 876611) (lf 876611)) (lf 3309861)) (node (node (lf 127004935774343) (lf 1409144) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772278987) (lf 1044936277747367944) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 1153055657642852412) (lf 132506789159081) (lf 132506789159081)) (lf 3342701))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (node (lf 133603213598867) (lf 7822347334334842257472) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353737) (lf 8560226076996030562318) (lf 132506252353737) (lf 132506252353737)) (lf 17248952529)) (node (node (lf 46730922074131) (lf 113259898847256) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953559227) (lf 131956428636256) (lf 12953559227) (lf 12953559227)) (node (lf 1007643) (lf 1153024869706203172) (lf 1007643) (lf 1007643)) (lf 9408965512754617893054)) (node (node (lf 1548437) (lf 100066832859176) (lf 1548437) (lf 1548437)) (node (lf 8412670172895966150788) (lf 1044951125986181200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 8707709977384637136946) (lf 1597603) (lf 1597603)) (lf 3359035)) (node (node (lf 15637749927) (lf 8265042165009354391606) (lf 15637749927) (lf 15637749927)) (node (lf 130305886871749) (lf 8707800026287440527368) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1153052359644790852) (lf 16040943787) (lf 16040943787)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 819744752982736926) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 7822284280641524072506) (lf 12550774955) (lf 12550774955)) (node (lf 100948774286038799349235726) (lf 1153011673955860492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1080994217999302828)) (node (node (lf 2885804043) (lf 9371657641756916432920) (lf 2885804043) (lf 2885804043)) (node (lf 11437512784544503578646) (lf 8855355999663247949896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8117540287063797563540) (lf 1153019371074240532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443539668)) (node (node (lf 12282159251) (lf 11544018974) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309471) (lf 140751649488910) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 846777896155971622) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 1581209) (lf 113260972589096) (lf 1581209) (lf 1581209)) (node (lf 99135754527527676485861384) (lf 9002677715489687502856) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 936856486981271620) (lf 16443547813) (lf 16443547813)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (node (lf 15906349229) (lf 9371864826031473524794) (lf 15906349229) (lf 15906349229)) (node (lf 53331750412365) (lf 8781505939988143390732) (lf 53331750412365) (lf 53331750412365)) (lf 140203773452495)) (node (node (lf 1171471) (lf 11543969816) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 139651399532616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 1153052356423565332) (lf 1728663) (lf 1728663)) (lf 1693419988264484952)) (node (node (lf 101715094462601) (lf 8265006123018195828766) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575609) (lf 950357389318963242) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 8707908129171172032550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473689)) (node (node (lf 8412490009117514285188) (lf 954873083708735560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906121) (lf 1153012773199069192) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755017) (lf 8560226102284798001212) (lf 66527500755017) (lf 66527500755017)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 1144016570873266234) (lf 2617319431) (lf 2617319431)) (node (lf 1417385) (lf 139650460008506) (lf 1417385) (lf 1417385)) (node (lf 6510223433) (lf 1153014972625010702) (lf 6510223433) (lf 6510223433)) (lf 132507192074449)) (node (node (lf 1225023080049508360) (lf 864774699392434200) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 103916399648939) (lf 123159127523406) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901657) (lf 1153019372147982372) (lf 8120901657) (lf 8120901657)) (lf 141304358985975)) (node (node (lf 1269907) (lf 954849990474891294) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 1062972120223285308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 8781587021274110623786) (lf 1990885) (lf 1990885)) (lf 3227943)) (node (node (lf 127005875298439) (lf 7527109351664846848054) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 140749837500424) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 8560226103384309628990) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342703))) (node (node (node (lf 4899151881) (lf 15033983072) (lf 4899151881) (lf 4899151881)) (node (lf 1089973376418857106) (lf 113262583201856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080987069898670280) (lf 1153049057485979662) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16577896691)) (node (node (lf 10268876947) (lf 9371954879332323426328) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244535) (lf 16107110512) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 1153029267752779812) (lf 1810635) (lf 1810635)) (lf 141304291786976)) (node (node (lf 1810621) (lf 9371783751342576058408) (lf 1810621) (lf 1810621)) (node (lf 5302181895) (lf 140753864646772) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 1153025970157371442) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 12416524453) (lf 8265060179407863906358) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 8707908112678497615880) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 1153049061915164752) (lf 62129722712141) (lf 62129722712141)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 1008913529518686238) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967755) (lf 1153014972490792972) (lf 131405666967755) (lf 131405666967755)) (lf 13503584177088541573222)) (node (node (lf 13624254603) (lf 7379454317788934766616) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 113263120072776) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 140749837598740) (lf 974937) (lf 974937)) (lf 8121147495)) (node (node (lf 6715326495144419672198) (lf 100066161770526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551866527) (lf 140752454844436) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 7674692302657953431590) (lf 14832804045) (lf 14832804045)) (lf 3326221)) (node (node (lf 303139) (lf 1008898683561574440) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 6936714436824497684488) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 140751448506448) (lf 7449927719) (lf 7449927719)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 954870335600754742) (lf 10000343173) (lf 10000343173)) (node (lf 1400999) (lf 927843785873408058) (lf 1400999) (lf 1400999)) (node (lf 62127843434569) (lf 8707800028486463782924) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017742)) (node (node (lf 9961593097067773902854) (lf 7600878297068635340824) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 864792845495894168) (lf 9371873843126332932172) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1630359) (lf 6936723459416915230756) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 101715094446217) (lf 9371810767442782191646) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248559289) (lf 950373881993625642) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457315920) (lf 1153055656166457382) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408159)) (node (node (lf 10846928731713944436742) (lf 13825835086) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262138234951729288) (lf 1153014972222357512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 1153035866433257532) (lf 66528037642313) (lf 66528037642313)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 1080973874818842696) (lf 11208302727) (lf 11208302727)) (node (lf 1974441) (lf 109964048269376) (lf 1974441) (lf 1974441)) (node (lf 123709085573325) (lf 936849887092932622) (lf 123709085573325) (lf 123709085573325)) (lf 16175194321)) (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 13825409102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 1062950678135930916) (lf 15101272265) (lf 15101272265)) (lf 141304358953151)) (node (node (lf 10671579275) (lf 9371954882630858309662) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 936853181668393022) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1153052357899960362) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 57727112241189) (lf 9371783759039157452854) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 1153024867827154952) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1153049060707205182) (lf 7315742763) (lf 7315742763)) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 1335416) (lf 110511187370119) (lf 110511187370119)) (node (lf 7852236851) (lf 116561118134336) (lf 7852236851) (lf 7852236851)) (node (lf 1728707) (lf 6936714443421567451156) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 14295441557) (lf 139648178307096) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956087) (lf 1004393985495842824) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 9002947946860493013028) (lf 2056415) (lf 2056415)) (lf 1157564758318907584)) (node (node (lf 10551960965571011592206) (lf 864783495485456424) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503843527) (lf 7010393326728413020168) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 1153055656971763762) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 128105521160357) (lf 113261912113206) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960629957) (lf 1153055654153191432) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429734148749317144652) (lf 1153055660595642472) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 756694357796782104) (lf 90119) (lf 90119)) (node (lf 128105521160329) (lf 123157516910646) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707800064226900869260) (lf 7010402336126691033100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057627309)) (node (node (lf 900803497552822404) (lf 774706007527112728) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7852236837) (lf 1080969471739166784) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400632900) (lf 8560036929110215540756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528306045013)) (node (node (lf 3691192343) (lf 7600815249972386922526) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 140751649439752) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 8781713118765142343716) (lf 2056395) (lf 2056395)) (lf 3219847)) (node (node (lf 10671546511) (lf 7600977385056530694184) (lf 10671546511) (lf 10671546511)) (node (lf 44535120437257) (lf 6936615357632695353352) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1098981675520393276) (lf 16443580645) (lf 16443580645)) (lf 3293509))) (node (node (node (lf 1089541) (lf 1144003926154002462) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 109963645616186) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125297862) (lf 140749837533196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192058063)) (node (node (lf 1207006482449645572) (lf 9371702677753190219800) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 1153024868632461332) (lf 974871) (lf 974871)) (lf 17114783975)) (node (node (lf 1261056275853262868) (lf 8264979101420431556638) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9371810785588751548574) (lf 1004417077119418404) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1040479) (lf 8560145025396877279270) (lf 1040479) (lf 1040479)) (lf 3440913)) (node (node (lf 1368227) (lf 11275272232) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 6272640657369000624136) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 140753864425588) (lf 16577847527) (lf 16577847527)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 900822190994817082) (lf 13221601413) (lf 13221601413)) (node (lf 1368207) (lf 9371900854828492554298) (lf 1368207) (lf 1368207)) (node (lf 53331750395977) (lf 1153052355886694412) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695761)) (node (node (lf 13892706439) (lf 8264979098121896673304) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 131955086458956) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 7674611236765148987428) (lf 8120901717) (lf 8120901717)) (lf 1144052310303654074)) (node (node (lf 119309428007049) (lf 7600977379558972555294) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 140751649718314) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1153024870108856362) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 12282306727) (lf 15033794656) (lf 12282306727) (lf 12282306727)) (node (lf 13893214411) (lf 846777894142705672) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 9003074060844199149628) (lf 132506789404873) (lf 132506789404873)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 1144026468625399884) (lf 11208417415) (lf 11208417415)) (node (lf 3959873587) (lf 918839885153534016) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 7674701296663068655630) (lf 123709085556937) (lf 123709085556937)) (lf 16175177937)) (node (node (lf 7748434236364146507923) (lf 112160387203096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 9372026969911710318676) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 8560136017098110894116) (lf 761883) (lf 761883)) (lf 9445881521099733975230)) (node (node (lf 1269901) (lf 139648580960286) (lf 1269901) (lf 1269901)) (node (lf 7822338331541218279556) (lf 140751649882174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1098979476094484530) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 11342766245) (lf 105565330604086) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 7674728314962298044424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1153035866970128452) (lf 15906726059) (lf 15906726059)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (node (lf 1342130965958639626) (lf 139650191573046) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1695823) (lf 9002677717688710758412) (lf 1695823) (lf 1695823)) (lf 8855504637150434525356)) (node (node (lf 1138699) (lf 7600770210677578252312) (lf 1138699) (lf 1138699)) (node (lf 34638307680295) (lf 1144019866925072448) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 6936777493816350752788) (lf 134704738771093) (lf 134704738771093)) (lf 16443654356)) (node (node (lf 10268893319) (lf 9371702681051725103134) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117047) (lf 1062965519932293132) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 1153014974235623462) (lf 1810525) (lf 1810525)) (lf 3326211)) (node (node (lf 1302681) (lf 112161460944936) (lf 1302681) (lf 1302681)) (node (lf 99135164195684672269221896) (lf 6124985639985762959368) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1062953978012991550) (lf 15906676933) (lf 15906676933)) (lf 3490121))) (node (node (node (lf 1409392645) (lf 927833893154439208) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 8855355991966666555450) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092016033906830) (lf 7674701295563557027852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194319)) (node (node (lf 13758472325) (lf 1008900884732313624) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 9372026963314640552008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 1153035863748902932) (lf 1777815) (lf 1777815)) (lf 13872496543863466164312)) (node (node (lf 84122774184073) (lf 9371783745845017919518) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028284) (lf 950352991003951142) (lf 175926223028284) (lf 175926223028284)) (node (lf 2089183) (lf 8707800042780114944038) (lf 2089183) (lf 2089183)) (lf 3375385)) (node (node (lf 10773348921001831055364) (lf 954865387127341114) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668971721) (lf 7010510420318724866056) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 7674728343549600366652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 12483584058) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1958031) (lf 131953878499386) (lf 1958031) (lf 1958031)) (node (lf 6510223437) (lf 1153011674090078222) (lf 6510223437) (lf 6510223437)) (lf 141303419363565)) (node (node (lf 5435940877) (lf 7527136356769936703512) (lf 5435940877) (lf 5435940877)) (node (lf 67624059232299) (lf 116562057658446) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288921) (lf 6936777502612443775012) (lf 6510288921) (lf 6510288921)) (lf 14093884496544365527102)) (node (node (lf 2080595979) (lf 927828392710619166) (lf 2080595979) (lf 2080595979)) (node (lf 97926681079912863791333380) (lf 17181696184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1153029268155433002) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 12282290311) (lf 17047060606) (lf 12282290311) (lf 12282290311)) (node (lf 13893197963) (lf 1062950676256882696) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 7674728344649111994430) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162479))) (node (node (node (lf 1677795335) (lf 14228676692) (lf 1677795335) (lf 1677795335)) (node (lf 837769598262853778) (lf 8265069192104676802624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322191048) (lf 8707800029585975410702) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9445818464107210014928)) (node (node (lf 5704425491) (lf 9371873814539030609944) (lf 5704425491) (lf 5704425491)) (node (lf 12685107373) (lf 15033368672) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608356753915930) (lf 7674701308757696561188) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358904033)) (node (node (lf 1810581) (lf 7084387486198430908456) (lf 1810581) (lf 1810581)) (node (lf 1630279) (lf 1062965524495695952) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9002857882564526833714) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244351)) (node (node (lf 101716168335497) (lf 900819989085880374) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713566560397) (lf 8781587002582412951560) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 1153055658179723332) (lf 16846250155) (lf 16846250155)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 878301993499017246) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 8265006138411358617658) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 7674593209172499939340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1957999)) (node (node (lf 9597722763) (lf 6715371531134182948888) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091763) (lf 918844283200045128) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 846777894948012052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 10671546503) (lf 6863008537417445982238) (lf 10671546503) (lf 10671546503)) (node (lf 140200551866551) (lf 950352989795991572) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305045) (lf 936849888703545382) (lf 15101305045) (lf 15101305045)) (lf 3178765)) (node (node (lf 1843353) (lf 9371873823335123632168) (lf 1843353) (lf 1843353)) (node (lf 114912455614661) (lf 1153002877594271752) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 140750643200068) (lf 15369543845) (lf 15369543845)) (lf 3440975))) (node (node (node (lf 4630683653) (lf 123158389948512) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 7822347331036307374138) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434573) (lf 1153025967607234572) (lf 62127843434573) (lf 62127843434573)) (lf 17114718439)) (node (node (lf 5301723147) (lf 1144008873553674264) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 8265069198701746569292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 1153055654958497812) (lf 2023647) (lf 2023647)) (lf 1693419988130267224)) (node (node (lf 10268876937) (lf 8855301933377975222302) (lf 10268876937) (lf 10268876937)) (node (lf 12953559225) (lf 116010826154026) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 8781695105466144456742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490073)) (node (node (lf 1026913085091496068) (lf 109962706485320) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 828755799051681800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 8707800054874742849596) (lf 66528037642341) (lf 66528037642341)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 1581229) (lf 7527172407557188288576) (lf 1581229) (lf 1581229)) (node (lf 7583965257) (lf 7674647253467540111374) (lf 7583965257) (lf 7583965257)) (lf 16175194345)) (node (node (lf 149538950201356) (lf 105563317338136) (lf 149538950201356) (lf 149538950201356)) (node (lf 102816351084699) (lf 9371954909019137376334) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 846777896021753892) (lf 15101272277) (lf 15101272277)) (lf 141304358985967)) (node (node (lf 1269899) (lf 116558836432926) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 1098994320172548156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1153035865225297962) (lf 1876163) (lf 1876163)) (lf 3309863)) (node (node (lf 8486322021408760414342) (lf 7822257256844736544822) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 7674692286165279014920) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110232232) (lf 8707800055974254477374) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375473))) (node (node (node (lf 4899282953) (lf 1144037461594194016) (lf 4899282953) (lf 4899282953)) (node (lf 8929061901273685835922) (lf 9371873836529263165504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898653896) (lf 1153051256509267982) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16846332147)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244511) (lf 139654083887216) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 8560226089090658467876) (lf 2056413) (lf 2056413)) (lf 141304291786944)) (node (node (lf 12684796045) (lf 7379562412976084877352) (lf 12684796045) (lf 12684796045)) (node (lf 13893181639) (lf 6272523563778688778248) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 8560226096787239862322) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 11342749833) (lf 112162400469046) (lf 11342749833) (lf 11342749833)) (node (lf 114912724033677) (lf 8781695088973470040072) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 1153051260938453072) (lf 62129722662989) (lf 62129722662989)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 10603487262) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 9371810782835944980538) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 7674647252368028483596) (lf 114912858300559) (lf 114912858300559)) (lf 13503521126143666995278)) (node (node (lf 11476787339) (lf 7600815246673852039192) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 8265096218100487585864) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 7010609506107596963860) (lf 729111) (lf 729111)) (lf 8121147447)) (node (node (lf 1253401) (lf 9371765731446508404766) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 1004393987374891044) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 8560136018197622521894) (lf 1810645) (lf 1810645)) (lf 3211535)) (node (node (lf 319523) (lf 123156577386536) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 7010501413119470108680) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 140753059119208) (lf 16040927463) (lf 16040927463)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 1008913531129298998) (lf 11074084997) (lf 11074084997)) (node (lf 1564843) (lf 113262180548666) (lf 1564843) (lf 1564843)) (node (lf 5436465225) (lf 8781587004781436207116) (lf 5436465225) (lf 5436465225)) (lf 1974385)) (node (node (lf 10671480971) (lf 8855256894083166552088) (lf 10671480971) (lf 10671480971)) (node (lf 105565532897448) (lf 116561923440716) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023575) (lf 7010510435711887654948) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 119309428007061) (lf 8855337962174994251806) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248559289) (lf 1044951123436044330) (lf 17248559289) (lf 17248559289)) (node (lf 15101272273) (lf 1153019372550635562) (lf 15101272273) (lf 15101272273)) (lf 3440927)) (node (node (lf 10847144912192706764834) (lf 1144027566593523790) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262142083443769480) (lf 828760197098258440) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 8707908141265799938108) (lf 66528037642281) (lf 66528037642281)) (lf 3178857))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (node (lf 1974465) (lf 9371846814931498893376) (lf 1974465) (lf 1974465)) (node (lf 132505178595533) (lf 140749837549582) (lf 132505178595533) (lf 132505178595533)) (lf 132507057856721)) (node (node (lf 10134659219) (lf 9371846792941266337816) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 139651802185806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 1098979475154960420) (lf 15101272217) (lf 15101272217)) (lf 141304358887615)) (node (node (lf 12550660251) (lf 131951999451166) (lf 12550660251) (lf 12550660251)) (node (lf 125907571875973) (lf 950373883335802942) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 1153055656434892842) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 57727112241161) (lf 7527136373262611120182) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 7231979435594699227144) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 1153051259730493502) (lf 7449960491) (lf 7449960491)) (lf 3506545))) (node (node (node (lf 110512261111943) (lf 1597560) (lf 110512261111943) (lf 110512261111943)) (node (lf 3422855189) (lf 9371900858127027437632) (lf 3422855189) (lf 3422855189)) (node (lf 1990867) (lf 7010501419716539875348) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 14295408773) (lf 6862945487022662680606) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 950352988990685192) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 1153035864822644772) (lf 1826971) (lf 1826971)) (lf 141303352131776)) (node (node (lf 10551960982613777399830) (lf 105564391079976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893165191) (lf 7674476113383164837896) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 855787295641944124) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 128104447385737) (lf 8265096208204882935862) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 6051171644292049518604) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639370194860933196) (lf 1153055660864077932) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3473791))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819744752580083736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9371954895824997842998) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 7674485122781442850828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307497500845)) (node (node (lf 900812293645844612) (lf 6862900447727854010392) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236821) (lf 131954281152576) (lf 7852236821) (lf 7852236821)) (node (lf 102762089264516544363790356) (lf 1153012774004375572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121131093)) (node (node (lf 3691241495) (lf 8264898036627138740254) (lf 3691241495) (lf 3691241495)) (node (lf 11732696719620923932726) (lf 950352989259120652) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1663131) (lf 1153051257985663012) (lf 1663131) (lf 1663131)) (lf 3227907)) (node (node (lf 12819095703) (lf 8265060171711282511912) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 7010402333927667777544) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 140750106329148) (lf 15638241477) (lf 15638241477)) (lf 3342661))) (node (node (node (lf 872488965) (lf 1144021518340046878) (lf 872488965) (lf 872488965)) (node (lf 15906218155) (lf 9371846811632964010042) (lf 15906218155) (lf 15906218155)) (node (lf 8191291231262545068174) (lf 7674692288364302270476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194343)) (node (node (lf 11610988683) (lf 819749700382408728) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 9371954905720602493000) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777875) (lf 7674701299961603538964) (lf 1777875) (lf 1777875)) (lf 17114783927)) (node (node (lf 1261056275853262856) (lf 8855274911780210950174) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 1044957720103157796) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1153025969352065062) (lf 778271) (lf 778271)) (lf 3457297)) (node (node (lf 1400995) (lf 139649252048936) (lf 1400995) (lf 1400995)) (node (lf 128107668906181) (lf 6567788562548890320904) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 7674701321951836094524) (lf 16040911047) (lf 16040911047)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 1008908582051905594) (lf 11074183301) (lf 11074183301)) (node (lf 1958055) (lf 1008908579166224442) (lf 1958055) (lf 1958055)) (node (lf 62127843418185) (lf 1153055654421626892) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792662138960)) (node (node (lf 13892837519) (lf 8855274908481676066840) (lf 13892837519) (lf 13892837519)) (node (lf 34638710399027) (lf 9372026965513663807564) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 8560054952304818077732) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 7969822186296669536392) (lf 918821193455861790) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663171) (lf 140751649783858) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 7674701312056231444522) (lf 876645) (lf 876645)) (lf 3195173)) (node (node (lf 100616656707719) (lf 1144037462198173792) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 882806691161735176) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 1153051259596275772) (lf 132506789388489) (lf 132506789388489)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 1008919577168183374) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 112163071557696) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178579145) (lf 1153025967741452302) (lf 132505178579145) (lf 132505178579145)) (lf 17248952553)) (node (node (lf 1220629) (lf 8265069170114444247064) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 14228062292) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 8707709969688055742500) (lf 1007691) (lf 1007691)) (lf 9445881521099197104318)) (node (node (lf 1548443) (lf 11544100904) (lf 1548443) (lf 1548443)) (node (lf 8412634141899923931268) (lf 950373883738456132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 140749837844530) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 12416524455) (lf 9371810780636921724982) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 1153029265873731592) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 1153049061109858372) (lf 16846282987) (lf 16846282987)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1144003925751349272) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 7527136375461634375738) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028331806735) (lf 1153002877862707212) (lf 61028331806735) (lf 61028331806735)) (lf 1080994218401956012)) (node (node (lf 1006739467) (lf 711652312061558808) (lf 1006739467) (lf 1006739467)) (node (lf 11437260579116744491030) (lf 139650862661696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704470204565) (lf 7010564470111323176980) (lf 134704470204565) (lf 134704470204565)) (lf 134706416615636)) (node (node (lf 12282175639) (lf 900814494077878302) (lf 12282175639) (lf 12282175639)) (node (lf 17114341567) (lf 140751649472524) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 8560090982201348735014) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 1581215) (lf 8265069178910537269288) (lf 1581215) (lf 1581215)) (node (lf 99135754491495030974873608) (lf 828743704423596040) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676901) (lf 1071961177267748926) (lf 15906676901) (lf 15906676901)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 1008913530189774888) (lf 2483134469) (lf 2483134469)) (node (lf 15906218149) (lf 918836586618650682) (lf 15906218149) (lf 15906218149)) (node (lf 1712209) (lf 8560145011103226118156) (lf 1712209) (lf 1712209)) (lf 140203773485263)) (node (node (lf 13758734477) (lf 1080958478770372632) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925142) (lf 13422755912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 1153049057888632852) (lf 1728711) (lf 1728711)) (lf 1693419988264583272)) (node (node (lf 10268893321) (lf 7527136360068471586846) (lf 10268893321) (lf 10268893321)) (node (lf 21475369022) (lf 950373881725190182) (lf 21475369022) (lf 21475369022)) (node (lf 1826975) (lf 8781587019075087368230) (lf 1826975) (lf 1826975)) (lf 3408153)) (node (node (lf 774711505958748292) (lf 12483657786) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119311039013001) (lf 7674593206973476683784) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 8707746011679214305340) (lf 1908841) (lf 1908841)) (lf 3490145))) (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (node (lf 16040419471) (lf 12483231802) (lf 16040419471) (lf 16040419471)) (node (lf 7583965261) (lf 7674593210272011567118) (lf 7583965261) (lf 7583965261)) (lf 132507192107217)) (node (node (lf 5435940873) (lf 7600923333064909127704) (lf 5435940873) (lf 5435940873)) (node (lf 34638576115755) (lf 8855446074954330406990) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 7010564478907416199204) (lf 8120901705) (lf 8120901705)) (lf 14093884494345342271550)) (node (node (lf 3959676955) (lf 113260301500446) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 950373883201585212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 8560226092389193351210) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 15503646887) (lf 7084387493895012302902) (lf 15503646887) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 1071957875511640072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461608) (lf 8560172060188781084734) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211631))) (node (node (node (lf 1677795333) (lf 123158389522528) (lf 1677795333) (lf 1677795333)) (node (lf 1089973376620322978) (lf 8855365002464456196160) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080978823360118984) (lf 8781587005880947834894) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1990771)) (node (node (lf 1677893637) (lf 116558433779736) (lf 1677893637) (lf 1677893637)) (node (lf 105565801365676) (lf 1144037459111116896) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827037) (lf 8560145024297365651492) (lf 1827037) (lf 1827037)) (lf 141304358904001)) (node (node (lf 1548429) (lf 8855274917277769089064) (lf 1548429) (lf 1548429)) (node (lf 5302198343) (lf 140751650029648) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1153024870645727282) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 128105521160359) (lf 109963377180726) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871693) (lf 9002947931467330224136) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 8707908152260916215888) (lf 15772246187) (lf 15772246187)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 837759151492251678) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 8855301948771138011194) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929432590) (lf 1153012773467504652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856929871)) (node (node (lf 10403029131) (lf 6862945483724127797272) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957927) (lf 112163608428616) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 936849887495585812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147507)) (node (node (lf 12282224791) (lf 7084369466302363254814) (lf 12282224791) (lf 12282224791)) (node (lf 12819325087) (lf 950362885400789012) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 1044936279760633894) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 1843393) (lf 8265096200508301541416) (lf 1843393) (lf 1843393)) (node (lf 128106595147973) (lf 6272631650169745866760) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1044949475108126800) (lf 7449944167) (lf 7449944167)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 1409187) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 8265069188806141919290) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 1153029266142167052) (lf 5436465229) (lf 5436465229)) (lf 16040911055)) (node (node (lf 2080497671) (lf 6863008534118911098904) (lf 2080497671) (lf 2080497671)) (node (lf 106115288719529) (lf 8855365009061525962828) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 6272640672762163413028) (lf 1826967) (lf 1826967)) (lf 2056315)) (node (node (lf 12416393365) (lf 864777997927317534) (lf 12416393365) (lf 12416393365)) (node (lf 17248559293) (lf 950362886877184042) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457348696) (lf 1153049059096592422) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522841)) (node (node (lf 1026915284114751620) (lf 13423181896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7969930299079227113608) (lf 7674611221371986198536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227529) (lf 8781587031169715273788) (lf 62129454227529) (lf 62129454227529)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 1974445) (lf 8855337980866691924032) (lf 1974445) (lf 1974445)) (node (lf 7584096337) (lf 1153019370671587342) (lf 7584096337) (lf 7584096337)) (lf 141303419363537)) (node (node (lf 149538950201352) (lf 7527172385566955733016) (lf 149538950201352) (lf 149538950201352)) (node (lf 138001260109995) (lf 131955220676686) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 936849888569327652) (lf 14564368585) (lf 14564368585)) (lf 141304358985919)) (node (node (lf 1532059) (lf 1008893186003435550) (lf 1532059) (lf 1532059)) (node (lf 112713432342661) (lf 140751649865788) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1153049059365027882) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 1384489) (lf 837769594302578742) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 8560136001704948105224) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992018976014504) (lf 8781587032269226901566) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 1144037463741677664) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094058533) (lf 8855392024062220468288) (lf 4094058533) (lf 4094058533)) (node (lf 696403) (lf 6567779561946705330196) (lf 696403) (lf 696403)) (lf 16443662515)) (node (node (lf 14295408787) (lf 10201530392) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 17046683768) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 8707800041680603316260) (lf 1810587) (lf 1810587)) (lf 141304291655872)) (node (node (lf 990895282450497676) (lf 7600923341861002149928) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 15503794375) (lf 828739306377019400) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1153035865762168882) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 15637749925) (lf 8265069186607118663734) (lf 15637749925) (lf 15637749925)) (node (lf 130306960662733) (lf 1153049057083326472) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429734148749317144652) (lf 1153052360450097232) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359103)))) (node (node (node (node (lf 1597579) (lf 10940039198) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 7822320309438543102010) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967751) (lf 1153019370537369612) (lf 131405666967751) (lf 131405666967751)) (lf 13503584176538450182222)) (node (node (lf 13624500363) (lf 8264898033328603856920) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091735) (lf 8855392028460266979400) (lf 105015777091735) (lf 105015777091735)) (node (lf 679959) (lf 7674692292762348781588) (lf 679959) (lf 679959)) (lf 8523800631)) (node (node (lf 48929945329673) (lf 7084387480700872769566) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325175) (lf 950352990869733412) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 8707709970787567370278) (lf 1810637) (lf 1810637)) (lf 3293455)) (node (node (lf 352291) (lf 9371954888128416448552) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 7674584199774221926408) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1099008063799459948) (lf 16577798375) (lf 16577798375)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (node (lf 1400975) (lf 9371873833230728282170) (lf 1400975) (lf 1400975)) (node (lf 62128917192783) (lf 1153035863212032012) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281)) (node (node (lf 113810124955787) (lf 100065759117336) (lf 113810124955787) (lf 113810124955787)) (node (lf 105565532897432) (lf 8855446073854818779212) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798002143725928598) (lf 7674593222366639472676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 12416393353) (lf 900806794946347038) (lf 12416393353) (lf 12416393353)) (node (lf 2105537) (lf 1062965521945559082) (lf 2105537) (lf 2105537)) (node (lf 17248821465) (lf 855785095679164458) (lf 17248821465) (lf 17248821465)) (lf 3473695)) (node (node (lf 10847144904496058220550) (lf 1008922876307046484) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 7674647250169005228040) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 8781695117560772362300) (lf 62129453998121) (lf 62129453998121)) (lf 3211625))) (node (node (node (lf 10134610055) (lf 1008918479804039244) (lf 10134610055) (lf 10134610055)) (node (lf 16174653609) (lf 7600977398250670227520) (lf 16174653609) (lf 16174653609)) (node (lf 123709085573321) (lf 7674692289463813898254) (lf 123709085573321) (lf 123709085573321)) (lf 16175177961)) (node (node (lf 10403094675) (lf 7600977376260437671960) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 123159530176596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 140749837729828) (lf 14564270233) (lf 14564270233)) (lf 140204578889967)) (node (node (lf 12550627475) (lf 9372026940224896368670) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 1044951124778221630) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 846777896961278002) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 57727112224777) (lf 7600923349557583544374) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 7674701293364533772296) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1153052359242137662) (lf 16040960235) (lf 16040960235)) (lf 3539313))) (node (node (node (lf 110511187370117) (lf 17046986878) (lf 110511187370117) (lf 110511187370117)) (node (lf 7852154917) (lf 1008911877701107776) (lf 7852154917) (lf 7852154917)) (node (lf 1728659) (lf 7674584206371291693076) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 954846693886673028) (lf 7084306415907579953182) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148511) (lf 950373879711924232) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 8707908128071660404772) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 10551960982613777399822) (lf 9371810772940340330536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503777927) (lf 1152998479547695112) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 936852088934760508) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 12416524425) (lf 116560447045686) (lf 12416524425) (lf 12416524425)) (node (lf 130306960629901) (lf 6124958620587021942796) (lf 130306960629901) (lf 130306960629901)) (lf 132507057873101) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 918841536568459288) (lf 1106053) (lf 1106053)) (node (lf 1342104577679573002) (lf 131953610063926) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707854107422429315212) (lf 8781289767206029213708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1080994218402152652)) (node (node (lf 900812294652502150) (lf 7084261376612771282968) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7852040213) (lf 9372026958916594040896) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726248130400632852) (lf 1153014973027663892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706416615636)) (node (node (lf 10268893331) (lf 756691606870229022) (lf 10268893331) (lf 10268893331)) (node (lf 106115691405495) (lf 950367282910494732) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 1153055656032239652) (lf 2056347) (lf 2056347)) (lf 3252619)) (node (node (lf 12819095695) (lf 8855355982071061905448) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874249) (lf 7674485120582419595272) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 936853188446388286) (lf 15638241445) (lf 15638241445)) (lf 3424585))) (node (node (node (lf 2483101701) (lf 837761900606865448) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 7600977394952135344186) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 8707709956493916209164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735759)) (node (node (lf 13758472331) (lf 837764098891923480) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418983) (lf 1080973869785677896) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 1153025968144105492) (lf 1777863) (lf 1777863)) (lf 16577781943)) (node (node (lf 1261056275853246472) (lf 837756400163045406) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028284) (lf 140751649669156) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843423) (lf 1153029267886997542) (lf 1843423) (lf 1843423)) (lf 3490065)) (node (node (lf 1466531) (lf 1080963977670688822) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 828753600028393480) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 8707718990081450033212) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 102265521111098) (lf 13221666949) (lf 13221666949)) (node (lf 1564815) (lf 123157785346106) (lf 1564815) (lf 1564815)) (node (lf 5436448841) (lf 1153002877996924942) (lf 5436448841) (lf 5436448841)) (lf 1657386792527921232)) (node (node (lf 927828394254614662) (lf 837753101628162072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399019) (lf 13691191372) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 1153014974101405732) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 112160789856286) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 140752455090226) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1153025969620500522) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 127005875314855) (lf 16107536496) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 936849886690279432) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 1153052359107919932) (lf 128108474212521) (lf 128108474212521)) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 13826023502) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 9371864829330008408128) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353741) (lf 1153029266276384782) (lf 132506252353741) (lf 132506252353741)) (lf 16175145169)) (node (node (lf 1677893651) (lf 927825094175735832) (lf 1677893651) (lf 1677893651)) (node (lf 106115557187757) (lf 139652204838996) (lf 106115557187757) (lf 106115557187757)) (node (lf 614427) (lf 9002857874867945439268) (lf 614427) (lf 614427)) (lf 9445881518900173848766)) (node (node (lf 1220749) (lf 7084369471799921393704) (lf 1220749) (lf 1220749)) (node (lf 8412670170696942895236) (lf 1062965523690389572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 7010609522600271380530) (lf 1990819) (lf 1990819)) (lf 3506487)) (node (node (lf 11342766217) (lf 7822320307239519846454) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323595) (lf 8560226073697495678984) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 1153051260133146692) (lf 16040943819) (lf 16040943819)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 756694358199435294) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 7600923351756606799930) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465414) (lf 7674584201973245181964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1067481769849749676)) (node (node (lf 2885787659) (lf 86871619387416) (lf 2885787659) (lf 2885787659)) (node (lf 11437512784544503578662) (lf 8265060189303468556360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406084) (lf 9002812830075578630164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 10671546515) (lf 1008900885134966814) (lf 10671546515) (lf 10671546515)) (node (lf 12819325111) (lf 950352989393338382) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 1153019372282200102) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 1843359) (lf 927833890268758056) (lf 1843359) (lf 1843359)) (node (lf 99135754527527676485877768) (lf 7674512142180183867400) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 140750240546878) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 1080971124227833896) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 112162668904506) (lf 12684992653) (lf 12684992653)) (node (lf 44535523156041) (lf 8707718963693170966540) (lf 44535523156041) (lf 44535523156041)) (lf 17114718443)) (node (node (lf 918828891447050372) (lf 94568201519128) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 1144024264971583560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 1153051256911921172) (lf 2023635) (lf 2023635)) (lf 1693419988264583256)) (node (node (lf 12416393367) (lf 7600923336363444011038) (lf 12416393367) (lf 12416393367)) (node (lf 21475369020) (lf 1044957720237375526) (lf 21475369020) (lf 21475369020)) (node (lf 1843297) (lf 1153035864956862502) (lf 1843297) (lf 1843297)) (lf 3424537)) (node (node (lf 1026915284316102818) (lf 12886310976) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035209) (lf 8781397851398063046664) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 1153029269363392572) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 13087752250) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176328683662) (lf 1144016568390189114) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192777) (lf 7674611224670521081870) (lf 62128917192777) (lf 62128917192777)) (lf 16175194349)) (node (node (lf 5435924489) (lf 8265006119719660945432) (lf 5435924489) (lf 5435924489)) (node (lf 94905178124558541550665754) (lf 1008919574282502222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 9002812838871671652388) (lf 5973286937) (lf 5973286937)) (lf 115457101795695841518534718)) (node (node (lf 1302683) (lf 9371873817837565493278) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 1062965523153518652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8707800044979138199594) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 15503515783) (lf 7379535399074901999670) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 1098979473275912200) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 1153029269497610302) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244399))) (node (node (node (lf 2751668233) (lf 15033720928) (lf 2751668233) (lf 2751668233)) (node (lf 1089971177395601554) (lf 927847084408291392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670284) (lf 1153035863346249742) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7852679219)) (node (node (lf 5704458261) (lf 123155503644696) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 1153025969217847332) (lf 1810643) (lf 1810643)) (lf 141303419248833)) (node (node (lf 1810573) (lf 102265856147496) (lf 1810573) (lf 1810573)) (node (lf 6912860231) (lf 140752455336016) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 7674701316454277955634) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 128104447402121) (lf 7600977392753112088630) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301381) (lf 1153035862943596552) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 8781695128555888640080) (lf 1941613) (lf 1941613)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 864780749256523806) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 864793391090106426) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644899552838074382) (lf 7674611223571009454092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574799)) (node (node (lf 11476770955) (lf 7084306412609045069848) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957911) (lf 927851482454802504) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 1098979474081218580) (lf 729159) (lf 729159)) (lf 8523817079)) (node (node (lf 12282159239) (lf 819742001653530654) (lf 12282159239) (lf 12282159239)) (node (lf 17114325179) (lf 140751649538068) (lf 17114325179) (lf 17114325179)) (node (lf 1843421) (lf 140749837746214) (lf 1843421) (lf 1843421)) (lf 3293453)) (node (node (lf 123158188507288) (lf 116559507521576) (lf 123158188507288) (lf 123158188507288)) (node (lf 110514274869385) (lf 828752500516749320) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1098992670636671056) (lf 7047274535) (lf 7047274535)) (lf 3539279))) (node (node (node (lf 9463472261) (lf 1597612) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 8855364999165921312826) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 8560226075896518934540) (lf 53331750412361) (lf 53331750412361)) (lf 17114718415)) (node (node (lf 5301854223) (lf 7379517368183718068248) (lf 5301854223) (lf 5301854223)) (node (lf 101717107875993) (lf 113263388508236) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023623) (lf 828753601907441700) (lf 2023623) (lf 2023623)) (lf 8523833403)) (node (node (lf 14563877013) (lf 105563719991326) (lf 14563877013) (lf 14563877013)) (node (lf 1581241) (lf 950367284923760682) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348688) (lf 1153051258119880742) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359007)) (node (node (lf 1368103) (lf 13691617356) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 8560054936911655288840) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500738633) (lf 9002947960054632546364) (lf 66527500738633) (lf 66527500738633)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 1144019869408149568) (lf 10134560903) (lf 10134560903)) (node (lf 1581225) (lf 900825486644019264) (lf 1581225) (lf 1581225)) (node (lf 114912858317001) (lf 846777894545358862) (lf 114912858317001) (lf 114912858317001)) (lf 17248952559)) (node (node (lf 149538950184968) (lf 900803496411463704) (lf 149538950184968) (lf 149538950184968)) (node (lf 7010609527555859234970) (lf 9372026966613175435342) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368537) (lf 1044936279626416164) (lf 14564368537) (lf 14564368537)) (lf 141304358953199)) (node (node (lf 10671579283) (lf 123155906297886) (lf 10671579283) (lf 10671579283)) (node (lf 125908377215173) (lf 140752455172156) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1153051258388316202) (lf 1925351) (lf 1925351)) (lf 3457321)) (node (node (lf 22542605918217) (lf 102266795671606) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 8707709954294892953608) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1153035866567475262) (lf 7449976939) (lf 7449976939)) (lf 3457393))) (node (node (node (lf 79791760605869319544422404) (lf 16107724912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4094058517) (lf 954868682172563520) (lf 4094058517) (lf 4094058517)) (node (lf 1745107) (lf 828752501322055700) (lf 1745107) (lf 1745107)) (lf 16846348531)) (node (node (lf 10268876933) (lf 1143997876692516888) (lf 10268876933) (lf 10268876933)) (node (lf 35738356211743) (lf 1004392885984198664) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 8781587017975575740452) (lf 1827019) (lf 1827019)) (lf 1157564758318907584)) (node (node (lf 1302559) (lf 8265006128515753967656) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 6936606350433440595976) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1153051258925187122) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 101716168319113) (lf 8855364996966898057270) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323533) (lf 1153051256106614792) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639371844329750628) (lf 1153055658985029712) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 8855337977568157040698) (lf 11611234469) (lf 11611234469)) (node (lf 114912858267791) (lf 846777894411141132) (lf 114912858267791) (lf 114912858267791)) (lf 132507192090831)) (node (node (lf 7453250302387237781643) (lf 756688308335345688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505339063) (lf 116561655005256) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 8707709960891962720276) (lf 974919) (lf 974919)) (lf 17114783987)) (node (node (lf 1261021641035644936) (lf 7379535385880762466334) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551833759) (lf 950362886474530852) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 1153024869840420902) (lf 794719) (lf 794719)) (lf 3375377)) (node (node (lf 417827) (lf 1080956277599633448) (lf 417827) (lf 417827)) (node (lf 119311039013061) (lf 8781388844198808289288) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 140753327554668) (lf 15638257863) (lf 15638257863)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (node (lf 1958059) (lf 8265096210403906191418) (lf 1958059) (lf 1958059)) (node (lf 6510223439) (lf 1153049057351761932) (lf 6510223439) (lf 6510223439)) (lf 62129856946257)) (node (node (lf 13892706443) (lf 7379535382582227583000) (lf 13892706443) (lf 13892706443)) (node (lf 864792845495894168) (lf 123158993305676) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288981) (lf 8781397866791225835556) (lf 6510288981) (lf 6510288981)) (lf 16846315707)) (node (node (lf 14563877001) (lf 109961766567966) (lf 14563877001) (lf 14563877001)) (node (lf 565315) (lf 1071972721200316458) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 140749837778986) (lf 17248821457) (lf 17248821457)) (lf 3490079)) (node (node (lf 88859811120682653817520134) (lf 1080980470345105492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8560090965708674318344) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1153049060572987452) (lf 66527500509225) (lf 66527500509225)) (lf 3228009))) (node (node (node (lf 11208351879) (lf 13691543628) (lf 11208351879) (lf 11208351879)) (node (lf 131954281644200) (lf 8265060184905422045248) (lf 131954281644200) (lf 131954281644200)) (node (lf 132505178595529) (lf 8707709957593427836942) (lf 132505178595529) (lf 132505178595529)) (lf 141303419347153)) (node (node (lf 12013707411) (lf 8855355973274968883224) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 9371954912317672259668) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 7010609514903689986084) (lf 761931) (lf 761931)) (lf 140204578824383)) (node (node (lf 12550627467) (lf 10604183582) (lf 12550627467) (lf 12550627467)) (node (lf 117111747289221) (lf 1062965523287736382) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 855785096216035378) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 1333122667058085896) (lf 8265006136212335362102) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 100344827939109294114947140) (lf 8560145008904202862600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 1153055657777070142) (lf 16846266603) (lf 16846266603)) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 17047249022) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852154901) (lf 123158187999296) (lf 7852154901) (lf 7852154901)) (node (lf 1744981) (lf 9002749779680795328532) (lf 1744981) (lf 1744981)) (lf 66528306159701)) (node (node (lf 1237015) (lf 7379454321087469649950) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 1004417075240370184) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 8781695104366632828964) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 10551960982613777367054) (lf 900812292504485928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 6272532570977943535624) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1062952878501363772) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 15637881001) (lf 9371900852629469298742) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 6272532573176966791180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p27836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37c75fc68d0582146c26b8ebf09213b5e3378b9d05060a1c5e98ed582d22e3a769c1a70cde2e74018802d171e2dec06f81730f662f4c768c28317d93b3e1f585089d9b19945f741bb8cde2e740cc8afd15fe0d9c7228be70b2e07640dd4ecb858e0824103854700060702764c5d90bf538062ce856a8eb70ddc01045f78ab215442e6866f173a15f431d86530cba2fac2fb8be88e07176c70046ff834e19bc5ce826d04d619d406f8bed050e2e3a2fbc5d70bed15d61438bec85cf18ec30341ed811e19bc5ce8bdd033207b410582070bb20b1c7648be883db07b45d6875b0e061d3c3e18743040a19bc5ce802d01422f7457e8aff05ce2fa411b85d90af237f40ea81d9178e2f9c19986ff17da09f41438575177a2e3c5f1813b8b0a0aec1608297053204ec75fce45097a167c2e846ff975a19bc5ce8743005a15e46fe81d917ce2f1c0ea858305760b040868e9d177a0acc13d86a70d422e3c37f868d091a2f8a74ec5831d1d150e31d85cc85cf19bc5ce819905ce2fb42c48ebf1bfa150c0dd828b1d393afe2c4866f173a2bf457f81d503b22f1c5f3865d04622f4c72c85cd0ba609d42ac855d0b3e16745de8dff0d1a0a5c748c4d509790b9e3378ecb173907b63a182050cde2e7401680a103463afc5f385a103da2ef42b68dfd03aa3a445f186ff17d23b345f68283050e2f1c5e98b8f052a037c13582e705753b362c08e8e8dff0cfc3378b9d0e8600b46fe81d50f861df42ec86ff07ba15d431d834b17da0dfc2c185ce9d2319bc7488237178e0a5419982ba9d2319bc5ce8e9117da3b2e1418ec984622f4a762c6490b9d3a462c28e8e8adb19bc5ce856d0afa3a420f6cebf17ce16843be866f173a09ec13e8bc7171e2fb40f685830ba20dfc7628be31d8f12343484ec58cde2e74016833f0afe0d3423f86909d7f1f0c3a1866f173a00b42b98dfd03aa2f1c75e823106662fa475f863d048a2faa75fc5d90bf21bfc1e78be31d7e2ef4761c29505753b0603281d29d7f19bc5ce827b04fa2e3c5f68e41808e390275ec1a30cde2e745e98e5904ea0a0c5de8bed052a19d46ff47bf8fbe1efa0aec15f02ba008275dc173171d3ae63fb87e09d6f1d743838e609d6b176c5f546fd8dfa0012380c70100093ace33a8bec9d631f7c3e2436986820fec1b4457b867e15ec240834e9d5f0fe41f485088e6b0494387c70f0e693ab62818404836706842c381b29d571634754c1a103653a9e03084bc9d4b0d041b446ff8bb2067437f4ea38b2206be0d081ae8dff023c1ee86fe9d43037c3d946ff8bf21f0c37f875904151c3638687c89d3f1fbc3a64e9d9d1e2ef274dc1a10092164c0d945758aea0f742fd4e998b3617323a8c3cf01451c1e38387509d2f181c74ac5df0bc21422749c11705613a465f68e8f8cea1a22731c5d9041119be731866f178d3a363a78e8b8fe21d6a0dac1a103693a263308bee9d0f39ac3894e85868201242c983649d070d04024859306cd3a060cd81ba9cff1bfc3a681ba9cfb06842c381ae9cd71fbc3ac440982ce2dea201c40909e2100a731c1a1045a08a4115821f17d22f4c5bd8bb51cd6398c5f1859304a206ca73dce3b02e939e62fd8e7781461f1c38bc7a30e2d39d626a8e738a36124a738c7151cdf1f7c3c04e6384562dec017822d17d20f742bb833f04522f4c10f8bb51cd6023c2ec819d034209440d985510b222fb42fd87c30f8a1bfc38387590f0208341a782c3059212045de8e63171d39ae04785d9033a06840058023009201145f18b8f067e15dc1ee80a30e261c5437f87070eb21e04106834f05860b242408bbd17da1ece33a82708cdf07c40d08e6917c639ac0d78045171e01045bd802300160cfc0d085510ada161c2c6859117ce2fa45f683dd09020d3c3be87810dfe1c1c3a687b30e2a19bc5da8e6d811e028a337c23f047a08e45f58b87175a175c2ca80530336152c0e0866f051209bc5de4e6b83e206b60d081ac9cd3068402485930361399e3e28e658fbe1d1a731c0df04e11ede38387b70a9518463ac87ef0f851836306854f0c2139860ce80530379397e38f8e5d8fee1cda72dc6750d1939665ce8bd305022e3a72bc0510b2e06f272ac09d0a11394e2c186869ca31a5c3588e4f865a39363f287e70ee517563ec87888ba717542a685d29c97149c23b84d3097939262948e2c9c8f066c0cc819d196939161d283950979390e2f28638877b1b0435f856a82b3055c0c4815900410ede1de84a7076d39061a0848d0b1e0da236cc1a10b2606d22f3c6d90df117962f385e50a1138fe1e485090bca10aa71ec4dd028938ee0a88153004138e63d38e378fe61e6271ac159013d38ce1e5842a9c630c541908a249c5f149c22e8e2d86e610a2715c3730a4e11742124e298d7a1b92713c52708c614542a04e2587860ffa711c52b0d4a1af4374824d05b9388635e867b04e1387e0928e1d8e6e1fdc3954e1b8a4a053435b817d1c331b2439f87af0ff90b66353856a85af0b6428382d69c2f16542ed861a82af043c0ab81889c2b160c2e54e1385ca0ca2708c2630521383e26886ae9c1b0bdc7034e0b8c8218fc6dd4e098a3e12fc28685349c0f04140bd4e058a1e112c1f04e038a3e115426585388a63143c28f844b0133132c2984095812a02642844e01833a0b1c1044dff81be09ba6fec1990355) (q (ReplayFast.packedGroup 6 0x2e3a154c2a909760aaa77ecefd0d55386670c817a9e5f0c4c3994f2d8d2e0bd47444f2b82f62bfc1964f299c6e1f8a793c6850d5d39d623b8e749e4b048c2fd8e0e9e4711d41a484829d733ae414847638fee1d8a790c62f1e393ae675c87629e3f3afc3f04f1d8d3e1a8c2b54f1b850a048a78ccec7065939ce23b8e729d7713a475d4f178cfa1aba78ac52708d213642a04f138a1a1a145f447798ef61de2788c7fb0f2b1f643ca4f0f80e20492708c69b1c213c362668f0b8b721ac2784c0ef02413ad61de8eb49e0f11ec2844eb5861e0b6c16e82671d693c162d085ce9e071144780c07108113bfe04a80209dfb127c1c74efb8a2a119c2a04ef980e2048277bc4c708a214ca750cea102021ec40bd87418ef61d0277ac28319a13bce14887658fce1d92778c1231ddf1ea4397c7e70e5d3bb628b8ee2976b0ca435b814d0ede1fdc5da4eeb8176030407a80209dd32dec0bd47ad8ede1ddc3fb87af0e6e1eb40bd84e30a6939fe17c8e7f1d792bf657e87f49dcf189c2114ee58d761ae42b5449388ee14642494ee388ee124a247c351091d3b862c086089dbf11dc2474edd8f5e1eb276dc0df04d5387670e81229dab04045f5408986ee12f2043c087000e0222762c59b0b023b12769c6130c8918ce31786330ad53b4631486e0976b148c39b87f517692f8e262847517c53b367048ecb86523b1e3d687af0eed1e6623a84c5020203bc091872b0e5a1fdc3f987370f3205ec27184869d831e9475fc7f70fe93af6291869d05f21b2275dc5230d3a0c0c3644eb5843a15aa750c4cb0a693a263648e7f8fea1fdc3b783289cb303dc078802097db0dcc1dd4beb8a4a0bcc0a6817a97d311d425f84871c7238225f1c48702462f4e3cc87f30e592ed60bd84a30d912eb618b86e2973b02dc06a473f8f5e1cfa5c7c6af170f1eb43d787ea96f70ca457fc73715fb1fdc3b742ad821a1a9415641ab806a06aa3e4c4d50a3612423acc51906a212423a6c4d102491d1e2d485a709791cce35e86a50dc51bfe0d185a91d8117ee3f585f78f5e1cca2bac58f1d8d15b62c085cc8917160c2e6440988120fb61f68bd2881304ec5de866f04ea2e721f6c13b177a19bc5ce827b1da904ee09d8bc685a7157c30442d1834e3a82106c5db037507b602e84bc837702441054173854e12f209dce7f02e619bc72c817317a6083414a8bad05262f74144866f173a06640dd813b044a08cc5da8b7b09161fbc0f6413b95fe2bf437f817303760b445f182d3176a083414a8bad05262f745e982890cde2e740cc848b0fde1d0c1f68e8917ce07fc09d43ed8cde10245ce42d38b160b4c16a85e31d5e183a168c1bb02e62f4c1068295175a0a4c5ee86ff04ce0a243378b9d03320d1c2bf803507da2ed416887430fde122e3a687591d950b465e9866f173a06640d58e89050607545f38bed0cba160416843ed841a0a545d682890cde2e7401a857f033208fc11e8beb170e166402981c10e9a1fbc3a181ab03aa3b4a0ddc17317a6083414a8bad05262f7437f826505320a5c14481a70cde2e740cc8be90af20fb43a187470fde1f7c3a687590f8a059c7658b7b176a06ec5f183dd047e2fac2eb85fa83770a241a0848b043606ea245cbd30cde2e742468ed0837719bc5ce8199008e008402681bb038216142cb8be687db19bc5ce83ed081300b420443ed82e62f4c3378b9d0af2083437f826703322bf457f81ab1d120a0c0ea8be717da160c09d8ecd05a31a342e685d30916167c1da4269867e0f741a74173841a0a545d682930dfe099c14c8297058619bc5ce81990ada0b441998bb504d22fa4731875d0fbe1d1c1f68b7b02e619bc5ce819915fa2bfc5c78031050e06ac5f681d917ce160c75f43ed8cde2e740cc8bad1cc61d743ef87470eb21fbc199802d011e07b40d581d917ce3b3475e4269866619bc5ce8199046209a40b98b7b005a17dc103875d0fbe1d1c0d581d917ce197475e42698cde2e745c78ed70ae908361f68be90cde2e741348eb517da15f437f82c303323aec5bd802d0f922f4c1688333176a1764047820d0eba0a1c3ef8b8f0e8e06ac0ea813505711f2613487c89d7709a475a8bed0cde2e743e482871d762f4a759ce6b0e850fb637f8eb302aa0fb275ac1a70cea09ba759c26907fb069c33d826e87db09a437f866f173a2bf457f83fd079e3abc1f68be316f600d42fb8eb28f071e8c3c14eb3858619bc5ce819901461c4c3f787590f922f4c1688207176917de047808d176a08f45c343fd8dfe0b0c1fe8231044a08cc16e8bb516f617dc75a47c9834e19bc5ce82831d6609ba2fbc66f173a00b43ae87610fbe1db43a387c91d122f9c0ff8269034e09bc33a85f717d93b6674f87429d6b19bc5ce819904923ad41044e898cde2e742b981991d113af63378b9d0332097c0ea81ff17ce081c2b9875d1cca06aa744c1ab1d7a3b621fec269034e09bc2a8855f1d12182a1f6c3ed07fa1422134c66f01be39643378b9d01be2e3c01886ff04d20b0c0cc856d05a20ccc5da828717da3b5c5f48e630eba1f7c3a381ab03aa0aea76cc1d917593b5e2c486889d7f07fc75f4ed3826a0b0237fc6ff1cff0ce45f746ff8cde2e740cc86ff05120a545d68ed31dae2f9c2b9859703b206ac73f87429daf1bfc14c8297034e2bf457f81ff1dae2fb433a87b30b06) (ReplayFast.packedGroup 6 0x104c2508ff389ce05e27f8c2fd1c213fbe1a3867d1dbd3fb625b842a8fa302dc3e84feb9e6e121a7edc0e51fb53fa61808f629fcf010c1b24fe58cf637fa7f1c101016e04847f0c72f0f253eb622f8fac9fbf1e1c1c74fdd868e03942484fdb899e19f424a83471f673ecc1c54fd9807a020a7ebc1011fab02dc2904fd38d7a1b8a7e8c7950e79022602e808897c703bc5f14e3f899638fa7e7c4210dd13f360918fcb89461aba7e4c5ad07713f1e27383e097a72f4c08f46c789ca1b1a7e2c4e90a453f0e04a80ae9f831cac75dce5d1d7e381e75d8e069f7f1a140778f248fdf134c3f74fbd8792187c2114fbb8d2e1b1a7dcc30f1bad3ede3da86ae9f6b056c0c44fab814e3eaa3c9c73b0f261482784c4c51e113ece25081249f631adc7d7c6970a453d8633e8f609f5b0dcc2124e3f81de38fa7d5c3c708013ea608181249f4f0db42084fa5807a0d8a77ec5b91df93e8e1e285088f5b045c3d64e399c72120a71fc50d1c7d3e8605884129f3f121471b87a70a6538562c18e151f3b1564344410f821e00827cdc4cb0a713e662c783649e533ca424146918786108a345c6910aa21a2a7cbc4e708213e4e2b98dfc9c7f14cc3d38e371c7d152e384854a9f2316141b24e9383860ac20e2c1c51d251aae7c986aa9cc71ed47318f91068e19f424a4f7f9efe049236cc0490db13dfe3978f7e9f2b2e1c29c4f93893e0e227c8c5b90d653dfe3d485389edf05e47a9ce5d1def1e9429c4e638f0e1ed42dc8389093e1ac272bc3c1081d38fe34284869c47049c2074e1b83860aa21f3c3e70a112fa630b840e975f0dcc1d947f7807200f424847f3822e1fc602d84bc8fdf144c2a047ad82220082290c5211efd147e28f87ac82b314b40ac47e789823d4a3f2c50d17d11e6629287988fbf14a471f47d9861e388a3e8c3011c351f2e1428f6e8f83117c5d747b98a3e3bda0d5c57f035506ee0cd81ba84d315dc13447af83b6395a364c19d1cc505f6292817c8373066c0dc45398a3e14e20dec19b037907060cd81c0841706741054207833a081a104c19d0411083e0ce820e86970cfc1a5434d867e0d321a7c33f069d10462908410890f11d4243448388ea120a29bc51f0a6d148e29186c882f314940bc417f8a4a05fa365c5230d951b1e29186c68d9f148c36744178a42105a20ac5210829103e290840e8827148420947278f5e1c9a3c5c7af0f151c163ef87048f3f1fc43cf47018fe21c023bfc7f10efd1d163f887448f1f1f643c747258fb21c923abc7d90ead1ed63f387e48e171fcc385478d8fe61e32275c7f709d51da63fb87688edb1db43e847a38eda1f023c2c76d0f091c763d1871c8e231e8c38846fd8fde1bf23d0c7ef0f95152e3dc854a8f3f1ed42a544eb8f3e13aa385c7a109d5001638580048e0b1c140024f8f8d2e3ce635b814d1e7106fe0cd81be9f1b160c3444f8b820a05ee292817a8a67147c2994f898cea038414b826e891f135428c848e8d9b148c3664f878d36383a706c5251c193d6e22f8f5a9db7069c76d47c988ee1f222bdc0330af508360ce820c9c67164472d47b3834e1eca714c52b1c5138862948e32977b069c710436186820d821b3c34106cd038e23e80e2836306840d841d38346074a2a0c5270a81125623b8494892311dc24843cd868a0f321b1c34106c50d961a08364884b14a421244278a52109a211c529084510a62948428885714a421546e98a561ba2370c52b0dc11b9629586e4827704ec5de4271834e09c2139c1a704e509be0d3826e84d7069c135426d834e09b26ffc1a71bfd1b8e29586e28dcf14ac3734f3586223cd2713c4d91c4d055e29681569ea7111c7a94f85829e3e0e08a831b031314b40c44f8181de048a7bfc17909ce10427bec01301f90266265851f024a3bbc04c4f7b89961cd47044f798786101239ac7350f613c7e78f86ae9eef00dc0404f758b061a1c7b9c5590b993d3e0778f4e9ee314a41b984bc9edf0a1c6694eb1873a12f23c0ceb10f013bee2938efa9edb161c2e74bad8a561af45d647898fb2127c3c4838e9e9b134403a85bf1e9914d628f85349ed71a6c3574f6989a201d42df8f67824a17ec3584f658a2a11641ff4f638a4a04040bd4afd95fa0cb27b0c0e51dc51cde24d87368f0f1f9c3c34f5f857236127aec4cf02493d367a681249eb718ac7164f2d8a461adc79647f58fee148c3fa86c89da314ac7684f59970e1ac27abc6b70a460bfc34e86c89eab1a6c3584f538b7e01cc1a483909c5b14b40628e2c890b11d42424f519e960cba7a7c68517c53cae2928f2a8e6f1494196876f0ee61fdc3f387370fca05ec7a6c4a30d611c2600287a30e113a862928ea09e8704040914f2f80de0492703c5250606381a773c52b1e5d2ebe1b98ee6973f1754398477b8d62185c7a187e88e531dec394479197e62e7c0ec8bae824f1fdc3c8411f824e126c08f4f4b82463d263978772891f11dc247475988ee1d627a3c7b11e8b1de41974f438c8a1f5e3ec87d69e8316ec3584f3f8ede0cb2774c5251dd12fae1798aff82020ca457f8bea9e7b18dc7174f3b8626056c7118f349e730c0470cc5231c313c962688f249e6f3ca43574e898a463a2279ac52d022a056c0c447338d4a14ac3994f3387861422399c3130e661af43748f318c521bea78dcf1b0d5d0aae2648e090d0a))) (q (q (ReplayFast.packedGroup 6 0xc3c1584b25891a0d9a58dc4e109d23a82580c011015d259e4be88fd0606259a1b4c0430b160da2310c6250c4215aa157c1c3055d2be60d381a505bd1ebe0cd87ae95ef2be458d8b2503b62bda57ccb2f15f207645804b2f83ae0774597511f80b20202863c041218d44762c3911b808206c2104c5db0411446676c81b8a21f05347b141ef83de443a88bc4fb09f2412a88ac3af0109444e2ad81cf0041286e50d8938939b0c044e651118eba166402987070381443e2d0910d80b2074a885c5d904153d9e0808f668c23184410651098bae17e2883c40d1c2d441601c808492270bec17c82f512251bde29585270ded440e180897c923b0bd448542ff86060bfc48e510180a243d250dc2fd143543862ec90e0a1ff024410541bf80a206fa87ec3870b8143ee2ed820aa1f316542e050f780a643d24b8c2fb12e143d62cc81bca1e718ec86d50f18bfe15aa877c597037943b629b853909be125c208503b897e40ea875c49f0a4543a602a80c6851f3acc105428d851e128c146412b825641c2873c0271bf9399e2bc90e31cce17e2872c5950ae6424c871c02d1bf94386047820a9913438464482811991438613b827518ed3d4e05b843f1ea605f286fc36d086e104286ec0c51e69436e2ee86068c47188c1bc8422a1b314641e1845b0c020d741ff40bd817a38d286bc4c70a71435628e80ad02e9406626685b92031434e01e858507520d9268ac0f90921343666b8bc903ae34525dfc7d70f552e965df81dd03b22e925dfcd0d03ae2efa868c0df04e5433e264844920b14336324856ca19704cc04050c9802a005c78e50c78b1a06c2862c2c91a8d430e39487b0a18311642a050bf84fa32ca5c3cb870d613d6626485bb1eb214d285ec1f3035942ee6b18c89050e332285cc00d001e3c7285bc59d0d5142d6225845511bd42ce20990b189be14ca857c6e50dce1a8c77250ad8a1e14ca855c50f089214ca777c4cb08a201c429c8eef1f510016002834ca15301140248490a09f146c76f49bd820a1a6c2648303209e26f429a4f6182aa05d27abc7b50e5e3d82785c4c9089e3e54785475989aa123c3ac867d01ca3d5a5cfc4d10b7201c40928b9f0721429e31b8e28a14b13440914f6189a23d847c3440f89ca103a7b0cf6102453d5e34d8f56a14719d476b50a18d12163c248509f89e613d416e509d8796008284dc429084e12e42828188a13313543ac509781c6008201fc03f008612427f2c2dd1fca0b5a84acf1d0dcd3c863718f210dc9424e2e090918f461d2a847c5731bfa423676c81bca117002c1375089849a0622843c5350f521ed43978f1a8c6318c41a55085884211ba841c3c10825420631b8acaa0ef19f47924ff19fe241dc7fb507f84220b5a83ec5030dc941ee30b86cc821f044c0874be9888a0f041b68be8991b09d46464f379e6e120a7f8c1051fe141e60a883cd0a1141de39f8766a0d70db483550759cca1c52839c69b0d2e282a838c0db02313df60038f7ca0df1a1456f4e1d820238747b1506d808e3a92835c0711fc541a62708534a0cf144424350658b3e167425e50638a1a121a826c45708013bd682690631dea35b2831c27904fa33a2826cd07209a37227f5c50d1fd538460818e10a0c33bc4298505f8206048a82ec6850a223faa242c34909093c7e78f8522a0b71a5c34d89fea0b31abc5c3cb870a65415e34b869b1409415626887b50e5e1ac42518122a0a719e46ff50518122081a827c4e309c23862826c2751af1412e10882dca09302dc6304219843215aa7abc1031e493bce34288ec8ff31a6c7ab82ff04c63bcc3fc504788aa14da28fc2f7020a147c194504586b203ec3e448a5914a0eca821c06f023d41060048082800b1e140025035818a10aa04cc9af032a0262818c6630a8126f675d87a491570a443b1872a9153116c21348a780b23dda452c03d1d491bb61a285088133026445889af031a24444e08101139640d44e44099935e40c404c89af0d4a0c2c4e386ed110718a43734099831a026445488ab115a220c45286ed1c121e9472e8ff72082229a04cc18d1222270c4de89c1020214344da8451013126f64de89c3138214ac4e39043135a26a47fb8e5d0f4a40ec225843f136e26e41e187c0a0871bb4820c309207f18a4714503d80e6035281dc50d0a6540c64d78195206140e625d8188813301c404c41c5838607141548265004140de77286e09f1705343d28e5d1f1540d634b8fbe8ecb1d9c3b2873f1c0f1fe470350338d2e1aba818c9c11162270c22a8e3f139140be1e1824b084540b6004902c8d5701bc35587eb0bee0492816c51d014e39ea7f9c0b71fe6104a10ec21d05b940ae05b81789fd305347f449bda05622a426589bca057131425f88aa8c631e143a5462d8c6218b42b550298b160d92813c0b71f4d40961a384069ff73fec0bc5023878e101a810cedd0a69407e3398688a03b1af4374501b86e6108a355c5bb0d65124e28c8493092219f41a386aaa0331ed43c386aaa02f010c1b150158a0a1012809c0b702f940461b68e56a01f143425f844306923e7a806c3670b161012805c189201302ec0608020a00f0db47ea4e2588b63892802c3130dd13b4e0588ed30855400e31b842aa0030f0c2154fff8b263a927fec7950f553fee25084109ff310c472b4ff785fa05347c54ff5882a) (ReplayFast.packedGroup 6 0x1eb28f9c6eb110547c682284d31a660dcc31588131c5e1eb40618e4b22b61a847508e7523df0d5c34451ed9cbe034a3c4cf670f121cc28f3c10109a2145c50c885510a605347c78ff10d562a344f18a7908ee134c8f38a59208a47a4542844d23d629c405b916502f2127c39d872f0f6a048c35780e50cfa3bb28f5c6a50a2e149c7b8837308ba045c3d685411c760f2c28486d3084547a63758f14a3cf04042688071088e04945cf872b150a397409386eb200e1fbc2308a70973f2e7c2fd83470cfa2fca8f2c34707bd17ee26880710b7204942fd86aca3c71a9418e86e6a3c304147744a0585f60bdc50251d589e647528d0c50502e93cc63718f310dd13ae617b88ab82024774194869b02023ae414282791156429275cc69b02023e1c75c91a0a3bf45444d749c585d627128eec69b09a21dbc3b987630f6a1cbc1488f8704fe048a8edc5b9088a19128ecc1530a11284e8ec8a1305f629228ecc2f306022a028ebc5550ace1a228eac50702e9474e8db91d182ee065a7cec54d1f3946be3d691aea2e745cc1e651cf9b060a0466d4c899912334c6ae827b1925473627e842aa3971a1457051c98e8e074a8d1c54d234533fe2b28561068a33fa8e3c5530ab6172a8e2c5550aba173288dc1f32235470e112860c9d7309dc75c51c1845642f25a3c2b105521a841384b1996522c6413d8b469fff01247ff454f8a9e155c2e651bf808a3aa23b2c76506060a428dec6af0fc2397475f8fc51ec546ee1d785d2a36f06548db51b9808605d28dbc253138546d606f8270a36719e435451b189a63bb47cc8ea0a35f0ddc74851ad84ea336a8d5c5b91be146a62f0858b0a121b043034f9187423e428d3c1550d7a0b722f0c58b0bc2181a8d2c0350afe0d343c187490355468e2ab86068ce719cc36151a182023c928cfc54f0abe1a228cec0b70821466e8568ed6a3330154040511b8b2208ac88d5197845a18328cac6a503860aa4158811104e1464e111918ca057040481551918d4a1b9a8c7c2330c19459e33a9166a15b15442af86069537130c2668a9a886310c4856518d812e02ba2e2c67d0b8746342e285c31d69463626a8edf06ae3ad43538375039a18942d5518b8b223aa248dc51b1cea246a703c73b1c0d46261bd842aa30f146c28451859cea2b728c1c51b214342847394f298b7e14441a48f28a303030c010517f850a36128bec50f0a6945ee899896ea2f30a0467d492b84b624aa8b7c4c90a1e45ba8bbc07113d945d634b8b8ea2e71eb47b851718d562b9a4cbc257132d44e63d487b5099240ca7d8c3011f61117e22f9138925724ac0c68a84a2df1a1471c516d899214d43d487b50e5e3f32495c92b150945ae2c5906ca2d3079c02c80849c73110c1a48e390a65459e2c88688a0bb18dc79cc6e90a063956213842b06e611ca728c0e51e852fb629586bd1caa0b724dfc6ab137d24ae4ad892b032223ca495cae90a621ea439781011255276680f868904ce0b6a495d13304ae268248dce850929244e33e87cd89ae44d23cfc1011e711d5e17b82f313b11cde489891b12551aae82e84a31e9d1a6626c845d17d91a5629f8d868be30bec3fa849b1ca107860a682f30e6e457a0efc96f089a0404268806f0b761aac8998f670e561cc424f86990d2a397409387570fae3f5c0ef81e10c8e19140cd857d0be21874426879f0f9945961e080b702f23f44208516385ca2faa78dc1010d2e0bec78d91599cba3afc8ac516185f63ba42748e88a2bf05341798f2aa2bb09c41594f1b8ede3c6c1944f4f8a223d3a8adc0f501f6008278dc4d10fc21cac78d47f58d2e0bec1968f2b0ede13a43fa515985f63ebc2748f62a2af0bd457e9130a2ab397475f817d09d23eba358c4d10d613d9e2688f66a2a735f429f8d84a2a30c5c35e914ca29f1a1453c514d82aa0bac8255079803211f483c4f2989863ca28a5c24504821ba28a4cd1509ae3e6489a51479b26367c1ee8c22a28b041c07151438216019a8a0c1530796027a48dc2f3123544fe1dd83b5227b1614752513b80aa00dc0424f27862e2eb4798901c9c47130c793477b8c2e1dec32284971c461f4a3bdc6970ef51ab635684990d6544e6315901a9e533ca43594e93863a1a9408682b71d25204e05f8e20902320444098020a26f086c10880ae9e6f133428883490d0a3cda89ac0f91ce5417626880ef20b91216288848492370bc417a891aa267134479751238bc6448a889c1a322250bfe17c82fea19700e48654f5589a23d527d4c4d11f512c962c78b24914f079c45350cd8b364332860c515218104ae02b812a817b0f2c05e50bd807642f27d5c51d1f551f0629587c0835706640d54269805e09a27cfc4bf0a1a3e7a750c4d31d4144c635b82f51f5d437e30b840f0d952dee5bd817ca13b10a4213837b21393a4623b8e909a670d042b285530a3634ca6cec3c121bd33666ce8d7f050633627b2c68510d5345628d8d14997f0d041a28f6497e7134c2898ede8f232fcc3c881db03ba32fa897c3410aca154c26b8d338d123b7a67fc6c30a1106c60f981b097e72fcc69981d719fd433e28790cea25b0c04291912b894605ea892c6a52249404e18090129a2b135c68a478f8f1e1eaa894c1f52239449e28d8490a24b043425e5123844a182a890c11909792ebe22f8bae9d43144c2484b2f8386)) (q (ReplayFast.packedGroup 6 0x16ec3bd45c58fc6064c2e247e38b8a27ec4df87e322a2270a4dfd1f10fa2291a3fac9bf0a111f8e3f187f5149247c42e28f3d0fea1f8c52491f115be267634287d08feb1f8c8f885c50fea19f43e68e4e8feb46dc3f18a130fea47c23f1ca0323e217144f48aa50fc6267426691f28fc727a42e287e3133b19f43e6906e8fc7280c4f48aa502aa17141e787e315be271482b47e3821a13342888f290692267424182b71c6e1f8c8c686ae93d3388c0aa8a030b8a27a44fdc67d0f9a44da4f4d1f105f61a5c2e283cf1f6e0b8c82b8a9b0d5e1f843f187b51d7e38dc703852313f627a42708f22a0af34548a4851b01f246e2711c5c51c4647c450183cf1546415c4cd91e5226d415e2df85f09c4747c417d87f49407171426e8e230cfa44d483785c509ba388c33e9135140647c4727c68522ae28fa711ca0323e2388c3e88a489c4747c450191b714261fd634b87f50936393a501c5c509ba47fc8fe905715de47c40aa85c509ba3edc50182e3020a381c3b289c30f6a09841088e2305be2b7435f8d1523de44d28fec5c509ba47f48ffc67d226a44da8fed1b70dea2bbc8f881550b8a0bec7db82e3061e377c4ec868b06ae34528b8c0b7078245c28f9ca0520ae393a8c6c693165d089e113918ca3e346dc53f51e985d605d232ac6f50caa0c4e35283132039479628d84d701f245243fb91da83c316ec0f051df8b160d828edc10d056e05128b0c30f22993ede17d869722c20ca424d8fb70ee538f6086807f056e38f28e9cd71194e09ec67751378d0a2b7279ec4d7226a19f43e843d387a6191a3e8c14d05e60b94396849b1dd117a61e080b70bd11cb6179814d05ca384c774872d0ee51a2634b87d08b8b46dc2e291d28c5f1de470945c583be18bc2e288f30d123cf447480b7116245cc8a888c89e7b44dc0f091730b7202c479e88d8a2e7053417982e516f544de4648f37a2a222c2344c62f03be1714479844d11f21bcc3444eed89b211742a0468985f6455c3fa8689119204146eb830f11791a2617d832d0be21fd43b785b90942049c75f88d921be117447445c58c5e077c89b88c91fde23e42e2869705f623b47118f370fc2236475f91550d9a02c405b86131c5e23a22e2c4d303be18bc404880b11f20bec344867d1dda171447480b722aa3cfa344c62f03be23e417d8697226e23241e7868911d20f0405b91550fc21abc24d849722e305fc7e885e88d1323e434b81551012202c8b885c523e21a2445e82e3020a45828b8c2fb0d2e202440588d9099a1abc3f687790652171417191fea26f3fc48ab88bd11f2409e352831d23e53c962dd86ac9c9f393c35749bf8d7a2fb416e85ed8bda0f324d3c3bd0a1122ce17588b28e5b128c7db462f83be234a2f4c4350821171607a80fb08c218ac84e80c3017e456a10dc4470782409a0efc72d03be171489b85c5043604040ef872d0d7a055435283130dd2184c8a886370bd20cbc17191708bd311343b78e5d024e3fcc4dc421b8b8a145c3968f2523d2077c10d91511d72269a10dc51723d21af41e786a506261ba48a8862f0c6e26fc2f484d902aa145c29384771a6614241e6801b02d2086a792c72d0b8a077c7929137a2a244da792c6bd02aa1a9418986e90c263c948b982e305d60cbc3ba87d723b626d2792c6bd0d4a0c4c37481551e4a45ce35e9171847e0b72792cee70dd61af435283130dd205541e782eb0c6e3c944df51379d7226a281fc29709793c9628b852708ee134c28481691e4a3bb27f7c6eb1ecf0c5c81f4f258d16467c8d8800907992e7e2698eec8ff713641b9845d07691cb63fd85c503be3d9c78d91710a2e136431d86f30a82117456d83c1085a04041e78b9f0d120394852872b0e5a1c3c72e81270f1a1fb47ea8fef1fe6127c2718f250d6219f431e91e49ecf171478d8f668eb70d0c3ad4b9f85d6272a10dc47702aa145c2938e751d42467c7ce83570ad6407c33a850905c2086c1e647fb8b8a04043fd87f5089a45c45cf8ab08ff7077c2e287fb226e3c6c8b85137820205541e791ff01ca429439591591ecf2bcc12a89ca8ff717140ef82e305d6040484189ca8b8b077c8ef85c48bd3145c0aa86bd0a4e11dc2848345208a2be426c86a5062647ac3748bed05ba17a41e645c59ece171431d84d90a2e1bcc2a0842d08ba04045468a71016e1fea2e2c5c50d5629e22e2cf6723fa077c08083cf0b8a1a2407290a50e5e2a3470389e28d1341140aa851702ea3a8473a8357203e1a2433a913705bd171626c85171a66055408084d1079e45cc07290a50e1e1fb44298a8d150a1a5c2e286aea2e71364699904508ee055428b852702ea3a8473a8357233e407c3448af9012a14243389172a4031c7c0694f679ece477c0ef51ff8a2e47fa7b3d20114b22a342dc80710d2e3d9a900c101135e2a1452c8a8d0d2e3da412e897aa3ff05d4269803f236147f60ef91fb85d626ba8f2d1e517e5420e34b91608ff7185c84187970f2a1d043fd817909d23eea452c45d06e613644528698a3cf07fc1604fef8202134405b916502f2127c39d87b50e5e1abc852867d01ca39ca359c7b50f0e1acc7f7838883bf479c8fd91630d8a3ae44eb86a5063a47cc52581df04a226b28fdd1e722c63c6c52851f98ee60cb28fbc6a5063a1ba2441c6a5063a220a8dec4d10d2e0bec8de51f5814a) (ReplayFast.packedGroup 6 0x3824570430582f21af426490050c2618dc56a843f016e42cc7f98ffd0a710ad60bc81c5056a281c7778aa90eb2472a15ac67d02f2071417486bd099214bc773900523960cec31b848f15aa11c4554843f06da35f403882851fc5071617481550992380c3d487b50e5e0ad47c381c51ca20c120e2c4c908aa380c3d487b50f0e0ad418581010e5e44cc3d281271cba14740aa82e90d7a0c2457c852b0d4a3b9c802833b0c263fcc910908108ee2fb428483450786264454c8aa503890ad60808e030f521cbc899851d05d21af40aa852b099219f47a180e502ea48844cb847705690c1686a89a8856b3b3c24a41c58a3a055457c81750156029c0e24179832213242978525056a0c141b7814d06e242d429c87a50f4e1ec43d58e5d0e521f5c7fb867f061a238c45e850f0c6e47dc35286b51e721b9c058833b02f203fc24e8b1b0e1622842dd83d301a519fe192892b11bd0dc61b7814d060a0ad429781010cfe3fdc887817905de48ac70187a90e5e0404899837104ae25a21b8c0b106e119fe72e87a50a62380c56143718d4a41721b7c191119214bc15a836f1c061ea4397810104ae45ea1b7c32506dd0c1615a8191064a13242978305029a0dc44958ab511be10fc05b81011edd0dc60a681910992115429c87a50f523974397837111d214cc4714371829a04048998179016e25b2182c3250a5e0c141b7c92b14550c1626484550a721ea439787a5024e397436283251476232451780b70a660f047eb8d9d08260404287817f0296052424f837106de288c30a89e910922134264867d060a290473a80e520c10c2e0388efc856b0c2c0c888c50cfe18dc45d82b5117e27dc45a869b1e150ad60c8830b118a19fc31b88bb0992115429c87a90e5e04048bd8a231dde275c15a830d23ee1ae48ca467f8992115429c87a90e5e1e940938e5d0d8a0c944648101147602dc7eb90071fe605e40bf849f06e20dbc511861509c6052c0a489e91092213433e848f14820c16341867f0f6e152c3b5806d1f520c12462c30d09920c2c22a85390f4a39740a688c5020205e40588a37078618dc21584b7246d28de26484550a721e9472e814d118a04040bc80b70f521cbc899896d84ae2642462c4c908aa14e43d28e5d1fee064445e8a370992115429c87a51cba3fdc0c888bd029a132422a85390f4a39740c888c502f202dc47448c5832223a418686a50942132422a85390f4a049c05b92390829006600c8bbc86170c2c21f845115aa18dc45d8aa88617064426485390f521cbc18588c502020644462913304ae25b2185c4c90a721e9472e8ff70616281c51bc63713ef0c34352923691770f0c22b901a8617132429c87a5024e39740c888bb0d4a0c2c4fb88c5146e04047f992398c2648de19e86e693ef132429c88f3029a1e9472e810102f202dc56a48bb8f4a3974525814d1fee22ec81589f6a16302dc21f8101099214cc0bc8ac50e763974858872f0f4a0db481d8aab15c6394484c50b18e7a39743ca87a52162104286cc5290c463c1a299c43f0a1e14cc3d28e5d024e48da4d3d0d9134d3ef622d83c30c4614a41b98fbd1e0e18041a98e249e0f15ac1de8f06a46f0f0405b8ffaa467147491952358a3a10b421f845115b62ac41e1923386a242640b38400a1671cf472e87950f4a42ca4fcc43f08a227e44f6923187861f02917c51d0906121c1a380e5234346842004f4f82023d3a916cae722de2ac2915c32512562b0a914c26501c5489e28191f6a44b2f9c67981d71a510b6608684d706ba12f435082d89dff12c40858efea44719f47b552218a1a03bc342916ca43f162c752521d82aa2be2802c6a520092c960238b248f331a143cc521b8eee3b7486b5219889e14e23aac76d0ea9485e086832292e30bcc4b84f9989223e647714ff986da435c3d281271ff148562e28984a04340843bb5213808a06b289bc4c9226d484634984bca41f041417b817ea26f1dbc3bb8ebf1dba44da906c1a703460aca4f3c24b23ed1d5e17d87568be316ec2f8472d8e5a19f434287cd13cd482e5df8644944b0bcc17d8a2491ab171446a52098cfa2e7a3f0c7b10ecf1de44df451f89920bdc28f87e104f21d9a903c1a7034a0b5a902c0452315480e2e28a64a3ff16142e651fd8a5e17128f9c58b0b123b7a8f7c58b0c1147b61b68a0ea3cb155c30441ed8202387c0bc406180c207b28dcc6650df546de1df8404a35f28347c78a66a31b040408288bca26f41a47d7500da01a100280bc3f3202d3cae17b81051e5544d672f80d4a15347b40be506f8aa60082798c6a5063a3cc282cc0e520a9404e0a69012a0af02c40be50119e920cba7e5c0b705e62dea04ac09507993ede1ac87f7007e42a40254f45885e404279ec63323ed2c6e0e186a5063a0ac254dc4c905f61a5c080915916361e9454d8e189e5316fc3564f2386a23452727c2e5148d388e25685089c1b0d4484c8fab1549381e05b8b7a954b41148d7915a8ecf1a6c08282910ece3b7439f8aa48fc33dac3f087eb1cba3b74552ce0d1537138c29a49fb8a0613cc80f835d13f529261768a038c0602b420249fb8b120ffa4f4c4c920b1195677386550df518a631491f6939b07fc2e949c59e8a1fb2359c49b1f95107620e84bc899b16e426687b50d66127c78649bf85e6384a156cbbd05591f8e18189cc8ef7)))) (q (q (q (ReplayFast.packedGroup 6 0x45543da8faf22621b3405884e90c26123c16c84650d5e0d7c1f5840d1f710fae3428aca86bf02dc51d42d99ea62a620bcc76b02f21f3433e8f2309920b641af83eb24322bca1f5cf230f9a19f468a834705b21ea4579844f20310d7e79187cd0cfa2ac416cc4c9227214e42288455155105e63b5817b0992120c0bc817b0ed603e479187cd1a2a0d042e4848315620d7c26b84770a3a1ec43bc848707d6124c27585290786116c20285fd0ce614240a981512306159c010837b05b1124e68a834701f2124a1f5c4870f621de40bd876b1e46120c558852f01561bd40b183eb09d614a434144eb937e28f2243c17b0ed603e47918d15068217242418ab1068e135c28e8155090e21348c1856708ae26ec249c7a90f0e135c264843706da124c1c585bf00d2476c4d244878ed617240b681b5861e06d21f5c43707d506d60aa8d15036a1f32241c7cd0cfa132434b82fb227214d42708f1e88eb1cfc82b433b8d0a120a0bdc4c902f614e470480ab0ed629e422888c4855f101c20183c308e105ee49584870ed61ea43da87a71c6e1e940938e5d0b92147405584c90a5e19fc157817b0d16453c53c850d0906418c1a3833b245e25b407281750df6197c1b7433b89921e9c71b84830f521ed429782ed06761bec4b6433b8c061e9c71b87a5024e132424183471c4a101c1df833b23da237a19dc50d08ea1e94292814d09d60cec538417b8d4a14ac086851d08ee1f3426b8d1501f244bc1ae835f0cfa460c25e901f0ace19d448d81471c7601940bd491b86d61a94295810d0a1245141df83c70786008446f8065029a05ee15982ef0d6605ea157c92b090e1dac3d487b50f4e38dc3d28ebf0b9202ac264852f0dea0abc345914f1236269e241896d8d5a368c1c2813d17f10abe3e684d701f219f48c18f290d4219d4157896b1f6225f2157c10d056e0aba341c7cd1a2a0d7480f868292571724055852f0e6602ac243876b0f521ed42e4892b0d16453c794897b056e25b24cbc255135d25b629786f51b4524ae08687cd09ae03e433e91830d423ca44bd82b7165d246e53d8fb11421237e50780b7087e1042290c2652289121e3b587a90f6a1e9c71b87a5024e39742e480ab099223148a78a5914f213742868483090e0d1c0728e3d12f63c9415586b30d5a2a1424f85ad175e29c405b843f0a41231668a835114b11dae055852f23a1124e3c387b509ae124a396c3c3084d1726396851f0b9213243b588b588aa14e23b5c1770a5e02ac0cb872d09921ea43da876a8b931cb44de869b0b9214740558177150e14ac7f882ab142a29d40aa86bd08ee14241e18a6d099214bc0cb87cd087e19f45c78538909b05548f4479382024292396c9a90156172429786fb0f2605dc0cb84c9116a213486a815502a2281c13584550a721ea4396868b109235e46e4827719651cb668a87cd21320d1c33e90190e5a273a45ac4c905c6281c454c4551e8e14e2426c0f9026a1a2c6d188498d0a27f21f5c51d08ee34543e6835d07e60fac80f8b6f0a111e4e05589e28907143424147678786388c21545c9815614bc0bb81970b92147c2e484c90a5e1e4c349907313f214e479387b10ece275a3c9c4c9055627f43e680f9213219f44f686af08a23e522e4c51d0992278c429862310aa041434d82ab02aa29e43e680f92132115c33e8a590b9229c47b580b706da1ed43c9476b8eb2488c3e64759a29e3daa33fc0ab0cfd1a0e28e84771d9e345233fc0ad135d188e4f18ff1143117264298a5908ae10dc53844e58b920eca247c3c31151115e23b85290786116c31189a687a714a4799433b887e02dc0938e5d09d213947fd42578a520f0c22d86231c4a18042fe8f0682f3382429c923515cd02ae12d8191015623cc055817902021a5c297922b04ae26840378f691ef62aa433f8ae082f304042978325015624ac0bc84c9158a488457183091556123c84c830b0cfa039456b916d09c642c2185c3c308ae48ca184c45100e23dfa055c455099214e4184869701561ea43da819104ae3d04450430982f202ac0c888f8860f084411b40ab820205e426480ab060e380c3d487b50e5e04947a180e506121a5c4de86af0cfa39d48bb43099c061ea439784c9020211543da851b0f0e0c2c558851b09aa3d5c5054307815605e4264852f066e380c3d287a91cba1ed439792211e860cec82d82e90d5e0a143788d84815704040bc84c90a5e0f4c28d830905d2115470187a90f6a1e1c397913306163d0c07280ab060e1a5c357867d050e0a1473a891b08e63382183c2e9060e2ac40aa8e750f9206d62c789d881570ba40aa851b01ca05d484c90d501561a0c34b86af0cfa0a1c142849506ba0fcc0da8ce08d07095c4c0430b80e20c2c7ed81208613040470187a90e5e44cc3d28e5d04ae0c2233fd099091e039483b449d899216e490c844f0f52416473143d38202380c3d4872f226648844cb4371817e46021b7c51d0a0a058c203433b867626f47fb8a428677274c7f489fe861b12dc0334309820245ec7f489a4838b1dfc3de417982f206440e28f36856b02dc7fa41c582f214bc0e2922b1c061ea43da82b506123e1c18243098a5e05e40e2922b1c061ea439782e909923d0c19b833d22fd0c168a889a8856b05e419e8ee6838b04040bc81c5056a0c145038eef1f0e2aa43f587591dba) (ReplayFast.packedGroup 6 0x31da3adc10323ba0ca23acc14d05e605f215ac1271cba0ad23abc05d20e11cde19b82bc8bc31d5c39b44c187d21782242c4c109091cfe26590868ddb033476946b589a23f32261c4c31fd519fe8f784008c4f05e452646239fda1b9a300c49f0d9d14860a68ebf1cba1adc896451f9baa374c31e8dd089bf041428f4305816e10fc33f853909c6137c24b817d1fa2467212bc6370c51026612b81790132064418286bd0a56055428e852f0df63b9c5788a8914121154300810505ee1e9472e86b502fe2b6405886370ecd0c1612b8099032205e428e81550d7a0c1456c8a89087e148417b8622860b189c1824257813206440bc825715ea2bc4544845505f63c6430046cb8ef20cb2300ce0921ae2b947918aac89270d7480f42e99d760ba212bc17915ea1bb436581550a3a05e443d887915b20f0c22d849308ae3ef412b90d915ca2ab41a386010b2611447cf840502da1722376c099032205e437647338c06101a376ca89087e0bec290c67f0d6a14843d28f2321ae2ab2365c099032214bc37a46b5887e121a341c45121ad19fe21f8537090e1e92339c15505d6435231ac635085518be77885388c530c5c80e46238c52282204cc52f01320c948e846159cba3afc36586cd09d244aa04cc09902f223d2174c7a50a6d048e7788e028133185404c80e5099604040bc81230e5e1ea47018af0813305542978177032e0ba486a809902ee14bc0cb815505d2435484c810102f2132c18489b28c3f0d141a084068c2b05dc297825b032d17f623e847b04dd17268bc8db88a971b3424f90de8a670f0c8c445218a1a2b9228fc69d1c3113ae30a854a89271b0430f8304890f049c72e80b702fe05f42508f9686bf04040bf43058a520f0c22d8e230d210b66352831d241a3cf2156cec70a7106d66c983851b3505e60bc80ab0a5e06d4072849306be0b6407c8135060a0ab426485330f621de4345852f0dea26fc2438da285b3132416c85350a1e13ac47142d98fc20b621afc1b501ca05e4055835e892706d40728179015614bc249851f01f204d418282ad0a5e1bd418785208a6714d4704850f157514863458da31b1e1a1417d8ae688eb03245f04305860a11d228fc4c90a5e147c29088e3117a143c29a87b10ef214cc39988f88a670bec19645218a5e040454d90a50e5e1ea429889f30e662b22249c0e506bf13241af8a650f4e1ea471b872f0a42234c07c849320ce29e2290c4c91e8513ae8b18a2e892719f43e6914e836b05dc29780ab032e05e42648493036a0c140868e930d4a3cc479384ff0d720fac275850f0a6a1e943d487b11cba049c3da87870ef226fc4b78a4108961f9c34282ab14461acc24f84dd1ee23f5451d44eb945e267455d43058992147c4f9850f0a6a1ec43bc89bf060a275a0dac493099214bc37a8475036a143c29a87a90f621ed43bc89bf09d6294434b82ab0d5e244c52044eb8992143c29a87b10ef21ea43da810d02aa0c3c29084eb10fa272c17591170422453484f84ff0d7e21341f580a501522b9c916875b0556137490844eb8d2e0bec3578329050a329a0dacac90d2e0bec89b915705560ca45178abb05c606d223ac4c920e611d422585390f521ed428f86af0cfa1f344244493899214bc1af87a51d7e124c161814d09d6299431185330d4a0c747988a710a061ae431b83eb0dce29e437d916f0f822962275cfb11519124e264835f0f521ed4297849314323c9c352869f13c60fac3ac449389920d7c3d487b5151a1a5c24982ab14f1124e78b87cc89070bdc196447593e626f4564435f8a6a143c532433b8216051216cc7a90e5e1e4c464417b878e027a0bcc17b05b20bcc2e481770a5e02ac0cb817909923cc428185070d720ab41f5847506760d7a23ac2c30a3a13243f08e090a7211d42168a4888eb0fac86a89c0867718bc3d842d982ee14bc055819702f2172426482d91c1214e421686a51e4e3cc452089fb0f990b662e48179015614bc16c86fb1dce05dc0cb810d0d4a0c7479886e7241a140c35c8637109e18cc19d851d015a1814202840706a611c219dce9304bd0b662e481770a5e02ac0cb817905b20ab60788135063a0ab479842d98f4e38dc0bb852f0156065c2e481790d4a14747938f311106140c35c833b02da292432f8407068e0b6452083eb89ae460a19dc52f1e62141c28186a511063c9c295851d02ea435434189ab05b20d1c330866907fd0b66264833a856f11e4376417982f21dac0bd85c9015614bc37a82d907d611d43d487b50d162b9c57986851b463c9415b89a4855f02b415743eb8a3a132434b82fb06be1e9475f91551f5e44c436680b10d6a184c24191cb0c2e0fac29483c3085612b42848155090f1a14520448389921a5c5c7835f9c1214e422a8ae085b314bc05586f502f205ec2e482d909060d7c26481790b9205ec3b5852f01561bd416c84750f521ed43d38e370d16269c573435f82f217240bd852f01561bd416c835f09071a1457344759c122b9a1afc5c902f605e429780ab0dea0b641af87d114a10d7e345851d02aa2ac42328df710fe21f421f8fbd15b50b66264869705f60b641af87a522ea3afc8aa86cd0162184c24780b707d50d7e228853885b3132434b82fb05b214d4704853909c6138454f843f0a462b2c3fe83c308ea3eb216cc2fb09921a5c3d287a91d7e)) (q (ReplayFast.packedGroup 6 0x3cd406088b12442270441b88350176456c28d815502ea028415a88b1055a26a40aa84cb0a5e20dc41a89c9136e437479a8f3b137202c44e5843f0d2e14e43d287a90f62237c3da87290c2e1abc06889c70cfa170c4da4443831a14c448842ad93920ab448882b51fe2123c4d642ad855a063c4e142ad855a06344d742ad856a22c408182ad1396272422187f91359110e15689cb05f20c9415a852f05121bd415e83151b1d0ab619282b5116214bc7ad8eeb055a272479b875b1c260b8c4d68ecf13b2110c37d4eeb9eb60c9415a88b10206053c265852f106e20d417782f1135a0c244da89c91e4e0aac25484bb0d3e27040c49183208a3baa7adc69b1391383626b80f923050ad60c589111392064c15a44c38d0a1a6c26149b7938605e4488448f82fe24447d882b582f2270a0bfc8b1122220dc41a83251eb614bc293848f136a17144db8f1b139605fc7f782f7138e26a418986a50c2618dc4dc8441056a1cac3c984631c1a3e1a247c101091e29ec4e591590e553d6e4d7810109a2270c54d830913961af40bf8f3105ee26a2247c7891fde271a221c43f13723d6c31580c5136a123c22189b6855b040c2658539055a3cfe3d287a90ec61cbc148827720bd38be17c8ebb1e7d105e22084168a973e8c88043059d7e049c30b84410a9505fe4da8101060a39740bf80b1016e26e431b8e2f138614c60bc89c8860b26d43b787a51f6e270c7018531060a271c7c489b69f6f0cb47d8c195135d105e17d84138c2e104c05b84169f5f3cdc1964fad9db21eba7d1ced921cd3be62678ef89f3f0db475b4f97863e46427cac0b708760db40808fe114f53d761d784728f8300a43e0407580ea3d727c8c03901f928de0778a369e5f040c79744578a32115a7c4d231137138762628e1c9f0f03bc4e046498b021924304460b8bba193c3054ec787423b1a7bfc3f31f213dee2c28fe69e9312f415191c88f7716542e08f490f7506760ce8091009e1bf27b8c7a10c353dbe1618272917700dc049913b04962aac45d80ae8263015c09880809e0b07a47824f698b0a3d5e02183651cea3a920d8c03b03613d4e01e90289e933a7c3d74f4786fe020a7a0c67b04e11e2608084d10b72114c038878914f53cf603884530b720cb43b987870e5e3ce61c78a7a9e6f040c8ee4f3382063d5a70ec2f3029a387230ac2fb0c293ca68a4836288271d043ff873d0f2a02dc30b841281a301c421d80d09e47043c25e4f1f81f2135c0a24f17a4360cb2788c15b0a113c3e7a4811e8c4741f43114f0b8a2a11642004eff88763e9a77ec9e90a6d31d631b8c749de30bbc7e94e1d81de3872777c18b05793b4e39791f88f9704043e547c18ae21f02767c15b0d7a0c6416e40038b32176c00145479d3e39ac730854703753b1e0ff85ce9d833b0465e81db24493b060d481dd24493ade17d810122e13a4e0bc85c49ce3160430347678a5214743b34e678642031437485030a0e10ac25c81889cc71b5c12749d585ee0bcc4ea4e518bb231fc047828e9c7b0b944944e37805a38a62ec808f01463896743820a9c4704148af43df88f609c21c4c3df0c7a0e2270fc0592209386653089330b8a2a0a705cf6510f538264af868512a5375673880a29b7b14ac8924db58a9a47926ced14f1511364e8e58af09b07041c77f4d6b8bca10641e64d638b3a39142e94ce799ce382c6d8863d1b65339e6da8dbd0c8637023e5c06f098a387c887476b8ed61f2c8e74cc985063322667c27912d9332e669827d1ab9329e0fa8e7c9943050409784bc991704e464541bf804e06fc76c8dfc835f07c40d74c8f845242f2645c03903fa466263fc57921c531e606283cc98ef3e8c2b54c7588b21cb25f6c4991f8929d618d8a74889f131c22786470fb63b7490c42ad89960ab419440db8252036c07e4bd3a0721ba2289c5130fee46c25d7ceb703752e3e2ec90fe970f0f541c1834a8d1b174c2c18f890cea173483284d50d192c6e25582a1163506be11481ae965f17641074b1b8dfe074c03184bc95f30044004808495c72c6c5718af9050609d46474b1b96362cbc673827f19952cbe13b8285199d2c6e63a8c7904f231fa57ccae3191609f46504ae3850e0a0413d8d6a95c30044004808095af0a7c101833105752b1631f91089557466402a818b018d2a960a183b1010d2a7e1d585d2800706f4001820a950f13642a04a7b899e3c3a53ac115018a290e0a78188947b02dc15a9200946f2f4c24247658d3a1d92515cc9904f63592508ca111456320413b8cd094570a0413a8c90942333a4651827b1ad9283e5ec83851b5d280e1e4842a93ff0f7473349fda34615b24fdc4c9170d27e674d8ea90b0e0ee24fbc6c713d3430c06949d98632056c7e98e29097642224e9c1a120de3aa24dfc67504d9116e28e83c308b6280a4dec56f0b2e0e1c32185c0937715c43d7834b13671dfc3a749ab83fa269e09e80808feb1af429587f4871f126c250838e933b13547db496d9ac646b46c1492b8a5a053c15b491b92263b048984913899214e246fc1271d7e104a462c0e5241122f62f185df05b91ff601d81b28d9f31dc13f8cda8d8f143c225853689d31a943744413882a104c24f86c6882f05fc0be84a10946139c27484171e221b3a3f3c5831f3a17423f0c0250ade0f743e0c38506951dae6498c970506) (ReplayFast.packedGroup 6 0x2cac3a587a319922ce44de80cf167a08cc5824cc98a7e2d0a5b2c47706fe0e1459b83f123bd195e013863b16ca2cf42bc8cc916760774665874b0f462d0c32b8669167e2ce42ca90fc999313bc25286650cce150264bcb430a7e2bec0138c971992332e6fe857d0ae62d0458d8b3a99932ce43a18e9f196e32fe0668b0e996f092c1218b3f22022caa64bcafb095a12940ee81d716762cac2e985a123fe0ed25e9c58507692a9623b8aa4970f11f45b3c1391f21213e1c2884e96cb13bc252866120612c6e23d84771ca52a961bf8385070e2cdc80b8b38952303241238b0e951f14742024a378b3243dc4fbc7550c35272e2ca802703ba0e1c4e4d0931bf9271e1ee8b6493870f645b3445188a2115454849c188ee461a4ddcd391bf2076c5fc49b98a3a40324dbc44d08aa2a3a4dac9b5186a378c1ec8de6936b26d46f983d7188126d61ea83dd187925b63da872f1e99244e571876b05260aea300c601199625b2300cccf0c0124462cc81be90ff06e474686c890eb176c8808e8d041521b63508e0090cf0e0431848638cba463a42ec6592109216625d8b1a909f00a44dd4309899e0c22318c0350c610ade26782b68a27134c289483f8aee2e1a41dc5791d9120b62878910803b007441648298afe20a2324c5dd0c9120e61018aa4906f19c47c645ed845644a211ac235218d027604e85ec906b32fc00f482f89b247aa3b2c1050ec920b600d902c8fc70bec3f14829806a0d3a412c44b13ed2066795832d09c61ddc76e90468563073415848118a3a146c7524807811e3752318c57f0c6206aa26dc4db0df520062bc8dfc8f4f335c0ed8cb684ff09ec13f8d068e7b2f440eb8cdc8b7f42fc6404531995e09ec6bb44958af2439a23cc5511ee510c62b981dd0e063acc873442f8c6e399a068c3210c6e03143118e670da22f4a055cdf11be618f46fa401f803e034443d8195015621c215bc43b20d5007e42a843110e210c4068887b0b8a064c068842f056e1af443d89ad106e0bac0aa800f003e3d9407e90d510c646f4403443190f605e4068429188f233fa068c43110e220840c6882105220344427442f8522213a068c42f01a221ec433887f0d2e0d0468a84c9087e14e43d487b50e5e202c69984d50a360d0468a8e0f0cfa12540728835023d10be43d886710d6062c405843f1c7d0346297842f01a1139605686088827110420944c780de0352217c6bd0632056c2b2801f04223cc413782e0852321ec217829110e110be0bc842e893b12742dc85bf105d127642c85bb10510a460ca8290885f20840c6829190f610bc42a8867098e0a4405b87590e821ffc898916309390a46218829110e1131e42a8867098e02dc3ac8e5d0ede120c41f44c78522003c00f801d002e131c408818f1075131e42a842f10f60a44178832d0ee61ed439784c7031e21c2263c3410686206426c819310023d542638fa885230a4443b887b09922154433843d0a610a4643d842f10aa219c23c83430522139439e84dd1b7a132421f853912361ec43bc832d03160bcc412473d90161cf44338855085e21ec14884e5022a14b41a1843f123621fc3528e91244221aa39ec4e50a5e065a272c42f09ca0a4443d842f10aa11e41a184dd032636f48ab8874852310bc42a829109ca064c41d818b1c462062272c4e510e10a4643d885510ce1cf441f843f05e21a6c26485390f4a1ea43b187b50e5e3dac405810320be09fc148473d90f62154433873d0f4e1ddc76e843f12251e9e178832c8e7b0d0468a800f003e007400b88390a1a10fc29b87b10ef2062c19682f3102113961a0800f0686005c26c84e508d226d2263c0691f91127623c834310fe202c26e8dbc871310f481d87a90f0e1e9c3c6850d098e0db41e0834907123fe2217c87b0aca154c39e842f0df6127443b8687238e216c2dc8e0b1bf1127643b887b0a361274897880a893b146c438849d10b51cf642d8855031e064c433880b10423b5439e8725087601c45ce442f90ce10bc42d819310163e54218c18f104110be42d842f105a219c1e7846b086110de03984088863131c21887a5024e0f0421b836d001e005c8ce88210316020c41a840890670454521482d90c21cce399817e885f10bc42e87331065174628c912e885f219c1e7842f08d60964436800f0ab6154c00b85d1105a02142df807317cd26d604083b4935b134c69947338a3a0d041a280ad0e6513961a0834309b211a427249a9829a04048b24911897e38e241ac80b00e2216a20ac0b70d6e110420a4795829a40aa367c835217609f4367460192da332466544158e821ffc39e87950c2e0c04300841491633a1c88542b78a4e145c0aa82b6906b42ec64b827b19b51ff60fd87fc89f313fc27c84bc8ff314542a047eb843e06c23f4c5db0c391d6e08185c380e2133c769812488870be47d744398d363c347268482881f0db421c8617081e3eea1ffc0710b72114c78687e90fd617542fb8f38856b01c451b417f81a2270c4e482b51162063c48883ff135e458c0bf89ac87ff03440ca89c2855b14141ff40d1888626bc15a88b109960ab44d480d1135a27240bc891114ea26e421f85318a72123e3d8877905ca0cba068c443135e0ad445884cb0a5e0ab44d489c9136e43744dc843f0a721ec4068877905c60cba068c2b50a5e27244db82ad1352))) (q (q (ReplayFast.packedGroup 6 0x7c46c24925924a24b457949259266257417a8924925b0bec1808a14918b2b9c72988c492433dac6d448c59ed636a4490892d1212257c49b88c5111d24b62e28f7315e924865648f6512420bd44964ae79ca63dac6d48ae7125224dc17a896295cf3dcc5468a5111f22b9c3e589a49ee70c0417d8a189ed70c8c11d8249048e09041448d431b8e318468f911104193d9617d830114193d6e0ca86c391de255c5778a4702023e3c57542d38aa20b4a2f5c5eb0d850ac635382b09de73bcc47a44df8606137a7aac515046208bc3734f4d877e40924b9c07100de25ca2fdc3ff094617ea10cc3bd04311d563fe8bd88c33176c0288599037a1d5430c48df88a6133230bc61711bd3d2e1ee8dc4881f16e42074f3b8a7e0ed2798c69b138b2714357440f8c2e19143e981271d7e103a10cc21905b906fe0eb81be9ad713f46b54f27997e427259fc56f167d0ce619c91b89e4319048834859896221624dec1db137918861a1862085c31af41704b3b804e2cea59ec3dd167920fe014883e803b004400e4f1180863dfa306c0a50c191eee0ed87ba9b0712d46c14d6b89e235aa4d4c43513511f2e17987ca9e1b1e2451142a9816e42a20e3c1c705513c0647c8f2d11913bae2068a3682bf057c1e38f069da7426449f48c58b760cbc3b987b520aa23143564ecf92b62bcc78d88f29d973abc5f94ec19d821022764c95f22c623d2217c6a5085d107e20f84bc8c43154c2b286208c6718cc790481985ee2062505c2f714151fce3f980809d8f114c7804c77877a31da759ce890652128c24c8f4a9d5311dc8f98e9681e703cc8a24ea38c563a32310c621068a40d400f4e8d88b21a420adc15b062a412a743c23d1a8539fe82984bc9ccf16142e74d7b8c0a43c2373c4591ef10c6637d86e685c30c640ad82e09abb3574688828b1af5394e128817e9c9b0bdc8f04e3f8df63e5a71ccbad09521fe2709c5bb2266128c3584e01893e3f7a6f9cedd0d8d379e10d8fd1202536f672a846e9663105480949b196620eea193c2f105ca098c4d88326916b132445a49b193620b3a6c6cecb208d362e2798503080135de1e186371fda18a246fc43d11bd35b621584b91f6933fe17c84cb065233fc73f49d993b23b3a67fc4e1204122d678c88b495fb2bf475e4cdb83b22e9a2fec52d04de09ac2fe867b1e21335e0d381a115c5333e5ec8ce903ba36fa665c4a7095216aa664c0e1023132fe1a183450846007a310c62b003e188265cc5590d4e4572515ca2b19b932de6d18c9999320a1c66e4c9782aa0b725e9c5870b9927a622a89e91c052ea635c86710dd10ff616b83fd05b9261e22a844b130d2e1e02291b50aa23aa25b5c54d0aae425236fc5030dbe10aa4eac6bd05c1245e4ea891705e2249a5b2c1150636402a5a1d01102492d0626787870e5e3eca59fc63d22112cf62bb802f06952cee2b981dd1bf92ce604781d710e92cde14e84bc966b161c0fa85ce8c671ae435d863321292cce2cb8bae96632f4c2e94b2b9b5235b41668d42934f269c5d44b1da3e6181a58dc601026a2b8a589cd8b0c7a3632587c4c9097e2b92582c95b08a624fa57dc00b01092a9611f8d42934f269c68d4a9189a642824e3c4d7214106ce02281b2938716342c4876a8cff19fc30649b18ed21dba4d3c1dd19710f7e23e83de8c9b19344e38b6a8caf04f4043464d87ae270a2a4c64d21b50cde2a4820a855f00ec0fb89a6838b07142e041f983f206ca0d7c2af163a195c1578b1d035e08a428084ff08f611f4599833704e209bc14982dc866f0abc58e81af04522cd459882af163a09dc13c8b13240a2d020d7c2af163a06bc75182af0cae2c720d7c2af163a2d040d783370caf07c45994337855e484c58e41af855e2c7428084ef166607c419b8b3b0b0e44740d78174866f2c4c1578b1d166607c47348b3709020cdc57d84ad094a16b41c283b908ee26c219bcb33055e2c7485e82af163a0cdc28084ef045608a40ba4337807611dc23e813901f90abe23b847d16660abc19b8b6716250cde5488b0f0062195c59d8337165607642cb8053211a332a19bc2af166604f40fe8087066e195c25684a5223e00f41d98501096209040c48cc9032d2a46599817f09fe12bc12383370496095437486f31685196e2b981d90b2e170232bc65716262c6c1438b408caf0abc23b8b8716650cce1bf8086855f2bec1578b39197e2bec1218b2b03ae009c64b42af95f6009c15782431656075c64b42af96660cdc57d8b0f009e0ccc3338b3303fe195c013817f09fa12b42778a9119961d243888aa5166e2c141bf847308e210ac2cd865b055d2c16013850109fa12b425880770c62046c1e7819708de0624124842a954b199c27e84ad0742161476384710b3610aa548cafb03ae2cac32b84ff095e452c37c8b428667195c57d817f166606a459d8b3d06fe0e1c5528b39160a03245b28a91161e08dc19984ff095e2d0c33486f91f9e11c259ecb3b15f6009c0ee8ccb0e961e8c2b9865702fe2ccc27f84af196e2cfc2ca85c10c7618f45a18b3d067208cc37c8b0515221ba265bcb3b15f6009c0ee8ccb0e921c4432b8b330a0212c465b8b0f009e01dc08d8337032e09240c44cb796762bec01381dd192f332c3a18e9f196d196e2c0865b0b9d195e57d802702fe2ccc32b8c9703aa07fc0f28ccb1676) (ReplayFast.packedGroup 6 0x7cc01d8087010a016c02a842b09e2141409981748d1330a44ff81d50be919ae21686890cd6032c38dc24b18c11a2610085f5810e16de09e8d848b63144c61480190a5e11cc6dc825b08a1144e61485130b6237145ec8663092116c631d8bd9003214bc0678db90cce19646e385b1081611aa2d8c5d71b7e16545ec85b11b5e3a146748ccf092a3dc43a145b18bae15bc1ee87e10f061f1c2fa4259811e023412c453b819e2f62289cbd91852006429784730923033c6dc42618b163f9a12dc3d907ae37147a98dae84b33a1c630420987b20f746dc81c3874636ba0dfc2431a3d02e61218dc71672347a059c24d18c100660598019017206fc0c9825b038506fe0df819504bd081e0b38ca2837f08446a181930a2e05541618b5516ae094c0df8233045a3a54614817519d2023c103875d1cca08245ec80872196136402c85411a3e0ebc1d18dbf1b5e07640d54209858608446a182331852023c103875d1cca08b46748b3b1ce236fa0dfcd4303262d545ab8dc50d921d743af8e651cde1c5c0df837f09b2082467482370152059c6518031100228446c291e70572333c14c87f2841308ac6148b3d1d3636ba0dfc08717b206fc67484950ba6333a0dfc22b1d0a30a46d7808f004a0f7405141918126318205cc0b3032a02e412889ae817302e46c28289037d02e60c980b8831b16c444440b9864a0642059c0b90166062c0c68259038507de36c8dae83870b046c240b98166006405c90dd038506fe0fe81f103fe07945ec8ce91b7e347c2b98597037d02e600c80b302fe070c0aa8315018a08440ab83fc8167006405c8f6704b607dc1048da901660bec49842098c760b0c1238249047609046308dc71a86347c04885db0b32083c3b0876d016e186a0fbc255121d02e600c817f0422350c0e1840b0586094c0cb81f71b5202e412582431b8e347c2cc82090ec21db43f4895705f602ca05cc17f03ee4534281821105ae36a412982511a8645440e1840b0586318472a809120a209143ae875f1a3e1c1c38e80530172098414481c10b2e36fc2e9810d16aa2d5c1b984dd097a0a646c24261940a2a0418189de83ef05fc1088d430386102c0aa82c3048e09241208c611b8e395468f809120a2166428180530a261d743b082df01721c1c3b6826103821d943f440198032063c00c81f70b6e14ec18d8da90316063453a8115029e062405d80c1132e1a2400f8b571b0a1c6c17a8845145228d452284350d5636e42488a3e8e37007c08a814f0636062406080bb16ae21cc5608ad315da10d43558db915be1246235851b208a13548ad849116ca0e4c07182991d211a2646182f511e1170e01b91988b6f07dc441853b803207dc0c5818d04b23d7a289c5db0e363a2c105446d9b5e3d2c61441f78032063c0e18019031a062c53a819081a3053c06841c388de36e40e18abd086a2b320e1c46f1b72113423640198032231429d892112b2070c0fb85171e2a16dc2e185130d1222148b18a2c910b458c5278f9f14711a265578a9314422a5c3cf849f1d6d144e2308db90d12111c4ae851314591a2678a8a21144a144e0a685128b8704042e29083159116de28b8f15032623040a682f30a2616c42db88e711c2379c47b45b78b8a2b2434488dc8b63235446b451388c218ac2a084a7085202c45bd41f78a2e3c540c9832b0202170c5318a1714ae232c22384611b71070e28b8f150326248c28b819305123c54442893d00e22f6404381c31a3e07dc4a2892712c20bd435b82b51d662544072851283ef07546c2820303ee36fc67485b10b6e3a043a7874521c606ac6fe8c291b5e008c0b391b11f492216448888d22ae221249ec941127a3cb448f4923910e096449149599242409c29d4921924214ea460c8c70b8a2302465ca6314ae232c5374923810e25cc5ec49218326064229dc9211246284c29d80b3176a24c24aad215133124c656085c515d9248e490893112b225548ab89229243255c29d814d110602cc17991e113e2171450048cb86da26a2462c25b0031170e2e291ae8657232c2e288d083230af46c24089848a347a00cc08903220062044c0190112064c4ab4089918a00640c985c314be28a4044814d1b52393419548c58032064c50989208033231400c819512ad231600c81950d872afc2e1c5c515d514ee51485c5148911b62378ab3088236e2195c31d13e102ce52f85c514f900663618197003211b44ad819716aa2d5c4a380b305de24a4178844d123236e43529191047e14ec3098637165625346c2832f052e1dbc25e812706d6395a059c1970a2e36a440d881f111e0cac3b982470f6a1cbc630895f1e7a384c6c2893f1212079477681fd03fe347c4a68bd91b7e014c05980c900da1ebc614874f02ce1c040738ca288db145c23685c50b8623cc5f58a4a8b8711b42e182f31499170e6d488c511921134080832b0ede121c51d8eed0b86288a462c14d1dd20c748c6446d8112238c57f8a2e81130bbc17982f713a2464431b824b2092289a00cc937142a065c5aa8b5714c2283446282ef05fa276c35291910dc618dc52e8441016e36e4630853b08da022412680c700322caa462c8cb0202065c28b8da9221e1cec39788c514f6294a462ceed14ba02dc1238c608d873d6c46286c2942b1714544495d9eca299c1798a30918b23144928920925b)) (q (ReplayFast.packedGroup 6 0x43dc0d5837f185200c46308daf012e328c02a83411cb23f6209ccdc502721d542f68c2900320f3c01281fb03ea087c73e41399b8a371c00c83cf19d204e45ec81b1185200b40c881fb9c52350a0dec8b10145064600c8dc71b8a04e40c88bd88363080467485790bae0f3c0c88d430362318410687610e1a2b142fc8db90c7646ea0d8c57900aa44ec0d6837f075236e46d78ac5006a1e041a5419199d215e42eb83cf047a08e46308d1f0b32050c6dc863f158a10347b887c28287080433391ba827333a42bc8dc70032050c6a18139079e090c630820d0ec21c3441d41438af208e409ccd1f03ae152a05cc001037902ce4338dae815f0ebc32881fa8033006405980b9027202bc67481f3046902be1198139006e02bc0c88dbf0126464c6a181430362193c8c741b18ae636e46308dc70c8210342ed8e170f9e1efc0d881d50b6e2b820d8c595146e170468f837f03ce2be20c8c65d0c19050e09c8037028504e61198139008208d42f6858d03aa078c6df860b1b8e050c6dc86411b8e347c0208227015e350c04985db1dd631820a1c2330cc61834057413999d2218c6df8573199e04e46dc8bd904662d545ab8143076e010c2c588111f86177c3074143870e14bc0748261136e193c6d78dc70b2a17043de877f08961f0209cc663231d02e605980190172470401b8dc516aa2d5c674819103aa06c46df81d91b0a347c09888a700b204e40a191c9052a28420d8c52f19d20a3c6dc81d5006e15e48698daf006a0f54151837f06961e0c3e381b08547434c6d783d5006e464c6a185d901d244ec31d865318c217e43088dc6851f075401b8b5516ae081c6df81d91b0a347c09888a700b2050c04291c90736096e15184bc8323371429781911b721d944b28255130d064601b91931a8615e42ec82071b7e06441bf83a31b5e1fcc0d58dc70e961e8c12d4191840e36fc01b91931a8611cc32c8dc70b2a064489d808518c201645d78d1e832300dc8c98d4303ce097468f80af175e0642103c6671eb906fe098808507360eb47a441ad806e4452074c44b08a102e605980b9008208ac074819d83aa06b2074cdc50bda36fc1158041232602bc6a180930bb231844b281e31666347a05cc0b300323714674857917b214bc05c8db9033a125407487430e963c4402187a10f4636fc8c98d43037e0dfc12d8dc710ba31842a38088837f36e4297847308d618ec32c840b1c2e371a0cecce917b22d545ab81d5199e075c3338d1f1b0a11bc23982430b422a7c42c8373097a0a8c23c90b7048a090431140e99b5e0cfc6dc857917b2009c29781ab0e861d243a587110f4606fc239837f234a06740548965040e36fc12d8dc710ba08fc63080e91a85096e31e90f8840f07fc6c2419d9b5e36e42978bd90af206ac3a587a3037e11cc1bf80a12326096c6a140e9809e067403b80e9040d096e8d2903b0f621ca40d587431cd6096c68f8243171e318212dc54701a506fe31d86670cb236fc6e3838521f102e66748bd916aa2d5c21680b91b5e010c0df81d5199e075c7bd8585074a0e5468f8d85227e168442c8e91054617348e48255160106fe021857917b212543a5870d0363112c22a91930a2617e205ccce90af22f641c183d5107e18c43c181d70f8e347c56282451b8d02ce0598daf037e162c05c81b119d202cc6d780b921a636fc12d83a31b7200f400c8573185200b412c828f0e2a39946fe81d91b0a347c02c89aa851f112c05140b9816636bc05c81bf045a1b6205cc1bf19d230a405c8bd8837f02cc6d7825b06fe06fc1d190d3051e07cc74d43d7811e176465185f9005639da147cdbf1b8a36e43218c2919d20a3c68f80cb0cd50a3e0ec865b212231fa0dfcdc5016636bc614825b037e2f641bf80190a5e0a3c6dc83a11b7e15bc1eb8c6110ba371c31e87bb1a3e078c74d43d7819230a2147c53b185106fe6748bd906fe0064297853b1b720e846df8ccf0192318442e8dc70c7a4392059c1bf0fc202cc6e282098b1a06c611681b081671f8412d837f185208240598db9075e36fc59e87830f8e15dc00c852f0d122cfc0468dc710ba3182059cb3d0f061f1c2bb8689158a023c0468dc70166350a0dfcc2904b61f8438c8dc504b233a42bf837f003214bc34483d71b72198c1cd83af08de36fc8e18d430fe6371c2ca8681051e07640df428f8bb60a3c0d546819b8e176c2bf8199185200bc19f8c610856083427885050eba05d473787b701ca0d3434087e48fe721741228c611a3e07643c2c5470e8606aa344c02f0d111c66017837f04122cf43c2871904b2028a3f0c25b0fc21fcc4228663232d211611688448fe72f64614802f04b60dfc6e283dd167a1e1438c87f2908b0d1c65383b68fe703240518c61011e3a1a3f0cbd91852096c1bf8ce90fc2371405cc0cf017236e23f4c0c918c102e612c80190a5e02e46df8b3b0e8639ac0648c6110ba08f46e390fb1a8502e633180190a5e16048918d43019211bc630842101711f866748bd907ba18c40eb8d1f0e3b0324335c24318c116c61c0834a83f7166c0fd8f6c8a2717646a1425b8a2619ac7a98daf0a2630a42d8866b0cc636e412d865d1b7e096401783810ae21a266ea834a8cd716c431d8513185200642978dc50cd636e432c846b1b8e175c38e8ce90d1236bc01e8f29010e1d960fe8d848e3b) (ReplayFast.packedGroup 6 0xb8c29f8169173e426433e8e150b2616c45f5895b127e2c1403885b917cd16c65258f0d1251164e46487d1111d16460c782e30af61636268858d17d638244a980ef1ea2128c4e2458d9252290408080ef1ea115ee464888f1de61f422a5c64b197d144e22886ef1512114437586ef0a262a322a3cf9514e5144e0c985128a77480c49b4513831e1144377852f0a760bac289832b126e1a5c2e2879f1419144e28984510dde115a29dc4510dde26ba289c6ef08a224da22bc16902ca1a5c42a885311a60fec0808fbf14f2115c84c8a711f2a296227ac2eb115d11460c9845111ea063c279c95f22c62934248c2eb02fd11ae52086ab145d11460c9818f0dd60b8c0bf82eb081b3c04206896317d62942206cf2d1e3624a2195c32b110d0fee49b879f14310fde268810116850f5e52b844714c50e6e62480c9181d0d961b28c6d019e301a1b2c0cd019230ea1a7c34f182e03345ff434f8192033c62742a1814a38ec0b3909684b70a8412d434b81c209aa198c51d23410c360089040833b3c740ce42ad89760c32151c37f08e50a3e2a387430929098602b87f0826320e4098906484bf13d4156425989e63ab211ac4f52029089e2f285a30dba18e2107c4710a6611ca104c453136d07ee6888bc303ae334a0fbc08f0d11078e0f189a683a7478c1208b6b03a5078e0f181d903b62e620f1cce317aa075c68d41c582c6179402041c38cee1aa2096c13f025a12f20dfc52d1e4506f60878188812b26cc1a7404182de025402041bb9d1a129c8604139818e04e475341b1895e13fc370419d8b5640da09cc05d018d02be0c38196800739ac00140a380b200dc0df409786fe0d92044c59913ee4402020c16f02c6142200cc041011208245ec8019014630a41138019079e025c0208089045a08245ec8ca71b7e09140f18d1e814724b411a4089812e0104674808903aa091468f81d9219a36fa046c037026102266748041012e00641e7808917b207146a1808d185200b40c887151cca37f40d585731b5e36fc10083a91d8902361228d1f19d208cc1258c610c9236fc2cb813913663982044c097011236e4066871a811333a40208019079e0fc41fb8daf185215fc0e28d43032241d48734041812e00641e78dc5014636fc2b780411852022405781d5033a2f640468db90806190c2c987eb237e0f5c6a1408d812e06745ec80af03aa00646e280a31b7e010461483cf049608fc6308d43011a442c3af87171cda00bc0e185f4815f025c6e280a3015e36fa0cec0a31b7e006404b8dc5008230a43f4824b012d02260518dbf012e33a40ce81d90111067600c80971b8a028c6df8041037630a2020c1b119d20104115819d036233a411f8d430bb20f3c0de8bd9048a347c2cb822b03e639a46d7911b1b92091468f823f1a8622ec1248c61012239843a78e8b0efe083c2bd82c316562e1c65141bd836233a411583cf048a347c0fb81bd1b7107de1e783f303c7213c6d741bd937a1ef43bf87c103ed06c61228d1f03b202be1228d1f0b2e08fc6a185d9175e1c6a051cdc5012e0064329859b0146347c0d88c2903c62cd40578097047e350c0478019079e00940de41e38032025c0518d1f036230a46e283cf19d2071471b8d42838b08fc04b40af97b202bc1d4840283770f3c63f87490e2e064455241b18b36194c6e283cf0bda33a411f8d430bb2078c0ea8d8503ae2f641258c6100a602440dd875d036207146d741b1806a06c20f1c5ed19d208fc6a1859b0ca6092c63085470e8612540d58bd91b5e08040e2c3a91ccd028e122809780320f3c6e38097014608245ec81fb1b7e078c68f81db038a30a44278daf044f0fc424841c58b2a2f641e783f707f636e46d78a0f0c8215c40e287c083c7025c051820917b2078c11a871d185107ee04b80a3045a329a09cc573079e0fdc1fd8db91b5e00d42d840b388aa2632051cce9012e00641e781391b7e15cc0fd8d430146347c0ec80b3185207a60c8907521c502ce1e783f707f602cc6dc40a3812e07a45ec8dc70bb600641e78d850146016401b89aa83d300641e78b3b0e921c5c3c181910f8207a20fdcce9027236fc2b980971b8e006411e8c610472347c0ec90f70e9e1d140d590e303d336bc1fd8c28827333a409c80971b8e00641e7865d03f6350c2ed81e903aa089c68f8d8503ae2f6412f80a398520964051425f84be22ec198824e844f025c2c0865d1b8e00641e782431e0a31841bf820d0eba1d7c7378717032230a41fd8daf006a15fc1a541e99a86371c4b2820103d22f6468f8b39220230a43a783fb0e8a06ac6d741fb812e197467481390bc63b820d8ce6f03320cfc414870508fe03640758b67194504e604b8dc700320f3c11982251852350c12c85db014738940c840979b8e37142eb8019079e04e46df85950c7a2cfc3e187c51cd61e84737809701462f640f9803b0362350c10690fb0c363184045840b155506c60f987eb043e16442c98dc91b5e15ec9098ca28147025c6e38019079e2cfc3e387170f8a39bc3e18e9f0f8236bc05187af1a3d028e00c83cf03c608e47348d43045630a404780250145025e6e38019079e2cfc3e18e6b1d3e33a404b8d43041a31841218d1f03b2000a0c8c02d1cd9025e00c83cf167e1f147328ce916762f643df87c31d3e18f40d282391a3e076432d8c7f1002))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c035852f07ae01ac0458abb0d0a368a1ebc68b0b8a38246d1430d896e12a44d842ed862e429a175c27b17810ade5f28b7d07ba2fda14fc1d91761095e3498e888377458c4a140ed832a064c045806b0922177c0dd88d11516285c35b80ed07ae295c0388257099e063c0b489351d423fa418083470e761d043c387ff21d60e2a12bc5df03762344035849101da295c038808b07ae298c53b84c5069203bc242879b0f3a1754387838b09423c22076c5171e2a3bb40c78a8301da29ba0ddc5df011614bc14f40ed942e2a2c59889348117064c0ca80ed0116234a076c08b05c603b40c781bb111a13d426641bb80d6389c045825701da063c0dd88d905c6164c0358ee708ae1a2c15e8da31c1210e442440ed84ae18ec045818f056e23a47aa80ec856f01ac71382e308820adc175841711ee3c04220806b1c4e0adc175841711650bae448840f11190ade46d84171111095e04582b704ae23ca15bc2b709a60fec0b4912709262e7a15bc08b11d2022c176818f056e0bac186846711e50c3621d80b700d6389c1868c6f00e6090c11e8247049634bc6a98dd71bea13cc30c42eb856e0bac45684670d1610ec0358ef31bed0bb60c7888e856f01ac71388d884a30c74319408b81160adc0358e2707ee01c42298459082611443458d9d17f2021c2438ee704a20bb2243c7371b45116628a806b1c4e11641e187ef17de05b4200803d1371104e15b808b031e47ec20944578a2a0fec0b486bf15210fde0358e2714b1022e1fb818f01160ada228c51507f605a435c8a9081170b8c045895f020201c42678b42811701c4267808a87f701ac29387ef09a605940b489c107ca449a1fbc2e300d6389c0c783f705d60fec49f43f780d6389c0c783f705da3b9c15e83171b1e243417b89ec87ef063c0358e2708a22ac215bc06b1c4e063c15b845707ee295449981bb1f2a29b20ddc06b03750fde293848707ee134c0b28169224e2e7c1f2835d203e27021fbc18f056e115c0358e270d16364c6d182bd05821a941fb807103fa2fe2243c457056e063c0358e270ff21fbc0b484a907ee01c43f784870d162fe46d181fd010d0fde553893b153a1e6477883f688af01ac15b84671df612a471c85151492140c768440d984636640658c5a861b02dc21d8bef18de0c3487443fb97d6288a1fbca9d1c3a287a15bc18f056e2bc47678a84856f01ac12b8e27056e10341fb42b780d6389c233849104ae1fbc20682b70d2e0fea206c491081a257c8b18a4c87ef0fdc52d42b794ee24d45378a5701de0ada17fc5e105fd114652c893f1e362ab21fbc5471271095e03590c1094e3a8a0ddc637037507b6038845317dd022e229832f07fe16e4700877280d7022c03583350326234a045c06b066a022c297818f0a25022e03583350116095c29f853d02da05a408d818f126e145c03486f303da16cc34f918283db040454484d114f236743458be301de138c6058ca9019607b2076c4590a2e03b2185c7951cbe16ba12bc06b066a14bc5448257053f063c29d4257866a01ac3758a8d1512046c0c78457126d01ae0c781930a5e0a7c03585d711e901ae2fa818f0bc6022c03482e3065e1dcc3ba872f0e4a047c07280ef00d6257c57291630b5e134c8c18a4d15b21a7c12b406b853e064c228806a853f0fdc2fa818f0326114428b808b00d20b8c44788f5065e1dcc3ba87250b5e23a414f857b09a6237c18588d8853f0bac14f43f78bea063c045806905c60cbc3b9872f023e03bc19787730e5e047c07287870f6a0fdc4af8ae50202426453d8aac87ef0fdc2db8ed30b6117d60c9845111e611440c785f48b671fdc84c85b3010517d64ad91630922292a2f1c4510bc5177e2ef82e311f212445288beb031e258a2f2c2132281178e19a86f28bbf064c2ef40ed82da059407645df831e12442ef8ec91499177e0c98491031e1b14206c2e3081916ce02b805b1c9516be2208b9c8ac718dc913842288272a342b184128a2714ec5444413951a24dc2098a708117063c19a808b0a262a140b68335011614fc0b481930a5e2a24469853b0b5e2e7c84c867d0bf629622d7cd9d0d1629e40778c0b1722033c654459191fa440c4b542ff85fe286c4f24303926e0c0c4f145639ee624da17fc7e305fd13ce4648301111d13ae0588d7685ff0bfc48a431386263cd43098fa081db149c1e186e70cfe17740768e94899b231c0a682f316f6381c0588c7511cd0a7e0aa85170a4e11641e1816d1ef2100433f83410ac60a7a243c67d173e364a1e6c441090d0b4e18b89d48117064c04540e785f20bec48c408b831e039c04584f2853f0f0c7bc840105a636d433f858b18ee1774076c4ad0d21039e04588f4813b0a7c59b408b8a261644035c3250de6145c293852f05c614f40c7816502d2175c26885df013a208440e881f1036251c355844d12a60cbc23b8b9f23061dbc3b9867d233e19b435c81270f6a1cbc2668f330d5a1acc35786b513821d3449f89190b5e16cc24f80ed01ce01ac4ce882f129a0f3472b808b09d5027626885270a5e17140808beb145e1e2435e83171ea22a540778abb138239d48c186751752275431b809c8bbf256c2e28ac28baf238c2e2888e8b6f16e403884531e71164624885908b6338244a980ef0d6916460c785908b27232444788e9029a3f2a2c8c5910a26) (q (ReplayFast.packedGroup 6 0x3c2b442a1801e0a820e9c00f03a50676007819c8a1b003c85741bf801e06fa0dec00f03790866007821889e7003c6bd44e5801e402a261c00f0c6512d6007886c821f003c087449d801e360a16cc00f05b112060078f0688c3003c8ad445f801e1eb20aec00f02b910d6007862c87f7003c72c43eb801e3c721dec00f1dc90d160078e7a8687003c71d4307801e0ef20acc00f02b10c06007856a8043003c01042e39b3633740ee8bd0842308440bf425382fe094c2bd8301060d094e2bd876b0c02037c6ff86bf05c603f425a81550956413c2af855109623abc129860f215a0894330866305ba1fbc0c281968603059c3b542538abe1544129860e85c704a43b5415f801e14740af42e186fe173a169c5891cb50b3e0b48cb6857b311461a848118190a4639e8d1684ff18dc37841eb84ae07ac21a843f1579095e220844d08aa2aca0f5cacd08962ad200bc5fb002e214a04cc15505a5005e2b382571096005c404809903d620741488155034a069c17782fb13aa21f20f5c017068902660b48098802f02640b4801703d621a4910887883d707ac180881c83d7146c12b884b01320b8c00b85670346069c1708cff107a0c4408a81eb0565095e00b827f1012458c12b881c84ff046c15e881d068609fc2b38290857b159c179827f05230fac04c82e3002e3b34434427f802e039407c88691e2621e204cc567034215540d3809909e6212c13f881d22c6202407c868f163509fe27980e5002e14bc2fd81a1034e475c43c8ef50c021bd4148883d057a130c07c88688133005c13f82cf240e207404c885f0a1e112c174830f10790b3e167887c85a706940d382d2868b062c404425785ca132c0cf883d0522045418d887d241a1adc17a825686870bc417a8343031620321a1c291031620121a0c1690d9d0c0600b817910f10b860d281a705c221f200bc01710dd0a4635281a3034e0c7c08a82b2802f005c03582cf0522212c0c982e506022fac4044301831e2072167c6bd2439005e00b82918bf6214a13fc315240d005e437818f103a21f413f886f00d606842aa81a705220b3c90e832d002e039480f8ae2859f458c78d8846852321bc0c9880884ff21bc03585fb034a069c17782d704fe215c42882f3031e208a13fc1a5034e21bc03582ef05ae17ec13f88410602063c40b427f834a069c03582ef05ae0bec17a818f1029098e13f85be81d345340bf40178ee61cbc3b78ebf1cba3d8c5f68f42801f005c1fd800f068234544d6801f8bf6065a00bc00f135a154c00b85fb10f6003c2ad86fb1a66135407485cb08e6216c8d58876802f17ec007801f0ba226b40cb80c5001e146400f85fb0ba226b40cb892b029e34cc25585290686062436f83150521003e00f845f059e064c00780170a2e3bb404185530ab6098c2e58877068a11840388bf50c1621ea230c2cf003e117c28b8eed10b50d1622f819310150b3e22f801f068a0b3c230854a859f0d142a98561059e181a1a2c263093a0d148e3449d88be20d42a9801f114a216c22f883504c621841a0887b10d621dc2dc8349088a17e46f0426384c6117a167c45f0ac2154c41a84e5059d0d1622f801f068a1174715824b197d117e7298871093a218422f8877161e42ac3d487b510f620c47058f2488bf1274430886b10e2007c1a2845f10b6382c416449d8e6615842a9850d0c120f3c05685371c1621ec2b285530d0e156c2e585fb0df637e4622849d03aa21dc1a08deb0ae216e43448631011e341c10f8d5a8a1b14340bf460b8b72216a2fdc25302fd17e629f8de484c7007c23082628beb0e045ef450d815a143229bc01f06820d1428e80ad2099143628e861e865345440bf42cf803e0d041a28f0a851b143429b42638c5632fa11bc23702fd067e178832904c61dbc3bb87691dba0b3c29a419b8336067c14645e582063e022f1c78f1c090ac618782b11d6917861248f26859f138c27082ce8bbf1dbc3bb81271dba43b2032c06504b5175e5fa81d71a6916ce2d984088bab190431f8cfd1a62075c5f845b78c7a18fc6f845b39aa633ec6978df5167230f21e2c3c5080916c6264843d0c2e3bda20ac415221d137e5dd8275172d082627084de81d303a41044447a26a0d7a104c2091542111c55e4593815247d22c6c0a50bc915ee3008edb0ed515a62b484b906f605622b4ce21085614140de454788a640f2286c50f0a1a2aea29dc4970249144e7e08f2e89eb132c03787351c0513ce8eb8cd6899f43146b844cd8d86255a249c9551209121e66f827b1acd09be1378600890b177431c446780262bea22cd20b0a69115e27c86e888a3375c1638d52887312a434f90a083d712a485040a383d6028a20cc2f915f9104e0359152851f075c147440f80d61bea046c1fd01190fee2b4862082bf006c0af43f783ae24421ebc0c5003e402210ec6c10439094612880ed003d0ca61788328832b0c7c419406b832a01aa076c63723c5022e6238c5504f6312a035c3d70a2e01ac0c980ed0116149c23b87ef09a6063c0b281692306449c2af869f0d721b843718509083235ac83c801100123e641c98e4b063a04621ebc3d71512063c1eb81930922257c47a8a4d1c3a2b921ebc18f00d6064c07683f71dce0f5a1fbc18f0326022c1fb8a6511a624dc7a78a7887ef064c045852f05c616342eb43d7857a) (ReplayFast.packedGroup 6 0xcd406c8bb916fa2fdc747802d0b1e0adc71440d9844205b424889bf052a391c3d980d9051208bc1188335032e342c69b8c150af23a3c2c1858f1a6a349c0ee83dd03d1065e013822f0462088419a805103ae065c6ab8c41011e06e43a78e8b066e1c020cbc1d700a2446424a416d84520cd40b68c230462367c04182211a7e3374360819680d701ac0b4833504523262035c2290cfa0cd40b4826300d605c60f28ec280d719f4118816d066a05a413182210c1605c4248827d010601ac167838705120a5c14c87050bea075c5948c111a0a009471483cf07ba0f6467885ff1c8a199c239470580a206e43a787451d161c142be90e68e0b30448708d04870f394c15d42cf866a321419a8386832f0b8c728417181060cd45d08b93050e2fe2041c08303fa17ec375408b866a022a041cc8f066a1c14167867502d205c4248818b0f66004c00580830d1613548c141718bf601ac0cb8171138e1a2a167c5fb059e07f437542cf991e0b3a382c169145519de2fd86768de317ec54246ef8bf6234a375c13d05811b9e345883705821f9c15d8d15021a0e5474842cf866a0b3a371c335183a304413d8c0c8313045414d824303111b7e19a8b45164e09ec58b46dd995e32c431e8cac8db3282c4b1460d866a19345d2860d04f60764656460d974a09ec64181dd171517d619a860d0c9a26ec14381dd17250e1e66082871a710e0e1c18bdd1b960e146e8438387062f6c1c38dcc87070e0c2fa440f850a0a1c6724335866a103a20fc529083d099e1ef82668c5f132c317440f84aa103a367cc39186e18f461d46cd89e214746de41238996048a321cb131b11067e265819e8c83247447d42e985d2190c3208d0285d333d431e8cf684130ba427182088d87394c12a848a8d8305a43608cb71d3a28ac360c33500d646e235bc3eb0dd11ad608492168d6700bc2bb83dd1cf11abe19e81ff05751a7e19e91e68d2319944e6460f8a3a183a347c2550df517e635385ab097232e222fc45f0bf119665ae8b610c7a2d7a133c2670a1118b631686588d0f30c4616863d185d1a161b8918900411a0607f84e48cff145c7b04523862e469a181c303151909be291826e8cef24dc544817914fd189e31389288ce7119c020466d83b632d2335c3eb0dc1198e0d19113090119863308d0903ae2eda330c1dd03b22e8a316c62d1a46075c5ef462d83ba18b232cc65919d9196e11e82368cb332ec0ed8b9a8ca70be417b890a8ca30c5484f464f8896035c39287ab0d8d19366808cc103b62e82325c64b122e24d417e89e08c97245c50b4649847e08da319c2e51191183e05684068c03095447945eb847a0b6a1eac64d160e2c2c1ea8b0881fb03f42f2ce531d3514d60528020894b027c01040fd88ee11f429a804501fa04cc29a8045095a12941dc81f513f114d6115850109de08a40ba45238ed6037c30044a3912a224c17e888089370e1c3078d9081bb11f406e8eae89330dec0618424864b098404042db896212b423e85ea824b0be4196876f0eee3afc76e90691d79021e787832c80eb0cb43b787730eee3afc3978edd00ea126c251852309c214d40438aeb00d21cbc08f80e50f6a25b4707867d01de461455140878bca0cb43b78ebf0ee601a4397811f01ca01d425186cd03aa046c83d80ef05b501d6034811f01ca075409280750932148c35b8087064a179612a818f12b50c9626584c502362a8c56e9045148e21bc4ab8155062a2b848cc81bc810f126436684cb098a046c83d82db15a2132c262811b010e0c941d187c915b90c960438613064a38b40cb42db8c26021c16d8517031e021c4a9894d133a466472442db874611747508aca83a709140e942d5898a1792133c67b05a905fe05f817e843b0c3c903830705b6087413383008543069c33a8300838b05bc0e2420381520a820e9c1a303a504c610181308433481c10c462d83b22eaa315c661046d188e053809e8bd7019c01042d585aa17aa233ce4908ce3c9a310c06b1786104c0668c568c3f260447f897f1e3622620cfc2e5033d0d061a086008c37353c60b83dd1a91186608a834a8c230ef4374460f870a0e045e3460d9a0232b41438df88c17331c64382871ab515162cf84f284fb0f7c5a28b2704fa2dc220ec67923690646016819087eb14a420e4191811e064438a87131cca39ac6fe854504150f9e1fa83e68c1304f40cb45f98d4a0aca131c26319a217e46bc460585fe0c8c6ef8cef04fa35c2301c5fb1ddd17fe67d8df7050e32aa2fcc287192117460c588f28b9f112c2268ae8871734ec13d8c8686db1ea43c387a5024e01c477f836d1e9a0e2a071c0e3004114e63238bbf0a71172e109809e8b1b2bc40bc895a82ff16340bf454b8a9605fa2dfd07f02fd0a86150817e843308640bf44f389e605fa0adc15b02fd116e22d817e8b2719cc0bf457b909a05fa2b5d11702fd15a686a817e8acf17fc0bf422d845a05fa118c23102fd08a6114817e845708ac0bf422f845e05fa119c23302fd02b6056817e815302a40bf421f843e05fa112c22502fd088e111817e842b08540bf4221844205fa109c21302fd0296052817e84bb09740bf425584aa05fa2b2c60302fd1586302817e842f085c0bf455b88c239ca2a9d16102fd0ac60c986fa80073a7c001400f801e0ac22a5c00f0b250dc600783708a6f))) (q (q (ReplayFast.packedGroup 6 0x944e1443b804a2b8a207c02519cd102e0128a1087b3009445e439d804a48721c5c02523a90e1e01285c886df00949034345804a322219ec0250ad50cde0128fe4866b009484f42eb804a0d1216fc0250fb10b760128db685af00945a942cf804a36ba166c0251b550aee0128c5c855f00946e342a9804a360214dc025163d0a5e0128ce8846f009411b428b804a2c5213ec025169909ee0128da484c700946494231804a328a117c025193905d601281748453009416e4221804a36c2107c0251a31082e0128c24840f00945bb41f9804a33820f8c0251af907be0128c0083cf009416f41e5804a0b5a0edc025170506e60128c1e836f00945e141ad804a36e20ccc0251b7d06260128d8482f700945ec4171804a37220b6c0251b5105a6484806f111d05961e391d88287009464b41418b2225c43204019804a0062098c15302f503ae01280eb090e326a075c0eb18f609dc66640eb8502323205cc4410551028e3c885d51d8102361be84bd00c616aa044ccd5004a0a046be4077804a0dbc2b440318b2e399438380b91f2500b62fd82ba80570c7422f4003804a3d7a000c02503ca00940008dc1005a00940018c2701922f5c01881f3005500c601280010c923702016c24b18bd000e01280011b8208ac001859b0d860592001c025005a2f5c1158ce5000634746dd8fad167500b6729802b8dd60622001c025000209146e04001804a00046d980030056309c01680cf17ae01541578d7e805b00940158c27000236cc0658c5e805708ac00140018006087c01280031a8200040f88d7e800300942ed80030456309c047820b0eba1d7c383871700622f5c0008751004a08a40a0803117ae176c001822b184e023c10587610eda14fc334820708de36ec20585950c3a1b1437c4001804a00b4000802b005e43d464f8dad1a3a0e8c70f4031804a000c1158c270062347412180c918bd00c6012802d000608ac43a808f184d00b6012802d18be000c1158c27019636cc12a802503aa00c4114802d18be000c10f8d41041a1d74383822b007606843098077009a016468e859903820a2404482b91afd02260c98079041d01de01280810686064c86586cd02e900c60128003005a317c11581b917ad00b60128003005a08ac0ea80771afe00c42c382550b9900c6012800317ae090c68e80510062309c2ac823d048e35046d385db011e082c3ae870703820a241458d69211607e203bc025005a2f5c6dd81db011100b6012800303aa00ec8cc813d1afd000e0128ce5005a01dc001808d17ae015432d802503aa2d3c5a881ad1b760764051408d804a075c0444031804a16640444003804a33940018bd7005a090c68e91010e9e1d1403b823d011a08da001c0251afe009403b802d19ca322c0fe8c9f006203ac31d8243047a34746a0800323761d0c7c98dba81d70094672802d1916327c018807704420dfc1d78dbb0ae616544e44077804a00b467286131b6601dc5eb8055031204c464581fd01d6327c6dd8ce7006215cc2ca8f930e961e8c2e0837f0702021401e8dac826300940ea8ce501d636ec0ec808881d700946458c9f169e2d4411e8237006e04c46e286650916103c6e140898486347203bc02519ca022403b8d7e811300946d986131b76339c2b989ca80ef00946d9802d19ca090c68e8077047a350203bc1d70bf6009c03b811b23cd01de88087530e22176c02880770876114c044408d804a2cec0d58dbb1e2236b2016c025005a317c6728b4f16a203ac5eb82231a8208343ae8707011a36cc0a1816902da028e68e80a31afd05a601281d503ce05a20b6c02521ee07648dd8dba828700943348dc4811b095401280eb17ae00b41118d4118be08343b0876d1e4236ec1008037169e2d446e2808d0b4207bc8b4839d0762096c2458cd8811b00943098b4f16a2093c6bf808d10721a4456b8eb081d701a40128c5f005a33945eb8027009e06640668db302ce327c1118d41012208343ae875f1cca39bc59d8dbb1e2236b419f857f03561c2403980eb069900b60128c5f184e05c40db8143004a08dc6728dbb005a07640b6402d804a08dc11c802519ca36ec613802d1a3a43dc3a787451f2508a601281e4844307f432b41e5867a37120dcc0c9184d06de0648bd6832f0dfc5924189804a35fa0b8c02518be309c0658db282db08e468e4169a1ee34720b2cdc3004a103c0b38c9e828300946e240d98ab23b5a045c0251de90076012801c807f135c01f849c810734340418cdb172d020e0ee87a680d72f2c5e283dd16e900962fd816904520092032c3851aa90096118816d00d6020c1108335045e00946ad8bf91a0e31141318dfb02e234e40eb8e50804b08bc0418335004a1b8c06c80651742330412180c90115019606c822f004a1b8c19a8b190dbe0594118816d0922020c0cb81e505761b9c14d814123a6062412180650116095412281d3124a1b7406482ea828305041604197866a343c13d8c8481b308bc01286e304620cd40db81b9032e474c123808b01b2020c19a80c91741065e118808304420cd406c8cc7174234146688051059a0a2c43f40d981b239440cb41b9866a009458c816d01060754373860c832f0cd429840d984420cd41c54025845e08c40418221066a03646638c11174234140128e8f0b1e38a41ee8cf081b308bc11880830442) (ReplayFast.packedGroup 6 0x458c4ad463f8236007a31ac6f112b62bcc2c6819311e63c6c578458d8b1a2ba21bcc3790c69175e09982ea88cf08440f3429f88ce2fba0eec64d0bae077414f4111822248a2310c63b0d99187e25691cc88d311a404c446388c60262305c329149511d6619847518c9179e2f38b7901962e122f3c0cd019e300a2cbcc63185603245ee458384b617d226ec4fb02e912ee37b8b6e8113022464a44958baa179c73142e985d20764695863d1a590d0614c903e84a70d041298e7e890f0fc490f44679be20e146f1443b84e210ea1f9c3f31d49119618c85d488bb117404c44158e5e2d047ee811e88270bbc17f8e1b02810a5e249890102f226220b8c2970c1605c21c1c4dd01310c3630f86490dce199c20a8656840f0e0c16f41ef85e20bf433341b5858206d45e841db83de081c06581da83df033406781ee85770fb418682ba87730954320432588a60fb4186845305750c3606680c904150b5e1dc8098855f119404c42a99dda026214dced909290a2e32f85d484c743242ef41fb80a203f62cb81d9211d01060208167051611dc2e980fd05360a1c7ba82d6823b1a942ef4041814a02b405491c50ba611e437b854f023a15342c185850b0e01043668193031e14f429f81fb061a1fec09c82c10c4107ee29f853d0326059c19285c31eee004c02c81fb0da21b5c33941fb8976064c354848705822d1a096c44d0882260a08ec6f70ba647140b380a5015a02a411980010b9a3a642cf859d0b4204b41578f69074a391433e81bf0a961b3429781930bea098c1548413036e18fc38b8a0711e607ec08e8f31133d0abe2cf86cd0a7a3cea096c59d0b3e04b415740418a9e174c2c282b10d9a177c29e853f0d7a01043fd85c31eee098436b846683f717b40fd473b88ee3b2a13ec1af16b60b1c13e473582aa08641bc80e90a0618d234cc699013101ee03d80988e6708b4201437386e6026238ec5d50031136626c80988e370b940c44617950e02622fdc1031e7d10f621e86170f4a3e6a02fc1a3000e004402f81bc8937126c6ca43d58aca177a193c32707a90c0e2fd83028d1f17ec34746b58bf61ad238cc5fb12cd192e2fd864a8e2f17ec70c46098bf61822158c5fb056118162fd860485ff17ec17f41418bf60502195c5fb065502be2fd80ae863317ec18c47158bf638fa243c5fb090d136e2fd84da8e2317ec8f3470d8bf646e232ac5fb0ca9077e2fd81de8def17ec37b45e78bf6179a384c5fb12ed1c162fd89e28e0317ec52e46fb8bf6297a37cc5fb14dd1bd62fd8a688de717ec53946eb8bf62332373c5fb12e91b8e2fd892e8dbf17ec4ee46dd8bf629aa366c5fb0df51b062fd8a708d2317ec544467f8bf62992333c5fb11f919962fd89788cb717ec4bd46578bf625f2328c5fb119d19262fd88968c3f17ec4b542c18bf60b022efc5fb0de517562fd86f88b6317ec54644eb8bf624d2241c5fb126d0c8e2fd8322885f17ec50c43b78bf61bd2193c47701fa3a0a16fc3b7013101fe03f8098831b0f0c09dd01b013104961f68bdd058a04ea082c453235503be2de85b503d1026612a8aa9085e0ca416f8105123e120c16f8327117e06340818105123e053c04c81250246039471880ef0a3605d4270c0a1014a02a44f484c981621832077c2df064e22fc0778a1c864f041416f818b123d026616f842f0132210a16fc2df064e120e0c78aa288873c647cd432788860634178832705ca3632193c443031a138c270832685bf041449f418d85be27b2082c177085e110c26485b1020a0bdc2ea8aa30326120c0c6876f22be39741e688bf241e13ac54c45d5888620642d8c4c905be22dc0c98aa302f227aa264c44305be13242d88a211c4627aa2d8c44305be458c75c89ce89930ca421742df85be10be0928ab085bf0b7c264842f023605dc19485d4885f23640c982df8ca2065405884430b622a8c2178a990bbe053c16f832f14460b9422145d58886288c46c9163127d16c6551843f14ea2a62092c5b108862ab409282550c3e24ec78d85d48c3f110c5568125032616c449f84430be21b14729861e8b63110c0c78125155913260c7893e888717ec52c4125954619240c58aa30c92455c551814f0cb6049445f8e0308861e944e78f8314ea02c432b4125824a3cd405890dd0b622a62092c4c9024a27b232dc2551551195e30b8a988ca324fc5568179154519260bc893e8a6b02a429a46418bf61bec00c42bf842208da118c5fb0392074415f417182e208c2305c60b052d05c614381708c57002c30ec7b308150ae62fd818b029e3e0c15c460d829e06f2071c34301c5182e141828119650a5e6838297050a3202300c0a50176084c71a45ffa0f24482001c5fb000517d62fd82b88bb70bec57a817905f62bba2eac1930c0117261728a4101de18ca0d8c52b03621b8474a83ea8b8314140ba45bf81ee03c40bf837123120fea2cac82d050a403a157c3b10649066600081990c7a0aba198cc4118e603245fb4025804a0cc2236c02508d909be012826e83c700940f14591804a19422bfc0250cfd148e0128522843b009410e4579804a18aa2b4c0250ad1056e012815a8ae700944ec4253804a094a007c025001d07ee01281fa8ad700948d34531804a16fa248c0250fe908660128218891700946ae43fd804a0ff2243c025122511ce0128b2a88bf)) (q (ReplayFast.packedGroup 6 0x1d1c0e68118812b0dd4060804d06a20f3c04a85a1045a08942298df1187a33ec0778d52812b013424487f906ea0d442d9804d09120dd4060835107d2036407c80fb08ee005c04a8461039208b4112837f048e114c7a38dd71be237d40d68cfb1aa610c45f741c9818216940e4873708a637dc0d68b6f068209e46ba41c98182114c6cc409586ea0df406080950b5612cc353822d0e6e094a04ac5a308a630f45b7826100c210240648c6e809b036407c80fb0a3211fc1ba8017079e2fcc7d58edf08c2135402685c10392332c31280c10d9a114c6f88d2f187a378c2de85b521de00bc04a41c98ab2072411881d11d5609ba2e0c51901b23b7c26a8bf306ea16842d9c59b0b650fde6fb8d2f17de37d41fb8cfa8b67197438680c10776114c1168225040216ca06cc0d906e9165e0f780048ac7158c610458d8252007a2bbc4d909a60d9a1bace5304aa02b42018e9b046e08d42ac8017151e15a427e84f7078e011c11d823d047e08e410881bd236a3e742bb8ccb06ea1a9c35185df0c0915de02383bb074a41941a880da86eb011c2a685ab011a0dd423083668ad731b4634863d18d5158e5e380c918b10d161158344861304dc09983fb055a0c22276c13706120fea273c37308ba0f8c1258e8c89c717d417f83231b0d138618b800489bb13641b9857c89970ca400244c980723d1a263c3150a6112861088004893f08f411b41ed8a8207b426c447d88fa13f428085cb00410c260858308891f2dcc0658b7e88d7179c2cb445b8216041c29a444b86ea026214fc453053d10fe31986ee885f166c170441187c60ffe1b9902e86db0bbc163856b00090dae163800485570b9432d425d868217d201bc037021a02020cdc1e50009052e27684dc81ff0ccc1b991990102109427e8260803b13c42e04005885e03fc002801d13ad03fe00e89d7085e0aac0a540a9814202a405284c91df9001612a80c1000a066a00eca4d003a09745178e931251007612e819b06da291c12a80c1149a24a400e878908c5007605680ff06da291c12e8255018224a4425851d03360dac0ba801d0a0a05443c484e286d7066c07f836d148e097412a80c11252040407287930e561cc43878e5d024e1c943f6878909b2139c51d84411faa16bc1b5849f00d21ac42d6809886db14bc0cd863f04bb0ffc07f825d031e291c0ca80b1029e15a4056856508b6039428e819b099628ec21f862f1f3612843d2836d024e0abc8db841087ff0ffc060425d945e03fc0c78a470336132c0ca80b122fa0ffc060844b0f621ca4263825d12dd0ffe07f818f0c76123c38a40ff885e03fc5238a510336293478d82ab831e24a207fc0ff14a1048e74d9127240a413a07fca4d03362a6c494819b0d2e132c03683ff1c0622d43d482ef0f6a40cc33e856301fe147423540ff8d2e066c2658e030f521ed4819867d07fe158c0a7801709c205d4072812301fe290c05880c5087a0aac5194563829e066c28d84d51dbe39cc00b804701ca03d4340812289eb118c30b44e786e611742b144e38a3a1364231840109c60d5401044e386a61a94295811706ee0b6627c84bd08f60b62247c24b03290f8e1e1860a86bf1ed43978e12810b0164042419b9192066c0c98a46806703e4019419b8336232219fc569029e007a188c56501810c261bb84bc85ab13bc28081748297052c523819b8316189a0a5ca470772232408183110612293434d92210e7e29042878a2f015a15941a882af08050526056809680db095406040338a3605d2002c11b02ee007c17b832d0ede39741af80b501621d8c0cd87730e5e1dc43c683cd1e6e3cac0a5814909ce138c0a3875b02ee0a240198f43010e131403680cd0192001451680ad08c630ac2478322800b0f8c1f08577067e0012019c51701ca05d40508569145a11341f183e10aee0cfc01986fd0efa0b541a6448f947218dc20cc37308510c46297811b003e030422a844305e20bbc08184f506221384729882686230304081812301ca053c26588a9023617240ba40c18832281c2c6848f14963cd418885d111e6005c0a7862315d215cc06085530a622b54132843f0a6a3e6c1c587a901ca1cbc8218e531341123e378848f15e6455c57845d18316163220cc48f0de2188c574858d15e6174417c869d099633fc20c85fb20d115ce0628f82891f123c3118ae9087e2b54068858c891f15cc525858d0de2188c574818b11e6123c7cd45c98a3617222bec099227a0ed21fbc57d07ed188e0c7858c8c030f1c30045738b1a15cc0c786cc8c170dcc212458d8c161632248c31702aa2eb417684af0921182e378819311e618d4320860a8937126c16f45d38a4e1cea26fc4df036d0fce36c85b08063076401841658a3a05921bfc1530c4504c602183f2814f029c098408586fe0212238c37f08e10d861bf836086cf0dfc1b3436386fe0d8a1ddc37f0ba502661dd809887670ecc04c43b5876a02621acc35901310e861d0809887470e8c04c435186a202621aac35501310e961d28098872f0e5c04c4395872a02621c9c39301310d5e1ab809886a70d4c04c435b86b602622e3c5c701310ec61d8809887570eac04c4399873202621d4c3a901310ebe1d78098873f0e7c04c43ad875a02621d3c3a7013101e603c809880fb01f404c44d589aa02621bbc37701310dd61ba80988c83) (ReplayFast.packedGroup 6 0x5c2087c58b0a91017e07a83a10746179402f81dd0cd2043c11f83f104fe11ba087c0f50746017c1d085e503ba19a408782470c5a078c11e834b06da17521a5c661172a19b4662410f821e03d41d083a30bca017c0ee866915ee020c23f8393003e450c1a5846f06aa12342b481a506850d2e215861f09e21414650817504461252087c5e501ea0e841d1805f03ba19a424b810f047e0fc41a5846e892f08f406283f108dd043e07a83a10746179402f81dd0cd20b4407a83a10746179402f81dd0cd20e4c1278157034a084c1a5846f06aa0084087806680bf11fc07a83930346095412182450472090424b8157091a053c237805f085614d42788174894710ac2374497894603d41cf83a3072608e4122824304aa068c23f81d5091a11bc294842b09e2140c28281750086007c24e84970289128e122824304aa11fc280861f0ad211ba24bc25b005912362f283f1815a0fc411b447f83aa03d41d083a30bca11fc0418135003e02f418d85f488ff17940b380470472090411b80bd090e10ee07c801e882711dc83682d487df055c2fe43e58c3a05c21c8c50502a21a12138c0bd003d03d612a80f50bca11c415183c3015a0fc41f78237034a394c1088239047608f411f8533200212e4521838d0a0e0d0c01e84b70dd212e452186cd04e10e360ba85bf003d0d865868b0301922c4207ac0f50b160fc429f80970292145c023857b0bca025c1b084d3008e18ac739426780e222820cbcc3f18e203245fa40f58a2e064c2f280f50b1e065c0c78149046e069429f857b04aa394c11c823b047a08fc199850d04e10526021814881eb179407a82bf046e095472980c104ce0ca41dd8239047608fc0c98333031e0b0402480830c8614fc03891e309450afe02180ad06c509c61dd847503ba0502133c0f50a2e1794133836306c2002c02180470aa215ec21d42678326394c19982550bca02b40c78237047208ec108823d0a7e0b041dd84750106050207ac5e504aa03d41f2835d04ce394c1dd4267815a08dc0c780c1002e134c73985170326149c29f81611ca608ec108823f06660b04261826705c6104c32140f589a639cc0b385e509a639cc02380970aa203d429f82bf04e2022a1c0c4d302ce39ca1bfc44d08aa2afa19dc01301ea0baa14fc29f00090b4619085d4832314b40c8429f85ca19da13bc33b05d509a62c8800480d701ac69e4205871a125c1c841b787d6177a035c20503ca001416482c71abd0126017822b16ea08b45e5821f1766176404786b30bca2f12017c1b7005e0a7c5e7402f805e2ecc10f8b97036e0a045c684df04220b42017c06b0092163c0178b97036e0a0472d848d171901ae01784de809300bc26f8e9d178a12cc0178bcb070201243348bd080932f245cb80c10c7a2f34122824b174e020c3c28b80805f12cc1158049178a01ac0174049809206dc720827680930f3c0178bc50092394c8c5402f89662f2c0db822b16ea023c01788071cda09a4389847f1cd638cc1bf8b2e896708b485184de87032f1c5e48bc507020b7a13bcb8d22ce09dc5dd437f85922eea14fc283172d0646293801e817b02f414f8095000a064411f8d6d0a0603a204ac191018a02f411f809486fb0df400c40958966064404a80bd034a045429b8045007208e43018e5306fe0062259c191017a131c33484b2898f08fc84d44b3831e0d2c0c84489844a02f60c780bc88e702b430340bd866e064404a801702ce02f408780450af20d2e06885d4866f025408a814f066e0d2c218c00507af071c2394191812a060c0c7816707ae0254089818b032209540f5846f187a31bc0648bef07ef00e41efce5301010f5e04a8115029e0f5c30c8211066d0f5e0c88095022a04ac00c81c70472180408780450072394c2638603000a0dfe14882aa86fb11d41628c55183a03245e041c7838e066a092c125057611ac169c2c7069d0a7e0c1809484f3110422a89f484df110422a88e4834f069c060423180e60aaa0dcc1eb08de10220d3c5cf08aa0b9437d4095812a06460c7868e823306e406781f0812b053c521816b034e002400581910232084404a41d198222e840678cfa812b06440b5814f1486063c0b381a70012002c02280390232025411b81e5066e0b4c14480c504aa092c121846f03d60fda0e4c29f05bd046629681d1003204640e4850904e2157c63c41d1800a3d040e4823d08e50726002823d038f071c2674191834e00e40228047031e059c521818b029e08f40c84119800a0f7c08c4191846e15842b283cf025603141218e5303220cdc160800e8323006406080050392114423881d1058e30cc6778be11a4a075c0c841d19a96331c5dc8d0b03ae18c20e4c44108aa2b420d3ca43039200140958211034e07920e4c1c9047a04ac0d38472839304ac0e4823d1a8e0b240d38d70839308f416282c7025634ec0d3c0df07ad04ae0d381a506de0014239812b038f0b1c1628d3a8257069c0d2836f000a133c2394119968a0b145b140fb9b3e366c31e8da081df363c1638d3e81b3131c0024095829e03d407d801709c9023662980c9183501361ba8565009a12241a880d901f203d423b83750182025437b86cd0bbe063c35181610ba6114c36986bd0daa2ef404683bb20ca1a7c0e3812b0eae158a046c453011a03bc2fc87371b2a1a542dc864a81df)))) (q (q (q (ReplayFast.packedGroup 6 0x15fc0028193071647dc2fa802f055604620c4c45304ce1022011c00d04aa030401e818908a6102434780228313394c2f2800d04aa03040b1803d03120dcc09681b902df1b34011c03d0086008c00685e502dd062602380431ca6179400682550182058c00e803d0046108c09681b90d9a05be0e88d2f03f637c20b1c047007a010c7608453089a0d541ac8abb02620dcc00e842282631154220844d0e022acc2bf818f032600144a187cb11b9047665085f4821f064c2fa40f587d616ac01340f390220baa070c0e120ca0a82073c5a1089502e6099911e81070bbc0a0806b860e03a2013c3eb0c210036013853f01e603d401383a107260e8c1cf85e5010600340ee81d50a4e160c17140638606039c1f9400d81ea0e7c0138517031e020c00680f308d2030422e84630a4e0e841c985e51ca601ac1208239048a08dc05080b90922079403181e3097a0a9c13f40b9800a02e48f1810f12d207bc32140b9800a24240a6814101722642087d1e30be901ae079800d1ca603d40138469074201ac07dc0c1058203ea035ce5301ea009c0c7800d08ba10b42f28613049208fc11b80a100d6203c51e882a80d703d41c9839f004e149c28b846308ba020c2f2800d046e07142348163044e13e40c780f30a9625a408783290d7217d4002826d091607bc035410f844e13e47218559023a0ff40878004823b038408bc1e50861020e08b8027031e13fc23b84af0962003407a802708d203041d0839307460e7c729811d0106010c05281310446155416d8247049619640a184570281047627f84af2296090411c82450cb2050c0a04117801a13fc07a802708d203041d08117048208e41228659028606bc1b58198822f03d42f283a307420772041c00d01ea0e8c2f282d5046e011c0d282130bd500362c580f301ea009c23183a10746179408b808322d6121c2bf8007001a14fc002811d04a2394c0e985f503ba0aac0c4411d8106121c0048027022e063c07a845d000e031c231916b0a7e05b4079846901820e841c983a3073e17941128e530afe063c293811d08ea09040ee81be823b001417782ff02820f5c1a082e28107009c07a84630b1611a489185e501ea0e8c1c983a1004e118c23480f30a7e04740c7845d1ca6145c2c580c10a4e0b040b782ef04920904041819d037d047607a802708c605b428b84690a4e04720cec017033a1aec0d886e102c210e20dfc00505821c6c186416f82da047400280ef81de062208bc0f5004e118c28b84690a4e0e7c08b416d8b1611dc1b4841280c7018c1528cc8823b05548d4411786d2058c7544113822e047425e410f84e60f5a079c193004d03ae07c851b1e3e116c13b405f98962e840648c10809f17745014027809e009c07a839304aa08f411f805f06b60d540b784a280bf009c11f823d047608e411182550426069407a839307460b6c306805f08de038c1a19143003d038e2b4858d003e019c1fd405f8a5210ac1c884f102ea0c2400f404f804e084c0d280f50bca0d641a8823f04aa11bc111823b08760e4401fc033003d009e2f283f1007e217402780f507420e8c12a8245049211bc31b805f0baa34940138ddb18ca2f841478cee80bf17941f8810e807f013c2f283f100be10b41a38e5304aa00fc058849701c603ac2c582370142034c39087250f1a1eac1468985120a265485485111f8d03ae07185e504aa00fc24b824707e211bc294804f01ea0e4c1cf906d02623a9416a838b001603a400f82470486095407589e7021a2d1c2ea8341038e05b2075c26b01d5038e2f283f104aa11bc01f80c30836125c07a83931026394c1d1839f08ee0d6428d801706860084230838d003e116c079841f028a0a64016403f802e03d41c985e507e20954237842b0a0a140c278861f1026394c1d083a3073e038c127825b02de0d640898e4102ea08cc0df9143007e080c0a28293005906fe060801f1f0606fc24a85f501f5044e771846100ce044c2c6425b81ea0e4c2f283f104aa11bc21583bf00be394c21683470b160d5c11b80a11336262c2f1828c81c703d412a80c1009e0e8412080e30b161b340f1cdd91bba18f46ed40e381ea0e4c2f283f104aa11bc21585030a0a0904278861f140614a41cf816f06b2038c21d801e82df1414278906d026205d2071c0330f9a00fc3a384bd0ce20c02027c3b901c6078c2f283f101ea0e841d182550496091423786370baa009e6638bb91aaa31446858027009e03f2071c1e3002e17941f8825508de030472982ef035e0d2c11b804302ce10ec02f80f50726204c0218391014214a42f283f107460e7c216801f08b612f40a2816f06ae096c05880c301a6038c39282990f5625a4146870905ee241212dc52905de093c215825b0a0625a4074859682df05bc02f80f507260e7c14b8f568877095424b8536852f19f40508529003e116c25e869309260a5c86788250cca241c05885db0fbe0faa1a5c2ef069602f421d916a869708cc2c5825508de394c177805f01ea0e4c2f2838b01d2181c2c5825505de280c3668497098605020f1c1e3058e00141b682ef0286140c27f815506de0cd419e85310bca0fc402f80f50726394c12a846f235210ac11b80c5018614d4132827f92d2194c38c41e3858e00141b682ef0bca0fc4087824b02861afc12a846f0e6a163c11b85d502ce) (ReplayFast.packedGroup 6 0x47204fc5e5001a394c00580230476149c12a80c11d82027c2de81d909b20e5c5968d2f1a260ac404e85f4813f002c00680231ca637bc6948c691b2a35342cc8053041a1d7438381c10512043a043ce53032608ec177802300160954060800d0bca01640438881079a02dc38f80d3189a31246368c4f16720352043ce5304760bbc011800b04aa030400685e5010a021c3b78763060a242c194831d000a241c7088968810f0bbc1964085879a02dc38f80d3189a31246368c4f1672111a02cc1931206226c4c791631e36001418b89928047002c12a80c11ca60034229844d088210640c98023049e0bbc0c78037000a0c5c187805900d6240c4c98e2f12d101ae196876f0ee61cbc035888b11d63aec45c406b80de047c072859313de250c7178ab880b31b8c37387010dd61bcc36f83510a26131437a4037818211043608441132200dc44581e111cd00de196876f0ee639741af8ed51295008e0c78211000a088c11d8225042a06940c982550182114c00684190882113472980230dc61b9c38086eb06a60d4411a825900de040437a85690d6e131407286f3024214843954023801a095406084530832064c10880050882394c011890322c6226a011c211000a088c11d8225042a069400682550182114c20c8441089a008c4a1888b06a608d412c806f0ad21adc072894f05ea021a011c45305e611ac1d48687019645ca005c2550182394c00682430482002c22984190046001401b806b010a44340c98058810b01ac121800d04aa03040058453083208e40d18009039602140c981eb014e07ac05683fb01e501ae01b8023000a090c00682550182002c2298419047209040d180091ca601ac0e58085013e07ac1a180a7037a007a04fc0c10b9a114c26c81cb223e110422681a3001a026425c8159014a029c04f8700814b072c0d18021223e136400680990972056429383430d8200342f2809f015a15a411b846b01ba13cc17a82f30d72253a04fc1bb11b9021601180050486003412a80c10016114c20c8441089a162c2c28353081e0b94380406ba23e00140608453001a1bfc02c806b09b2161404c406b801a001402c80c108a615dc2e6809880b3030422a844103d61b7413c80ad05e211aa01bc023000a090c00682550182002c2298419047209040d180091ca6073c2d381cd006e447c07384d908ca17d40774037806e04240ac40378182115422081930dba252471182788047090c00682550182002c229841908aa110411c82410346002472985e5066a008c2a685570b4216a40e785a700b2057488f83a70452140c27c845b013d008e120823903ca090c00682550182002c229841908aa11040d180091ca61794011803700b216140354059813212a41c184d90c52175416082e3131900de22981a30bca0ddc37f815d043a09942c58021014a08da011c1e50346016488f83a7072e44340ae810d054e13e4114400b847209040d1800904aa0304729800d001608cc01188a700b202141c183a9072e0444002833d03ca057411484ff0172443401b81728173229c0d1845b0e8d008e00582330472090412a80c11ca600340118005022216142d082e1001a095406082410472002c1198023000a044412180091ca602e42e64111881e147c1638d4f1a9a18f46a840fb88a2006205cc1a3039e169c0e680e7095615dc1c181590632138a011c00b015a00340058409004609040d1800901723a9426a80e700d502e6006800b0812008c11982551ca616141948167017202641c185df01f502e60aa81a306ee1bfc08885348047394c039807102920afc2c787cd1141002e2f28239046e162c12082430346002412a8e53001a008c0a5800b022a001405c8124801708e41208243034601640e7846b001601ac002414b8bca08dc2c581a3001a0fe41f48567017211ac0058005067a079406f810700220554331410782ba129204fc1a308fa0cf40ae8481013e198c0838746825b164c00240238486003411c8241025a008a098c005071603a2096c0090bca08e411b858b0346016407941158b163a9423b833d066a05748d4402388d6002c00283350af5002612a80c11ca60034021803d008e00241218241047211ac0118115001604662bf8004822b011c0218453089a11041aa835908322aec0988982804700f400680090486010c120846b0472011c12a80c1071600740748427000a002c229835503d5002e20482d30575002602180470296007416a80090046161401e800b04aa394c00685e50a9e0eec23c85cd074a0e541aa859d20ca108c0f581150422181c11b411582960b5408c8005030604540c286cd04e60df208cc01f19420222004c023007a09540608e53001a1794004811906aa114c21b41198bca003472982550046002402380430182007408c8453089a0e541ac8abb084604c208cc043031e145c0c98047003a0e2c16a85270b0a00f4003840900e60e941ca85410846177c2a791f7217217fa004c047007a010c00480070182046400e81930afe063c0a0800503120e541aa84230259008e01e82550182394c00685e502c6008c1aa8453081205bc0c9826682df003401e82550182008c1aa845302de1022011c0470086394c2f2800d04aa03040b1803d0332008a096c12d018e0c3417282ba8333145c0c980c1023206242ef86168233)) (q (ReplayFast.packedGroup 6 0x17c02e85ad0c8e113c3ed87dd0bee1e2c3bc8085071e3be40324085817a0bbc0388065865a194202ec3cf032e01742da85bd03d230d41c28b7c80c3007c18a80bc80bb352c0328bb880af100c2a283b4809b1794399403789de13f4200403197a60eec2cf802d89b20ed2015c29f0031009e2ce85cc80470b0c71e84828037147405685670789002e1308f46801300342f28e5304aa00240058011048e08f40118527005600b426c835309ce064c0c780ad233208dc2b380310896026425c84b7095a0ddc063801b02ca057c01384f30cf6001415982ff006e35bc13d82c91a8900c6729825500120044123823d004600ac01683950bca02b411b856706a6145427a835109b247141ea81b70d6e115c06d838a805b179401683670b1602b411b402d8182114c2f285150a4e02c4006834708ee0d743f784d3029208dc2b3802d0326063c199840900e2200c4408649036e0cec0308371004203cc44d8165009a105c1de88a2805b114c2a3872300e616f43c382048057008c008823d00121794015809706c6162c2c78381046d00ae0118527002208f400482551ca600342f284d90056145c0c9818f233200b404c857d08ee015c0638093006208da02bc58500ba358c2e6403182a63aa2016c4ad06ee031c0498153046e3a5458e921e8057004400683730846008c26c83c909fa030c05f80091ca6064c040809909ba00ac00e801708c100ae2c2802303260044293800904aa394c0b38b9f238a0dc416080e10689008e12a80c10046114c015835306fd00ae12a80c10046113422a8abf0056003412a80c10046114c2208455002208f4123800b0012394c2f280ad046e159c0c6898d10ca00c407a85d5005a07744a480bb155500c62f283970d9a0772015c02b0022091c0748023047a002c00482551ca61a3c3728031066e03140c0856903d500c600283d70256030422983a50752007c01883430a0213ec0b0805d00c2358c0a28299236500c600f812b102200c42c6849d02e900c6002801907ae00c42b481a6806304d40788b471db500ae12a80c10046114c1ca83a908aa110400882470016394c00685e50a06141c21181eb131a15a405e86cd003e04d414840238d1e004411e824700160954729800d0bca2db45b78cfb035a34bc6fa8dd7038e354c381875d006237c46cc868d050637da008c00d0046004402b802b0bca007c099805b827a022202bc011004609540608e53001a114c220845508321b744a4898d005a0ca400281e1159d00b612a80c108aa110436e8ad30be22b3a008c02b0046002412a80c11ca600340bb802d0022114c220845508321b744c6818b148609bc177832100ea2b4a008ce53001200ac008818b01010046729800d04aa008c0048011002a183419082b90baa3662016c05702120202015c0230016002412a8e530bca00ac016805b010a093c11b8091064214b42c2800d030a17342ea8b6d1ac5024600f801704aa003425d80ad227a11dc12a8e5308b61f346b186c2810b003402d840900561614011800b0012095472985e5034a085410982110476088c16d846b010e1834042852b004e1adc6b1858d071502160a081d70baa33ea02dc02d00561614011800b00120954060800d0bca114c226844108aa10641ca8865156620440568405046a08dc1e3801d01c600be11d80bc805b00ac011800b04aa0304729800d0bca08cc01684530882115420c898d005e016c0678bfb03ae2ff202dcb8906722e02017c0cb019a00bc19c8b7c805b002c112824f046600ac12a8e53001a17942048365069e021c029807303ae0e941ca8b231642335404e80a48057008c0058255001a17940158233044a00b42048ec106ca0d3c043805390ea02440478c04805b0304229844108aa1064568402b8046002c12a80c11ca600342f280a3005600b422080b2805b394c005800d04aa0304004805b00a6008c204856b015603243678223015a059c1278ea509aa026425c85d506420c7400f802d0289016e029800d04aa0304015802306a607ac36680aa80a7394c00585e5001a095406080a30046114c204856b00e20324367822302920afc127858f05de1f343248f17113900ae004800d0055008e004800d004600ae214842708321cb4253837b07960d8c04b85550b1e156a011c18f0046002c00482550182394c00685e500a6093c108822504460014015805b010a102404381d70735021e62680c91825016e17485271d8237442078def1b2a2da46f682c50b6e35cc29e89ab027a016c12e40858b0a0ea4869837505c100ae0058053049e08440028223044a084c011800904aa0304729800d03260214015851f08d60ccc1d4402b800a0694178814112d200ac8fb86b9236a0e2a042c00b04aa0304729800d0bca1b9c3338649016e0c2c6268c4918da31ac14d910080a7008c00582550182394c00685e505de08ec04380530dce199c0c980850c91014e043823b0046149c00582550182394c00685e5013e33dc6248cbd19861664029820d0eba1c1c0e08289014a33cc2dd84eb016e1be2052cb210b0a17346b18cd5025e17d2043c23b0046002c729800d0bca021c04f8cf7189232f4661859900a608343ae870703820a240878cd4813f008c293800b00120954729800d013e16142e683bb072a15dc2ce83a90812075c5968d13013a) (ReplayFast.packedGroup 6 0xc2084005800a000c0568059046e04e420140058622012428e800507aa019c27a81ff0221019e02480050006006c2c081ff012600242cd806700d602ea049c0ad000a000c0128135003e050415c4049800a01241888093021607fc2fa409386220014061859b0125030e188800501861574049c1ff0125030e18885810a3a000c06185030d7604a40048400818716042b3866a809301b4061858101e604a400280cd00920a7400190cd09d200246c540cd8d4a030c08890cd09b20c7406d40498b0201242cf8543018707fc00240498d4a14ac2c082d8801f01bc024400580da000c090812d015a006c0028201001e030c1d4803b006e100c0128581019700e400a808081870804088400f8762030c1994005815a04840368003000a043c007805783b60aea007c003003602b409680590a3a092c0a0849f001216047d58037028e362c1e9800e800b02b403681211ca6001400186210196029c26c80570b0a0332002c06d1ca600140018453046210220a0c14f028215a209fc0031d8d04860568059028a01b4090813f08aa1104229824302960a44729800307fe26320a5c003040201541d4803b010200e4012414580da04fc229844108aa048400183e315a104fe02c8144824314740368005000613d40c98453022208040d681ed024104b6293852b005d043e29e8620800b00140364059800617b40264005800a04fc229800300b202ee12583e280b31284002810f0b36000c00d8066800b128409f8453088204b402e8003015a14740c680091f56362c01b84010176042403080f509ee091c729824106121b0400f82ef09960f3c0028058828f000c282825f046610020a2c00303e2000c66a828304ea365c74e8d608287000c6cc4141830e02f209fc0030996012c6cc40cd819a002209cc23f001104de26c83b2800702b400140158c760052007c63b001d04be31d8484806318ec018406b8c7610ba002c06b0009044e31d8112825318ec2394121858610fa08fc63b0545047631d846e822b119c00241118c760eea020c63b0081043e2918004821b0b0c20e410b8c760ac2084c15b0009041e0a1800481eb154c00240f38c76153a077c531000903a6176800481cf0b0c0a040e586260012070c2190009037631d8ea881b718ec18c40cf8c761c52066c63b1d31032e31d8478818f18ec74b40c38c76136a060c63b1ce102fe1ec800481770e7400240b98c7627f2059c36f000902be32a8004815718ec8d140a78c764712052c63b0981028e31d90ac813f18ec8cd409d81d2001204bc2c321a1024e31d856c81233cd4002408f9dce0012042c307000901de35e800480cf18ec31c40618452001202fc1e7000901760aa8004809718ec2ef402f8c761752010c3150009005600a81b704c1000e0018463032601940104027878e054c2e5402180060084729825508c60eec0c98463001a06d2010c53f0005003e06382630271000e010802f0006003c19f8045003e064405e8185015e009c1d6800d03e64814040904f1ef9009e00682af01820f3c0258361045a0cc4013819704920172013c399075607d42c380270979017631e856f1ab237a40fb8c4280970abc1684003805e000c007833f004208dc00f80bd015e012c02e805e80970abc00683cf075e1b346788c11198e340404785710d1100be007833f005e007a001c00f003e06a4007833f0096000c11b405d86420a2a025c00f005e0cfa015cdcf059e0b1c6a5400380c2394c05e80af06420c6c145800304ea3b6c15c8d64801f005c00780210076003407b804b045a01da007c02100760e0c00682af001e0ddc08582d70056183c27e84f7097a0174729802680bb0ddc01d8587046e08f411c91428057003c01083830076042c006837705ae00ac00c818b00ba058409a8b491696159c2b084bd07ce419425a90c9038501762c9829e8057008415786cc801f008415782b1001a147417583fb204615841e3812901e204d41a1802b042e041c007824707f900ae0c5802a8077147403c807d002e175a010c51d001a095423883c3080e017400b85670ac200841f5803b026e04a400b852900ce0dec25e847b086a16fa033c01702fe0fea01dc25508e2017400b80210c6e147400683c3080e158400b856707d60e2c15886e08043095423880210842017438e80b1078616fc0c585690b26051c002802300760bcc33b403b82fa39743d286831c9e47c2010c51d001a095423883c3080e089402e825508e2147400683c3080e0a2c010812b00ce04cc2c9800505aa04fc29483d7007614cc13085a30cf213ca01dc0210a3a003412a84710786101c145805d0256019c0998593000a0f5c2b3856105d600ec1bc82a102e1019e28e800d0786101c11682252282019c1fd804b05d5019e1bd810b0a66091403340218a3a003412a84710786101c145805d0ace158429480850b2605541128137026603dc07881292282005c1b0802109020dec3a38066810b1474006825508e20f0c203828b00ba062c19186b506f2005c279847b0d4202142b4815104aa11c41e1851d001a101c11683e4810b16fc09b83f480bb0174032ce530665017628e800d04aa11c41e18407003e053c2b480bd030e017414586d50db61d9a02ec01f029e15a405e818705de039428e800d04aa11c41e184070bde0304216822d044a))) (q (q (ReplayFast.packedGroup 6 0x372c69080b5006a03f40608dd0810b1064213833302660072000c005012602440fc8001010a059c11782870112020c16e409180a212840028093046e059c044809105060a040418ca881230014049808918fa0a140418cf880a30b9400a4041802a001404982470162149402082f3029a1d646e58b5904f642a439c83db07a20f743858dd3059608946a24041800a0054049824701220b340fc827b05ee01041f68243041e075c0289119035501060028093016205dc0348055015203546cc87290fba01040448133003e132404a4041800a024c2d682010082021402640a9991604f40fe801f0b860462048c0050126024400a80051d260bec2658af48123091c67582811b0e329464581350e22081a010c109018a140c04884a10042036413483ee810b001410583dd059901de00280ad0a1e02a200ac0770a5e033c00a80850d1e03a42d84077800a1a442e28076819f001434880770b8a033c03b81030e09033e002869100ee47f400a80850d1e03b42d840778906005404280d10b61005600280cf00ee14bc00a8690819f063c03bc0050cee0474049807703161a3c39b8d9880ef1b048f8800500ee0f0405986c70f4a049c33b868f063e065406780e5023a093407d4077810a16c2030c07709421384030407f870601fc0914103800a0bf47c586c6810b0214081867703161bba081c52f031e064c0974027800a024c0ea8026810b021436283b700321a44002808523e21a5c287811b003e042c38281030e7d048e04c800d05ad042e04291f1029e3e142b980b102961b02042c691000a063c0ef8482800b001404240c787060542012c10900420092061c193058102ee5fc8ba1050605ea052c16102d6031a04ac37308ba04da041ce53010500be08f800d005d020e160868b01f2042c26b8e0d024619d4205406d847209040e3406b88ba04ea02bc5890185012e2c580a5020a04ea024c0d1076d006e190814f012a02a40ba400580920014025801b00d6020c0cf812b00ee042402b406b80920014095818b00ad012e0248005007a082417c80570886062c0414049817601ac00282f70326020c4558048800b012c04181930176062c002406780ce01b2018c03100d9000e001816c8227044c036415386be01b208fc003023e01b208ec06d000604720a8c0030af90106020806c829710f40364147864a01b20a2c53900d9042e085806c8287000c266414188b201b209fc5af00d904be001832a825b1dec03640dd80da000c06e40cf819e01b2063c06d0006031a095c81900d904a620b806c82430e24036411180063ffa087c0031ed1030600180c100d902e60368003017102ae03680030155029e053806c814b029403640a38006028c036409f80da000c04f410580da000c87940f397d201b2073cf5900d9038e001906c81b7411c03640cd8dda01b2065c5f300d9030e00182e700d902ee0018abe816710cc03640af888a01b2056c44900d9024e226806c811f11540364085800619fa041c00311c50206322806c809b191c036404b80062b1c026818f000601340258081128e3c6c8b18ac90a7e023a026c003009627cc0368003023a012455f804d14ea251a026c06d116a458c05785da8097000c01e804d1592012c0408ac7000601b408d801f032a0c7c06784d1157e1884454808f049a1142040c00313e5012e001804d1592000c0c7804b128d01360268003158e3c6c035c18f00af000c4a3404d800627cc001803d0236007c0248abf00da000c48d8091016210f453a8ab68093000c563403d80da000c2268455007a064c55f403d80da000c01e804904ae034400f404980da000c01e8453085a063c26c804d06e618dc004813b083204dc1da83c90182015c0358247009101ae00b83ea80af171c2c385c3093d012602486e8809b01b40018441089a1c044a188dd0097458c26540498a0604ea01ec06d000611542268abf00da114c216851709b2012c2a0403b803a04ec01bc24b0c1500be26a9126804f0ccc2044025817a02a41c5401b80062b2200ac5c5090500160018ac702f2251a001c027032602b4001804d000a02b4001823f001208942014005804e01b40568005000608dc2b0803708a6012426c801505be112c00480b300b204bc235805706da01aa00ac02700da114c26c8e53005e000c00d8527015a009401e8351010200547be82d4804b00bc00180270036149c03680ad004900de0568e53005e08dc2b08003004e006c293806d00760ccc26c8083004b00dc06580248107009c19984d9005e000c00d852700da02cc01e8081002a13fc13e809c807702b411b8561004e0014001803b05be1364059805908960494042809c8077000c2048e5300da04fc039802f00da0014001804b113e132c2dc8231044100be013851500da001400184f508a60ccc09f840900e6041444f4027805e007c0498009047e1a3c04980b3025602b401780090bca092c0138005046e15847298245098600ec23a81dd0106039c2d2805d01c500ee34780ad00da00ec09e8453028502ce124800881271a3c03680ad000a000c0e48133004901ae1a7848e805f00bc004818b031e0924035402f812602b400184030622063c017832109120092049c1410316053c7c180ad0006394c2fa840c810b02cc042406b84e20cfa033c6db005d016612580088093) (ReplayFast.packedGroup 6 0x10e4da8004802b04a400a40418242001201fce93000900ee76a801480731d6400a40379e8a0012019c21b000900be2e28004805b03cc002402b86920012010c3c1000900762878004803302cc0024017815e0012005c32f0029001e001802114ea03141b980a3044a001c2158249022e055c7b74007800603141b9804f00ae08b4051802114ea002400e80970115000e000845d003e002c000845d001205fc0018373085a0e0c091801700d204f403c83fb003a0e2c003842b08be0412003c015000a02c412380d5013a1c7c3928e5d0f561d64003400b800a000422e800900160edc006800306e6007c1c181230c12451a005c00500020dcc22e80030012002c21681430d8e1ec439480d50162007c1c1812302660074801400b80d2048c1c1801e8013001400080090142000c22e837300160e0c09180690031002e004800a8033193c0a1400b8002117400f4009802a0014000845d00120e0c26a801700161b1c03b87b105de1b2a004c18b00060dcc0918069000a000422e80a10c9e002c0b3802e80070054004801900060b94010400b800a2b7447786ab15d50026001800108ba0122001c00108ba1a3c00140078d8e255a001c00108ba007c00280010742345400b842d08ba0ebc0038003001216b40a180b9161e143c15b8141028a032430983dd18ce106c11e82470b7e00ac0984009800a16b434781430a1e036c3d587d700120132001c00b000211741d780070b5a00a400c8b7d161a007c0bf8017005a0074001823d048e30641638c3280070014000845d06e6302421580cd00061f6c6f98956805b006429480f101ee13b41fd8371021a01b4156402980021174347400b8002117402e8051000210b422e83af0742001c02e803f00160dcc5be8c35005200b462080a3015603042c080e1048e013a016c0050942306461a805d0bde032c36482370eba161c737834d03660e2c15e8e5b0229002e00285ad0d1e050c5878145001307fc2f79146800f394c000845d02860014294837300020eac2d680a108ba2094327850f01b61eac3eb80cd09fa001c053801f000a005400085ad014220941b9864f0a1e036c3d587d7019a140c27e87b10ef20eac216852908b612f4349812b065a27ec50482f301e9001e00280a10c9e143c40e890902d2116c25e869301ce257a001c005002a000422e842d0c2602043e987db0c2a3b74363863715dd0006000800900020104001800b003e0dcc02c8136800300140208001000e000c005801f02ce13640508373012610643058613077e00b434c813700d20d1c2f280d70e421e341f0851112a639cc0418088805b001400580010082007c001800702ce02841b980930b5a02043ed87d50e4e1ed406b8069005a043c4af867d0d59002600280030126002c020801f0b5a001c05080b101a61ca43ee80810c260dcc0198009005900ce10085c2800f001c00180330832182c00e8249017900ce06280078016000c00f8007003a00dc03540078006002c00f8517055213641b985290066001c01c8699005a05442ba85e508ee001c08986af04a500e600a80070016007c28b8003055213641b980010a5201ec02a80ff010a12bc36b888f022624244b1806300e900ce005800306e6007c0198039008e00b2019c0050006002c049801f09b205ac1548001103a0dcc019802d0d32054402585e508c208dc34f809b0ac500ce1ef800b80060dcc1c1800b076a04cc002800100060dcc1c1800b076a0ecc03e8079031600cc00b83430b5a34540c98093003a05d409d850b0c26255c4a984bf028100ce3fe80050126059c02d400b800a000c0c983730002002c01980a10086031c034818b0c9e255a019c00b0222000c1c183730066026403f804b046e127c11f80848067000c2c280e30075002e00180f900760014050800306b21f340c583830326000440e89570106193c03480ea8007001400a800b0326024c000804500a60b9402e80330316000a029c1930d1e06b2028c061076d0116002800b0126064c3478013835a08ac67d82831b32020c6fb400b800a005400b8093000214a4020888f00e20ad400f840912a6145c23b84d30fde1fdc20a8f4700161dcc009837b00aa0cb479381130dae018a020c005012603440c783b7035a00d60288020800700144a9859512ad000600280150002000c049803502ce17941938045043e186c029804105e6041c077817f1ca6140c06f849913a5014e022816702c2068412380530a06019c02f80df0bc1019e00280450342024c2948249083210a479384a7096e03c406f800b0cde051c164808c806b001400a80030002024c2f2822b043e007401a82f30082091c029c249084d01060028dcb1ba60f746154035800a00741c58119020e091c4da8067084d000e11680018a52000401a80030b16029400080350b1608cc00e8041020a109a020c059000100d60028015012600d411b81670002002402c82490082140c04e82f305ca09ea020c60b084a052415f84a70b1e39ca01ac139000300140498041000208941198e53006a10241a780910492090420c8365010e01cc0294091800a0054049840902ee0494235805d0996066c17d80bf01820fcc4d2849b052a3b0201ac0151ca600041128233010a0924122803505e6041c281838b093204cc1fb4035800a17740498c6319d6)) (q (ReplayFast.packedGroup 4 0x42978953005e2b92002c18f000300040018005023e046c0328f02800b000c08f8001023601c40138e5313350006001800511de062c4ab811f00022b440198015016e1e5c57787410072132a002c003023e000400288e90316253401f8ad8800b000c00b801d0f721e940938021006601047d380370162184c002818b12a6004468a4005803a000c3dc87a5024e00b40208017003e202447688f9004a146c00d4003800e063c0048029000a000c4af84cb02a61dcc011800a8007000c002894d004200f44b1895f025a00267298030800b001c2978003005e2b640148101001201a400a813f001e1c7c093853b00090026729801300520024018400f80061cac3988e5d0e4a00ec09f84cb15b50026003803d00de102429f800f0106002405d4031800e14bc484802f134500a600381930a5e0066447802f11e9004e0c780068013002472980c3000d0026003822b045a394c2f280090a7e011a004c03105bd001e3478003023a001c0d6800919f6004c14183871bee15d46554013800604740038009002633ec0d68283013e37da009c003023a001c0098042801308ac11685e50085001e047801915a1000e000845d0006002400380d105150026000800d000600240148035009100162f48004809311b40024047a28e0012022c2b70009) (ReplayFast.packedGroup 2 0x2064c2978005003200040c98003002e01c4003800d00ca1022003c00300e200040c980170012394c19984090a7e2f9401580068013000c0388e530002134c28b85271d42058406e81670326000c00b8333081214fc0224007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27836 : (runProg 6 (evenMask 217) (s27836,get4 s27836 0) p27836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h78 h80 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1034 88),(R Z5699 u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1991,Z6892,Z1991,Z1991⟩,Z2772⟩,⟨⟨(R Z188 u72 72),Z4921,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1324 26),Z5782,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2175,(R Z7201 u64 64),Z2175,Z2175⟩,(R u26 Z2956 26)⟩,⟨⟨(R u43 Z519 43),Z5200,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1588,Z6012,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z7482 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩,⟨⟨(R u80 Z752 80),Z5389,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1849,(R Z6738 u28 28),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7738 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4248 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1123 88),(R Z5722 u124 124),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2032,(R Z6995 u28 28),Z2032,Z2032⟩,(R u87 Z2817 87)⟩,⟨⟨Z247,(R (R Z4950 u62 62) u126 126),Z247,Z247⟩,⟨Z1394,Z5807,Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z7263,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z587 u16 16),Z5260,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),Z6326,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7540,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5413 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1875,(R Z6792 u64 64),Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R (R Z7767 u28 28) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4514,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5741 u62 62) u126 126),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u8 Z2059 8),(R Z7033 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2846⟩,⟨⟨(R u87 Z343 87),Z5004,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5831,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2244 43),(R Z7410 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z610 80),Z5284,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6442,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2482,Z7601,Z2482,Z2482⟩,Z3467⟩,⟨⟨(R Z962 u23 23),(R (R (R Z5497 u22 22) u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1892 45),(R Z6838 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z7791,Z2651,Z2651⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4644 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5764,Z1254,Z1254⟩,⟨Z2083,(R Z7144 u64 64),Z2083,Z2083⟩,(R u88 Z2881 88)⟩,⟨⟨(R u65 Z446 65),(R Z5033 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,(R (R Z5858 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z7455,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3258⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5311 u124 124),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1778,Z6618,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z7691 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3525⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5669 u124 124),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1965,(R Z6862 u64 64),Z1965,Z1965⟩,⟨(R u113 Z2713 113),Z7818,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4114 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5705 u62 62) u124 124) u126 126),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1995,(R Z6900 u64 64),Z1995,Z1995⟩,(R Z2782 u126 126)⟩,⟨⟨(R Z193 u72 72),Z4928,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1360,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1360,Z1360⟩,⟨Z2196,(R Z7238 u28 28),Z2196,Z2196⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u107 Z545 107),(R (R Z5206 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1602,Z6078,Z1602,Z1602⟩,⟨(R u109 Z2328 109),Z7496,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325⟩,⟨⟨Z776,(R Z5394 u124 124),Z776,Z776⟩,⟨Z1858,(R Z6747 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7743 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4280,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1132 88),Z5727,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2047,(R Z7008 u64 64),Z2047,Z2047⟩,(R u87 Z2822 87)⟩,⟨⟨(R u78 Z290 78),(R Z4960 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1407,(R (R Z5812 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z7281,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z592 80),(R (R Z5266 u62 62) u126 126),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6348 u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7552,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3399⟩,⟨⟨Z883,(R (R (R Z5452 u22 22) u62 62) u126 126),Z883,Z883⟩,⟨Z1879,Z6797,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z7775 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4545 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5746,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2063,Z7076,Z2063,Z2063⟩,Z2867⟩,⟨⟨(R u8 Z354 8),(R (R Z5010 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1471,(R (R Z5837 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2248 43),(R Z7434 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z631 45),Z5293,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,(R (R Z6566 u28 28) u64 64),Z1742,Z1742⟩,⟨(R u49 Z2500 49),Z7612,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3495⟩,⟨⟨Z972,(R (R (R (R Z5506 u22 22) u62 62) u124 124) u126 126),Z972,Z972⟩,⟨(R u109 Z1930 109),(R Z6843 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R Z7796 u64 64),Z2673,Z2673⟩,Z3817⟩⟩,⟨⟨⟨Z141,(R (R Z4686 u62 62) u126 126),Z141,Z141⟩,⟨Z1299,Z5768,Z1299,Z1299⟩,⟨Z2092,Z7158,Z2092,Z2092⟩,(R u88 Z2886 88)⟩,⟨⟨Z463,(R (R Z5040 u62 62) u126 126),Z463,Z463⟩,⟨(R u78 Z1548 78),(R (R Z5864 u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2311 45),(R Z7460 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3263⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5361 u62 62) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1782,Z6654,Z1782,Z1782⟩,⟨(R u113 Z2520 113),Z7701,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3589⟩,⟨⟨(R u88 Z1022 88),Z5675,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1975,Z6870,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z7831 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4206,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1070 87),Z5711,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2018,(R Z6945 u64 64),Z2018,Z2018⟩,(R Z2786 u126 126)⟩,⟨⟨(R u1 Z206 1),Z4936,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1383 u28 28),Z5792,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,(R Z7247 u64 64),Z2203,Z2203⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5220 u22 22) u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1610,(R Z6166 u64 64),Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R Z7522 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z5401 u62 62) u126 126),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1863,Z6762,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7748 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4308 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1136 88),Z5731,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2051,Z7013,Z2051,Z2051⟩,Z2830⟩,⟨⟨Z300,(R (R (R Z4964 u22 22) u62 62) u126 126),Z300,Z300⟩,⟨Z1411,(R (R Z5816 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u107 Z2234 107),(R Z7291 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z599,Z5272,Z599,Z599⟩,⟨(R u88 Z1656 88),Z6406,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R Z2456 u64 64),Z7557,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3436⟩,⟨⟨Z932,(R Z5475 u22 22),Z932,Z932⟩,⟨Z1883,(R Z6805 u64 64),Z1883,Z1883⟩,⟨Z2636,Z7782,Z2636,Z2636⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4550,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5752 u62 62) u126 126),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u8 Z2067 8),(R Z7106 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2872⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5018 u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1497,(R (R Z5845 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u43 Z2252 43),(R Z7443 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3238⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5300 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1768,Z6588,Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z7620,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3501⟩,⟨⟨Z982,Z5655,Z982,Z982⟩,⟨Z1950,(R (R Z6847 u28 28) u64 64),Z1950,Z1950⟩,⟨(R Z2678 u124 124),Z7803,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4704 u62 62) u126 126),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1305 u90 90),(R (R Z5772 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2100 u72 72),(R Z7166 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z486 78),Z5050,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1573,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2315 109),(R Z7473 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z5372,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u43 Z1802 43),(R Z6710 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),(R Z7711 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩,⟨⟨(R u88 Z1026 88),Z5682,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1981,Z6874,Z1981,Z1981⟩,⟨Z2737,(R Z7836 u64 64),Z2737,Z2737⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5715 u62 62) u126 126),Z1077,Z1077⟩,⟨Z2025,(R Z6970 u64 64),Z2025,Z2025⟩,(R Z2809 u23 23)⟩,⟨⟨(R u65 Z227 65),Z4943,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1390,(R (R Z5800 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u43 Z2213 43),(R (R Z7256 u28 28) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z559,(R (R Z5256 u62 62) u126 126),Z559,Z559⟩,⟨Z1614,(R Z6232 u64 64),Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z7533,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5409 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,Z6784,Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R (R Z7758 u28 28) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4492,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5735 u124 124),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2055,Z7023,Z2055,Z2055⟩,Z2834⟩,⟨⟨(R Z326 u23 23),Z4995,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1460 u90 90),Z5822,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2239 107),Z7402,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z605,Z5276,Z605,Z605⟩,⟨(R u88 Z1669 88),Z6426,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7566 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3462⟩,⟨⟨(R Z957 u23 23),(R (R (R Z5492 u22 22) u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1887,(R Z6817 u64 64),Z1887,Z1887⟩,⟨Z2645,(R Z7786 u64 64),Z2645,Z2645⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5759 u62 62) u126 126),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2077,(R Z7131 u28 28),Z2077,Z2077⟩,(R u88 Z2876 88)⟩,⟨⟨Z406,(R (R Z5027 u62 62) u126 126),Z406,Z406⟩,⟨Z1514,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1514,Z1514⟩,⟨(R u107 Z2273 107),(R Z7449 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3244⟩,⟨⟨(R u109 Z659 109),Z5306,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,Z6605,Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z7631 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3517⟩,⟨⟨Z993,Z5662,Z993,Z993⟩,⟨Z1959,(R Z6855 u64 64),Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R Z7811 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3830⟩⟩,⟨⟨⟨Z176,(R (R (R Z4722 u62 62) u124 124) u126 126),Z176,Z176⟩,⟨(R u26 Z1314 26),(R (R Z5777 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7193,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z498 78),(R (R Z5056 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1579,Z5976,Z1579,Z1579⟩,⟨(R u109 Z2320 109),Z7477,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z746 u16 16),(R Z5379 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1827 107),Z6723,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z7732 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨Z1030,(R (R Z5691 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1986,(R Z6883 u64 64),Z1986,Z1986⟩,⟨(R Z2757 u22 22),(R Z7848 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4058,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1035,(R (R Z5700 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1992,Z6893,Z1992,Z1992⟩,Z2776⟩,⟨⟨(R Z189 u72 72),(R Z4922 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1325 26),(R Z5783 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2176,Z7210,Z2176,Z2176⟩,Z2960⟩,⟨⟨(R u43 Z522 43),Z5201,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,(R Z6026 u64 64),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z7483,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320⟩,⟨⟨(R u80 Z755 80),Z5390,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1850,Z6739,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7739 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z4250,Z35,Z35⟩,⟨(R u88 Z1124 88),(R (R Z5723 u62 62) u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2043,(R (R Z7000 u28 28) u64 64),Z2043,Z2043⟩,Z2819⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4951,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1395,(R (R Z5809 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R Z7264 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5263,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1621,Z6328,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7541,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1876,Z6793,Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R (R Z7768 u28 28) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4518,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5742,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2060,(R Z7035 u64 64),Z2060,Z2060⟩,Z2852⟩,⟨⟨(R u87 Z345 87),Z5007,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1466,(R (R Z5833 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2245 43),Z7417,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3153 u126 126)⟩,⟨⟨Z611,Z5285,Z611,Z611⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6446 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7604 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3488⟩,⟨⟨(R u87 Z967 87),(R (R (R Z5501 u22 22) u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 Z1918 109),(R Z6839 u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,Z7792,Z2660,Z2660⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1255 26),(R Z5765 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2086,Z7146,Z2086,Z2086⟩,(R u88 Z2882 88)⟩,⟨⟨Z455,(R (R Z5034 u62 62) u126 126),Z455,Z455⟩,⟨Z1519,Z5859,Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z7456,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3260⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5312 u62 62) u126 126),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1779,(R Z6626 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z7695 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨(R u88 Z1016 88),(R (R Z5670 u62 62) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1967,Z6863,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7822 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4116 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5707 u62 62) u126 126),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1996,Z6915,Z1996,Z1996⟩,Z2783⟩,⟨⟨Z194,Z4930,Z194,Z194⟩,⟨Z1371,(R Z5787 u124 124),Z1371,Z1371⟩,⟨Z2197,Z7239,Z2197,Z2197⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u107 Z547 107),Z5207,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1605,Z6086,Z1605,Z1605⟩,⟨Z2329,(R Z7500 u64 64),Z2329,Z2329⟩,Z3327⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z5395 u62 62) u126 126),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1859,Z6750,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7744 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4286,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1133 88),Z5728,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2048,Z7010,Z2048,Z2048⟩,(R u87 Z2823 87)⟩,⟨⟨(R u78 Z291 78),(R Z4961 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1408,Z5813,Z1408,Z1408⟩,⟨(R u107 Z2230 107),(R Z7282 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z593,Z5267,Z593,Z593⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6350,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7553,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3432⟩,⟨⟨(R Z906 u22 22),(R Z5458 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1880,Z6798,Z1880,Z1880⟩,⟨Z2626,Z7776,Z2626,Z2626⟩,Z3761⟩⟩,⟨⟨⟨Z87,(R (R Z4546 u62 62) u126 126),Z87,Z87⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5748 u62 62) u126 126),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u8 Z2064 8),(R Z7081 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2868⟩,⟨⟨(R u8 Z357 8),Z5013,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1475,(R (R Z5841 u62 62) u126 126),Z1475,Z1475⟩,⟨(R u43 Z2249 43),Z7435,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z633 45),(R Z5295 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1754,(R (R Z6568 u28 28) u64 64),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z7617 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5508 u22 22) u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1931 109),(R Z6844 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u124 124),Z7797,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3818⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4688 u62 62) u126 126),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1301 u90 90),Z5769,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2097 u72 72),Z7159,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2887⟩,⟨⟨(R u26 Z469 26),Z5041,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u78 Z1553 78),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2312 45),Z7462,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3298⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5363,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1784,Z6658,Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z7703,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3609⟩,⟨⟨Z1023,(R Z5677 u124 124),Z1023,Z1023⟩,⟨Z1976,Z6871,Z1976,Z1976⟩,⟨(R u113 Z2725 113),(R Z7832 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4208,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1071 87),Z5712,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2020,Z6953,Z2020,Z2020⟩,Z2787⟩,⟨⟨(R u65 Z221 65),Z4940,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1387,(R Z5793 u124 124),Z1387,Z1387⟩,⟨Z2204,(R Z7248 u28 28),Z2204,Z2204⟩,Z2999⟩,⟨⟨(R u107 Z556 107),Z5247,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1611,Z6182,Z1611,Z1611⟩,⟨(R u109 Z2356 109),(R Z7525 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3372⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5402,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1864,(R Z6763 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R (R Z7753 u28 28) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4352 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1137 88),Z5732,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2052,(R Z7015 u64 64),Z2052,Z2052⟩,(R u87 Z2831 87)⟩,⟨⟨(R u8 Z304 8),(R Z4965 u22 22),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1412,Z5818,Z1412,Z1412⟩,⟨(R u107 Z2236 107),(R Z7292 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u80 Z602 80),Z5273,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u88 Z1662 88),(R Z6410 u28 28),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R Z2457 u16 16),Z7558,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3437⟩,⟨⟨(R Z933 u90 90),(R (R Z5478 u22 22) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1884,(R Z6808 u28 28),Z1884,Z1884⟩,⟨Z2639,Z7783,Z2639,Z2639⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4582 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5753,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u8 Z2068 8),Z7122,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u88 Z2873 88)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5019 u62 62) u126 126),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1509,Z5846,Z1509,Z1509⟩,⟨(R u107 Z2269 107),(R Z7444 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3239⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5301 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1769,Z6594,Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R Z7622 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3505⟩,⟨⟨Z986,Z5657,Z986,Z986⟩,⟨Z1953,Z6850,Z1953,Z1953⟩,⟨(R Z2679 u124 124),Z7804,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4706,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1306,Z5773,Z1306,Z1306⟩,⟨(R Z2101 u72 72),(R Z7169 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨Z489,(R (R Z5052 u62 62) u126 126),Z489,Z489⟩,⟨Z1575,(R (R Z5871 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z7474,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u78 Z714 78),Z5373,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u107 Z1815 107),Z6718,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z7718,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩,⟨⟨(R u88 Z1027 88),(R (R Z5685 u62 62) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1982,Z6875,Z1982,Z1982⟩,⟨Z2746,(R Z7839 u64 64),Z2746,Z2746⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4245 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1082 87),Z5716,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2026,Z6986,Z2026,Z2026⟩,(R Z2810 u23 23)⟩,⟨⟨(R u65 Z232 65),Z4945,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1391,Z5802,Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z7257,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z565,Z5257,Z565,Z565⟩,⟨(R u87 Z1615 87),Z6296,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7534,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3384⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5410 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1870,Z6785,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5736 u62 62) u126 126),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u8 Z2056 8),Z7024,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2840⟩,⟨⟨(R u87 Z340 87),Z4998,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5826 u62 62) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),Z7403,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z607,Z5281,Z607,Z607⟩,⟨(R u80 Z1670 80),Z6430,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u80 Z2479 80),(R Z7587 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3463⟩,⟨⟨(R Z958 u23 23),(R Z5493 u22 22),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1888,(R Z6829 u28 28),Z1888,Z1888⟩,⟨Z2646,Z7787,Z2646,Z2646⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4616 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5760,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2078,(R (R Z7136 u28 28) u64 64),Z2078,Z2078⟩,Z2878⟩,⟨⟨(R u65 Z434 65),Z5028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,(R (R Z5852 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u107 Z2275 107),(R Z7451 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3246⟩,⟨⟨(R u109 Z660 109),(R (R Z5308 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1773,Z6606,Z1773,Z1773⟩,⟨(R u113 Z2513 113),(R Z7632 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3519⟩,⟨⟨Z999,Z5664,Z999,Z999⟩,⟨Z1961,Z6856,Z1961,Z1961⟩,⟨(R u49 Z2694 49),(R Z7814 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3831⟩⟩,⟨⟨⟨Z177,(R (R (R Z4724 u62 62) u124 124) u126 126),Z177,Z177⟩,⟨(R u26 Z1315 26),Z5778,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7194,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z503 78),Z5197,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1582,Z5978,Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R Z7478 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z747 u16 16),(R (R Z5380 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1828 107),Z6725,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z7733 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨Z1031,Z5693,Z1031,Z1031⟩,⟨Z1988,Z6886,Z1988,Z1988⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7851 u64 64),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4074,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z5701,Z1042,Z1042⟩,⟨Z1993,Z6895,Z1993,Z1993⟩,Z2779⟩,⟨⟨(R Z190 u72 72),Z4926,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1326 26),(R (R Z5784 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2177,(R Z7214 u64 64),Z2177,Z2177⟩,(R u26 Z2962 26)⟩,⟨⟨(R u43 Z531 43),Z5203,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1594 u23 23),Z6050,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2326 109),(R Z7485 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩,⟨⟨(R u80 Z756 80),Z5392,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1853,Z6740,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R (R Z7740 u28 28) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),Z5724,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2044,Z7003,Z2044,Z2044⟩,(R u87 Z2820 87)⟩,⟨⟨(R u78 Z281 78),(R Z4954 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1400,Z5810,Z1400,Z1400⟩,⟨(R u107 Z2226 107),Z7266,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5264,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1625,Z6332,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7545 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5417 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1877,Z6795,Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z7770,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4534,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5744 u124 124),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2061,(R Z7036 u64 64),Z2061,Z2061⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u87 Z346 87),Z5008,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1467,Z5834,Z1467,Z1467⟩,⟨(R u43 Z2246 43),Z7418,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3211⟩,⟨⟨Z615,(R Z5289 u124 124),Z615,Z615⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6530 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z7606,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3489⟩,⟨⟨Z970,(R Z5502 u22 22),Z970,Z970⟩,⟨(R u109 Z1924 109),(R Z6841 u28 28),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,(R Z7793 u64 64),Z2666,Z2666⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1292,(R (R Z5766 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2087,(R Z7151 u64 64),Z2087,Z2087⟩,(R u88 Z2884 88)⟩,⟨⟨Z459,Z5037,Z459,Z459⟩,⟨(R u26 Z1520 26),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),Z7457,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3261⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R Z5325 u22 22) u62 62) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1780,Z6630,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R (R Z7696 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩,⟨⟨(R u88 Z1020 88),Z5671,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1970,(R Z6868 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2718 113),(R Z7826 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1067 u22 22),Z5709,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2006,(R Z6916 u64 64),Z2006,Z2006⟩,(R Z2784 u126 126)⟩,⟨⟨(R u1 Z195 1),(R Z4934 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1381 u28 28),(R (R Z5788 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,Z7240,Z2201,Z2201⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u107 Z548 107),(R Z5213 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1607 87),(R Z6098 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2330 45),Z7517,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5398,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1860,(R Z6754 u28 28),Z1860,Z1860⟩,⟨(R u113 Z2555 113),(R Z7745 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4296,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1134 88),(R Z5729 u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2049,Z7011,Z2049,Z2049⟩,Z2827⟩,⟨⟨(R u78 Z293 78),(R Z4962 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1409,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2232 107),(R Z7286 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u80 Z596 80),Z5269,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),Z6378,(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7554,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3433⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5462 u22 22) u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1881,Z6800,Z1881,Z1881⟩,⟨Z2628,Z7778,Z2628,Z2628⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z4547 u62 62) u126 126),Z88,Z88⟩,⟨(R u87 Z1190 87),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2065 8),Z7089,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2869⟩,⟨⟨(R u8 Z360 8),Z5014,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1477,Z5843,Z1477,Z1477⟩,⟨(R u43 Z2250 43),Z7436,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z5296 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,Z6578,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z7618,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨(R u87 Z980 87),Z5653,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1939,(R Z6845 u28 28),Z1939,Z1939⟩,⟨(R Z2676 u124 124),Z7798,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3820⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4700 u124 124),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1302 u90 90),Z5770,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2098 u72 72),Z7160,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2893⟩,⟨⟨(R u26 Z473 26),(R (R Z5045 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5867 u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2313 109),Z7463,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3299⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5369,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u43 Z1789 43),(R Z6670 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7704 u64 64),Z2522,Z2522⟩,Z3613⟩,⟨⟨Z1024,(R (R Z5678 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1979,Z6872,Z1979,Z1979⟩,⟨(R u113 Z2726 113),Z7833,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1072 87),Z5713,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2021,(R Z6958 u64 64),Z2021,Z2021⟩,Z2790⟩,⟨⟨(R u65 Z225 65),Z4941,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1388,(R (R Z5794 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2206,(R Z7251 u28 28),Z2206,Z2206⟩,(R u43 Z3002 43)⟩,⟨⟨(R u107 Z557 107),Z5248,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1612 87),Z6198,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2357 109),(R Z7526 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5403,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1866,Z6780,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z7754 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4362 u22 22) u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5733,Z1140,Z1140⟩,⟨(R u8 Z2053 8),(R Z7021 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u8 Z305 8),Z4991,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1444,Z5819,Z1444,Z1444⟩,⟨(R u107 Z2237 107),Z7398,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3105⟩,⟨⟨(R u80 Z603 80),(R Z5274 u124 124),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1667 80),Z6414,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7560 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3439⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5479 u22 22) u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1885,Z6812,Z1885,Z1885⟩,⟨Z2640,Z7784,Z2640,Z2640⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4584 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5757,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u8 Z2069 8),(R Z7127 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2874⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5021,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1510,(R (R Z5848 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2270 107),(R Z7447 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3241⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5304 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1770,(R Z6598 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R Z7626 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩,⟨⟨Z989,(R Z5660 u124 124),Z989,Z989⟩,⟨Z1955,Z6851,Z1955,Z1955⟩,⟨(R Z2680 u124 124),Z7805,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3828⟩⟩,⟨⟨⟨Z161,Z4708,Z161,Z161⟩,⟨(R u26 Z1312 26),Z5775,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7191,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5054 u62 62) u124 124) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1576,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2317 109),Z7475,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u78 Z722 78),Z5375,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u107 Z1818 107),(R Z6721 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R Z7722 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩,⟨⟨(R u88 Z1028 88),Z5688,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1983,(R Z6877 u64 64),Z1983,Z1983⟩,⟨(R Z2755 u62 62),(R Z7841 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4246 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1083 87),Z5719,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2028,(R Z6991 u64 64),Z2028,Z2028⟩,(R Z2813 u23 23)⟩,⟨⟨(R u65 Z239 65),Z4947,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,Z5803,Z1392,Z1392⟩,⟨(R u43 Z2218 43),Z7259,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z580,Z5258,Z580,Z580⟩,⟨(R u87 Z1616 87),Z6298,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7535,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5411,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,Z6787,Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R Z7764 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4506 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5737,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2057,(R Z7026 u64 64),Z2057,Z2057⟩,Z2841⟩,⟨⟨Z341,(R (R Z5000 u62 62) u126 126),Z341,Z341⟩,⟨(R (R Z1462 u90 90) u124 124),Z5828,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2241 107),Z7405,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 Z608 80),(R Z5282 u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u88 (R u80 Z1671 80) 88),Z6434,(R u88 (R u80 Z1671 80) 88),(R u88 (R u80 Z1671 80) 88)⟩,⟨(R u80 Z2480 80),(R Z7589 u28 28),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3464⟩,⟨⟨(R Z959 u23 23),(R Z5494 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,Z6833,Z1889,Z1889⟩,⟨Z2647,Z7788,Z2647,Z2647⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1240 88),Z5761,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2080,Z7139,Z2080,Z2080⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z437 65),Z5029,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R (R Z5855 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2277 107),(R (R Z7452 u28 28) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3248⟩,⟨⟨(R u109 Z663 109),Z5309,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,Z6610,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R Z7688 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3521⟩,⟨⟨Z1005,Z5665,Z1005,Z1005⟩,⟨Z1962,Z6857,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7816 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3832⟩⟩,⟨⟨⟨Z182,(R (R Z4730 u62 62) u126 126),Z182,Z182⟩,⟨(R u26 Z1316 26),(R Z5780 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7196,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨(R Z509 u90 90),Z5198,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1584,Z6006,Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z7479,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨(R Z748 u16 16),Z5381,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1830 107),(R Z6730 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z7735 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩,⟨⟨(R u88 Z1032 88),(R (R Z5696 u62 62) u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1989,Z6887,Z1989,Z1989⟩,Z2763,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5703 u62 62) u126 126),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1994,Z6898,Z1994,Z1994⟩,(R Z2781 u126 126)⟩,⟨⟨(R Z192 u72 72),Z4927,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1327 26),Z5785,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2178,(R Z7226 u64 64),Z2178,Z2178⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u107 Z542 107),(R Z5205 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1599,Z6074,Z1599,Z1599⟩,⟨(R u109 Z2327 109),(R Z7488 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3322⟩,⟨⟨(R u80 Z758 80),Z5393,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1856,Z6742,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7742 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4270,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5725,Z1127,Z1127⟩,⟨Z2046,Z7005,Z2046,Z2046⟩,Z2821⟩,⟨⟨(R u78 Z282 78),(R Z4955 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1401,(R Z5811 u124 124),Z1401,Z1401⟩,⟨(R u107 Z2228 107),(R Z7271 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5265 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z6346 u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7551 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5450 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1878,(R Z6796 u28 28),Z1878,Z1878⟩,⟨(R u113 Z2616 113),Z7772,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4542 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5745 u62 62) u126 126),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u8 Z2062 8),(R Z7052 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z348 u72 72),(R Z5009 u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1468,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1468,Z1468⟩,⟨(R u43 Z2247 43),(R Z7422 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z618,(R (R Z5290 u62 62) u126 126),Z618,Z618⟩,⟨Z1731,(R Z6532 u64 64),Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z7611 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3491⟩,⟨⟨Z971,(R (R (R Z5504 u22 22) u62 62) u126 126),Z971,Z971⟩,⟨(R u109 Z1925 109),(R Z6842 u28 28),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,(R Z7795 u64 64),Z2670,Z2670⟩,Z3816⟩⟩,⟨⟨⟨Z139,(R (R Z4668 u62 62) u126 126),Z139,Z139⟩,⟨Z1293,Z5767,Z1293,Z1293⟩,⟨Z2089,(R Z7157 u64 64),Z2089,Z2089⟩,(R u88 Z2885 88)⟩,⟨⟨(R u26 Z462 26),(R Z5039 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1547,(R (R Z5862 u62 62) u126 126),Z1547,Z1547⟩,⟨(R u45 Z2310 45),Z7459,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3262⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5353,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1781,Z6638,Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z7697,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3578⟩,⟨⟨(R u88 Z1021 88),Z5674,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1972,Z6869,Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R Z7829 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4190,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1068 u23 23),Z5710,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2017,Z6940,Z2017,Z2017⟩,(R Z2785 u126 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z4935 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1382 u28 28),Z5791,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2202,Z7246,Z2202,Z2202⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u107 Z551 107),(R Z5217 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1609 87),Z6118,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2331 45),(R Z7521 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5400 u124 124),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1862,Z6758,Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4300,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1135 88),(R (R Z5730 u62 62) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2050,Z7012,Z2050,Z2050⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z296 u72 72),(R (R Z4963 u22 22) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1410,(R Z5815 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2233 107),(R Z7289 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u80 Z597 80),Z5270,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),Z6384,(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2435,(R Z7556 u64 64),Z2435,Z2435⟩,Z3434⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5471 u22 22) u62 62) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1882,Z6803,Z1882,Z1882⟩,⟨Z2633,(R Z7781 u64 64),Z2633,Z2633⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4548 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1200 87),(R Z5751 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2066,Z7101,Z2066,Z2066⟩,(R u88 Z2870 88)⟩,⟨⟨(R u8 Z366 8),Z5016,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1489,(R Z5844 u124 124),Z1489,Z1489⟩,⟨(R u43 Z2251 43),Z7442,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3237⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5297,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1756,Z6586,Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z7619,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩,⟨⟨(R u87 Z981 87),Z5654,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1943,(R Z6846 u28 28),Z1943,Z1943⟩,⟨Z2677,(R Z7802 u64 64),Z2677,Z2677⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4702 u62 62) u126 126),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1304 u90 90),(R Z5771 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2099 u72 72),(R Z7162 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u26 Z475 26),(R (R Z5049 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1572,(R (R Z5868 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R Z7467 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3310⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z5371 u62 62) u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u43 Z1801 43),(R Z6672 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),Z7706,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨Z1025,Z5680,Z1025,Z1025⟩,⟨Z1980,(R Z6873 u64 64),Z1980,Z1980⟩,⟨Z2734,Z7834,Z2734,Z2734⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4214,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5714 u124 124),Z1076,Z1076⟩,⟨Z2022,Z6965,Z2022,Z2022⟩,Z2795⟩,⟨⟨(R u65 Z226 65),Z4942,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1389,(R Z5799 u124 124),Z1389,Z1389⟩,⟨(R u43 Z2212 43),(R Z7255 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z558 107),(R Z5255 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1613 87),(R Z6230 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7530 u28 28) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3378⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z5406 u62 62) u126 126),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1867,(R Z6783 u28 28),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z7757 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,Z5734,Z1146,Z1146⟩,⟨Z2054,Z7022,Z2054,Z2054⟩,(R u87 Z2833 87)⟩,⟨⟨(R u8 Z309 8),Z4993,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1447,(R (R Z5821 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2238 107),(R Z7401 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u80 Z604 80),(R (R Z5275 u62 62) u126 126),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u88 (R u80 Z1668 80) 88),Z6422,(R u88 (R u80 Z1668 80) 88),(R u88 (R u80 Z1668 80) 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7563 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3460⟩,⟨⟨Z936,(R (R (R Z5486 u22 22) u62 62) u126 126),Z936,Z936⟩,⟨Z1886,Z6813,Z1886,Z1886⟩,⟨Z2642,Z7785,Z2642,Z2642⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4586,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z5758 u124 124),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2076,(R Z7128 u28 28),Z2076,Z2076⟩,(R u88 Z2875 88)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z5026 u124 124),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1513,Z5849,Z1513,Z1513⟩,⟨(R u107 Z2272 107),(R Z7448 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3242⟩,⟨⟨(R u109 Z657 109),(R (R Z5305 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1771,(R Z6600 u64 64),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z7629 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3512⟩,⟨⟨Z992,(R (R Z5661 u62 62) u126 126),Z992,Z992⟩,⟨Z1956,Z6852,Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z7807 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3829⟩⟩,⟨⟨⟨Z165,(R (R Z4716 u62 62) u126 126),Z165,Z165⟩,⟨(R u26 Z1313 26),(R Z5776 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7192 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 Z496 78),(R Z5055 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1578,Z5972,Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z7476,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z724,Z5377,Z724,Z724⟩,⟨(R u107 Z1819 107),Z6722,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R Z7729 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩,⟨⟨Z1029,Z5689,Z1029,Z1029⟩,⟨Z1985,(R Z6880 u64 64),Z1985,Z1985⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7842 u64 64),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4247 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1122 88),Z5721,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2029,(R Z6992 u28 28),Z2029,Z2029⟩,Z2816⟩,⟨⟨Z244,(R Z4949 u124 124),Z244,Z244⟩,⟨Z1393,(R (R Z5805 u62 62) u126 126),Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z7261,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5259,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1617,Z6314,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7538 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5412 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1874,Z6790,Z1874,Z1874⟩,⟨(R u113 Z2604 113),(R (R Z7765 u28 28) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4508 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5738,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u8 Z2058 8),(R Z7030 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2843⟩,⟨⟨(R u87 Z342 87),Z5003,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1464 u124 124),(R (R Z5830 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2243 43),Z7408,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 Z609 80),(R (R Z5283 u62 62) u126 126),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6438,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2481 80),(R (R Z7596 u28 28) u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3465⟩,⟨⟨Z960,(R Z5495 u22 22),Z960,Z960⟩,⟨Z1890,Z6834,Z1890,Z1890⟩,⟨Z2648,(R Z7790 u64 64),Z2648,Z2648⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4642 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5763,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2081,Z7141,Z2081,Z2081⟩,Z2880⟩,⟨⟨(R u65 Z440 65),Z5032,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1517,Z5856,Z1517,Z1517⟩,⟨(R u45 Z2299 45),Z7453,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3252⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1775,Z6614,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z7689 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3524⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5667,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1964,Z6858,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z7817 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3854⟩⟩,⟨⟨⟨Z187,(R (R Z4732 u62 62) u126 126),Z187,Z187⟩,⟨(R u26 Z1317 26),(R (R Z5781 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2155,Z7200,Z2155,Z2155⟩,Z2949⟩,⟨⟨Z512,Z5199,Z512,Z512⟩,⟨Z1585,Z6008,Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z7480,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R Z749 u16 16),(R Z5387 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,Z6735,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7737 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨(R u88 Z1033 88),Z5697,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1990,Z6888,Z1990,Z1990⟩,Z2770,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27836 ok27836)
