import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 7084261376612771282968) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301325) (lf 136353267253326) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930637) (lf 792724804620124198) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (node (lf 133052920774802) (lf 864777994168942620) (lf 133052920774802) (lf 133052920774802)) (node (lf 679955) (lf 9150593972437638709312) (lf 679955) (lf 679955)) (node (lf 132507057856721) (lf 127554355527716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944596496403) (lf 112163272884252) (lf 15944596496403) (lf 15944596496403)) (node (lf 1414197357364789274) (lf 1080987063388209180) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 16980353229) (lf 13959323728) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466033208) (lf 12617924658) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 1144021519816441908) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 9372062969021915398174) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 1044912086343680012) (lf 7449927719) (lf 7449927719)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 1342130965958639626) (lf 109961363914776) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644899552838074382) (lf 9150449850652492824628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 11946688562) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995733) (lf 1116985074618007580) (lf 103915996995733) (lf 103915996995733)) (node (lf 974919) (lf 9150666034429723279432) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 882808892198256678) (lf 16577880243) (lf 16577880243))) (node (node (lf 253975) (lf 1008893184392323102) (lf 253975) (lf 253975)) (node (lf 1040447) (lf 9297915704756752678942) (lf 1040447) (lf 1040447)) (node (lf 123709958095056) (lf 6125057697579801018376) (lf 123709958095056) (lf 123709958095056)) (node (lf 17114833147) (lf 1098992666072973368) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 99135754491495030974873608) (lf 9371756729744811786280) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66528037642281) (lf 10738581518) (lf 66528037642281) (lf 66528037642281)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 12685025421) (lf 9371756720948718764056) (lf 12685025421) (lf 12685025421)) (node (lf 53331750412361) (lf 9150512901047276126260) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 1071984265401319528) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124955787) (lf 112163272884259) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228325415) (lf 927840484519739420) (lf 4228325415) (lf 4228325415)) (node (lf 761939) (lf 9150666047623862812768) (lf 761939) (lf 761939)) (node (lf 16443662517) (lf 846774598292095024) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122774184073) (lf 1008913530189774888) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 8855247890182446678046) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 1062924286098341896) (lf 1892515) (lf 1892515)) (node (lf 139104664527037) (lf 1099005865044639848) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12148056197) (lf 1135020366734786638) (lf 12148056197) (lf 12148056197)) (node (lf 1044949476249747592) (lf 9298239969427482083368) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899561) (lf 8781505941087655018510) (lf 136904835899561) (lf 136904835899561)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 7583703081) (lf 9298077831044803428376) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573325) (lf 8855337980866691924032) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 801730897383931940) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219401) (lf 1116999920173121560) (lf 5436219401) (lf 5436219401)) (node (lf 3825541145) (lf 1008916274136809500) (lf 3825541145) (lf 3825541145)) (node (lf 2056395) (lf 122608298491966) (lf 2056395) (lf 2056395)) (node (lf 991351) (lf 8781587024572645507120) (lf 991351) (lf 991351))) (node (node (lf 1279038238836817932) (lf 16913031292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 8855355976573503766558) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 81373255860236) (lf 7852564517) (lf 7852564517)) (node (lf 140204578824383) (lf 127557308317776) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 26940786663433) (lf 711652306021744664) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 136352327729216) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 801722101290909716) (lf 7449960491) (lf 7449960491)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 8855148807692109463576) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 138553498501216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590604) (lf 11141382182) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 900812294652502150) (lf 3359091) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 64325255864371) (lf 1008893184392282140) (lf 64325255864371) (lf 64325255864371)) (node (lf 16376365252) (lf 9372026958916594040896) (lf 16376365252) (lf 16376365252)) (node (lf 1085498367919587536) (lf 792724797640802342) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99516071190675) (lf 136352529055772) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472885) (lf 1117024657037197340) (lf 139101174472885) (lf 139101174472885)) (node (lf 778271) (lf 630578718380752904) (lf 778271) (lf 778271)) (node (lf 136905775554793) (lf 104466221613112) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140627843104918) (lf 927847087293972544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503777927) (lf 109962437656616) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 104463000387596) (lf 15638257831) (lf 15638257831)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 12685025451) (lf 131951596797976) (lf 12685025451) (lf 12685025451)) (node (lf 131405532717199) (lf 8265042163909842763828) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676941) (lf 104466222415934) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 12885426204) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827015) (lf 8265069198701746569292) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 107763280150566) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671546515) (lf 1080953531370700830) (lf 10671546515) (lf 10671546515)) (node (lf 12886466718) (lf 112160789856286) (lf 12886466718) (lf 12886466718)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645)) (node (lf 17114816747) (lf 15838576696) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 8855301938875533361192) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 91268994875406) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 15906349221) (lf 8855301930079440338968) (lf 15906349221) (lf 15906349221)) (node (lf 6510223439) (lf 9150593965840568942644) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 15973220462) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113259295359110) (lf 878288798956634136) (lf 113259295359110) (lf 113259295359110)) (node (lf 11437260579666500304918) (lf 1135006070465789980) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 680011) (lf 9372081019704308629600) (lf 680011) (lf 680011)) (node (lf 16712114405) (lf 1044931877552980016) (lf 16712114405) (lf 16712114405))) (node (node (lf 87971199107220) (lf 13087703092) (lf 87971199107220) (lf 87971199107220)) (node (lf 106115691323553) (lf 7379562407478526738462) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990851) (lf 104462731952136) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 15973449838) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368103) (lf 1117015865977405536) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 112162266251316) (lf 5167996939) (lf 5167996939)) (node (lf 132506789159081) (lf 129751902421006) (lf 132506789159081) (lf 132506789159081)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 8855446045267516456984) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353743) (lf 7600977398250670227520) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 103365099323428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1225023082331209736) (lf 107212987154460) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 35737953542169) (lf 1144024264971190300) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 14966620196) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 127555160834096) (lf 1040503) (lf 1040503))) (node (node (lf 1279072873654419468) (lf 878307492533633076) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940559313576148996) (lf 8855364983772758523934) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 10738565132) (lf 15638241477) (lf 15638241477)) (node (lf 1148555359906676926) (lf 134154378182736) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57727112241161) (lf 864774695634042904) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 123158724870216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1098959680723943444) (lf 16846266603) (lf 16846266603)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854107422429315212) (lf 139654083887216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177963) (lf 103365905481776) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 1144001175226662940) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184144532) (lf 7600977402648716738632) (lf 134155184144532) (lf 134155184144532)) (node (lf 1085498367650955440) (lf 96768163708966) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12147957909) (lf 10940039198) (lf 12147957909) (lf 12147957909)) (node (lf 1564735) (lf 1144050653250650140) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 720654014831771656) (lf 1826975) (lf 1826975)) (node (lf 16712122600) (lf 130854501072952) (lf 16712122600) (lf 16712122600))) (node (node (lf 123705863954585) (lf 1080971125838446656) (lf 123705863954585) (lf 123705863954585)) (node (lf 40136939708425) (lf 136350717116456) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 8707908114877520871436) (lf 16577781927) (lf 16577781927)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 11476967565) (lf 7084360455804573614104) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092566125297806) (lf 9371846808334429126708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856929871) (lf 12751994942) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5167620109) (lf 3539325) (lf 5167620109) (lf 5167620109)) (node (lf 846776247694688404) (lf 15033171996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023575) (lf 8855446073854818779212) (lf 2023575) (lf 2023575)) (node (lf 68727329300533) (lf 96768432144426) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 31337759301641) (lf 1135014319085289502) (lf 31337759301641) (lf 31337759301641)) (node (lf 139650863194270) (lf 136350046027806) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892581) (lf 792708304966385672) (lf 1892581) (lf 1892581)) (node (lf 1711436586065756268) (lf 1044942878306795588) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1351717) (lf 927853686511222860) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 8855355982071061905448) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 7674638246268285353998) (lf 132506789404841) (lf 132506789404841)) (lf 3522845))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965000868) (lf 7527172385566955733016) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62128917192781) (lf 9298239976024551850036) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 846768000416923684) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288457229) (lf 878300893584719896) (lf 3288457229) (lf 3288457229)) (node (lf 11437512784544570589206) (lf 927847081589604380) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1007643) (lf 630578720192692232) (lf 1007643) (lf 1007643)) (node (lf 139104664461493) (lf 936852088397889584) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 106115624304800) (lf 9150449838557864919070) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 130854635290686) (lf 2089087) (lf 2089087))) (node (node (lf 1035920284480454790) (lf 1117024662070427760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 136351522422836) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 10738630676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326247))) (node (node (node (lf 2751668233) (lf 3244397) (lf 2751668233) (lf 2751668233)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 9298077853035035983936) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 1098968476816965668) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 1335324) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 1117004865827602460) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369933) (lf 14966734898) (lf 8389369933) (lf 8389369933)) (node (lf 17114783987) (lf 134152230699056) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399822) (lf 1008905279020490804) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490495621) (lf 8855446048566051340318) (lf 13490495621) (lf 13490495621)) (node (lf 15906676901) (lf 792710503989641228) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 134155988795496) (lf 3187075) (lf 3187075))) (node (node (lf 31338833158153) (lf 1008889885857382424) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 139651399532616) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 104463537258516) (lf 16040943819) (lf 16040943819)) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 8855193843688383250456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 7379562419573154644020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1071953479075741744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 11363446580124630417428) (lf 900812289282998300) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 974937) (lf 8855365006862502707272) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 936839987327336486) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910035) (lf 878307491057238046) (lf 1677910035) (lf 1677910035)) (node (lf 4362592287) (lf 7084306415907579953182) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 792721504474628104) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8389615731) (lf 12751192120) (lf 8389615731) (lf 8389615731))) (node (node (lf 123156108132504) (lf 1135014321366990912) (lf 123156108132504) (lf 123156108132504)) (node (lf 48933166948361) (lf 7379508369780556333096) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 134149814779916) (lf 66528037642343) (lf 66528037642343)) (lf 3326229))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 15906201741) (lf 8264952076524132401176) (lf 15906201741) (lf 15906201741)) (node (lf 44535523156041) (lf 9150503893848021368884) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361578709332567834702) (lf 1062963872007028816) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 112159649513604) (lf 3441023) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857884217955877012) (lf 17046683676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288921) (lf 9372062994310682837068) (lf 6510288921) (lf 6510288921)) (node (lf 16712114419) (lf 104465013653546) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573028832560988180) (lf 864783498371137576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 7379508364282998194206) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 103363220275208) (lf 1876131) (lf 1876131)) (node (lf 1711436585663037532) (lf 1071971073140834384) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88255274414891845003001860) (lf 1135019267223158860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 8855446054063609479208) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 9529917454) (lf 136905372803301) (lf 136905372803301)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877964951692) (lf 9298059816646293913624) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6510223433) (lf 9372080995515052818484) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 792723698129174564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219407) (lf 918841536568459288) (lf 5436219407) (lf 5436219407)) (node (lf 8120639541) (lf 1135012667535654940) (lf 8120639541) (lf 8120639541)) (node (lf 1810587) (lf 936825693877698572) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 104465416306736) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 16107462768) (lf 221195) (lf 221195)) (node (lf 565315) (lf 8855337962174994251806) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 639588116658765836) (lf 7047258149) (lf 7047258149)) (node (lf 14093884494345342271550) (lf 130855037943876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833174565) (lf 1144046259834699888) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 9002749779680795328532) (lf 1925227) (lf 1925227)) (lf 3309867))) (node (node (node (lf 79791760605869319544422404) (lf 3244399) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 98968060313746) (lf 9372080980121890029592) (lf 98968060313746) (lf 98968060313746)) (node (lf 1080987069898670284) (lf 9150512907644345892928) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107185) (lf 1098981674178215972) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 107214463729692) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 1080977167783411740) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305037) (lf 1540179) (lf 15101305037) (lf 15101305037)) (node (lf 66528440295481) (lf 855787295239290930) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88521357615247) (lf 1116991674574110772) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 9150666011339979096094) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 801717703244398604) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326211)) (node (node (lf 57728186064937) (lf 1143997876691763224) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510062301381) (lf 136353133035596) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 792723705108496420) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 7379409281792660979736) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 138552290541646) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630988) (lf 91270202982438) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 756688309476966532) (lf 3457393) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1482805) (lf 900806791724777500) (lf 1482805) (lf 1482805)) (node (lf 16443482309) (lf 9371954901322555981888) (lf 16443482309) (lf 16443482309)) (node (lf 132507057856689) (lf 130852890460196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15944596496389) (lf 123158389325852) (lf 15944596496389) (lf 15944596496389)) (node (lf 1414197357364723738) (lf 1117015860944044060) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 794719) (lf 5239505895649074839560) (lf 794719) (lf 794719)) (node (lf 113643491687329514818043960) (lf 104465550524466) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 105014032031887) (lf 900825489529700416) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512007) (lf 9372080983420424912926) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 9395699724) (lf 16040927463) (lf 16040927463)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 15771984011) (lf 112160387203096) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967755) (lf 9298023803242437673012) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177933) (lf 12617777208) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460787) (lf 1134999473395925020) (lf 134702859460787) (lf 134702859460787)) (node (lf 581655) (lf 9298276015816687157320) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1044938478783889446) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 1008895937332641822) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 98966650126366) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714698912) (lf 6493992579054663139336) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16980599027) (lf 13959299128) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 99135754527523827993837576) (lf 7379562412976084877352) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 846766899428884494) (lf 62129453998121) (lf 62129453998121)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 15906349233) (lf 7379562404179991855128) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434569) (lf 9298086853637220974644) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 15570567272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124955783) (lf 136352529055779) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825524759) (lf 1008905279020367900) (lf 3825524759) (lf 3825524759)) (node (lf 761931) (lf 9298240000213807661152) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 97868346441776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88520954929289) (lf 1080956277062393896) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926222979120) (lf 9150395795362336374814) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 9127264264) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 15570796648) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15369412773) (lf 1080987068958376032) (lf 15369412773) (lf 15369412773)) (node (lf 1044949476249731208) (lf 9298275998224501112872) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108474212521) (lf 104463134605326) (lf 128108474212521) (lf 128108474212521)) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 9371864807339775852568) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595533) (lf 9150485886046581620800) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 846774597486788644) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1225023080049508360) (lf 1135014318682636312) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8120639529) (lf 1080973869248479260) (lf 8120639529) (lf 8120639529)) (node (lf 1663131) (lf 1310803) (lf 1663131) (lf 1663131)) (node (lf 8523800691) (lf 114361021104176) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478164980977407000588) (lf 17046986878) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 9150503881753393463326) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 792721504743063564) (lf 6778560549) (lf 6778560549)) (node (lf 140204310388927) (lf 8781713142954398154832) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57727649128487) (lf 756688302966538264) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 138551351017536) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255266859) (lf 9002812830075578630164) (lf 8255266859) (lf 8255266859)) (lf 3326257)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 9150296712871999160344) (lf 97318121808009) (lf 97318121808009)) (node (lf 8117504253868195217548) (lf 139653010145376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788193594314358860) (lf 103365502828586) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 900812294652502148) (lf 3178869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 29140480991253) (lf 1080950779503951900) (lf 29140480991253) (lf 29140480991253)) (node (lf 14765555860) (lf 9298276011418640646208) (lf 14765555860) (lf 14765555860)) (node (lf 1085498367919587504) (lf 846773498109362214) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268876947) (lf 138551552344092) (lf 10268876947) (lf 10268876947)) (node (lf 16980123837) (lf 1135039055815114780) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 846753704886501384) (lf 1843423) (lf 1843423)) (node (lf 136905708437736) (lf 114361826410552) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8191210140627843072142) (lf 1008913531800387648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 112161460944936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 107761535320076) (lf 16577847527) (lf 16577847527)) (lf 3440913))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 11879669901) (lf 136349643374616) (lf 11879669901) (lf 11879669901)) (node (lf 131405532684431) (lf 8855337974269622157364) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 134153036365940) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 13422362652) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023647) (lf 8855365009061525962828) (lf 2023647) (lf 2023647)) (node (lf 66528306159669) (lf 114360350015526) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 17047224511) (lf 113260301500446) (lf 17047224511) (lf 17047224511)) (node (lf 876647) (lf 6494001586253917896712) (lf 876647) (lf 876647)) (node (lf 1144052860663513322) (lf 15972810808) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1368227) (lf 1135017068199903304) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 9150449844055423057960) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 93468018163726) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 15906152589) (lf 9150449835259330035736) (lf 15906152589) (lf 15906152589)) (node (lf 7583965263) (lf 9298167918430513791028) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 16375873652) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113260302033034) (lf 10939990040) (lf 113260302033034) (lf 113260302033034)) (node (lf 11437512784544570687526) (lf 1144013269854748700) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 679963) (lf 9298276037806919712880) (lf 679963) (lf 679963)) (node (lf 136905641205941) (lf 1062946276330897456) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84122707067016) (lf 12886237248) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557105825) (lf 7527136360068471586846) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990819) (lf 114358336749576) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 16376103028) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10847144904496058220550) (lf 1135030262339436640) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 113261777895476) (lf 5302214667) (lf 5302214667)) (node (lf 136904835670185) (lf 130851414065166) (lf 136904835670185) (lf 136904835670185)) (lf 3162407))) (node (node (node (lf 1677795335) (lf 3342697) (lf 1677795335) (lf 1677795335)) (node (lf 16174817457) (lf 9150593950447406153752) (lf 16174817457) (lf 16174817457)) (node (lf 123709085556937) (lf 8265060184905422045248) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 855774093315080228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 92369915805724) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 927853678659469340) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321741) (lf 14966669354) (lf 6510321741) (lf 6510321741)) (node (lf 16712130803) (lf 8781713125362212110384) (lf 16712130803) (lf 16712130803))) (node (node (lf 1302559) (lf 900827139937992756) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 9150512888952648220702) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 90169349013516) (lf 15638241445) (lf 15638241445)) (node (lf 1148553160883421374) (lf 8781713156148537688168) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 31339370061861) (lf 900803493189877784) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827885064449117683724) (lf 131954818023496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 9932570644) (lf 15906726091) (lf 15906726091)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 792726454291169416) (lf 6641584554839210524696) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898083468) (lf 138555109113976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 855780696961564720) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885804043) (lf 3375481) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 11274616860) (lf 64325255864357) (lf 64325255864357)) (node (lf 729171) (lf 8855355999663247949896) (lf 729171) (lf 729171)) (node (lf 1085497268139327664) (lf 846774597621006374) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12147925125) (lf 13087522846) (lf 12147925125) (lf 12147925125)) (node (lf 532543) (lf 1144052852273938460) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 6493893499862860808200) (lf 1843297) (lf 1843297)) (node (lf 16712106216) (lf 134153036005432) (lf 16712106216) (lf 16712106216))) (node (node (lf 123708011454623) (lf 1116998271643877440) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 138549740404776) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 127552744914956) (lf 15503777959) (lf 15503777959)) (lf 3358995))) (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (node (lf 15906201765) (lf 7379508360984463310872) (lf 15906201765) (lf 15906201765)) (node (lf 8781650092566125265038) (lf 7600977391653600460852) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 936856485370658884) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574692) (lf 16107044892) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135254830006422) (lf 9298167931624653324364) (lf 135254830006422) (lf 135254830006422)) (node (lf 13724918087124272316468) (lf 97867943788586) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759285257) (lf 1144021518340046878) (lf 31337759285257) (lf 31337759285257)) (node (lf 17047216286) (lf 138549069316126) (lf 17047216286) (lf 17047216286)) (node (lf 1925349) (lf 846773496096096264) (lf 1925349) (lf 1925349)) (node (lf 1711436586065756252) (lf 13154877508) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10773132748219717271556) (lf 1008918479804039244) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035269) (lf 9150503887250951602216) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 96766553096206) (lf 136904835915977) (lf 136904835915977)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 1062946280492531852) (lf 8265042148516679974936) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6510223437) (lf 9372026952319524274228) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788374734) (lf 7674593222366639472676) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5435940877) (lf 864780748853870616) (lf 5435940877) (lf 5435940877)) (node (lf 4362543157) (lf 1008911876090232860) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 74772361183240) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549813) (lf 1044938479454978096) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080612379) (lf 13826023502) (lf 2080612379) (lf 2080612379)) (node (lf 106115624206496) (lf 9298023791147809767454) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 134149546344456) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529118) (lf 114362363281476) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 126455045701766) (lf 1135039058432458864) (lf 126455045701766) (lf 126455045701766)) (node (lf 13758980235) (lf 138550545711156) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 6567779561946705330196) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162411))) (node (node (node (lf 4899151881) (lf 3309933) (lf 4899151881) (lf 4899151881)) (node (lf 434227) (lf 9372026936926361485336) (lf 434227) (lf 434227)) (node (lf 8855446076609906966728) (lf 9371864829330008408128) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312604388730732592) (lf 11006312484) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 548892) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 1135019264605519900) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241755165) (lf 679992) (lf 6241755165) (lf 6241755165)) (node (lf 17114783975) (lf 103366038847538) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777367054) (lf 1008913530995081268) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15369609413) (lf 9150593953745941037086) (lf 15369609413) (lf 15369609413)) (node (lf 16443547845) (lf 846773496364531724) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 130857722298476) (lf 3227907) (lf 3227907))) (node (node (lf 57728185999397) (lf 1080947480969052184) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 113263388508236) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 130851816718356) (lf 16040943787) (lf 16040943787)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957384) (lf 9150341748868272947224) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100948774286038799349235726) (lf 7527136372163099492404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 11812470832) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741530148) (lf 918826688060915740) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 729111) (lf 9150512912042392404040) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 1044926379994841126) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579607) (lf 900809546275553310) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 8264898036627138740254) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 103364831543304) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1024123) (lf 13153894456) (lf 1024123) (lf 1024123))) (node (node (lf 1008911880453079192) (lf 1144019869408149568) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 8264952085320225423400) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 792721504877281294) (lf 66528037642341) (lf 66528037642341)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 12685025445) (lf 8855247886883911794712) (lf 12685025445) (lf 12685025445)) (node (lf 53331750412365) (lf 9298077846437966217268) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541573222) (lf 1071971071261786192) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 864790088797028380) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901705) (lf 9372081008709192351820) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 114360618450986) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330573028832560988168) (lf 878307491728326696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 7527082316872943042590) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 855758700152291336) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 13960183888) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773348927598900822020) (lf 1135019269370642508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249747652) (lf 9150593959243499175976) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789388489) (lf 936852086116188174) (lf 132506789388489) (lf 132506789388489)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 9371846792941266337816) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 7527172407557188288576) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 7674638258362913259556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3288440841) (lf 1008895936929988632) (lf 3288440841) (lf 3288440841)) (node (lf 4362543145) (lf 1144019866924613660) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 1062926485121818636) (lf 1827019) (lf 1827019)) (node (lf 8121147507) (lf 107763951239216) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671579283) (lf 16107724912) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 9150485867354883948574) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 846754804666581004) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 22542605918217) (lf 1135043458626453624) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 113262583201856) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 90169885884436) (lf 7449976939) (lf 7449976939)) (lf 3326251))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 133052988022946) (lf 756691601501437980) (lf 133052988022946) (lf 133052988022946)) (node (lf 1080987069898670280) (lf 9298086860234290741312) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 12617809956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 105564055535644) (lf 12013756563) (lf 12013756563)) (node (lf 4228276267) (lf 1117005965339246620) (lf 4228276267) (lf 4228276267)) (node (lf 16980386013) (lf 1540191) (lf 16980386013) (lf 16980386013)) (node (lf 66528306077753) (lf 936852088532107314) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014166282395) (lf 1116999922052169780) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302198343) (lf 9298239963929923944478) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 97865930522636) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 57727649128457) (lf 6198817661073102192664) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 138552156323916) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 103365100175396) (lf 1941613) (lf 1941613)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 7526983234382605828120) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793800333) (lf 131956428636256) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788193594314408036) (lf 103365234393126) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900803497552822404) (lf 3482023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579237) (lf 918821190502694940) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482261) (lf 9150666030031676768320) (lf 16443482261) (lf 16443482261)) (node (lf 132507057660081) (lf 134151425392676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004497941) (lf 131952334995484) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414197356559417370) (lf 1135030259721961500) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 778319) (lf 720652915320127496) (lf 778319) (lf 778319)) (node (lf 13872496543862660726840) (lf 114361155321906) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014031999119) (lf 918839888039215168) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503843527) (lf 98967321215016) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 936852085981970444) (lf 16577798375) (lf 16577798375)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128654337392778) (lf 113259898847256) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405666967695) (lf 9371810779537410097204) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 104464342564920) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573477) (lf 1144006672784883740) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 9372062992111659581512) (lf 974871) (lf 974871)) (node (lf 1126035163149394098) (lf 12617826342) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10671562903) (lf 1008893184392585246) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095008) (lf 738665109437841416) (lf 123709958095008) (lf 123709958095008)) (node (lf 16980599019) (lf 15570108472) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 1008916280780783688) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 7527136365566029725736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 90169483231246) (lf 66527500509225) (lf 66527500509225)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 15906250893) (lf 7527136356769936703512) (lf 15906250893) (lf 15906250893)) (node (lf 5436465225) (lf 9371873829932193398836) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 1071986464424575084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86871016292486) (lf 89620398440472) (lf 86871016292486) (lf 86871016292486)) (node (lf 7986421799) (lf 1080962874132037660) (lf 7986421799) (lf 7986421799)) (node (lf 1007709) (lf 9298276029010826690656) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 103365904629808) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 1135014319756378152) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691421873) (lf 9297969747952281223198) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 936852085713534984) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 1071986466303623276) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15369281669) (lf 1117015860944044067) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 105565196386356) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 114358739402766) (lf 136905372803273) (lf 136905372803273)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667154984) (lf 9150512885654113337368) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085573321) (lf 9298059838636526469184) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 9002812838871671652388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023082331226124) (lf 1144021517937393688) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 8120639513) (lf 1117002666804314140) (lf 8120639513) (lf 8120639513)) (node (lf 2056347) (lf 1310815) (lf 2056347) (lf 2056347)) (node (lf 974963) (lf 8707908134668730171440) (lf 974963) (lf 974963))) (node (node (lf 1279072873654468628) (lf 17047249022) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1613893) (lf 9298077834343338311710) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 103364831576076) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443678942) (lf 129756331606096) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31338833174537) (lf 10200776728) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 139650862661696) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 97866467393556) (lf 7181262891) (lf 7181262891)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 9297870665461944008728) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707800064226900869260) (lf 136355548954736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 855777398426681386) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 1116979577059786780) (lf 64324987412517) (lf 64324987412517)) (node (lf 16376365204) (lf 9372062987713613070400) (lf 16376365204) (lf 16376365204)) (node (lf 8892402629997261095088) (lf 7674638259462424887334) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 99516071190661) (lf 139648916504604) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091061) (lf 1144046255204073500) (lf 16980091061) (lf 16980091061)) (node (lf 1827023) (lf 8707493781512778776584) (lf 1827023) (lf 1827023)) (node (lf 16712122612) (lf 127555966140472) (lf 16712122612) (lf 16712122612))) (node (node (lf 8191210140077751713934) (lf 1080969471201902627) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 123156577386536) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8707800028486463782924) (lf 16040911047) (lf 16040911047)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3539277) (lf 4630585349) (lf 4630585349)) (node (lf 15906250923) (lf 138548666662936) (lf 15906250923) (lf 15906250923)) (node (lf 8781650092566125297862) (lf 9150485879449511854132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 1540256) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1946263563) (lf 3473789) (lf 1946263563) (lf 1946263563)) (node (lf 134702859460757) (lf 13690830876) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826967) (lf 9298086866831360507980) (lf 1826967) (lf 1826967)) (node (lf 68727597867109) (lf 127554489745446) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 711652314142883974) (lf 1116999920575774750) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139650863194270) (lf 123155906297886) (lf 139650863194270) (lf 139650863194270)) (node (lf 942183) (lf 747672308692598792) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 16375513144) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 9371810772940340330536) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 792711603501269006) (lf 136905372803303) (lf 136905372803303)) (lf 3473693))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 15906349197) (lf 9298023787849274884120) (lf 15906349197) (lf 15906349197)) (node (lf 53331750395977) (lf 9371954894725486215220) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 6494001601647080685604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113260302033030) (lf 13087473688) (lf 113260302033030) (lf 113260302033030)) (node (lf 11437512784544570687510) (lf 900825483422728220) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007691) (lf 9372063014101892137072) (lf 1007691) (lf 1007691)) (node (lf 16712114357) (lf 1071953475719856176) (lf 16712114357) (lf 16712114357))) (node (node (lf 87971199107208) (lf 13087801408) (lf 87971199107208) (lf 87971199107208)) (node (lf 869299194305052832) (lf 7600923336363444011038) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1597603) (lf 127552476479496) (lf 1597603) (lf 1597603)) (node (lf 9335178535360133824700) (lf 114361960628286) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 92370185240710) (lf 1135030264486920288) (lf 92370185240710) (lf 92370185240710)) (node (lf 99740291179273090748661770) (lf 123157382692916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 134149948997646) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211559))) (node (node (node (lf 4899020807) (lf 3178861) (lf 4899020807) (lf 4899020807)) (node (lf 132504104607913) (lf 9298167903037351002136) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178579145) (lf 8855355995265201438784) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 936838887815708708) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 107213658325020) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 1008918473160097820) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389402717) (lf 14966718512) (lf 8389402717) (lf 8389402717)) (node (lf 17114800375) (lf 129754184122416) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960965571011592206) (lf 918841538447507508) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758963909) (lf 9298086841542593069086) (lf 13758963909) (lf 13758963909)) (node (lf 16443613413) (lf 91268860657676) (lf 16443613413) (lf 16443613413)) (node (lf 9408965512754617893054) (lf 129757942218856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786647049) (lf 918817891967795224) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 136352864600136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1098981673104474132) (lf 15906726059) (lf 15906726059)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 7084306412609045069848) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 139654620758136) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 1044931881311469616) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 810740295393411100) (lf 64325255864341) (lf 64325255864341)) (node (lf 778329) (lf 9298077857433082495048) (lf 778329) (lf 778329)) (node (lf 7852679219) (lf 103365233541158) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 810737553727979550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592287) (lf 92369580261406) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 846754804398145544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 1540152) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454617) (lf 1116999922857476160) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 139649252048936) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 129751768203276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227925))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 12684976269) (lf 7527082313574408159256) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 8265060178308352278580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 1071964474192019524) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319574676) (lf 16643981340) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288969) (lf 9371954907919625748556) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798452) (lf 11408965674) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10330428896601853558792) (lf 11275624488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 139648580960286) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8560081958509419560968) (lf 1990885) (lf 1990885)) (node (lf 1711436586065690716) (lf 1044949475376562256) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10773348927599102173218) (lf 1080976073842098252) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455598217) (lf 9298077839840896450600) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915945) (lf 936826793187803150) (lf 136904835915945) (lf 136904835915945)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965000844) (lf 8855337958876459368472) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 7583965261) (lf 9298276004821570879540) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788341966) (lf 8560036937906308562980) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3288457225) (lf 878307490654584856) (lf 3288457225) (lf 3288457225)) (node (lf 3825639465) (lf 1080969471201902620) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 87970326142988) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 1071960077219250224) (lf 16443547829) (lf 16443547829))) (node (node (lf 237595) (lf 15033720928) (lf 237595) (lf 237595)) (node (lf 106115489988768) (lf 9371810767442782191646) (lf 106115489988768) (lf 106115489988768)) (node (lf 7852597349) (lf 720654015100207116) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 127556503011396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1384489) (lf 1135039060579942512) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 139650057355316) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 738671706507608084) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195179))) (node (node (node (lf 4899282953) (lf 3342701) (lf 4899282953) (lf 4899282953)) (node (lf 7717953587) (lf 9298275989428408090648) (lf 7717953587) (lf 7717953587)) (node (lf 1008921229322191048) (lf 8265069192104676802624) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107241) (lf 1044938478649671716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 1597468) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 1144026463994478620) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369885) (lf 1826872) (lf 8389369885) (lf 8389369885)) (node (lf 1144050661371822310) (lf 1098976173398360114) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 86441664369572064459407374) (lf 1080962877555081268) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13758931077) (lf 9298167906335885885470) (lf 13758931077) (lf 13758931077)) (node (lf 16443547813) (lf 7674638245168773726220) (lf 16443547813) (lf 16443547813)) (node (lf 3252619) (lf 134156257230956) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 1116976278524887064) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 123158993305676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 134150351650836) (lf 16846250155) (lf 16846250155)) (lf 3391803)))) (node (node (node (node (lf 1335435) (lf 3490121) (lf 1335435) (lf 1335435)) (node (lf 1044931881915941000) (lf 98966247473176) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929465358) (lf 7600923348458071916596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 97867272749106) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741530132) (lf 1008898681950502940) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 680007) (lf 9371873840927309676616) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 11140530214) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 900827138461597726) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 8855193846986918133790) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 1071944681372106760) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8523833459) (lf 1062963868517138488) (lf 8523833459) (lf 8523833459))) (node (node (lf 123158188531870) (lf 1144021520621748288) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485877828) (lf 9150395800859894513704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 103364831592462) (lf 66527500738633) (lf 66527500738633)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 11879620749) (lf 9150395792063801491480) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434573) (lf 9371864822732938641460) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503521126143666995278) (lf 13959954512) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 4228325427) (lf 900818886352863260) (lf 4228325427) (lf 4228325427)) (node (lf 5973286937) (lf 9298239990318203011150) (lf 5973286937) (lf 5973286937)) (node (lf 16980549875) (lf 127554758180906) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560971784) (lf 918841537642201128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 7600869293167915466782) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 882780298319167496) (lf 1990887) (lf 1990887)) (node (lf 139105067245757) (lf 1062977068025610344) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12148088997) (lf 1144026468625399884) (lf 12148088997) (lf 12148088997)) (node (lf 936859236700815496) (lf 9298167911833444024360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789388457) (lf 1044938477173276686) (lf 132506789388457) (lf 132506789388457)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3228003) (lf 10134610055) (lf 10134610055)) (node (lf 4362477609) (lf 8265060162915189489688) (lf 4362477609) (lf 4362477609)) (node (lf 7584096337) (lf 7600959383852160712768) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 8560081973902582349860) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5435924489) (lf 1008913529116033048) (lf 5435924489) (lf 5435924489)) (node (lf 4362543129) (lf 918844280247222300) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 9395920908) (lf 2056415) (lf 2056415)) (node (lf 8523817079) (lf 8560226095687728234544) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579275) (lf 16644595832) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 9298059819944828796958) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 7674485122781442850828) (lf 7315693637) (lf 7315693637)) (node (lf 140204578889967) (lf 8781695128555888640080) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727112241189) (lf 1144050657881211000) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 123158187999296) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 93468420816916) (lf 8255283307) (lf 8255283307)) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 3342703) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089970077883973778) (lf 10603446300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1080987069898653896) (lf 9371873836529263165504) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 104464611000356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 801725406134829203) (lf 107215269134364) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1414164371210584090) (lf 1135020364117164060) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1810637) (lf 1827004) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164312) (lf 1044938479589195826) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357582479) (lf 1135006073083625524) (lf 88521357582479) (lf 88521357582479)) (node (lf 4899528711) (lf 9372026940224896368670) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 103363488710668) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 57728185999369) (lf 86871619387416) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 139651667968076) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 855774099891798052) (lf 68727060930667) (lf 68727060930667)) (lf 3375425))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 8264852997332330070040) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 136354475212896) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 855775199403425830) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 900812293645844612) (lf 3506545) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638579221) (lf 927828389891653660) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443285653) (lf 9298239982621621616704) (lf 16443285653) (lf 16443285653)) (node (lf 132506789224625) (lf 846770199574429734) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182836929063844724740) (lf 131954482479132) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953559221) (lf 1144037459110920220) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 6493884492663606050824) (lf 1040479) (lf 1040479)) (node (lf 13872496542763149099064) (lf 134152364916786) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191075032088930599054) (lf 918841539252813888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 105564391079976) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 12617613324) (lf 15638257863) (lf 15638257863)) (lf 3293453))) (node (node (node (lf 872488965) (lf 3440973) (lf 872488965) (lf 872488965)) (node (lf 11879669925) (lf 123155503644696) (lf 11879669925) (lf 11879669925)) (node (lf 131405532717255) (lf 7527172400960118521908) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 1310776) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 12080021532) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 9372081006510169096264) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 104464745218086) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 1008913529518686238) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 109961766567966) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 8560027915313891016712) (lf 843877) (lf 843877)) (node (lf 17114816755) (lf 1071986461069115448) (lf 17114816755) (lf 17114816755))) (node (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 8265006128515753967656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820872) (lf 846767998940528654) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 12684927117) (lf 7600923333064909127704) (lf 12684927117) (lf 12684927117)) (node (lf 62128917192783) (lf 8855446060660679245876) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 15839002732) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 107212584484888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228276263) (lf 1116991671687872540) (lf 4228276263) (lf 4228276263)) (node (lf 761883) (lf 9372063005305799114848) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 936845484885475376) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 720660063086346376) (lf 12080930868) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691421857) (lf 9371756724247253647390) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925283) (lf 12617580552) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 15839232108) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412526037914533249156) (lf 1117015860944044099) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 109963242962996) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 127552879132686) (lf 136905372803241) (lf 136905372803241)) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460905) (lf 9371873814539030609944) (lf 12953460905) (lf 12953460905)) (node (lf 132505178595529) (lf 9371846814931498893376) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 97867541135396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1225023082331226120) (lf 89620801110044) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35737953542185) (lf 1135017065582231580) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126021967398912154) (lf 1826976) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 8523800679) (lf 8781695110963702595632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279072873654468620) (lf 864790095440904244) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 9371864810638310735902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 936836692819181580) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443547838) (lf 130855843250256) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57728185999399) (lf 810731499300290584) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 112163608428616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 103364025581588) (lf 16040960235) (lf 16040960235)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 9371657641756916432920) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 138554572243056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 11409817642) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 1134993975837704220) (lf 64324987412501) (lf 64324987412501)) (node (lf 16376168596) (lf 9372081002112122585152) (lf 16376168596) (lf 16376168596)) (node (lf 1085498367919390896) (lf 8560081975002093977638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268876933) (lf 139651063988252) (lf 10268876933) (lf 10268876933)) (node (lf 138551351550132) (lf 1135043453861691420) (lf 138551351550132) (lf 138551351550132)) (node (lf 2089183) (lf 76974940848136) (lf 2089183) (lf 2089183)) (node (lf 136905708437736) (lf 129754989428792) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 106113677910169) (lf 1080969471201927232) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259987013) (lf 131952670539816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 114358605185036) (lf 16040911015) (lf 16040911015)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 12684976293) (lf 139648178307096) (lf 12684976293) (lf 12684976293)) (node (lf 8191291231262545068174) (lf 9298059832039456702516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 1071961175657136190) (lf 1957999) (lf 1957999))) (node (node (lf 1946263557) (lf 3506557) (lf 1946263557) (lf 1946263557)) (node (lf 134702322458773) (lf 13825064988) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 9371873843126332932172) (lf 2023623) (lf 2023623)) (node (lf 68727597867061) (lf 129753513033766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 1134996726899245086) (lf 1253401) (lf 1253401)) (node (lf 139650863194270) (lf 131951999451166) (lf 139650863194270) (lf 139650863194270)) (node (lf 106994141370981130044981282) (lf 8560036922513145774088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 12752224318) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 7527172394363048755240) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 846773496498749454) (lf 132506789404873) (lf 132506789404873)) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 846773498378748044) (lf 9371810764144247308312) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5436448841) (lf 9150666023434607001652) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374758) (lf 747687701855387684) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1006739465) (lf 810737553325326360) (lf 1006739465) (lf 1006739465)) (node (lf 11437512781245633052694) (lf 918839882200645660) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 614427) (lf 9372081028500401651824) (lf 614427) (lf 614427)) (node (lf 16980549861) (lf 11811618864) (lf 16980549861) (lf 16980549861))) (node (node (lf 87971199090824) (lf 13423370312) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115624304816) (lf 8855301933377975222302) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 129751499767816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 127556100358206) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 126455112851618) (lf 1144037463741677664) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893214411) (lf 131953475846196) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 103364831641620) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227943))) (node (node (node (lf 1677795333) (lf 3195245) (lf 1677795333) (lf 1677795333)) (node (lf 131954281685160) (lf 9371954879332323426328) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353741) (lf 9150503900445091135552) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 1044925280483213348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82814444134824463330082835) (lf 286748) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279119913) (lf 1080976068271767580) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321693) (lf 103366039068722) (lf 6510321693) (lf 6510321693)) (node (lf 16712130791) (lf 130853695766576) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399830) (lf 1008905283517022260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15369576645) (lf 9371873817837565493278) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 93467883945996) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 130857453863016) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128485) (lf 927825091356753944) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114897932) (lf 138551887888456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 12617678868) (lf 16846282987) (lf 16846282987)) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 8560081976655523119240) (lf 8264898033328603856920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806735) (lf 139654889193596) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 1062946279820984368) (lf 15906726093) (lf 15906726093))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 864783491727163420) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 9371864833728054919240) (lf 729159) (lf 729159)) (node (lf 111830139851395719213236274) (lf 855775192826708006) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 6641584558137745408030) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 78074452492296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523849851) (lf 1044939574134423608) (lf 8523849851) (lf 8523849851))) (node (node (lf 105563922088088) (lf 1135012670153392192) (lf 105563922088088) (lf 105563922088088)) (node (lf 57730333745221) (lf 7084360464600666636328) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 130851279847436) (lf 1908841) (lf 1908841)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 15906349227) (lf 7600869289869380583448) (lf 15906349227) (lf 15906349227)) (node (lf 1712209) (lf 8855355988668131672116) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 13154648132) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758472325) (lf 3408255) (lf 13758472325) (lf 13758472325)) (node (lf 1098977826827436180) (lf 16912449564) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967257) (lf 9298276018015710412876) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 12617859114) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573011789929414664) (lf 13087604776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 7084360459103108497438) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 96766150443016) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 1062963873886077008) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348921001831055364) (lf 1117004870861127756) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 9371864816135868874792) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 1044913185855307790) (lf 128108608430249) (lf 128108608430249)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877562298508) (lf 9150485864056349065240) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192777) (lf 9372062981116543303732) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 91270471270436) (lf 1974385) (lf 1974385))) (node (node (lf 5435940873) (lf 900827138058944536) (lf 5435940873) (lf 5435940873)) (node (lf 3825639449) (lf 1116998268757737500) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 882782498349154316) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513076) (lf 12617908272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 253979) (lf 15033983072) (lf 253979) (lf 253979)) (node (lf 1597507) (lf 7600959365160463040542) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 6493893502061884063756) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544365527102) (lf 129755526299716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663461) (lf 1144046257687216240) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 109964048269376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052578913616040) (lf 846766899831537684) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 40134926082057) (lf 40134926082057)) (node (lf 942131) (lf 9372062965723380514840) (lf 942131) (lf 942131)) (node (lf 1080978823360118984) (lf 8855365002464456196160) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 1071960076413943844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403111059) (lf 98966985670684) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023577) (lf 1008919572671741980) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843421) (lf 127555966140499) (lf 1843421) (lf 1843421)) (node (lf 2039929) (lf 11945836594) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615255) (lf 1080971125033140276) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412634141899923931268) (lf 9371954882630858309662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 96766418878476) (lf 15369543845) (lf 15369543845)) (lf 3293443)) (node (node (lf 31339370061833) (lf 1134990677302804504) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871749) (lf 131955086458956) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 747687708834709540) (lf 15772246187) (lf 15772246187)) (lf 3506491)))) (node (node (node (node (lf 1597579) (lf 3539273) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 8855301945472603127860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 103366039699506) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (node (lf 11363716797751741415444) (lf 1080956277062172700) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 679959) (lf 9298167929425630068808) (lf 679959) (lf 679959)) (node (lf 16846348531) (lf 855787294433984550) (lf 16846348531) (lf 16846348531))) (node (node (lf 204823) (lf 918841536971112478) (lf 204823) (lf 204823)) (node (lf 516127) (lf 9150341752166807830558) (lf 516127) (lf 516127)) (node (lf 123709890896033) (lf 10738532360) (lf 123709890896033) (lf 123709890896033)) (node (lf 1040507) (lf 1071971067906097208) (lf 1040507) (lf 1040507))) (node (node (lf 123158188531864) (lf 918844280247222307) (lf 123158188531864) (lf 123158188531864)) (node (lf 99135164195684672269221896) (lf 9297969753449839362088) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 855771899660582926) (lf 66528037642313) (lf 66528037642313)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 15906250917) (lf 9297969744653746339864) (lf 15906250917) (lf 15906250917)) (node (lf 5436465229) (lf 8855364995867386429492) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 1062977066146562152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5301854223) (lf 3539327) (lf 5301854223) (lf 5301854223)) (node (lf 3825623079) (lf 918833285130780700) (lf 3825623079) (lf 3825623079)) (node (lf 8120901657) (lf 9372062995410194464846) (lf 8120901657) (lf 8120901657)) (node (lf 139104664576181) (lf 134151828045866) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88520954929301) (lf 1008898681950724136) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 8264952079822667284510) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 1044909887320424456) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 1071984267280367720) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15369314469) (lf 1008919579315667022) (lf 15369314469) (lf 15369314469)) (node (lf 1044945627757707400) (lf 9371954888128416448552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 12617629710) (lf 136904835899593) (lf 136904835899593)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 9150503878454858579992) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 8265042170506912530496) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 96768029491236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219405) (lf 1080971123154092056) (lf 5436219405) (lf 5436219405)) (node (lf 8120705081) (lf 927851479636181020) (lf 8120705081) (lf 8120705081)) (node (lf 1826971) (lf 9396019212) (lf 1826971) (lf 1826971)) (node (lf 8121147495) (lf 8707800048277673082928) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871821664394) (lf 16912769148) (lf 86871821664394) (lf 86871821664394)) (node (lf 1614019) (lf 9371846796239801221150) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 78074720927756) (lf 7315693605) (lf 7315693605)) (node (lf 140204578889919) (lf 9003056057440805912656) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 31339370061863) (lf 1144052856904466556) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 131954281152576) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 846773496901402644) (lf 7315742763) (lf 7315742763)) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089970077883973778) (lf 810734797835190300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 942163) (lf 8855446067257749012544) (lf 942163) (lf 942163)) (node (lf 132507191877809) (lf 114360215797796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 109964249595932) (lf 1220629) (lf 1220629)) (node (lf 1414197357364789290) (lf 1144027563506122780) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2072797) (lf 14966833214) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164280) (lf 1071960077353467954) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014166282391) (lf 1135014320561684532) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893181639) (lf 9298275992726942973982) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 936825693676175372) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 97318121824421) (lf 6641539518842936737816) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306960662733) (lf 123159127523406) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930661) (lf 11007164452) (lf 68727060930661) (lf 68727060930661)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p38061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444e2dc910d0a9d44460828164a21f01cc09b510d8c1a1c943a24fa98e2e3ea47c2510b896a116428b510989fe123286bc4ef21691ece3fe8805116a215c3d9885521ae05ba883d0b5023621640b787bd90121ef2882ce231c560a4c6fd47ed91321fb2881c4ef097242d409c910190a243fe44c879ea1fb1bbc375854e9f533ea485b50fba0e205ba87cc7fd100a22d442b87b310aa05bc2638518a15f0c6c85790b8a0db41b445950f78ffa0cea87ac50f064e06242728766a197432c3d950f3884a1942878c7290e4e153a861c7270d491eee3dd90c3067d43be27e848ca1db0db424450eb8242427a874c4ed0a061ff442688a5067e146c3348734a1cf02ac0b350e590ae2152871c0f504f143860aa8164a1bf059486ed07b0f39436e0a9811b20ce05ba7d7cfaf0271022e08d909e81130224004808aa1b313ec3a450898b724222811c5830aca408a86bc49b0a3143561398f00a1a71aec365854ea1a31c6c39950cf8c7e190c2a750cd85ae0b32849c5072125432e45a884ca127146442688b50f6622cc84950ad8a0e42b284ac4f5212942ce28590b2a19322bc42b87af02c91fc640487f0a18f0cf4862c8552187215c40250c18b8a1c4285fc84d217b22d445950bb8a02187c3a550b98a0e1ba418d8754a16f141c37483250ea9425618e9094a16b12e428c50b389ee1492858c755215f22cc45a87fd067942b6276906b2136229c24c88a9109e1462855c1570e3614240908273063e0c043fa88a90f6a05ba854c6e90636426a853c50b20f142961bf83c0a1473f0c39950a19152229a84fc509062a055c0b7509d9152205a84dc5070e2e41ac3aa9099914e425e45488b6a12b141c38b906b114e22a43da88b7212705bc2528754a123063c847c125029142362c18764a1171ccc28c8fc39f86229a844c6ed0a1e16b42a787290c7e1d92843c6c91f92153a842c4d10e65420e3538732a1031adc361854ea0ff215c3dd507d9f8a059283dc8a90f5141e627d8524a0ef1c0483ac85510ae2272839c3191f3241c619e906f8f6641b645a87fca0d71c5c399506982a63e64833c16520cb1ecc45a87a69fd7142c7f550638dda4186366870ca0bf05740c441b7806e06da82ec4fd06da122a2c9c5930b2212ca82dc5f30c9d09fe2a1854701f609fa82cc5470a7601640e85057913a415642b87a2a0a715942e750518ace173a827cb85060e2e1a810c5892041413605284e6a09712c40a542a7835e0a9a824c5730dad411e2f38256a08b17843e250438b12081c7fa504180ba12ca43dc5830c9d0a9e07a82a71fe11f1604982208f2f1e5c43d87c4a07f13dc246503d8b961c3a81dc4ff0e9140e620987be9027212c40950378f961efa81ac0f52067010408a50318bbe1822813c659204d40be1c18024a05b0244059436986b20da2815c1af0a76150c0e98015050121d63e0887504c940a60d780130036074c29e8280a04f176c30250258cae18b2811c6750ba1219e4488866a043017c0e9501f8fae1dd47f4476f8ede001a80ec1850189406e2fa84e6911b223480cc89110e1405e09d877f8efe1e923a7c4e1081d1d1e3a384d70e9d405603084b2a027019425950118b061742807c5830b9d223e43d888ea01b1814132887510dd1dc62ef81a50ee13fd602f81d090eb228c3ef477181220f94303886d0ee23fd23bdc77b10e91f2e45087ca8f9f06a40258577038d1dd63ba87ce90c314bc3bd8860a0170d84030842b0b1a0e2a804c62d200f17a42f584e6a00b09943e588a10fb9400e34e86d68fab1f3445187d48f07104c3c147d386be012c2bb8376882722843e9440d88261354206500187a6103a7ffc6091ffb02cc7fdc8730f0f212c3c34ff98f0a3fde448880e9feb1f4c1104ff390e21f0e44887c29fe31a7413f4fef90160daa42ec77510ba14ba7f6c7d3114221b27f5c4f70a453fa60d28051039532ae45a87b2993315a42e640cd8ade1d12065c0cb00260332648ccab1922324c21f8c98992311542258c909957116c227844519553f9e027857f03953f9610d82130ad617327f1c0a709cd3f8644b88991001175e442881a8bab175c29885d49fbf098c5144fdd8a1612ca7edc1e303ae349a7ecc50b0a493f5e2858461079e10ba219c50d08653f561d584b29fa717cc3284fd18ec6194a7e7cfc90c993f367d0818d1f9705740124fc98be217bc2734fc789de058c28b8fc58f523f0e454884e9f830f1c1f448378a1e12cc3af84e68efb1df441b4fbf832a2a027dec50b08ca3edc26a85209f7704440a54fb98a1a0dfc1e7845f085d10ce1bf84329f6f0dfc2858465085d3ed6285846b09f214827d9c3cf08113ec66958d3103ce34d232ac5f30449194e32a853b0ca53ebe3d988b50f353eb628481570e3e05c47d5c7551f531eec42b88bc9f4f05541804fa58bbe18127d1c57d0bc218f27d0c12902b606327cfc5670b993e76175833c8c27184c312854e9f3702c40724f998a12054c7c44f978c2a189c2a74f9585a60c4c7c9c27305993e462578f8f81020efa7c6c273053925e64bd89790a9d3e2e25f82e50e013e2618c8f849e7b197c32d8f3c9f0f3e1c16e82d718413e1e52582d314793e16090816e9f0713ac22983e89f03140c22e84b90a393dfe25c85149efb026404e84e69ef703d413e4f79834206da7bbc0410171) (ReplayFast.packedGroup 6 0x1dce44887728f2b22443ca480d914620323e0c8a30f812126451886e90532214414478d910a1e323c9c8990f25211e44c88968fcf22643f3482191522082412c8a910491f9645487e48d2f22d434b483d916a20f2077c8b501dd1fce45a87f28ff71fec43e48458ff621aa40ac7fb102914be450852e8edf22843b74843914221da34bc8890d2d14be42d852e9083217c29744d39092134a41fc84709a520f642184d29043211426944a7907e129a3c9c83d094d1de642084a6879b20841e640ef8f2603ba003c779000d1dce3b98006a4531b748b9c71f02ae45ca28ac5030a29489e090816f8a1205ba912c4b90a2f140c28b5223803609f2876c4fd21d9488609281888eb3141c3ac4f8b8dc23e2a7c4c5091f11462627f9188a11b143c846505f8a22417a871c1af21c541e62879078a04306ac8105045834a41127fac1ab1fe93fc60d78ff08cab06b432a41c78352071a0e9c1ab03a5148e28585228a43142c29041d1835607420e7c1ab039d07360d581cc87af0d8c1eb437786be0dda217c50d085d0e2e1b0838a844b06b411244318a1a10c2216c50d085910d628684348edb143c3b647658a1e1d923b4c50f0ed10a060d7828084fb06bc13e4279835e09e213dc1af04f53dee0d78f7a831714440c541878a22061a0c4c51103111d9e28787668ed7143c3b5521f8e42461a861c6f12185410e0d590429f4314447d0521d8246051a889c70d0e26463c3759112831b14440c6521b8c023ca290cc3810965485e0b684cf0835485608f8f7f8972140c09d91011efd484e1e7840ea423171438551898d9e4622846c6f32119483e36786bd219d1e8e2d287a28c1b18348a1520d8a1a0dfc259520b852a0a5c7345209a28e1ed28ffc3b109654066303880fa032203a8dec4f521c146d60a98fa8903346d440c5115915e20ae42b882aa1af142c88a509d86f63f041cf909d104942d62b585d090ab1bb438687110d7642223cfc503216a21544288857113222743cf91bc9037140c86b47a380ee12fc17c91ff094a128409d87a10f46221442b881b113a0e8c383920786ca1a9c24451bd897e0be403b85a5237914662818518a40b1c6c8455203a1be04d28bdc11b22f547fe25f82f90b4a47fc38284a311362274442885710361e8c1d1813524030d9407f848aa3ff12fc17c80770b4a47f609d90570e0947ee44a86fca3cf1bb48f351f98a12046c0b751f7888246da8fac6a7027247ce07f848ca0db41b419d51f18ffa0cfa8f7c7250e46153a8f6c899103147ae2a790810dd61c2a8f1c61923c51ea68c288a901fe1ea487051e98f3e2264400833ca3cf1b1438651e590b243843d8c8090f6146f68de813aa3c718342a751e189f644ea8efc25d0685477607f90e0a2b7141c38f915a91271c1444988b3916a141c4598754a3b70bd419e51d9a0ea1c128ebc7ab21fe04d28eac0b11a1d474e363870ca12f1c7c28383210dd21d523fad0970fe94746277871f239f05541919093a126473624d84991f55472e38f83212241472636387129f97056c7e5478b80ea1e2a8e3c4b70e3e0c8c84951c585c6470e3708704a38302c40b351bf8162114c6c745258a16065c29251598a1245628dec4a50e0946ee83d87fe8f174654073881911321e2a8dcc5a31dd146de1bd83a4a2d713cc8b551b5913222028d9c2611dd146c616d825f068146be376870c90971a9c8844777800e212c3bb51ad89de054c883c509220d460e3699182a35701c409d51a981fe05927c2c509064a3e128d3c1fd1a5146962eb87a08f2320243c8482f916a20ba8d1c4fb2343142c0c88524827b46843384135827a126c09a47a58f4a141420e88091071468685e887ea33f1c2c8619088a33b13442628164a33704e48ccd0ff1001465e058843f01c946562d284bb00ea0dec22283a4a327201c1a14883910a220a8c8c4b10e19463e37785ad0e154636259870b0b8a0e2a8c5c5010e8946261b78488a30f143c3768766a30b1b14884518389fe447a7d8ce8f03fa3ec28c0c5010e9545fe42a8857100a0d0a8bec467086545ee38d86dd22e543ee28490faa2c31c04453d161114d45e685087fea2ef13d4082911121ba04e28bac71f22e70c8c7d5c5071f55458e25f9162a163141c85851718d5e422a8b7c59f074945b60aa9110a2d702c40b15169879e139a8b3c4e30821459635e854ea24b140c27687172249458e09c90570e0145864548894a2bf1ebc42b88aea2bb1c6c35787329f573eac0b751358a1e44d28adc6dd062e42c28acc16f20df41bc1a05157884a032a8aac5070dba0c5c38f82630eaa454e836833ea2a31b7484d514f82ae4532845c503096e13b4845514d859a452e18091498fd6451e45487f48fd322d43f45145a17a224a41dc8b51076129a8a1c6f10de6153a875c31920e341c4875514184e20b3289fc4d1216d44f63538700a277142c2388520900f20244035139917620d64428834a26f3e0c2678166a26b1c843b3513380e604ea81dc6d3207544c605880731a1144be0588d689f5314241928fa8a25b1abc380512b8da644227c9c6e105b23e4a894c4b709de1462893c5030dc21c7c19091258eaa42fc28c512386260cf2890c2731f4d447e088848ca23b12ec2cf87048a2b12d422b8514a2373df401251198e461d2288bc717216d445627c846f0a41)) (q (ReplayFast.packedGroup 6 0x4dba7d9c61f1f654e9683d8166a1bf437c09b53a3916621329d0c165273f1ebc3fb539d85f201c409a539b8a02187c204539988a602c445053978b8a0eea3bbc7770f8e3de29cad235272742843da5391801602129c7c0bf1b7145d63749174a69313ec9a45259817e49629c6d3590f354e2e38d86a72713428439953878d4e46ba9c2c0a100494e0e2b28746a7031594389537f90c201ac003537d884a11ea9bdc52f10154de6427907b23794dde83d8164a6eb46f49b9cfc510354dc694f841ea6df0b5c09c51ab85f246aa9b6c6a7108e3e2a9b5d13f10994da616b827302720b349b3c7e90f354d962318430a6c70d8c273536180ea039a9afc64708594d76655884d10ed4d2639086ed243e1d941a391af0e221d2c36186b70b064d229adc15723f14d6665592d6a6af160c878535580e6167c93a53538ece1dac8d787110e521c9c2c185670a9d4d468788764a44f0c7c0ab884d1956489a9a7c15706461c7c849534d8b6e170c2a7534b8ada4d262f3854e908321044098366a59f02fc967841ca68f172c388534582d606629a1c0bf02d94d0642890ff109a1fa408f8139027603fc03482b5043609c40e482cea583055c960533f83da3b3a885c07122154cf640a87c8a67701c4276910a8c97192c324854ea67312342448745021e4cde2b78376a6531d943b3862f06224ca420f5335804a057406081869f0b054c7c2533382a605ba998c38b09654cbe0909172a65b02fc92e532b905622f2994c8390f7a05c2993c05501914c963c988b8a6471e9c655882f25b34b640b65197a32e19741f653218ace3e7c98fc53d0dad4c7618087f911614c6e39084ff091a483c97b8764a6330f4c20853178f7a227a98ad0e50a314c4e34d86d6a623049c043530f85b21c02986c37f08594c2e3099309a3de1d12983c07b024e051a926d07b21424932919c4fd21de122c353836524654c1626683eca607211c8f69232a603054c0b252ffa1ca146a97ec07b024e052a97dc6470ec9183630c860ca5f30f1c41e52f78962052297ac4e3081d4bce05f8170a5e30dec90b52ef8b8e1c42976c5c70e253ece2318fb2a5d71bb438852e98bf61042973c72125cb1bb43b252e38dd2493a970c5c10a9d4b7e258814ca5bb20d442952db824a053296cc4a308354b5e18f8157244d4b562cb86fca5a718cc968c41f083a128c967c4cf02d94b3602c8214a5934b243ce52cba0f6058a964c0b1251d4b1e1b283e88f4b046c05f87a502714b162c18650a58702fc43e523780e648da960c32323f14afe02283768ef3141c08f86e90ef222f43a952bd883244e43a952bb823602fc09b92b9a1fe3efa95bc4b103114ad61bd80bf1f7e47b41d2526f897a1a9c2488365074e49bc1cf52b389c21042958c03f01094abe0558410a27b44f424652ad87da4aae41487aca553172c2e08376a54f015404252a58e2e4a5636e9294a5470214950c01502294a7e41a87b8a53b47bc273529b8e2e1d4a94cc2f102724a5e2528700a52b18cc3a95293895e1c42948c03f00721032947c4f320f620940b1928d899e0fa2945c3d10a9d4a261e88408a50f13343a9513f995642f489f8f84a50b129c2eb83a4a5071a9c24652818a9e0f54320842ca4ff176c2a985ab24fb181c4248864a4f720d420e52798e2e49de36e8752a4eb498482b91c2a4e7006c08a52718efe22fa7dfc7b710663efa92dd26120ae3e2a3b7c76f0f7d42de192925b216d49be25186fb027548de2cf9236a4db128c1cf5237874e0e941b284a3094204dc37e80ff246d49ae2fd866ea4d31c7c933c6dd0ea947ce35391f2a3870b948e15265a31e47bc3a45263823e0b5c09d5261823e0b9409d525f8dba449292ec37b0835496e45e907f02e54966655816ca4af42fc28c5255909e145a3bec77d110d45be1bd916ea4a704a401252518dba493e38b8754a49b4674399524b8c0219ba924c57306ed491e1e7842ca48b133c20d5243825203f2920c58f03a548fe7e48650a47b1c843b4523b8eee210291cc56906ed48d627a90d0a46748d437e522f908e48bc9198365246f1a9c248523589420e72919c59f0e0d48c6655884d0a3948be8f688470b3e0e742508704a45b1c843b2522ba41e1d9290bc3c7083148562779224a38f1224246811306ed45ee0248376a253172c1e1512786fe0eea888c0ff21dd442e1709214a20700ec01f848aa1f3016c25950db86e61222843c6a7204f03fc2474fef89ee14827f3c6a71fb717ec3974fcd8d72421a7e3c3591fdd3efe28292168f1711143c54fad8a06440a45ac50321f122a628490da8f67140c3d948a38a223f32450c5031f8d22660ab917a912f055c8e34891896e449a444c4f5222122161698f8c90fb0c8c7d648778a06442a0dbc563036d21be27a906a90d7140c894485f8aa6409a3e2c1a30f89216e0f08fda90af07a47f3480983223efa0b8c50902e11476281851c8397068c0e54221834a08821b3c35906cd0dae1ac836a836b06840da41bb834206ea20dc5050835146e281851a8eab141c3aa41758a1205d20b6c50902d905ce28481728eaf141c3ab47538a0e1d4a3adc5070eb510862828420883f141420f44198a0a106220ec505083906e60d081b8836706840d947f990121fe241fc857107d1de642b87788f1f215c3c747af90ae1eba40ec8571039) (q (ReplayFast.packedGroup 6 0x39e2164c2cb094a0b220a0c14127a5530e1598487056153060158f78a97f019402f842ea97b157ca5c94bb9fe6181aa0ec57d0ab25074a5c50f38bce163c33b90f2a97300c47bc54b78fa60ddc01f821ca96b0ed43e954b389fe139a293c5270a56181aa58c0910441366e16b8d9aa46302fc224923102e1328625b84b5194151ae01c946aa95f159c2c185f31f3e1ae42a754ad8bce18b2a55cdd11bfe0a4471354a989fe1b1424454a78c8a0e1421654a589fa0f3c231861b06e6102294ec5012539528e2b2856d0e155286079809f0049513e25a944ea93f12d428e549d948643b4522549b80be5162a4cc4970946145c865816e8e071b842d28702a92f12ec2cf9302a92b13bca46d0c70a3151f625a84572785487e3878e458296390601f8569076e0dda70cce451c32199c7205145920e167c47f4e638dba4512163d1350de20c2c731948d00460b1c1408f009a4f487c7378e5503ca349a90fd21f03b207c4697521f9a7e076c74d478b817e1e2a749c88310a5398e18591350de61c843b4921f1cc63a4ca3e867d069d3bd61c685cc9cc7398c749c1ad0352003c00e830b04ce0944127862b0171398e18582c7035e06a449a8e631dea06ac0d781dd1d253bd60d78efc9a5715bc2b987469a47348c0f781e303f63482691cd2303ea07746954d239dea348aa49c0b117ed5236a4687210199524615d948f81ea0a02a46c30b226a1c843b491430bce13fc3a5548b83ba06d275cc67520a53a1e0bc809f018926964e4859f13490b1e185872109fe1d2c163822d069d0b1e89a86f10de60c2c39084ff0e9626fca45948d1d0e0b1c75c548d86160bec797548b8356074400c8f96937f099c1a749a7937e522c4d384511341522e22b844d136926fe4e189a5088626faa44c2fb1d6d521e3c88858a90b063c0c440e9816203a2a41c2e31cc952062308520a8ff0654853547da706173a9d2d3a50f6951ee1398ef6a8f30c7c591547785f63ad2066c4ff0d9e03342445255a0f64952a3ac2fb1c1d4f761428dfe9deb07a47264e65896e16848ec85189cc309cc5634de384e631220b4c15727ba0c7c0b44de185ca0b6450e4dd39bc2378c73282951ba5378e14982911bc5378677a8de1052e39820b4c7eb228e0bf20b0c161098e05a2a39c4b70a31186627f86190d9e1d12a38c7690ed61bcc878546f89d6145aa36c04528d7025c05c5137909e209483d84ef226d51a604d80b8a8cf12e422c80730a3a4404930546588ea518e34984250d15310e3258c42a8c3011c025848aa8bf14fc2a28650a8bb14e4007854b022a1b5c246545b8a661942a2cc1d30de6163c3b6535188c64d429dcc1210dc212dc19293b928af4dac28c54558e9618343a454538c3e1a4a8fac84721fe47d29d9d0ed20ba1a9c07f93b2834f068c0d382cea8a3132420c544f89da145aa25c7b9106a1edc284944aa89b12fc2cf8073027646941d3544b817e0dec3c984c908354b2e3da80b109e64b2aa24c4bf02714d5625f9354a3eb12fc8fa8f8aa88b13c4a225447899a1062a22c7170c0213dc7f58437078e4a9445b882521420f9c903872ea6570f1c31983ed26561d4aa21c4f7286a1a747bd9436a7671b849d954418ada1b5aa1fc4f728671224a19848ca87b3e5c3a5543b84f650e635186a10ecd50de36b8573091550d6246848901ea50ce0248114a27b1b8425f92d702ae1edc7d7884701fe44f28a2c701228a1d4aa18c009017150be2c981d2a85b02c422780e2a85711ec82e8478a853138c0c65427a67a06e2a12c041008a122a915c59f1edd1836390860d2455508e8a1876aa843025c06453518c8e0f3c348842d0b6216f425793509eff11647bf541f8a6a09eaa0ec5ab283721143e454198e3e4f0aa0bc4e1081150567c590751035504e70f8dcf051637eaa08c6e9224948269048300a81f056c0948188a81b4cf41b3524382b6490a8a5c1570e36452a3f7c31f02424f740ab87ef20fe05d2a05c501281318ac3a55407909e206aa02c11f2759500e2128478a803047c7d653ff807202e29fec43b078e10729fdc25127f3096404d8224a7ef1a9c8b153f58c421d2a9f0d3dd27c24b5a929c12b24a54fce8e59147116e425a8a5c273063e452c9ee52b79fb2136426b8327256e4fc61938766a7df12fc87f9260a50b14141bd9284a7db18049f5c71b0e694fa62388feaa7cf12fc0399260a7cb01a41de53dd82424f729f1c3d709cd4f8683f87eea6e34dc40ba53df8d5e48129eec31f1f254f6e2769148a7b320fc45752bb86f64aea9ebc7c30f0945263579148a7ab188412c53d381e204b29e8c31f166147e631082509f5f046c7d791f89eff01cc7bf52bb80e64aea9e7c8b9212d4f362628518a79742fc28b43af875e12ca9e4c5870b0a12ca9c1c56727054f1e0d281b6a78b3d2c780828d1cf54f0e9d18516a78314442878332a77f047c09c53bd8e0241d428b53bb897e211c87f8705094a04e29dcc4c7098a3eaa9dbc0bf1b7d4ed613382588fe31fc445f53b3823e458a9d8cf8b228a425a8b0c39b1c6d45268b0915c9b37047c13983210dd2472c8a482cc9aab055427a81669a23355468880db1b354ebe22e851a914312dc450530189de4c0245ac319024222d419e517785ae45da9d6c1051f594eae3bd8606a753181c7f68220a74f104c110536f820a) (ReplayFast.packedGroup 6 0x1c1c903839cac27098c607561190020d02b07c4690a4155d62849574ac1b433c3b25575878e02fc21f957502da127441087b4ac170d943539532a0af12fc039859f0276415c37f5609a4523092b03c6e105be1c02b02c5650b99580e367848ca7eb1c849fa5601843e093aaffc74b0e921af47cb55fd878e20bc41e849d242d152e29c854b0dad57ee299861d044a094aafcc0432b414c7e298931eabef39a4779828b1bcd4c7698e90d0abeb14dc2a486d6ab2706a4ac955f383a60e142c78434abe314dc29f85ceab7714c4add55ef8a7e152437a95649ebb15242a283631eb957b629b853f0b9957ae9e485ccaa5714fc1b0854506c654aaaf4c5390a8206ac0d485cd0429579e04b95e580aa0312af1c1a92985578603a8d4cabbf19dc3b255dd80e6347aaedc6dd0e3e0c8c44955d98a6614ec2e755d7808e071a8fec07123f957561dc85d4ab3f03fcacf55d3837a0aeaa48d4910565574604b80c4ab9f4cbc62655cd8fa654ca0e6c1cd039e018c2c955cba07e492417f55c9876a440c1bb4f1f8cba3c7aae3c0a704490fbe0d481ad049d0fae1f584c307dd4c5e7c5931725ad57162cf8f60ab87087410985891f3d49d603885a124e948e6a9f88ac9e4f06f49da4f1d876648e2765cecb1e4e198c78e55c18ade17ac31645718ae2071aadfc5ed0c5956f62b3931f0b9d56ee29d862cab7309ac1aa55b78a66150c36b55b5817e106aad9d5a7288156c602a8082ab5f0854ac2821cab5b046c9a155ab9d9e3cac3308f24ab531a74ac355a78a6a150c316558b8d5e562aad2c43b28dd568e2fd8254ab4315d40e3559f85ca1b8442387ed1f160b34353827105694e369c691aaab3b1c843a5559b84a21c949fc55998dba55ea966d2cd0439565e7e190d0ab2b09ac1a75593835a0942ac8c1c104b1563e308854eab1b546c0de92cda59a0212ac5c4b70a32214442390ff25314c3e370930eab13016404355878aea1b5aac2c05903a5560e0d482b0ab0312fc09d870500d2165c10d557f85ca0b6451d48a7914e1bfaabec883100555ee08d9172a7db13c49f69579a2f20cfaabbc00900160312852c465214955d61e380bf02da4a7c20d55738e6a4c162629304aae31abcab7c6010e6141b618b906d2a9147f625f91fcaadb055c18a9542aad719cc4158886aad316c42de90f0aacf06f4109556586c212caab1c50f09fe1c847be521d82164872ab0cf1b1e520f946c1555f824603f2aaec12700cd556e02a8039010d556645b914706011bfe37f84990e0d555e15d82b10d3a0a02497c92f12620092aaac6f104f9554e2328522a9df06aca77470385c61c0aa41c6e1290505a61398168aaa313c49f651c189e647029b7c11f26dd46ae25f91aaa4b712fc92d5275897e49d285bc121216d522e18389bea4c31564a4542cb852a0b2a8e1c4bf23851a5e25f926081df120407743cd88fe1a5a1aec35d079942560a99094aa73143ca9c554f861254d2aa6c71721713ae62c18eb8a90313e4a405485824a52120a0c057028106de0d081b6a56f064c95b554b89f61482aa4c71f062e499aaa3c2df20e54d269a490a6aa8b18cca238756aa871eec0b855418a2a115c429953f910619caa9ec195216554ee37986f121e2433c3b444279fba16342138650875b016c1d6838aaa730d8437684b2aa6f0c4c4a655358d8e1d1a995c43d265554ce27b8488aa630c1c1aa552f89f23f62a96c35f0a9214dc245848902221b5a7aec72b09cd3d6e7ad8edd0cba3d726f4c6dd283137666e98de9050a3762a95c64f0869547e272874a9a4723842cf88d6934b26944e1485b9a46547c42d8e5503da34baa94c35f06c20efaa93c26d0b8e086aa92c26d06a93e3e1af83610b923e3a979c32325e5548e231939a936310dc9cb939b134726c421d844d134526c64d8844113414e6e1af836327354d7e1b1836126bd5486310830d0e8d547e6918d351cba076c747539786be0d849cb551da42a3f148b6551b837a099c10e4f11824a12ca77fc6c7235d39de77f8f11050a39daa8cc2f72891545e0de82b29033110c8db88190ce517a6a56862d0bd21d92925c45524950bfe27b848a85fb0bfc26882fca5c316d497053538b0617bc2a747398dda4d4a398c731098a1ce289ec31f05ca44f2a8ac81b2a2742fc84b54ff8a36432c0b8495f92be25842a748578346215a67fc3350a1e144419794ff19fd54462c481ceaa1f1e543eb550d841253caa85c3b9010d1dc62ae8770aa13177c11051fd823647f2a83c58f039d54163198aaea9db53fca765503964a02fc5ed55018bb6181aa7fc50f0a2253f618a8317166953ee9a78ab8a9f300ec04354ef8b1253baa7bc05903a153d602c81cca9e70164673c58903a117966738cfc8bc7178c2f293d90e6d4cbe374932ea9e313b49a7545789de12d4a2b54ef83a200642a754ed8a1e1444a75cb2506462f92849c3150e3e13b484951cf89ea1c6c8e754e9809e534aa73c20529cb0164a71c58f03a1339e183850b0a220674673409381260882a70c4032805537e286850f0ca553762f08220a9b71984a6cc57d0b55535e02894d2a9ab01440e554d38b02072aa68c6572959533e30b854ea99b01442bf81caa997028432a54c98e221c342d690d2a7474e8c28d54c7908a1f42a62c6570ca540e62c78ff49cf340e411042cb8522)))) (q (q (ReplayFast.packedGroup 6 0xc6c8a9954cae870c6409081530f755d0637692eea2ff098c8bf93aea7b712dc9ed573fa5ae432cb34573d89de2242b9dc4ef0a315ce616983388b7f16fc2d990f0a39b055c38f91cd0a395cde191831518f95b8e4178cab2dc54d8612e9360ae6b13b428d52d1817e32ac417970d06221dac31792d0ab8f112494fd70d109a4a7aae0c017003a031286dc6c921b51c0e25d870287ef0fdcae0502b8bee571a814d029205608928c6d18f231948ce25d9232a3eb0b948fa522f897648ba2f1c5df0bc5513622d944ca8bb0084a2e5299897e4a6299cc4ff26713f1e0198fc6a95f06b4a5753b385ca4ecaa25c445289545de08f9176a60712ec981509d88724272b99c5b30e155cc634883fb0d155cbe250875aae5b0f442fc572b89da565cb2f57298d8a43b2b93c0cb1b895a2e05f8c009f5704847d5529f817e1124b90851d098e130c24b8171253e56d2b37c0a12cdd4b3e05f968b08391db605f84492e42146c188884d0eda32ac417862f259d5c9643b8c2aacef59dc42c5715a27e5c52b91c5b90e1d527e22c949eae43112428d970d10995c7e1c083baae3b17143895389a7121ffa459c8b30ff95c6e38b971985a642ba2b8c2550ae2093ab8bc6ef0e215c56426851aae270d8c1af84109b631c5c39a4d5d9aba036c6d857118d4e41aaaa2c2db06811d663ac84a12a8922d625c82dd11690e161c2842e827701c409d52ff88ba442a7d5c6e91f55445e276911708ba4bfc45e413b85c204eab87c019003e0d84062842eae1b20bc65580bf248b05cc0b884a324895c2e19496c0ae130b9416c8a30ae0f431428e57058b161bd2b81c11702955c060678d48adff06f45ca56fd89da4572054c3d301515bee0a2821aac5f0bd4b1756f988ba1472b7bc45908ba3182b7ac58d0ca15bce2cf866cade313b483556ef8c3e11b42045583835e560ab76c07d029510c61e78430add718ac3a656e99f861cd2896c2eb22595b9e1e78463081d5b962e483baa6cb0f3c9b251698a1a45a2b6fc3750915567eacf8850a5a702fc96953f7a0ba43b407f93f6acf712dc2cf96ab08ae2144b3d922ea59f5b7c22492ceadc702fc96856e185f23992935c62f24d55b7e251841eadbb1aa443056db879e117c98656d980e6039ab6bc44909d6145c4268cab105e4b661e380bf25b15b561718e26aa83167caa056bfad7e22da88dc12722355b4e9e485ceada31c8430c920f2d9f430c86756cd8e3e224ab65c5a123895b263198ad0ad8f1c8485d56c5801e008408a56c3861a574ab60c7210c3254ea895c0ff225554eea9d8766ad7f451c18156bdad7a28541778a30ad7b0bc417c8b96ad770bac5e656b9a60e122c1ba8024ad6f42c4b5ad69b06795ace19f87fd2d6342f4aa456af81fe5a627cfd08d2c0a3e7c3a256ad88ae12ec27f922ead57115c28e56a9a7c23132b53c7fb0fa15a96245924909194c5698a880491271b7444956a385d60bd417b8a12ad43347c6ff81db1c114f3625b93ccad3f048418c8172ad3b46a424653cd8ffa201485e90e527995a6e3ff907b23395a66369903ead2f1a9c81f569583c253a2b49c3371c215a4607f91bcad1f15bc2b68488ad1b1abc987568b90721ef40b643d587aa10b28afd15f0e695a26353848ea58f0f1c96350418b3e16945d4406180c24102883c4ed220d5a1e2cf89eaad0b0cfc8ddd1bb02cd4f369e69266ad070b7c713568180fe04340a7515982424562b3fc52f111559f605f8c02acf703fc9dd56799c96390c37d8e26acef201c19f56759fd613dc08882ff091a15ccae4814eace7098c19f55e3835e578a979c15725e5598691a80ab115e1ebc6aa564fa3320d0aab6c0bf04c655b28bcd1790d4e40fc07f966120f61ffcb27517989ea45e2b38cf7d07ad59be02f80c4acdb509405c472f87ce582c39747bb8f7605bab07d60f0c8e11a426a84d7085a59ae2578764aae7180427a80b108aa059c3d687b1105222c4ab952f188724bc2955c3c725560fa2b34c4b72cbd59860a99660aaf31c6cabc8732aa87098c05f9542accf0bdc50e566588c2148ab31c3732a65598627a8164acbf13b428c565d8ff61f22b2dc4ed277b12dc9de477d8ce21df420f5193a326227a94bc49b252d587e38382632c3d412624590490919596619a830f1c59595e2788735099a0f9ab2ad15f02cd58661b29618aca7386c68f81ed1bfd4c8e05f83c72646059ab28c25d15251c1e2cf84bb108e1c1c250911ca55b02c495691c0ac9f0c5419e564d8b42167c5d15621878e5882b25cc050c8e2ffab24cd771a6e033c6d9564784c63012b22c25d1719590e139827b1ded5906390963f86521d9ab1ec081029558ee81783beac4f1b4435f854e9f3b0bac0ab83151f3a126c87d4f9d862a055c1758f9d21f6589c40056398dba4b0ab1bc4691fdd58d684685ccabb71b740ab83230e3e576c93388b71172451c42386fd05120c02b19c2eb22b558c62328520ac5f168437f5179862a43448bc833cac5b17dc1eb562b84c60d0ab14c43f1f81127e05f83c709e214240ab83150e3605c4aba87b5093e2082b13c847252d589610f8302ac474e4c96b5621887e106a996c44f078e4cb2b0fc801068558761bf8465077940be1b0902eac370d9417f561981fe0bfab0bd4252b9557fe8f795feac2b167c60c520788d231f2383c84723da) (q (ReplayFast.packedGroup 6 0x43fc09b80ff2f82585c685586b8d9a43bac34c039010a619e00980b8b0cb1bb481e5863902a0daac2ec193214d607e222925cac5313cc0589628a4df49bc07f8135026e1bec098509382a6424a459c4f5063a054c459981f212a6174068829520ce05c2984c4fb0a421b14a549185021e1c3438986ef1e3a15a41fd9308b0c332ac999585f8f4e41ec85e884f0eaa126428c585d82a60c740b387a7195642f499984a5249d616e37786eb1f2d616603f814ab0af1b3488f585581fe45aaa43d4870a354c8e0a980b1087e4c8ac29d2d90f4d614606d8342b09f17c41eb5611a1fe5842c26c78f1009612e0918148b0930ff4a365847884a194abeac1252fa95b4e2b596d2abaf15d4aeb57a589660ec40a657478aae5d1a3e2c5810bc25e92295c7cb08263fa429587c4b08b072ca6385a8b08735447b7839b1eb161062b2862cb07f13f41b68408b07b02040a6583baa722672c1cd0c7103560de23c90ed08f560d616f90aeb067026405c5831802e0074064582f8bbe0244059982d8f060882c15c125030d05d63708121063e12ec05f8157289605d2c14c2731681358e6b180cf1a313fe67fc80b2b04f049c87c5671ace2139ac12c31f16495bd62598fc92de9608e0928328a237048c88d582188b6167c76e581f863a054c38b90b1094a43ea8fec5a105f247f2c0ec0ff02c13d1608f936f020a1e6c3ce883b20f6132c26081649e7f470486e93e69e7b02c484e4f39a79a0cfa79bcf391e7a3cd432c8f369e733ce479f86651e89606e27f97cab0333ea4604581785c23c52c0acf151cf6076475258138cfa5f5ac08c15d030d482e7a586fb1e853c4e1a283491c59379e6f3920b1e25603e0448d38a6e30dec22280bf26e16036388980b8ace46bac04c2d320e5601e0c88feab00b13bc83458038cf65f5ac00c55f29715ffe319844b0e2e492c43f97fd905e42f490b84a10ea55fee25c9124aff31abc796566589f2599283ec0ff20f95fde3758f7aafeb4264aa8560182aa355418180ab2c015fce27d83092a9e1b1c36597caafe3063c09297ed29095fbe7e1946eafdb52840c55375820a4dd2bf5c30b2b295fa638f83212ab309ccaac90969f4f1c6c7d357e785a60cf2bf2c6212a69497e25b925eacff0ba4b3f86b290df1a9c43757e3a46a03fc13897e18d4e0adabefc30d27e95f7638b97c8afab0644bea974aafb71ba418d96b6afb31c7cbe457d7a1121c9c97257d5a9420622be9c1bd043e094abe8c4ed09724c54bcf531d8e364c72be7c71b04e64c72be6c4b724ae5522be5c7490e261c342c291ee8273047c1728138af930b74857536b8dba0bdc85851cda6d64732be3c2e909725c1c19e57c585ee456a8acc2d322b1186e30d854eaf87440cb5257c189ee440cae546cb8d964e02bdfc0b5016e0092bdec43b28de4be4426484186b22102b49ce292d26388abddc2650fc21dd4a6b501fa03e1f12bdcc6ed0ed55ede2c48ff4af6b373c71582951c45024e2ef8092af670f7c1ca83669c1738a417d8e0aaf631fec31e50538d06414abcec3b72f395ebe25a8c62af5b004c0058086af57004c0058082af531974a8057a78cb654022b0c0ed020d06e62b08297006a06e23e8c7d10fb65e960e5800504415e8ea36946b07795e867168e31068a386abcfc2dd22454efe16e93beaf3b15a42e95133897a44ca817d02f004a01f41de579b864e0b1abccc05528415e5e0ad8186af2b06547ec52d9905e32ac0a992d8a55713cc81f953301fe0d949558160a6230524988814ea8eb38c4a3a8e209bcb3794148828b1ded37966f582851bc95e4e73d8def05163c02bc8cd4707363ccabc7c5670e121b5abc6c01500360322bc5c6610cce3dcabc4c0f302bd5e1e1f294bcab7756ec829576b8c665daabc2c30b0e8d5e0e128874d0e4a0892b2dc6af2cb55e065e6914b18114f6e3708b2d16662c8c16c93daa9ff054ca7f5487a90e0392841d083207d41d625b859f0a2a41d437e577f831e049437690f492f754e44bd54a1829a052402a803b29413a9e76c8ea703c607840eb8f4f1a9239f4bbec03d2ef715ac0e357799dd21bec77857778d3a09ea0b6c157024205b292ac4f1016249546aa516589fe18648b28744abaf0abcaeb480d8aae215c1b3880d0f995dd60508224aee71124b9a549b8936128c1d2545980ea113c6a5412ba8b2526c095818c826312f4251813107495dc60c990b2aedf1084bb648b38e2e0c740a987bb067e1294459576d896e1472bb5c82f217a1072bb4c4bf05ee1c02bb3c4f520f642848de969721a15d963d388a52ec746f491a969781fe5a5aa1bc4fd286e43babb0c0b11af309cc6bc575f8c8e4b9a72cc1ef2971375672c8e6f03c6393a147cdd5051e39c2baec59326615d6e39090d8aeb30cd416f8f86aeaf04144545755824a063c0a65535861a54d2893c45f224d5d4e27584530a355d4643f8887105e439428d851d0986125c20c52f98a0a13ac97c574f89fe1c843a24df59bea3cb41488e84ae9b03cc08a56d986565d2ab58c08121494a1e22c96d8883b107c20e84a1250d1086b58884c82e705cc0b884a3094a133c268842122721d6a8cbc3c7087e02fc27980b102a605b496787b50f7220943c69196ae9704940c8818a9f8f15741f28fc6ae93009c2a983e52e8f0e6c1b34c5fadee317c22d8c7eae8b) (ReplayFast.packedGroup 6 0x4394b9a4f7f89720d1c19383111efe2ae4478941124ca2ada7bfc347031e0c9c1888f7f24ca52a4af190069eff3dfc9d686cd25da1c4c5ca95598b8a01c4170980e9eff13bc25c8d9b28222f4c3668f7ea6d34da409296cd064e0c44b7e8c0b15621c7c0aa955931e62f32b7ec125064e5bf4c79c1110291637638f98dcadfb0c4470e96fd061656e2c77c2d91e295bf684b88b7214263bc55a8ab72dfa2a9ac77d097117a4394c6a8bd32cd22f4270ecc1517aa0b641398e1d21c60522c6ed267217e51ca9b4d6cd064e0c4471698dd0612637c9b498e5b1de28ba9b4d369275a2ae2c6fd8df1815637619398e5180e637451358e5862263cc18884b931e24da4a08951531c963ce5178a2d24be28aac78d8dd182963be4f2973d14554da6c6e9369156a63ae0828bd0a6d3047c25c86e931ba4da45e858dd85ca389ab66d6cd31b95fee37497fb13c95b36b668e2ca4cb4994b8ec35f29515b36b66971d11e223d48898ab6b1cb0c2455b56cdae3a0c9cb66908f02220c9cb8e96cd211e0c4455c8125029a1c6c84b88b721425bc4353871325da1714a7c8055030e2a9c0a89558ad9b279418896cd15715c7619383112e3a423cc72830731cd639618398e49eff1c4c976811f0b8a2e4c7bf8beeb1cb401cc728a2cae3b0c4419398eb2e3a258c4b29113182d5c76188832731d603fc0aa84ef0e3e4ddc427816510ee1e9c3f9830131de0c24156971d17dd63be13998ed86162f4a9bbc15509de4ddac75c71b01fe46f43d3907b0fe642f4427830731d244845ea58e9acbe126492758dd9e2654c41938c0b0e3e255c4aa8311179a63745138125029203fc55891210fee1ebcc749113181163a68de8ab0b1bb2f3419398dd1815639ec7384b928224eb2c73ca2f31aa28729d6c11f17aa0b5c9d658e597a6366c60b56cd89725042acfcab915665b345494fad823e0b9440d959f1f59638e35393bcb1c363545e6541fa83e071ac6fca27179a63766cd8ab0b1b70b8471358d983d63a42b66c5a12d99635e0e98fe4b1ab0554c69c71f2ab1634685e907b233a42e23f8c3210dd21fc484b58cfa1fe443ac38c26321ef0c6c3ac90f69f3f1c847cf5447820a61c2795c6331e5549de1bd84430c66511c93b58cd8d4e1d12c65c0730b3e116c88e889b113a175c82a86aab193076476458c78ca63bba3f8c7f1219963161b29628a19b047c13990cca55f17ec9574f859f0a5d4a7e2c0b12ea63f140b058c38222123ac29c11130d55ffe28c849b213d05ce2258172a8971b3481f4759a17a20bc319844b0eb105ce18e8172a7b31a9c88f532ba7b2554220ec3172d6505ce319841d017e05ca8a9d1530ead40de81b94c0a4f74a941e3863326565ffc45d80d124f51e4ea25879309964d0a8b5c15330a645aa887c4bd221d4ae605f844506f6046c95c9132b18313e4bca58bfae9a002cbc452b5897a01cc95a569f8dc262fcb4f53a5835606a410a4f8989e602c40a993a51f1162fe090944aa50312bc3759280aebb404cbae58bd801e5b14ae553a18046004408a95caa6973fbc81f95330ad2012478e83b308de17428a7c1552742472a7d9c153260241940b74f859f8a470274ccf8531561ed23fac3b908f91d6e374871f23961fd43ad4e6d8a023eca72dc121229d16b637785ad0e211a4637786eb0d21394e7298ec71d32075c7364e53a696396c0ef8e52a69707640f58e8c9f2312c47c88081090e052a348c69326961a427bfc2e11efd62ee6988d2d03ae3492c5cc7e91f29401e27f94a90d8a4614389870d06be15a402496c509561bbc375974d0a9e47bc803540585ae5012951c03b254562de04b8f76b16b01dc69c511389fe1b1488958b390721ef4b4f5747805a5d1ac58c6d32e9d62be00c8023025a5592b08c11f05ba584489945bf8dda16fc38858ad9d3607bc74453578dda5ee49ab8766b15741ec8e0584d8a1e0732074c0e9309a0ce2c54c4b90277047c09d5265a9521b1427f8d2b24c916460e795070b221daa83fd07f25ad4d8e00f802302be4d8ac53c4f326456296374812106321c7c8a7c273229d628e86e93be9f5f054c7d758a1832e42cac4fc4bb2895515627f872128a9627624c914cb13711c47f758998d72433ac4bc4d725c93d1625e837b1e89401e8038744b12b0ff478e4fcf89ce1c847e758938ad24afac48c133005201e27f4c57f1fd1531e3e588569fd316aca638fe8b08b210c31e40518afe0144c22588f901e180ac46c38d07fa4afac45c8150f0201e2c44c57f3089621e01f93369c17382c70f5545841a1c4aa4dc38d01094cd612e9544995f32bc068925c8d57526c89943cd824a5a04c1e814d029211dc03d8109266909d637086ab04ea0f32c42c111207d4cf608f91f4a48b5d9c3ff441d8f7a22fc3dc8835017e18cc20e483190621ed49224e018ac60da46fcd33d036d34667008df903b63462c41c05f01914dfe037937ea0db0bdc8365881a4a612ca8f8c31d227e47c2837c31505be41bc96b587f86f6111420f519f8dda467ac3ec25d170961ee16f9122b0f30c748d65373a6e64382c3bd1150e6961d60de82b6ab1713d4082958ab0e703fcc35551985ee4a5ca8c5871868661468cc8134913f225444e889f20f64154403810505d20584c288134b0df1b34246586d820a475e8eb8160826f02c427b91c10f56))) (q (ReplayFast.packedGroup 6 0x41ec8508eff128227340de91bd246a03fcbf0408b8d2a022c2a480230626232449598fd050233544e189cf0e3e240c9f989732fca273427a954d215242bc45b86a705b641ec4a091bd01fe61d266ac191216526c64dd89b509ea42a485786a705b64bb449e497b8a0a0f641e384f3238202c405c87a719aa20f2497c71f0e36277a464c69501162324495d8df11b9232632b869512a6151429f98fd0c9a23244e79097117e201cb3948c98322429c09298fd066a24ac4ef890f0e3613d40a480ff237a232483d87b10ffe22c419f865d0e6924ae0c898fd066a18cc464c32b1c5d223634a808b066a254c1b18023003e14fc49388c90a160c4c446892b125e13ec0af93631f9e1c844bd8932925f1a54045892f119125ee19686331ea124be00c801f0022008c497892706260d7c17f953311d20444353815509ea5f3c48b488d8046007c28586f706be435c48f815f11d213cc058815502ce1eac3f394a905fe54cc85984f701fe0444353813f1eba22144bd469592a6640434a835f31c2254cc808695111a63e4a9c8117213e32ac42698fe911b0c544a999010d2a473422389b131f51a5637b888d02421a52446c88d2ee6544c499488d8dda13b4bb9884f21424344353870c8d2b13b438d831502ae43ec84f87b51956451c850884d21d20c04181873521a2146c34a82890bbe156c21d86b3111a181ac80c08b320263f446652f988764be44269734b203254cc8084ed0e365dcc426884f217a41ec8508733212e1a9c1af848f23ba243ac80d71d13be425c45e90e531ff63fcc7ac4ef31e963fe4a984490a3563f609295389363254c220843713624e5c4d658fb86be52a44ea55b5a3824374899510788e24e5a24ec50510421274ada408b8116441a8b0d1611c85441e88397d931f30d7ca5489deb1ef0d7cc7b58f186be63860088023003e0064a54892ea20f441cbee97d1139d022e09798e1011623a4b8e893131e2213c40d98df124d63c61af907b214263c2045c35f062a022c88398f5235a63dea5489ccb1eb0d7ca54890aa20f04bcc6f408b825e637c0ab8315220e022c3da90a120f60d7c48198f1a37a421c91a58e78e6a09dc04885df0ab6639635993a711156386376850f2aca0d7ca54812f066a00440119063022a0c3c24584d71c5a05fc3b358df86be004401182ff2a661b3408a58d5897e61ec8cc93beb0ab1b34247581b88de4e6ac07c46f09f2188c204577d86365042b7ec6cd3185580627b952c9e4f4adc738c72126c537661838f268517374c6ec8287051639c2af1c50b2ac9567e107977ca597054c9659332a3ef12d48fb558f8bb6157c3028ff32981547e26c951e997f2e0465c98a7197d5566277951ca9875184bbd53c389fe4434244835f0a9d4eb627f8488a74713e429052b582364ad2932c61d2b1d493e3fd87da9f030d3c1aa8f7f83025792365c5df29610c2619383111efe0c240c9818f068e0d240c08f8118162ac451398df212e499445b907b0d96355476b8fad81a236fa365cc0712ae2554604954f0d8e1b2cc0d4f81a49e3e046088c17157228bc22e93ad242a213c83d84ef221605547d696ff182a54d431586c717fa615415d4f818dd23e044f28a290e3e13bc22e93a29f03545455995131f01493e38d84ed249e304455c8a2f08ba639c40d910b109a213cb7f87f320f65802927c6e92bc50c2618490b3064e0c449e18c0b1e262ac4374871b02aa13d492798d5116e2f3483d91472142355418187350156087c2fd830704a94f0e1848f7f064e0c44276871b2786304455c845d0a36213442787f320f642847d39121237a48d41388bd501fe1a9c9f7c30705694f0e7bf830927862acc84b9515116e28a483d81252d2205229e1c30923eb11742768e1daa26146a4b1d0bd212d224e18490b3064e0c4444989630e3638748b88e2d060e2f5270ec71b09da12dc36e845d2785258e1888c0b156263545e68959860e38b2449d0b3064e3dfc4ac4309a1663dfc1938309112625666028c112e7a2aca449d0b30612256427f8f7f064e0c444b181252306224c60598e11561224e44984ef096e1bdc22e8517109a42f49348e1c912712dc55c8aa70e3e0b64449959f0b3e60f455549638dee0c444b198e50dee0c44c78955924d1258e6058a270e3e047c93391f5117125667bf83270622302460b8c0f0dc21c7c25b845d278613bc55b4309a1660c9c18889590612302460b9097117a43947c08a2d024a05240888ab731aa2f4a184d0b3064e0c441848c07182a425c45e90e51f0228ac8c193ee861313fc19386c5230a52a41af83090e9234ac391948f303606a49e294c3128d0c26a54835f0d8a13fc18883090e1a1c4c80392df0dd61bbc2b48e412616258c4a398d511e125667bf8c0f181a0c2c36294a912b62564695981aad9b04bcc6f5559a17e3e02a18c60115594fbe55a98d517a134160688d04a6d3025ca1894209eff5dc47bf4b89a6d228440398b88a6d301c403a8a209eff0c9c1889369031e0d1c1a481811efe302c51398df24ca301c36692ed0e2655645c6526585ca49a47678db9117203549f74f7fa6d20d1c0c7832706223dfcc729265156a2ae4448946709d62aac9d98aaca4cb545460a8fad27593dfe0c08349068e063c19383111efe28bc46586e92bc6499451655e3a49e3b5c6df88bd01b2) (q (ReplayFast.packedGroup 6 0x24b44b6897b12ba336417f9533022a0abc156828319ee451446382f71e1933de67b8d2385ee3c5267bc15506be348c4718e751e1a3cc467b84f5006e158c17a89bd284e0daa66dc59f1e4933661af801100460bfca998cd78da604524dec71b0a0a0f1c995496d93a225b44bdc49f2c0125b646f82f706be004401182ff2a6604541568f14925b11fc4ad808b125a257249ec88d12660c54aa1492d929a11fc04595ed12a645544d784430b3e3d847a1847704c613e4774824304825c4a461c08500e63532240c1252bdd11fe4a6808b12a6441c8ba88f502aa1414008801f0032435c05c847f090226dc1e384f3118602c48e089db26461e9c38d892d12f620f40c8808511c201cc668448188fe004400f90d7017214141af893d078e230c17f960101fe13cc87087a702aa02c424091cd11c5230e86b849f06be230a49ed0d712a1230ea9986d3274111fe008801f21ae02e40aa8cd908fe230c4de871f062e5524b19915b2d6622dc4b682f504b6451c49e97d30605230e279815506be470499187a7217a552449982ff01fe120447291a32c01120617b8073240511fe008801f017205541bd850506be0d5c00c88c3136e27741e3843909e602c48e093230e3e1e9c496897b105e20f4afe8191083611fc2408cdb19ae18dc31a808511c202f42ae937f19a1336686b81550bf6336421b9099136e0f1c27992aca133435c4a883c70022007c86b80b90a0a188427981552132277c05891c1239a1e9a84cc1552a9262ac45b4cd98bf6435c0aa8621125e4264008801f017233644db5099925e004400f80b902aa426466cc4f3078e141422291c101621e9c66c883ca1332ff44dd954909ea42646d85175a20e2534045895306be0d8c4d488ff02aa45d44d79549116e41ec8e0980f134145d647f81550a0a004400f90d7134202e41e3843f09e6470405893230f4e1eb448e882907da17ec8e689ad234645d28e6c71b19ba20f28bad8b12741441e4a7895312ae441c47a84b52b4a213c83d8fcea20f25444a98957088223d40aa84ef096a1474427907b02ce02ac31184fd2e2543ee27e952c9f9f05548e04f0989fe122a77cc083077926d62368623307d26660558d5492331ccc85091fa893f143c27d872123464d8a0b6c35f06c211c4b72408b811625344da816d1232127cb8e89991df23c243768011003202144a984490a8a14fc0e9952708f619443b58f519e760d1c71e4f0992a611244b0933b126d3be624f86ed0a1e2464ab28ef9004600643b5832702593be624f86ed2182517a6e9d7510ce1262e390850f0a024d8a24fcef912320d7c24f895302da24646e9898b089212e4a89851c9df3262c276895302da24647e78dd2931705b4c7b891902da254c6e9898b1ea13a7e36690ec931705b448c90fb0116262c4a98dd30a92008c190828106120c1c29f80191df23c2415f81d31d3d3d4648c816d11ba3d44493441f817e1c7c20f50fb92a605b448c8dd3220e43ea20fc44b083d441e008802313220454883844922ea23449f988c6a2eb489442790a106be5a24868510791ba25cc6cd8902a1f705b4c7b895302da2464224971d12fe238c4c8951d1215374e47289cf0892374c48750af82ae56b26e9c15509de4854a8e884f130241ec0b2835f01fe6152147c01100460a3c8318114851f1bb4287835f0916135c9f898ae85170a2c6e98289051a0a3a7edc84d2b493d4696090ab0f6a25cc83d835f0d9a240cb48848e936b233448cc919136a0c244ce49b582da26444a98f511fb63d444da816d1322254c96b87bd117e425cb9089ce9fb7249c4998fcf889238727a8c16d1ea222344c8891912a61bb4a9c8fdb04d60d3c1aa8311027e244c4ab835f089202fca4c8fcf26513f6e29f89191ea23f6c8d786a70dda05b44c889530a8a19443b58311122642bcb908902a15f4b5c3da90a1246a5c844e64fdb8022151400f8eff25ce1c84112945f21765d0413580b90ae13f3e26b848a9ea32464183830b122625248558960936b0c7c19089329233022c4a9816d136a2464092983b131611244c88e1c936b262c224831f253d26c604085cb2a51267600f8019031e0494064818a933305b44ab4991930e240c27a98f6930f13b4c7a496983ee0794748488d82ae0554474416d8116254cc6f888d02d923264b493f3133905b6008801f02da2464092819111fa60ec0aa871f119225ec4c348c982da246424ec1912a5d05b61af816d295226620b6c0bf02da1ee441a87b502ae1c6c4648987078e10fc278849c91931c6c05f816d0f6a428486b89910896107cc1d84b10e1a232447e488daa7a637a34ac11b2ae9107e3de88bf0f7220d431983232e5e107a24fd4a911c5022e24f8695011622340ab8953024226d47a8917513613d46c53890a936b04844da8157062a26ec86b87bb04c627524dac1210a16055c18a84fb26c645d439089bd3036550cc7d49b18a1613ec9b1872131f124ae376963e91931a9c91a449f8d2a022c4468953093e048438d872d02ae0c54011801f02be2324aa181210e361cb4285815706be0d8c48389b5268613d427c87b51eba41ec8508d55235e02ac3538fdb0821232632b90d7220e24044d080bf268611144d887b9137a1e34ba0936112791a5634a808b111a240c2a4802325ae4cbcc04907305021ed44e7897305b6) (ReplayFast.packedGroup 6 0xd7ca9986a709ee142c011801f121e3d7436e92a502be22e40c988470a46511437e890108d64512460c8c111ca254c126808b11ae230c25f835f2a66336435389df125e18cc1728e62918323944a9824d0116235c1af80110046007c00c92b7118224c417f9533022a0ab406393b691cb0d7c46ec2ff2a66236607f86a711c1235ea3f960091870d7c46382ff2a6633640aa80ff0d4e238c91a84f52191230627d850b1e4d225e463801100323ed4af688ff228a230a1abc4f506be0d8c83d90a102ce4abc39a416d82da0d5c4ab489381fe417223fc84f20f60d7c46089ba86af23d423f824d12a60d5c27784b70892145c427907b109a32ac1af88932a3a42bc24088971183481484391bc912f277c498897f064e522c885894491272394287863511c613fc31bd79b1ce118d627784b70a2e213c850907b06be0d8c38d92551aaa236439a80ab09fa4ba21abc9530dba23d427784b70892145c42690bd0e3e1d4c31b86350cae224c4b084ef096e145c42790a120f60d7c1ab920524aa46f435686a90d4e1cd407f8607092221b427e88c10a5d224e23f848189fe0d7c008802311ae122a23fc16d12ae11fc126808b12a6120447a88dd0622224c163831f112d224e46e831111265fac44b48dd889212dc46e84ef0a2e2134b86891f112e262c6f4893291bb223425b923111d1225e87d891e912713bc2a6c89712c91206240824d031e224a240c99d049911fe0b6895308fe055c24084b72dad1206c53890288ff05b4126808b08fe249c288848109b21534a96447f92a6093404584b72b4a213c83d8fcf11d2144424084d908fe54b2240c48111430c9ca42447f82da254c1af84ff091603fc2a6843f08fd1536126808b0a220494bcd95ee88ff22344748927016222820b6c24d2a7a05b412690b30326244a0b6c24d02d605b486b847f003e008c0af850b06be0d8c1b0801905fe54cc27b93a119b20ab47ae834f025a20da23fc26b049911ce1318340849b11fc239894d0116254c12688dd0a9a23e64358859100e61ea2a6c4b70a92153429f85370dc20b7c18988f9118e5f449d9890b12024f0c275843b31c523e67c788ed08925c1c99a48dd91ba240c484893c91bb23e4c4d815506be0d8c46e82df06263e3c4a0825d06721ffc83d91c1136613f4b7790fa91f30d7c47c416d86be00441b0801902d924f61af801106c20064481816d82da11c477c4909a3c2580247cd8d530f603fc400936d091d237e1899684849b242423f8473129a022c4a988df1206241c131844b049a24041ec835f2a660bfc48385450a9214dc47c890b2c0218b436b8601118e0ab417b8f0e91f3098c1af953319b21b4c24f88f9121e0bac87b424d86be0d8c1b084f908d6102c1dd83bd081257c4108824d1da1237e484847f08e6253404589530022007c46f893d13862734225896b0d4e43b4c1b89b3017202c46c7496b82aa48d447088af01fe1ebc82e91c1136524f61af85490a6e0bfca99960101fe1a9c36b82ad11c2348c47148df929a242423f895300220d7c27f848b0046122436981150d4e03fc46f896b13b2273c8d1893c92d725ac3f2896d8ffe61ea46fc31722b65acc13188de92d7127c4428972921311fc239894d06be242443584ef109e41ec87080ff1e1213bc435884f20f6438407f90a102aa0d7c82e848f0d4e48d4496d1c11375242625b89072df2213c42890a1108e2424485955109da434435390ed1201242625b835f09fe1224353960688ff11cc4a6808b08fe254a468c0b9225d11fe1af847f13920bfca9980ff0d4e23444ed890911c313d48de87b111624342468ccd92c02127c8f089dd13a2098c38f83170c66454a23fc47f1212055446889db21f61c6c4db92f90876124c92a48d186be242427785450a9214fc29b84ff2306122c244897901fe1a9c87087ab0fce221223fc8e106be0044011847f01fe234427f88d799ae1222468c4b913b613b4b2f91e5121111fe1af848b091e242427484ff0d4e206cacb89da88e7022c23f892d08e613fc4b688d1139226a425a835f1212122c27780ff23ca5aaa468c94d08e613fc1af88d12306122c24480ff0d4e235c25b9607112a22743f290e510d6221447c48d788e613fc1af88d109121a9c24580ff2306022c4a6847f125a26944b982eb0dfe22543f2888491a3253423f892d08e6255c4a9808b12da12dc223851d12a6022c4b68447109e41ec46880ff12d6235c463496b89fe0bdcb3d88ff11af13bc87048d190a213fc1af84910d4e1b4c46882f7245e214487f884709fe54644b588fe91a313fc1af84910da6235c46882eb2d5925ae082896a92db13fc4e889c306be241c245815510d613bc83e48df85ee0bac46f918312ed11ce496847f129a256c045895306be0d8c23989c91352276c223944f0e3613b442790a12aa21cd44db85fb09fa11ec2044473811657b41af896d08e613f487d897b1342269446e82f71e49268627a886b240a213c353907b23ba12424bdc97b11c511ce0aa808b2bda254c23989a71a023d844d2859f135a268438d92f892db022caf6896d09fa240c8a289a308e63d824b6c96d011654b4463496d811657b44b6497b85ee2734b3d89ac92d70bdc4b9967b12d525b617b8953120623fc8a284411ec259ec27e8472925b022c23f95ed129a254c1af80110046))))) (q (q (q (ReplayFast.packedGroup 6 0x5d4c4268cab1cc626c2071c95b130e255c22e89911186038c4a880bb1a6a38febcd89b192c2180472749918a3613bc47a40e392b62644130893704b6255c1af83610a7e214487f80e312ba172c4d883bf119a56bc03484b9037a498c4a440e392ae230c4a888590f22213c412895b1322098449b898708ba004400f88f5017202c407180691c7e5d542404e3f92a2256c2a2853712c218b43008dd9260a45c44a448c3930e0c244ad899104c224dc4ab853f0a8a022c22f96db0c9e23d4bcd89611c7e257446188cd2b16522c4a44e3f81160d7c2e591269323255c4ad845d01160d7c1b08e6f12ba38fc05d88f513223934a43885901621e444a880e708be4f9271fc957130e256c0458d351f722544ba9884d10a632ac4418e631c7e2582737c98712ae256c22e808b06be5db4426885910a632ac3c8888311ea39bc73189611c7e02ec07280ab0162254422f96db24d61032737c08b0a8a14fc3278d352db602ec7cd89509cc75e6c72ad2d7122538fe045836306c210d47dc862f249625424c3c95712b6117472a895d1cc638fc4c3851a9c7f38fc4a6895b06be0d8442c88070f2239bc05d80e700d254dc1df91b10b9624da737c8531106256c045836306c210d469a862f0ce2165c9754e639caa25744ab895b129e273442790a112ae0d7ca54896109da554486889510d4e397627e84889cab255c71f895b08ba022c1af836306c25db442c88530f22220c72a842f085a02ec31780e70ce201a42cb859f0786253a72ac94d12ae10dcbb68859100e38fca9b833e9b1b256c045836106c610b429b94ad12a223d4008801f017211540588d8c9ca710dc25f808b0c02254422f84fd246e253a727c95708ba13b4726884f2142255c27693ea9c9b146c4ab4e3f929a098c4ad4e39812e1094c414e338cfe500a70cc31330492036016880c9c2f114c92a49a5806e269209cc4bf027138560508f7e921712f4485475b86421d6a701c2d33149380601b8e009bef1574bd94de98dda60326eac55f20610dae2b1836a9ba71a64bc749cf86c6273a69ad52b0115029e053962c9a6313f486d4d2fa6be022a68cd52301153406141964299ef022c8c649df89fa5ae24eec2672b19276e22592d293b31414afe49d18a025bba4e7d70f0115273625a96aa93935a8cb5e49c389ee585a1b5c03706d526ee3a9913930fd110637692eb1292251c4dd953d179a270c5e785c70b5a4304c0197d73026191c0e78b85178e2f2c2208e531d1a3b1cacf81e51a95270e4a3977f1646252437689c30eca48b42df8bd3178e13b4913851493874bac37689bb128e25248d78597301a270c35c864a938718bc5e584471ba526ee12d977f25d62c8c4dd8355032a4b5c5e68aa7195613bc4268877178e17142e58bcf04c22e124ddd77f164646bc353830b154e2f4c4dbd39525ad018e9e081d300c6404a4d9c20929ed26be37785890e2126b637785b50e2126a67138e1b03ee26a4a868d1e9353386c71381df1c11269e0c78352915b13cc45684cf099a457c8e048ad89e602c41f692ad105213444568734934b158ca0681b693470cac18483329343157c7bc40fb854603ec7f8499d84fe3f224c5ce6f03d2393a4bdcd19131625ec6fb498b83c2077cc5d498189fa5b7a4bfc4772a5e11ea4bdc1eb1c0525e64bc897b1f6207e40fb8d2e92f725e46968e8903f63a6a4bcc97912f607840f18d3e92f725e469881e91d9125e60ef81e703ca34d24b9c97912e637540ef81e71cb925e64bc98ad03d607cc74749799c9e39340fc8e5492e7075c0ee98c892d738e41f28e3292a727b49f98a62928b157ca6049418aba623c1b5493d9c3224f432e86611c7d24f670b86591c2924ce208847492632e6c54a8a132a2a2e82497c1bd0ba124b627794fe923f09cc18f815702420b5cbab8faf098a6272485c44525752426058890780e6343a480c833117249da472c6e1023e20ea471c489055e122a248d5f5022a124246bcf8b210e04e244bc15302e1224e16e964f277d18d616e987088ff12d4978882f1fb50d5e8659734849b168c8db416d89fa122a099d0bd2a99022e045813312b9057e184948a826723d44a9824d02be12dc0aa84ef112e111c28b884d109e42f483d88c102da04cc466916d09de0d7c0b280ff09fe18dc24886d3130104ce4a9815f112e05b427784b7088e145c42790a102660d5caa8847e86af04cc27784b7088e145c427907b02aa24b2099c4ef096e111c28b884f20f605541ab88e302ca13f427784b7088e145c42891ed112626b42cf91f7026659ea1abc4fd02aa1c6c1ab863482db235c0af895302da225c22385130116239487d847891cb13bc25b8517109e41ec46184ef02aa0d7c0b280ff091e1a9c370920520ea26b246bc95302be225c223824d02da144c46b82c70c6e140423c8f5091af254c126816d02be225c27784b7088e145c42690bd1182144c045830b11ae57b423d89af0b3e3cd246bc95302da057c44b84ef096e111c28b884f20f60554289808b118611e4280862b21ce5c4a461c35f06c20eec1de80812be118de287863691831c7c94a489782da256a1abc81b06ae213a0afc957049a022c46b816d02be225c66c89d4912f2394483415f82da0934045895311ae230c25f88c119b2242c38d815f256e22344748897120213c434a415f9216) (q (ReplayFast.packedGroup 6 0x12e416e8313292922b63908bd280c71c846498bd31d0e1c8419a830f19263a2426b88ad23422f34276872704f63c04092850f179e0c4c797875f00c645fc746c2bf1d493a1e6498e8909ae22b48d08bcd09da1c9c13d8aa701c6251c1898e8717a2467cba086a7170a0974abc4e8986260cd41948721066a0c3c7974e8785be12dca4a48ad992622b416e8a1c915b324c45689e702aa448c6f687fe915b324c45697d1179939c616e9838978f0b7c78a48ad99262a9c26b8521086e324c3908335061e39c432b8a1d115a3ed45e383131e5d2f1e1888e6f2c222f1a456cbc90c0222b2738cc93143a135c6498bcf21ae44ec5e48bc702aa0b7408f95b4866f0cdc78a4e6f84c62f3a031c59300c5398e1438dee9cab46f49cf8fa69ca71c3cacf82ca9c9f03fc8244e4d804600441af8115091506260928191031138fe9c4962a9bdb13d438a84d720f642840b291f30e65379e3e7848a9baf011cbbd4d9184ba2e4a3fcc7f910b13636a448f009b171ffc19f4d2fa6de12648664c938e420b4c393827b066a0c3c4c849cd8fe61ff23fbd07f0fed26c630092392aa12666169899184e63bca4c3c181033925960f194cc92c3002c112495d8b1e0744009865492a325443df495b8cee52b24abc20129ed25462099508929f15640ee857f0b5525361ec93fe92930e34044493d8cf6500a406c39b101924de33c89138bce1942483c20529e523d62c094d72d4e18f2468c7d32bae1222466c5a52979230e0e182b285e70bcc5ce47d58a6214cc327479188b2117464940198032007c062466d83020d24194433186621c422a6c54d1b163d4c1f18f568a9b15347b283e11b2915361ef83e51b1d0b2e6f382cb1bae0a4c6f64545a7be31c229fc64f20b6411a29bc77b0c11148e27c84fb2959127e2f0849e86631bb4198449fa9d21f54110442187262692147c64b25cd038e14789570a462574210843701c6259429f976f1299038e1b0808b06c6038c323843501761084233894f093e258423189510a4625741478957096e10dc276851710b21e4429b942d11e914de071808b0842119c4a7849f12c2148c4ae828f12ae12dc21b84ed0a2e2144423853700d201cc46681251f765a344a4449f8a6e038c045842108c62544008836306c2007c47a80b90162127c4b28647247a10d40c08d688a7f038c04584210a6e118c4a88467129e004400f801911ea02e40588d69031e233404289068a6f148c4ae828f12ae022c071842108c62544275836306c2007c00c8913018a10d4323854c8a470d7ca5480e301160a3c4ab836306c2007c00c8961093e259432384352f72031419398fd129a5f44466449f81c60a3c4ab808b0842119c4a784b5086e118c4a8951328dd1086147895701c6108424f895d272e11644a7449f8842038c14789570a8a152429f85370a46257c9cd845312a110860718d2f12ca0a3c4ab849f129a15142a4853f0a6e19b44af939b12a213ac461895d096e108428b48c38a9214dc2a2853f0cda5c744af466d81c634bc4b2828f12ae127c4a6808b06c20d8c216862f0e2e19b44ae9397129e513c42690bd062e1d5a336c4ed096e4f2c93c4523851e255c0718d2f12ca022c1b18361085a18bc25b9279117a4394b9d88f4893f038c697896501160d841b1842d0c5e0a3c4ab8523129e4e5c4ae84b7093e114c4a88d1912c2597c85f9278893f127c71e4523851e255c24f84591c79127e4e7818f119a23d4147895701c634bc4b2808b06c20d8c216862f002215142a4801f0a7e14dc40d884d217a127c4a7939712ba49e44af939b12a202e48df449f851e255c466801100320e3422c8073010a352a147c08b2c6e038e04580e3093e254423084f90a46022c071849f12a211841b184f906c210b47eb828f0a1a00644e78e8702fa139c3ae95e2893f127c461895b093e258430085370a8a0f64316866d051e038c1af801100321bb4af188d1129e0bfc09f88cd010a01cc6a748d181160d7c1b1801f1f6e58740be95e4893f038c147835f0022008ca9982ff0da6127c08a48c392ba256c4b086010a6e15141ec862d01c6022c008801f0a7e23d46c684650172253c2e680b10b3e3642336d0b301c50a3e04580e306c20d8c2a2853f0c9e10b4232894f0032004414788cd010a01cc045846112a2004400f88f501724752147c0e301160d841b185450a7e193c216846112a2006400f8d35018a00440c888d111e9038e4ad808b06c615141b0853f130e038c4c8828f12a211f42168e3f0c9d0a3e4ad80e3051e25944ab894f2a262732147c987132219b4147895c8cdb26444c3853f0a6e256c4ab845d01c6253c4e6885110a6220c46186f70b9a23d44a7859f12ae5e6c4b084ed061214fc4e68853110611740088019133219b4aa0862f04b6098449b893d119a0214ac5951b129124f60c7834d127a0924ad74999af36258405d830912ae253c4e688590f22213c83d845d01160d7c1b185fb133210944d8865d01ca4a1c05588cd08221364a4249b1a456253a4ccc5fb06be266420648c3929e256c045836306c210d469a862f2f360a3c4ae88c32de50a3ec7e828e918725841b0808b06c610bc87f91ed108e256c37b88c29323256c4ab80e3129e27344268cab1ca9230e72990fb1199038e4ab898712b6022c00f801901c6031469a8fb912a2) (ReplayFast.packedGroup 6 0x2f446f08f18919f055427a9655246920de28786ed315e1ce23aec6ed2f72393477c427d9b1a3cba011c063069608a403183270e4e503c13e947480231d7411b8837145620dc008806300461d7495b888d280a301a41bc011111a22b4031823700464adc38a9171144e04148b891bd0f5643fc09c8a26802320dc03180230eba4adc11b888d115a004446780ff237a1eac83d90ff109e23f4b348139147123f66248a3d0972485470b84491872529462048cf8e4e1c8426b904880231d740318023064e08dc39084d7002222c63938729219e508a41bc72704f61d7411b87210a7206a4b6286d70516251a3aec06300464adc11b888d106e1d74465940512a91d7626b86ed00c6008c19397b90e4e191c045875c906f018c01183272f72191c04586ed0e4e135c4a3875d9e4e433a39bc49b30c112461728f14804708dc44688ad1162008c2488737020a247c390940527b62dca39bd0ab140e4f7c505449189ae1c8411b801100c609ac393913b20923fbc23788371f6e3ec4b3695fa8047135c39082371162004444688ad09ea1cdc4ff8a3d2e7e28e4b078fef08de28dc9918a348023008c008835f09211cde11b88b100c61c84135888d115a1c9c394871509ae143c82480ff1f6e089441b8e9b0eba191c77986a72b0e46f439b87ab168643fc09c483789ae1c843939049046e517439484e509c2143c8a186d7219e43c4a1984890ed60034078883727920e04b9883769163018c1358727046e2234456871509ae393445888fd004206a40d688cf28661a9c48a873782aa13d418f935b0f6a41ec85081670e6e02ac2fd825291633a244588ec9820a247a744c6ed0e4e3a2438848b1a5d61c9c46590888b7f00249504237916216fc11b84e500c6228444688ad1e124f7c59884e511421c9c27092eb06c23a264889088916322b4446806309ca22842df844111622d0c0aa8ec891631104b9f8bd08b7f16fc11b84d700c65e5427288a10e4e3dfc493892311fa135cbca84e511422dcc26b979509ca228439093da914f229c91a423780c622b411b88b12156135cbca84e511422cb2458c8ad00c608dc85584e5114222c49ef8b30916322b44468063046e22c40aa84f50e4e3a227e7c0ff029e3794acf8fbb9ce60a1c7334e89a35e1a9c713923504f622bc71087af050e05924bbc15508ba3f6a494c4512fde55422dfcfcf00c508de2df88ad111a018c45884d72f2a1394450823712522cfa11bc8ad111a018c45885bf09ca228411b8b4112530c7c71842378e4e09ec44688ad02aa51d47168229046e386c72386691fb516fe456888d00c622c418887610b7e135cbca84f50e2a2f34bd08e490cc61974b74851a8b7f1c9c18888b109ae5e5427288a10e52311c4ba8b4112ee0484b9f8fb3189e03fc97585bf029e122c970803f262122c626b979509ca228427a88b10ec20d1c1a489291d12311c4ba8b4112ee4b5cb9f8cab189e21342df97249d13135cbca84f50e2a3d2476b865d0cc61cd445790e50a362f32494c72704f64352458d031116211744588fbb09ca228480989291d11404e38a917121562de2458cfbb09ae5e5427288a10e4e1c8445884d72f2a139445090131d113eee81884d72f2a411c744907502aa11746278ec99f7659a2744c4d71d923a22823c97508ba25ba818c4d72f2a13944508155208e3b2474490311fb625ba818c1552061411e823907589ae5e5427288a10e4e1c8426b8bcd116322c4824504789ae055427a87270e42146c427907b1c9e0592458c4f501fe46f43d888b122ba42ac5b94cc19982452c5b850319fb6404e8558922925342ac4944fdb89ea3eec28d4fcf89ae5e545e64fbb9bda213a6f3d5d71bcd22260aa810505ae22243d587e71f7646ba031c0630e4e09ec390830f21a93eee3538f8c9f7337b4a03406380c62f12316d68f0c593ede00592729f63561cae64faf833e38b27aec7b1116245727a8c07323ad0d861b0808b0032191c21a4f279e1e1b2438548fda1124baa446cf511e4e22b42728aa711fa22844468fb11f5e23c47ae4fb1a15623a27aed2eb0e4e4224559488d89ca3c9c47e88a1154e3d444568f5d1f5e46bcbdc86a706222ac427690d1115e439428a97cf02ae223447385bf15053ebe7cd8b0322962a227cdd3df15693d763b08f270e4e09ec7ae835306a208a4a3a4f5d954e3d747bfd0ab11593d762728f2711fa22847a888ad0e4e1ca426b8a7f1512239c47493df151a46bc97592e10ace3a2453d94ef068e530cc0a4f519e4e135cbca88fd93ca018c7ae8f51154e1c8418788fd11f61bb409787270e5216fc3888acd25c22a5c04482ed3169264616b89909ebb2a9c7ae88ad15624adc7bf4f8f85ae3e327bfd0ab14f93d7645684b91ea24e1cb954f519ea22a9a430c8610fa13d4655a82f11ea13d4e3ce87e51f193d4639384d70e4241247bd947a9e4f018c5544e9bad1e3c3c3454e898e4e5ee49758de926a522b63908ab709ca3a2445688a11d3522b639088ad16653c3e2b48567091122b64568f098e2a1fde18f87f722413be627284d70e1a1c442c18fcc9d131c847448a2c9d930d7ca9c813f09153a2676487211d123022779c53109ae50cc244801501e20dbc9984ec9915a3a6c95b8721020a247c5994e9b80c61c845f14e8f85e25122744d40511593a1e27788769927))) (q (ReplayFast.packedGroup 6 0x2564011415d80aa032c064815d290a5eaa011c023068a099c5c280479b9e011c88282a72061011e0238dcf9c46387c1428289050e38ac6fd95d71b9d413e27284d92811411eaeb959f0e2540c67118dfb0522373a80ec5012dd5404e25b930e9fb711742298bb09113159c1df4047808e5ed47f8800d1469011e0238f7b0a6a071a011c26b04ce0d44185802306a20cd48278b9105b21b8485988888047099c0118e309c8b055498e4bc381da2e4a011c35106420c7c5ca8b150046461a444cb8d11122e44b2d8b9297671bb40088766963f049cb764b17afea425a498c1252fda4882076c0ed16291fde1899121139a5f9a076c72d02d603b43fb8a9d17762c5caa38ba709ea0c7c58f88a9142e04444984b9fa28e3e9a58fd547174e0c7c07f8931936e1a9c96b87b5228e24c254ac57f247524c67d3827127dd1fde076973f09da0c7c0ab812115423ecc96b80ff0f6a32ac83d90a1109a059cb3484ed0e3648d4b9a87350d4e0f8c8778bb281db05ac54a80ed12622c7c5cf871b02a61fdc5e14b9f82a62e7c7d48bbe973f0c7c0908fb301fe5bf4366986b0e2646447224b1fa35e2c6e35389b692632c6c18f871b02422c7c96b87f71f661ed449880ff228e3e9c13886cd27dd2c7e50b8bbf0dd255ea58dc71b0fee418c5c24a95953a055c58d84ed063e055c8d786a72f9e1b3454a4b1b9f522a92076d0ab1636048458f84f501da2e9c8348f9901fe1ef445f954d177e1bb40838bb92c7e135c79386cd30d643048e3410784c65d0a076c1531f52048418f8fb301fe03b45d686ed2c7e135cc3740ed82420c7c7d992d70f6a451c7d380ed20f63554017871b02a60c0c655884d214213d4be890e92e6a434439a83e3020e156c2ef87998c0e1dec3cc4b1f91da23ac54e8a970e360c7c276934f213e2a94655885521d22a7a58dd0ab173613b49a78ba1125700444954b178dee2c5c58f8b1a962f2e7c58b8a9497873ea45d04b1789ee2c5caa38b972f2a44f45094b9f9786452c53d914b05b21abc13984f702aa13d43709149263a12fc18989fb2f2a2c6258dcb1b17352c7e58f8b9f27be2f0e9f08b20973f2c5cb9f8b9e96372ef48a58b1a973b13f498c4b1f963e2e748558bc29f7309ecbbb86a10e193e3e0aa97ce87db115430083ec9eff18aca9a4f5d8296053c092819c9e2703fcb81482b81621ebc415928d23813c2619f87fd100a3be685e90e531d13bce2cf845b0ce13a6e8dd83389d130a141448e849c9f0b6c3524e4d89fe580a6f0c6ed24213636976826d0d221c426b3c4f524992ffea99917b207d2fde0c8908e946f0154212888c946b0a94ad049778cb254024b5c55d00660d9a48fc65924fd223605080c88d4b1a9450a82df14351a9616e82e5175517be2ac81f51ef1102e04881db093d101635b86a4830b140420741838b0619f42028425308e3f4432880cb0a1e060c0c283af1f9211dc27c847a880b19f42c1888d012e28dc20286510c9e14342158763096510162058f130cfa10140c1891f0c920cba202c40b111a10142f7867d012e011405c9169123d1016202946c911b3c4c33e866d04de0844446491f8ca63f44065850f030a3f5480584b2919713f48b4488d9c7a347c06e8d688a9b13f490944298ad608342e8440b8816232c33e854d0b0619f4446864f085225ac465891f085619b44bb980b146928de02e901c911b10a4465891f085619f42c1866d0a66223451a897784de07541088e3d08a625da51ac30904ce579c1de85d0911b102c465867d0a9b103451a866d111910a64b5891f085619f42c1856b041a09bc2e88309077a55dcacf96fd2b61102e11f85830cfa179c32787630aca25ac48f842b0a1a038c336840b04de17441a28309077a55dcae091af2b62153c86997a508821a740a09412881719f44b588cb123e10a433681d504220914205854d12ee38f2205d12908161e4471e496b8cda38f44b583091196410c33e866d146a28dc206823d2bce099cb508888946f25ac2c1826720a525ae465867d0cda09bc0ea820d042238f451a83d912ed2236446896a946b11742298bf692ef347c71b8dff072b0e544d2479188a61e424b5cbf708ba38f2465cf131195102e280840a8a9b0f642a685e73081232e33e826f0422247c21584150b0619b4465896b0bce193c7f5964b1c7a116c1de8be892d710342a68feb17e9247e33e866d1fd6247c6028bff089638f248fc5830cfa24dc33688cb081a15345fb8bf3088e38f2465c66d048238b2456c74b0a0202e2446c96b1acd222622e8b8e906f080c81c43ed899e1344c3b83ec8ebb51ac6a3423782aa55ca031c6d5091900460088947046e0044b62888d119604140d481af1bca376a008c23700c61d744fe8f7f00211d760318011115a223427a875d22da20dc3578105123e2cc241bc1050f561f9c7c7475d911a004444488ac80c7004411b8063111a22b426b850f064e4adc41b875d26ea13d48b68f5d180d23f69ef8a2a906f018c95b8237144e22b4031823700220c9c28780e327be28ac3768ef92f71004641b8063256e2f3441b8011111a25dc456401180c64adc0088237111a22b40aa8a3b1f72311a41bcb2309ae1c8439388ad111a08dc41b88fd143a22b4446831109ea4d6c3da90a1270e434247ec4f5164628741888e4f115120dea3c8237106e) (q (ReplayFast.packedGroup 6 0x32d46498a62a19f4b7428d49c18216557a4d5c84f275d236e8d786c911b511fe4d5847f138117fe65985ff1961409e228851b109e41ec41290a1145a55bc35386010e6a595c8ce8365204d272e1b7848e91b7004497291af0d72433c4b788db139609cc0828e54a77f417446c90ec8dcf1b9c9dbcc9321922902373ccc90dce31329d9c2dd280147a618991e8a75f13bc40d8519096a296a9d0c0ff273f1a9c877537389de4dca2ffc2dd0bfd230e36888c2a7374bbc97686d921371a9c84d5335a66a2eda9cbd0fd29914e564268cab1f314e2637786eb24c92dd6bee8b749f23171c7c84b9584ba2e52882c155228e5894882523baa9a5d1445b964520f60c5c84b88b7228e428491d537f81c600928efc2db23bd48ee0de923aa617140498553759f1230f29b5c30d2a2d491e2309246a6cf1ffcb15535f85a63c529a9c2db16414cfe9f98c4aa67715a42e8532b85a65f6a994ca07141e5df4506517d8c8e45f2991c30d28154c865bc931d2e8549fe83d914724fd47e631494ce915b5d0c598407f8c420c340de826923f24f549fd809b115a14ec00481d300fd4c761318c0c8b7b14c42de95ae866f0cdc797410d821a616298ac46124254c46916861522854c1601c97ad01714be60a99086a5e322b412b52e987ea100427352d384a23a2412a52bd802a048c99852bb84a257e412a52af9222153a956d1c114454a963408675312e1482950c32911610d861b18360a147428cb2f529f85b6285a94ac3af2eb9493629e924ca51b43c497252878c96032a93fd0a1247549ee16d82d317353fcec008ff31ba949de26c818686770b4c19d527381da2ef2935c0ed16414956189833e8263443c22d8130a49b150c328524b8c56462a8f4c2dd23d24efa91dcfa72fc646f291cc2e9288d48de18d9610a4630f64a35514d85ee593c9f348df82aa237a445c15502cd1ad6a848555aa1e158213bc2770aaa1ad4a63888a8bff13d40aa871b0626448c3fb87fd0ffe1fcc83d90a11f4e0c0c6aa92350e6a09dc2ef80910bfe639254ac6e1023e13d417b81550e36448c18998d5229a1ff43ff88010206040413b87e90fe641ec850884721fe0b441818d55246a1cd48e18697009e024435685df152945be4528db0a02f116c48091ed049b12fc039916e80ef093403b9017103d47160fd91c49bb306f46ec946904a148be093814ca45722f48729752973f2e7c45b52258dba1154300871709e249ea910c00930cd48562328feaa42315042a386508bd31bb4a5185e8a41343fc09d51fb86120d3a8fbc4d509c21d228ebc41f25e5421e05f837b088a4ca2736c4631cda34ac84351cd820a443a458c8b12a7506ae39c86ed1bd2005c2a081ab001e06a438885d1010a084a09ec59f0c6604f446051bf9dae46ee1a48f2ea36f18cc4dd519f86120d328c6c21f2b4545d62fd8dd8a2bf3c546f78dd1052a3fc47a5433b862609cc8af833aa18b12dc8625171a2fe0cf426384c522bd45b691396f8a2d344fc42696f9093612648b9515f939a0c0285cc3130e3e42e285fc4ef275d156e2ad879986060c042ef87990ac142e60aa84ef21723874c2f88bf02ce201c85f47578eae4eba3d9c15509de0c543d9833f22be059c06f80d11259457e3d3907b1956213cbff5145861a5b1a89cc30b1c5944be0cc912984d654c2893c501061618acace510b80224b9230dc7173069183e307861aa20f02dcac8407f80fe084a882d07b2142059c39a80ab2b451a463488712a1f746ac25296e0a1ef0c1caca50e9909e5cea873c6e105ca560286dc3fd04b1434e16e831b09720cf486997c8a1ab0c8c0ab98d2a1a7131498a50c5adf243142394d8d8b8e3632865cf9326ce3a3a864c2d306265254891849b093262e43fe50bf81be0cfa3abc2632ced1b9e38d87f68dc71c5c9b584ed097242b4b2f9125109a213c42c86e30dce42f485088070eae36c419e855b0bb659fa468c8e311a134b60ee8d2ca15f0964127968f2b7d238e3e988e29e5b5d742c986f48ef313dc9908f0f17fd132695e84c90ef11cbe319871709e218041e397fd10462294397424d897a01dc12648d1a8c22344ad0848c8a9714e42a58bfe9e0f56ccb478bfe907f20fc457915c828f064409281469bf337e41b54e8980865dea733cd471cf607d47a14a1b94360bca51ece5712e5286e4e482e905ce286a179c9c9147a0bcc6104e639d123bdc73382931e0d37467318f00852f37fc710977721c6392c14b8dd09d133a24739828d1e59423e8478e811a5207ec72f509faef23b3a72bce57211e543484f8ecf03ae3a7284fc1d931b1395e7398e5f03ee077c694950d1cad42668478e731cbe07dc694508fa11e350c0f58d36a11f07c499f50898d1e160c3494ec189fe1c8c35e87489bbf3b146ef82871d81421e27094a723dd11062208a1ca0ff43f4386507d86120d4a83ac3092fe1414e1e794a69f770a546c1487b8bce19d443d4de59ef61a8c27f874492a302444a898009bb737947dd8ddaa0631c7c0ab832324124b02715d3c90ba5387e0a2803b022937d66fa8e1f05260a546ed4e1f9bd60a5c7394dfb84b6038406a8d5c9b9f3fbc27b850b220602142359631076a2e1417f40f7802a03dc9984b859f6e5d349f145cf8ad6173a1a8cbb3060e0d424acc26717190d5e0a481232aad0d1622e83568047) (ReplayFast.packedGroup 6 0x4dc26788a90f66133c09b88a92c8e5d0a454cb2d09de2c8c169917f165d1eee3649898899f04dc19a819d0f7622d42674733a4565532267c4cf0ea21ccc36688a909de424cc3c971514aa114c8768a6091531d4465a4733899e1d445ba86cd21a65f743a88b75220a43b42ff8a04899f1ccc45484ef1246133c8348f8901fe61ac65d44cf8d9a054c88990ed099e3e1453149238d9a33fc19a86ed315e1b248c790cf002e00840968cf70c8e4b9426b848d01fe41a2454d063199229bc18c84f51f12273445447339246418c50787331f524eca491c6cd066a2dd449189270dda1b248c790ce8f7704dc19a819d0f7622d6366811130a65bf40a792f719611eee4d588b502a60484b0983190f7522d665788b5143232ba4d5c137135633bc64986b514112966c048c4c8d931b24b91443988724972520c6cd148129568898a5514f2515c52c5113a1264e549d750d3a1a62832882ca03096a4ca27d4c0ff30d62d9a65accb502a641cc16e8fa914dd2dd65038b7516ed43a659182d3067a20148728519096a2c9c6f086b90d924aba867d0f12c7d431eb8d8b5ea1532d9cb8d8b3aa04f0cd44954fb3821e26027d3c27921853cf68da8c4c9d3f60246254d2f968250145044a55863246b245ad093116a041c5394a198d9a22d46978f9920e632ac16d884d14325cecc3284b514a934be45a84ef204e288cc39906899df324c5064cb5899e29b2657c4cf144d29068c88fa6935704dc596455ba6023ecc83d849b21d1133e16e9072826f156c09b91a3200e109e8c294a900921b14aa58f7f135504de2ad8cd50ab6133c21384f71482435c290913b08d204dc79e86cd2a664bb41b28cb4948328b4bec8a40826f13dc89d90d7066a29e465d8ca702aa047c03984bd188a0c3c09b4a4194f2333c0aa826305ba047c18983390ffa1ffc40087e920f643fc69791c12266316465d8e9f194d133e2ad8cef09ee44ec86b8335084e0cac26783171e5e32bc366830e899f13dc2908469086e435c19a84cf148133be8548fdf248a4952213c42709ee44ec86b98df0dda418c7938011235e62f435c960c884f13dc28886ed1fb2418c0088bb30eca05ec0bf8fc9084e139a533c6a72555290627a8a6314ce055438d80b12556470428283c70d9a5ddc3d3883d061e29041398cee899f311426750b1aece22dcaa650a9aece1ffcbcf508584c63f1618b91529e8b04445fb4f3d97a628b4374850718063d145f74cb5945a2fbc5fd8c03171212f42798f3c995f13dc5ff8c9d9e1e1c4a64bd78d1f4131163668c31a5da463c9a5871291bf41ec85090852381133e27b852108d244ec86b84f5099e03fc08282ff186230f4622836511bd133e27b852108d210dc89d90d705ba133c64b8c31193a02c495581610d4e1eac3d6907b0fce20a43ff829f2c52477c70044cf823e0b7427a8073097a44cc90188930f361e74267882f20f605840588cae93573c7438948df816201cc25e909c8ab7156c46f89ab176f461407f93d4935726ac39698f7230a03fc9f986e712de098c8898c4693570c6c8c2929f01fe0b7485848df8ab642e42ad88df2476302246fc335061e0c6c99f84f50e2e5534ba288b704b64412437c4f521511b9e18d93cb067d17feba990cf1f8a213c1b280ff214221bc247455b8ab6479c37385ff230613bca548365230a03fc86790e1219241ec61e884f2e5221dc61847f786261fdcb4d97e68dcf17fc27791e7230a03fc9db90e126e641ecb9489aa8bff479c605455b8bfe32d43738125218e195c2ad90c917a9156e09784ef05060444b7e985306ca433c65d871b02aa0c4c89b8bb7266a09743fe87ff11be55e43f9907b214202bc870855b0e6944de0de963d24fe325c4278e86a19f02c489b9752a18f13bc7d3831321921d5c6294fa78d9a0444b7e98530296390438946e78bfe32d427786e70d9a1ccc96e986b21da03fc8f293ae996b17fc60549cdb0e632d22ffc5ff0dda27340928e9b00223e9cba092e517660cd418784ef2cb206046df935f30fa237c76b80d30cfe3cea7d3ce9b09de0c4c8648757179d273619a819f20c6596246dc0b111bd17fe37685ff11b60494ba08e9b24f659145d9831106721ff43f98c090e3644845e648db8626418c46d80110116191c97245ff8bfe0494b238c090dda3a6c097871b06261ad46239739139a448274dc6cd0222431cb7e4cb19c821c3a35ac3130e36055427a826311be1fdc19f80ad015e1ff43ff87f320f642847d38303237a1ad439a45ffac8e17fc536815506260b7408f83390ffa1ffc40087e920f643fc8e093c1226632cc6258e9f193d17fe27a85ff14d20c4c0aa871b05ba3a6c19c80b10ffa1ffc65887f320f644848709873188d17fe27a83ed062655e419f86a70ffe41ec87080ff21de17fc52e50c7b0a6487a7c1d0c72ea51cce05884f32ea63f1442780ff20f6209485091c1099e13447c18365091e1a9c366873318b2041453c443b8876433c9fe4ded899e0f146f684e686e30dc424743ed81620fb4ab953d5862e13bc38f985f21c14f2e3fe98d10ffd4a7e8c1918501fe1b1438f815506361ba4b5b9097253e22dc8a3830104e24daa8cdc4d902a25a72858d6b521620cf4252849923354f0eb479008a6e7461407f84ef26e64384531907b109e5f9428d845114e54f061898d2ea5bb)))) (q (q (ReplayFast.packedGroup 6 0x35f4afb80b118752ed60688d1696ef583c045989b21ae13dc03196a5001e22c24d5c9ab01c92dd676b8a5f81aa351a4d5c335061e2f1a4bac9ab181e26ac4ba819109ee297c88f86a7165e298ebb2831514c6233c65580d1112d297e0c880e5165e45e41758bce941f0bac5ea4a0981ca13dcb0f49ab92da098c0aa89ab062a0cfcaa187ff20f647045fd9481180526ae4ba8191166625b6072976712d926660729765217a5524517497592ea28a407284f7105525d64ba8a2d0d6a25d607284f7117f0bdc456d62b267a2002415d33d100261ea401c84727765a5c37f47bb91561eacbb146e789ee29bc5fe45378cce3d0a268c6d3061a5d6a198d8a321c10a8e05884f310560ce2072c4d101ca0a8c19887bb09a20cc427b86e7234222b2268c331054603a44018721019a41e4072872d066a13440c88f870a6e47845ff86bd1a022f4229bc0e9066a4c7429b48038e421e36186903a8a6f3e1c78a8ecf04de08ec1148243048207547398eb51e52360cc00855f0bbe02c429b87c88dcf0394151833106261e3413188030da65a64a9980ff06ca1b9c4cc480381ca0cc427b80e9066a3e1c5378cb914be366c61c478d81d225d2072c33101d20cd486b8313263a26ac19588bf067e22b44018191024a5b643c68feb2cca384c714905f01760324c238437047608a407280e700be38bc6fe8e0d0816381a45fc9ab01d20cc415190d7263a22fc369969921da03fc3738b74935703a419882a321ae4c7418984f7066a26acba191a1166126ae50490790e42435c4d58a0e94133fbc36998b107f654ca4d5cfef07b213dc2858f871e2a3b3c78c826f047605ec0ea8e7309ce37e41f88f1a92eb3334bec8a708f77429cb1b87bb032225d24ccc0e91972333453b80b108aa0b7494787ff06810fa607f961b07d122fe07483310546435c98e8a0913321b9a456c0e9263a22b2268c9ab01d23e2459842a381d2304c268833109ee46840748313117e28aa150c2a1054640fa52cc6d52cc5134652c80e909a23e245fc4a5996ee03a452c932096ef03a413188ac96eb0cc40748a77194a133c25e8c572d5e47a25b7d09716c742f4bb249ab81d226ac5b145cd9e1e17324c0c1131301282619890d701d2333453b8a0918ad299e467843f14cd29be058845509e658ac415c7ff100a41ec415920102c1298e18a97671b15296686b833094ab32acbb24a1989ea41ec850981d2105283e0cb907894130ba4082962b100243fc09a80731f6a32924bac33101d225d44ccc0ff2d3263ac5154975866213ec29084372c6e47840748a2b17f22fb460080b100e64aac0b086d30f562f4487f82e902691eee0748cbf062e13440a9968b112e1ed483d91c117f10cc6198899912ea460c3dd49d788b238724ccc0e9133205542778f8518262fe4877905d0d4e275c5f6499992ea0cd4088830f21c603a44cc8bd08c3f187c502c46d139a60fa4ebd0d11f8621da4e6c3d320ba0db4236810b205d26ae0749809187110e61e3843892eb0cc418980e91ce228aa493cb6b06f62d6a491c6112286577a45fc71b02aa13d416e833d099e1ff43ff87f320f6428418083031116639c86848a984c647c23ddd0c90f7521be10f82fc8f7703a45e84751896a2d6a398c6d32d8513460748b30899f04143fb433181d2301a18ec6ed0d921b3435c84d0826f582cab74107838e095a074c137099e041c3dd8c310d8a1a9c52090d70e6203a418e909506620c740a98e99176a30ec12e9158866330c43628fef08d20cd42e38331019659f46e140e98e621d4461886c50d4e3fbc21b84f72276290486b88a9117e0c6c437935316ba2c8403a825d01d122fe86b8a4118621b143988751115213cc18b939b166522a68548b648e6322fc4548fef1482054c3988b9517aa0c648ac48bf9152435cba08f8917f922a67f78a41166a1cc600892e50cf64baa268c6ed00225832266d8bf1f99106627a8e44820f133c09b88a90832041c26698fb09a213dcc2b873112ea380c4eb473189ee615c9848c511c06333a268c31902a613dcc2b91e718a2584c8ac44cd820e3e643de88bf09ee615caa689233012314a20ccb2f09ee615c20c98f116661b1498481af0352398c48a4419924613dcc2b89270d4e21bc5a382d309ea13dc1f6962b1c7e42a43fe87ff10021344266882f20f642846b391ed02ce1cc407f80ab0bf60bfc82e836508322d7a493c4f509ee142c81f953301fe0d9413183ed0dce42a45a3836d05a6431cb1587fd0ffe2004417907b214247b48cd8161233a37b405587350bf6106620c931516dd106622d837b24ba106406786590741248e27b9857204d22a609b84cf0f770cd4c5045ff84aa0aac12945238dda528c29144cf826e133c2ff87bb1152479c8c280ff27aa43245a347bba3ce461407f87bb265e29623ddcb3f26562dda2ffc5ff20c61eea459cf9721fa5cca3ddc7bb1153461407f98048f77461407f9183176e4ecc50745ff965a460c65744cf826e133c2ff88a88f671bb488587bb1bc117fe45987b30bfd22ce2ff8e9f124629644598f3c92475d0493d90728bff2cb427789230bfe2d145c182d306364cacbf38f8301fe20145b2905d21ca21dc5ae45ff89de248c2ff971b166917fe5a3831b0bfe42b4a088b3b0d4e12d48768b389247442c5d9863f0c860c441b090e89153) (q (ReplayFast.packedGroup 6 0x1c6c35646e781ca0b7c074883f179a13fc373483f81d22f340748c09107e448a442c0e9181520fe40088470ffe03a407286af2d1a20fc25d8be8907f13d46b388df01fe41745fa480385be43123ccc8f901d2289a356d1bd1aaa48d439a802f0d5a1e623fbc4692a951c0e12198cc89a35b2c7f091b084bf097c26845f782f248fa268c2f5232658ba20ec60f08110cc693b91a085471c6c41f40e981ca134407483310546460c0aa9549083a22dc83d91c11792460c86b8e6e89a31c0c2fb826309a2054c07483310546460c18a833f0ffe41ec8e08bc88e0713442fb815301d20cc41519183062a550ca408bca8bef0a8c27b84d101d20cc48c185f723c258c47da8c37314e30fa2fbc0e506620a8c8c180e909a217dc9ba87031f1230da381c16b01d20cc4151918301ca0cd4b1b96410db23e247cc8121184e627c61945f7a1ae52046158175187d134607483310546460c27b80e50bee478438184d11f6a2cec16f8a6e8e07468c5a045f786620a8c8c180e901ca1c0c2688b3905be17da381c0e906620a8c8c1833523462d1c48a89172e162d02074c0e52c66602407446e794ce1ff440087e9108e1762074c0e505d613dc0748a6f09a21b9c7da8b288dcf03a407282eb0bee1b9a2ecc0e505d60c4c3fb8f9301fe4a0c94b40e989ee03a4b188331054603a47da91e109ee33545b48b6109e602c421f888b25561eac3d686a70fce20a4b148365091603fc44240e981ca0bac19882a3230613dc07485d92c6e52042688b6116b22df427980b10e423e7c44593390f4e1eac83d98290d4e1fa43f388470ffe0c4c164829b0e065ce40e481b1163a096c10a45d9854633540458331054613dc19a88030652176459a4803a3422cba373c4d1164d186696382fe8bb32444b6044d199aa0a8e2ec8331061a039469182a309a23f7c20e44d1866217642688a2e8bb3176430c86e71006039417b84f714de2f22401c2a30c322f3a373ca1d0c33200c08280e50dce13dc30c82eb0bb258c46f58fb70b7e59b46c180c91b72098c067923890071b9c2ec80e509ee0bac5378a228dcf133c44f46199282200c15185d91282186437380e505ee0cc427b80e9138628247cf8d831e4a167c0588c26941329bc61e46e785462f3c30cc9411412176430c88030dcd18664a085d906621c840668bff0d4e1862373c0e505ee1b9a504c941020a039417b85d905462faca498f50928328742ec889f01ca0bac27b85f714de294244fc2a3145117667da85d88bef116c50445d981ca0b7c2fb85d88c33039444f8f8a8bb30a8c07282df09ee148421b83d906621764390924b2eee250430c8f1492830a8c51d8a091465186619a8fdf1d9e09bc11d81d51bb639cc6fc860d890e3c6a2fbc0e50bee200489145f789ee4cf22ecc0e505be1b842ec962b0ffa200485e8847223a425c52d45d9947658cc53942a381ca0b7c27b83310a42429c19a98a121ae44ec66c872d0a1632fc390861917fe1af43699777317a270cb6896c10c1a5834188817b030205fc8a184e70bb217dc15148cd867a3f84bb442a3886e233405882a31ab2096c06a82530d16342410788d0919b03a40728a2317ce195c03988cd04d2094c34587d3041e34f46a08d0900662502466c08911a238ac6a08d091a7e23346924cbf866232fc677c6d32a4132fe27b90d72276270c65f4ccda5465f0265fcd83016226645fe49c389ee509405c8fb7138532e621f916a978f0c7c5e34cb58b0218f2461c30d1185286e19a8a1a92ef154c4bb4cb1866a393a20ec41d01c932be21f92d891f323e407245ef805617ba4b5c3e512d510163758404995b0a94ad44ca5805a37da64ac5591cb1324e022989481d31bdc0744c578c8618fc323808b0a9d314e973863f0c865d7c0459080986312ec93748d7897e235a600c0a11f012fb63779280978f1c6c72d4bb7895a446a5cac1d51d4d239625f88e496ef63540724a67b0f6039248fc57d123d298e22292b4941f34446b180d51a091eee27b825904a2026cb364331a1661eec99783309333456c07247bb93321eec0c88b32933342c4198c331182e0cc43dd8191133213dc88f86a714c62cd24ccc0e50662283c3dd819106622662530c69d209126668bc8b3492db3df4b3647bb8f7625b407297c5145925d682e82ad21d925b63dd8331182d1eee530833112da1eec401d7c501c91eee07282f7248a0d0c12d81552ece1e745ca87bb037a2ff405891c1119e1eac3538803207e165c07f821d00d204d23ddc0e505ee13dc4c087bb277e200c5f885970f465bfc966496d86622662471c0b114cd1d7ea30824e8bff0bacb33433192ea626c4b683310322583c86b8bb6866325b44ba90d701ca2fec2798a2d097e17fc07f83308bff03944ba90d72c1e626c4b68335178e62847f7843717f60b7c27b88e30116142c03197c32d4a2ddc2ff800f062205fc3af90f105465d749e4825b042e36422ffc975066a62845e38b7702f60c4486b989b09ee5a94007903f0d82270c03180e52c1e3fbc21b896d05be022c285960d09ce450c81585eb0bfe096c1518bfa978f25b44ba989b2c1e435c5308191176f2ccc07286e11f123e640908cad313e3252530c96d12ea626c86b84f701ca1bdc19a830f28860b7c5db8fb7254659b469c8d7d0162036c530914d19292ede17f89c30fa6) (ReplayFast.packedGroup 6 0x8147a182571d4a51ac2bf901f1b7d2e76571807313e52e0e75285db11e92dde1c6847496db25947524b69884a3f4a5b2c0d901aa3cec6a3808108f904060808b651561110e38f844296cf5b2456d4b659c5a06440c98aa913ca0b7478a4b6186262aa259ecaa914e70c5c55c4a67af223d0a50ac3132c2123a61318aa891cf541455c4331824a0cc2080c10111ce29f455888e914cd24068f88afe91ef290c03a8a148ebb1d7479d48e791ee04047168ab114fa24044738ed69203096c8df83231571239e3ae8f3b08d2239a3aec0df01b203843ae48e791ce29f247bc101156223a653e960f11cf032c6df8491817e2aba080c491020229ca463d68713e90406248810111ee2ac459e88e7118e4cbc487890d2fe6240456548c7918e2314bf9900691cf278447388e915225fcc5afc7f114fd2cf647b849114fa279459e8ab896832c243198afa967b046c9148ab49677539c75248f789220404558975b09f618dc59d93490d8e06bc462899111ed2cee78a8ab505ca27922f6c5ed20562ce6826822494cf0cbc7978315862a2aa2248c49114cd2c7605f8ad089230404a3f8ab08203299c2488101156126f60ab89bc94cf0ca470c8f2e89232c745338a8b150a2a3c4f086011e8e17a42488a8c963b2adc5598aad152b588caa84a73832e38b2538c4f11b6129be1918c8e94cf29bc5388aef15162c2c5338b0c94e32ab455b89e514fa2ae496093932aa11d766df875d1b0d29be5378a8b265e2c32537d431156d299e278913f22dd2986815901a8f073c5473d981503e2539c6a3472b8f065372155c6670aa66222154c2ab055212322fac5f50e55294603f84f309ea31c251dd53306da0d94632845b11bd085e10b955091bf01cc25e91ed21fe237a502d09706422e7a383d09706421c1a45dc07f01622d2a3afc2a71bdd085e89f88a483733ecc5024103842e06e43af8103179a22ecc76816b06420ccc79749d9819e361a3afcbd5020706e47648102842f06e408181c9025e133a081c2170ebe040c0dc932f13b1282672b8bc293b3313413989d919920c2c7dc8f0093b342ac62647ff82a6606210bc75f020606e4ae78217061663bc3ff42178ffe0c7cb5489d9042e4cfa051c0a32965276679e8c4a92e32984246475f8392040e0dc8971020651fc803875f28fe054c4ec913f0f4e4ab24eccfef28fe435c23089d914e2475c53249d98dba4b0c512475fa8fe28ba2b8c75f0ae1227e1928faa899f05acc5041038206227c4ec84cf13b75c7498449d9a14e05ac0cb489f80fe227c61081212c1126ae7f88dd0933301fc5eb4971837225c44cc953d117628b24ccc1b912e254f45174971820622ec39748cdb14e31e245dd13f2ec9222e20f86332686276c252883511764a6a0dcc1b911162334b66897130ba2c8a4b8c12f200e25c4c2e8b3092e30c2c1788f14919b0b3446681b8928301cc0388ba2927f31e431989d8922f632c2529056922b2f7c3198bda9213598c945490185ae3c52466c7f10205222e0dc88cd11165b3247cc0ab2319237e936910e91175dc44458b45168e1c5c27a88df16820fb459d8fb529024e8c59c8b3d086e132246fd89b025e2ce403988de91175dc447c8b83020a24245bd888b1f6a2d94058845502c21e9c4808b6d08ca0dfc7de97a31b1d240622a86330e3e5ff2445c90916f62e0c082812f16ba2404039948111162db2484d0d7313624065b280b1025e2d740398ccd1386343a47cd7710fe213d447c8b7d07da2d9c7da8b5f097a05548bb48f989ee04bc86b913b16ce2d7c66689c31211237e86b8b3b199a270c8ea44438886132246dc0f12865233644f82cc899312f437484c88e5f01fc5f1443d887a1cba264c63306f6132244fd3f30205222e31986531be64a8c6a84885aeee50d241fc6af020a359c44a879d25311ffe66393f318911e7e2cf84bb08b61b748db890106f604f48f680d507491dbe03f8bde899f01fc9f9896685a354b4a5042cd80fe2f1215cc07f17c109debb889fc837306e460593f31799072603f8bdc837306e4a9e81c9145d085e35781a683934fcc50e41b980fe06e40e48b5527e62cda0e4c32b00fe06240a88be52fd22f120dcc07f14624fcc52741a789ea4542081c07f17c904060ca8e2c81d301fc50f40e58f3e2fba03fc8f901d21cb403f80e5097e0bdc37084cf023e299c18988cd0ffa20043f4884721fe0b3416886e704ee1a5a074c07f01ca12fc17b812f01d20cd437084cf023e2ddc533831301fe040408187fd100223343f4884721fe1a9c16682d1034e1b9c34b8271039207a4027859700d21ffc41f81bd0572085c1208229033e338c6728dff1ad2383c47281b901220d6c3b7483f80fe03a4072893f152a2ef23ffc07f01d20394625897115291e660df85bc8dcf1b8416f870480ff01fc85c807f0f321b9c8c180e513320bd437380e9171a30240de831724a21c1e93f88b68dcf039407496bb13311ad61958f1880ff23e403f46ad837a085203fc07f1109176622d870680ff01fc3cc85d9230603a460286b51811176607282df01d2591c1a187fd10021fa442389ab179a13fc2ec44e98156165c5ce963a80ff039416f86e70f3203a435691452fbe1c84274807f17ea591446d46ad8dce0a0c32b80e91812448c0aa83130ffa1ffc3f9907b214247040aa80e509ea))) (q (ReplayFast.packedGroup 6 0x348c2f743b19dae0d6c080875d1a8e144c6f58c4d1e850d6e1d88f471b0e210421783b11b0e3d1c08085130b4e2ebc7a1835b1cf6082c01e94b51e660f9454d8be7071a34f25f3c08700b2217e75286a983ce3c521adc1010a2610bc2d38baf1e860ec46c38f4706b60e345f783b51a7a3cca1adc513175e3d0c21b847d0cae19fc7a48bd50afa176c0d0855300d26004a0e94bd2f0e1efc3e484b51e661dec422946f007e492442f85a910a23d2c8f686a9073e0d6c297480b87661f4a2d3c3b11b0e351c68b8d4710163d0c2d381fd1e29169e2d3838d1e8e202c7a18553085e04042898e331e92362c43188430afa19642ed8be708f2105431e4be797ce10ba2d3c42f0762361c7a381010a26169c23e480b9016351c21783b11b0e3d1c080820d0d0e410c63c8ea507663ccc1f28a9b10f3079478a480b8762361c6a3842f1e8e040440585a718f1202e21783b11b0e3d1c1c6880b19ee3cca420cbe91e75191633d8868885f3b5c3ae842f1a8e3b5c1d88d871e8e04042898259296a3ccc6808cc908f910be42083b18c8a3d1c0808513045608f475b8e7b0c7251ac01c8b9f01724c1404e88f51e76312c1d88f4303ba2cec43c43b19e76040472083b11e6610bc1ef844915d5312e2298a9a91eb331c6254639847a39ec1158eb70a26351c31c8f3b1b1e25143df841311ea024c6df48f5847a39ec4a287c9108a1efc20987cb0abe08ac75b946d1c663ccc7a48d670f8a11f4752838d2086362c7a1464591ea00e476b8f470202144c05c809b04a219143c8875c91eb3b5c6a388f50086253e05c80971c0523d66a38f471dae39ec0f689450f9221143e388130202144c128809b017201147998ca51e7623d47a48e071e86199cbc8894f01aa3a9471c8dbe9c0f24f4701c0d51b7d23d66a381ed128a1f2442287bf0f96157cb4a80d51d4a36fc8108f432f22362a43cc5591e7636fc7a4865f082e17847d1887910ce2f542be88f50b563a941c682052f5921962ac857f129e218c43287cb0f82072c0008f789bfb4f1c3df87cb08261f148228ea51b7e0824aad4df79cf63b5c28987f51e8607bc11c8eb708ea3d2433b847d071a0ed47008f3288eb1fd47a1855903de11d41c683b529b63ccc43287c1278d11d63fa8f430cc207bc23a9887082a3ccc7d1965d278d1fd634087f49a4715640f687c9108a03546914c4d9cf615646a38ed703da11f433b8f49189a3cccbc894db10ca1f040db4deb9cf63b5c6498f330a261a0423e838d03da3802663cbaf17aa3d0a625c22b1d6e157c2ef8baf1e86312c1c683b51e6634240db8f490f9221146c54c4b975e3d0c01c822b1d6e11f433f8f490afa09a4aad80871b7e016480f8ea4975f1a1c3fa479183aa08c475b879117073d0c5b6c1f91e291e462ef83b91be611f423a955b00b2195c33d84151b7e3a947a48093249e32d2322cf471dae144c2bd8f3b0cd208c475b85df0c8a0e343c88f430d26154c6f08fdb04023a923c8cf3b1e8e39041078f3307be2e2a322c5130af63cec3c886931896083c22c8bae8af73b5c7a394b51e6615741188eb70c8a0e341dc8deb1e8636fc33380931fd21f5c75288670b5615ec4ab464584623adc76b8f4708fa11d420a8cc71b7e2e0c0498f430d161f5c322877512ae2db25c1c657041e37cc33d805917063d226f9c0392a1537b61ef89a49bd73d1c7a185531dae199c1188eb70bbe37847528e391e921a2ca6d857d08f2218c20a98449bc315fc2d588450fa13646a32847c9b1f39ec5e78d469b171964a6c4d678cae1a1c33f8f431e920e6ca6c46399cf6351c5e7855f1a8e25143e4877b08a6117411586390c0d358e22980b29a2f033c6df480b9a8e202c73d8d47071a04042898d171e760ecc7a18e67019e36fc7198f490cb2507268bc0dd1a8d0da675b809101a236fc68b8f4929ba1f5c7fb83689a833b5c6c380df1e7534061c68bef0aba25ac40980df1a0a03444398f3b012236fc6808eb69a7b25ac40988730aba04042898d0512ee023c7a48e331b7d34e664a81ef0f9221140688d23a9b636fc7a48d178cee500a688cbd50bc239e40db4d099c66539c6df8ea503ba14ac3df81b69a0b00cc7fc83669a030ee451b8f4312ee3d2267fcff51b7d2f2665f81010a262f247a185ef0f7e104c0678dbf1c6608b47a494dd1d6d2f2634281010a2608b475b80cf08f236fc2129043179133de73d8d4707ca269473381db1d4a339606790431b7d338e73d81b703d707ac78a4cd99b0e3b5c080851301be11f479d4cc99dae040428984751f5a331e01e805528c6083c043499f84025392434c583041e42d2420cd871017036c76b46398bbe3ada2d3c6571a8e040428980dd1e761a1c33f8f490b4e180e20a84748b4f176c7a1857d1a8e04042d38f330fa639ec7338945308a1efa2d3c5db0afa154c01383e507365d244cf880b10262104421887310d218e430185ab0b4e1b7427681fd0d524ef265fc091045a3ada63cc51308fa037479d4c4b9e763d1c34983df189531362b792be9897624c7994c3f87c60f847a398871e6530ce3418f42984f105c57c4bef87c60f9479d8beb876a3cca5f4c3e315592f9e1348a9297ab07cc78a4bcf83e23c525e5c12502952f267a4840b1d49278e4f1807315312e8e1378349302a008a5cfcf471d6e177c0ea82110416) (q (ReplayFast.packedGroup 6 0x556c6f9838d076e3cec79997a7006e203c1b3404da08601e46df8f3b208a3fb4bd340059cf6157c7a480051b0e01347528ce5000500162af8f490006001475b80251d4a013602781db0b0240dc0e54025a08636fc82287d70f862f3c4a240058456000e1cb8e7b1dae00947a181ef000a3cec001810107b20cda012ce7b1dae04040128003009a001479d83691d6e0c6c76b83ff1d4a075c33a858307b233f420380391e6606dc4d287bf071a14acb028dbf20164a9c43d95e70dda3c421b4c0051e76000c1b48ed687ff160c4d9436984720c6a026c0051e763b5c001836900990e5e0028f3b00063b5c1b4c24b063501360028f3b00063b5c08083d91cf601347a181ef066f037c6c3840708423cca026ce7b000a3cec76b804d046703646df404d800a3cec76b8f490006009408083d9009a3a940eb80df1b0e101c11c8f331d6e26941c68dfc809b0134012400580060014012803d0202100c6c383fb1e6600cc1ff8ed707b208cc7a4867708623d0c2ab83371d6e02440598d050f0a0e343ba899f1d4a25946df8425254e11ec8d09156866f00941198f49000604042018d87071e3b5a119c003000a04042018d8707f63ccc01983d9066e08cc75b433781221cac0594005800604041fd8f331dae169c0028f49000604042018d8707f63ccc01980251dae0f6406880b31b7e024451b8eb6800b000c08084031cf6361c1fd8f330066009476b83d9000a3d0c0f78661192a1f1c3e087870fbe03440598dbf01220cda002c0030202100c73d8d8707f63ccc01980251dae0f6467187bf0f8e1f2c3c380d1016636fc002804d1d4a075ca69404d84125eda001ced7009a3cec001831b81be361a001cf4708ea3d0c2a98ed70cce000c012810107b20c6c7a38f490bb6013423a86931e763b5c7a18667004a000c08083d906d225dc4368843072e3a940f18cb5088a247a1cbc0551e9200f41ec85f6809b3d1c23a8f430aa63b5c3338003004a04041ec80531b0e01347a4899f1d4a078c2bf83b11d6e0e3e51b8fac809b3d1c0808025000611d40298d87071e3b5c7a1866707b2176c2be897710da1f2c2098843072e3a940f189650f8a32d40e58dbf1d6e1054026888c872f00f402c8201010d0e3e0128ed71a022faa029cf471e860f641fe80530aa63b5c33383d90637267c75281e30afe0ec41188eb680a73ccc7a38f431dae33e467d8f490c063a940f181a30afa176c1ac85530cce247c4bb8397071e21b4438877b0f96210c29788670fc6072c31d86e50e3a16a4132831b00a64c949334603807a3d1c76b80590bef0804043838d16da247a253c055010d11d60128003041e3b5ca798ea505860094001820f152510c61dc86448587077c78a40039dae000c16186931e8e3cec3348ab287c33adc1d8c5df07334eac3e842c58302579a001cf471dae0b0c79d8669020239ec2af83d9058a3a940eb83951e9203646df94cb1d6e177c303886d10e2104c3e19509000626821cac1d70abe5e9c43688710f961f0ca69800113410da67a48f3b020236fc2188c2685870b0c12c42c5aa1a0092161ced71cf6009408083d907fa3ccc0758f4303de37e2075ce7b1dae01e475281d71bf101e602c82091be500960128d471dae0d6c080802b880610ba012cd471dae10bc76b8d4706b63d1c08083fd1e6615740158d471dae0f641188eb70bbe00947a1866720325d1a012c02b04623adc08080b51dae351c0f68f4907fa3ccc20080430b0619ec0158d47005a157476b810107b233f406a8e2d1b7e20dc2128ea5009e0784012838d1f6a0d9c40a878100f204bc2fb8198804b3b5c0158d4701aa36fc41b8ea5009e109433d802d06b206a48058f15004a025455580d507320e4467c8cfb058a0b0c2538835303e2aba012c08b034a33f4a8487d70ee603ac16080251e5e01747e884b283db0ff4799855d07b25ea443688710f96104c7fb96952e8e3a947a18589040608c475b809319fd00ae6a38ed7020200ac2178ed71cf607b41ec8403080e3cec1ca8f328057351c76b842f1dae351c015835b81c23cea015cd4702020f6476b8f471cf600ac0f689a10f8e204c1fe836b1e6504061ad8369047e11d479d8603071a39ec1ad83b106d209146c38031197e04046b187850f860f847998e411e8615645ea94b887c3158c1f08d048c070d6c1d88369048a361c0809887187e3ccc56e8457072630cc57744759cf60ec4080851306d20d6c342847d076a3ccc5d78f43048a361c65f822d1d6e34246888f4886d33b5c3ae8603071a0ec423a94b51e660d6c1258d8700661fd47a185571dae0404289823306d1180e080851308fa0d6c23a824b1b0e08cc75b80910fea3d0c08085130cae19dc7a494dd0fb61fec3018fa28feb11d41ad824b1a820d6c1d881010a261fd22d3c7850f86338a23aced70eba39ec76b83b106b604042898df71b0e11d41c683b91e86156469c44759cf604041d8835b1bee361c76b8513310e3ccc6718cd90f82195c34086770fbe3d0c7a480d103de36fc23a83379d6e38b470a833704c90ec61d885a7047e0d6a2d3cd470b4e3cec4208a9b81ba361a420c3b1048a0d6a2d3cd471cf60ec41ad82451792361a1d8cd471dae10bc1d8824b06b50ec66a38ed7076210be06d8d8687633b5c6a3835b02020ec41c6875d1cf63b5c2898deb1e86) (ReplayFast.packedGroup 6 0x96406a88451b7e16acc24979083733b5c001807f0b021c246a387db0cf63cec06c8dbf0cf63cec2c1979d1e662cec2d3803d0352000cad881b906aa0d3c60082c504a906e633d8f3b1e8e160cbce8f3307be01fc49d81b917492cee7a38e7b04b237b41c6955a8fb73b5c32b800300fe1a3c7a483b92f7636fc253955b007a0962384c65703de1aa67a4867b06b516061618ed68843401442b43698e1247fc1b44037806e1604752825b04de008c21091be8b0300dc135800300fe2e1a01bcea5006e096c78a8e2d04de0b048df4037806e361c7a398151d4a16043548f428b03195c001807f1d4a1a1c33e8f3b1e92089c13585810bb63adc048822117ba1f6c22497b0967326843a549b38da61f3a3a7c4d70e9d268626b92b2933f136497a41db975201fc54f410198fe01fc5804037806e08f45d18ea508423cba01bc22b047a00dc33e867f1e8e3a9475b8e7b1e863cec2ef857f03ba06d4080901f1e6651b46df403784d6000c7a38ea51cf63d2403f8b8717ba076c0ee8d471e861a1c01b8f3b08a62f624b5cbdd12af01fc55848e98ad6404242fc5df0fa11fee2bb804b04d2071a3ecc7d90ff63c340ec8e7490833ff44bb48379a8a342c0698d148ff71fec3ec480f9392286c1768a4a8ff7079c0ee8e688feb16b44ab45598afe15642d4941b29711f8eaad84672f311f667518e5103e63a523e2cbf308922fd23c3c5631b5d1e162f992c48ee715fc2d4475d81ae36ba395c9f900e62ba238ec14309651b964748ab28ceb1ae438640a7814e2ce22fbd651155110562fb84148cdb13f478746458b06162c388463b8ad6403a301c511310117de07080db1b09169e2c1856b0ba500160028d4501b234522b1c49114f903b60768aa2866f031c19b90148aaf015c041814306a90cc60c8833088530ecc7f744159a16037c6a543938726342c0688d148727035406d8d5a86ef015c0414369810e609c044433780ba031a0f7d0052d2904061c98dec8003040443688710f961f0c0db89a11d420004a6941cb8abe52ec4a241018abe5ea2013c38d06ed001607080d51b75000e0018027047e001400187831cf6009c002800302020f640e58d47066e3adc1228d87006207bc3c287c31ef206dc2ac8f331e8608441db90228397000c0e58ea506d23cec06b83971b7d0da673d802702020f641fd84031e66361c2b183371d6e07bc9eb94c0866f009c1168002839739ec0348005004e000c080858f126e0f3c19b94bf03a2081c7a1822d03963ada19bc027000a040420190f31b0e0cdc6df4027800a000c1b48f430852009c20a44758c0e3fec81644298852040400180051e8e0da47a1855307b2009c6a394e7041600f4752857f08ea3cec33282271d6e177c80f86071b7e21c402a8867010e0e342d54475a9ce3a9410584751b7e089c75b852f8bbe407a23ac67f084a455cc23826f064e0572013c4751d4a000c00281011e8e0da47a181b51b0e009c21483d9044e3adc81687850eea215a23ac101000600147a383691e8606d46c3842903fe40e468b442986d23d0c00280031cf610a473381dd167510a60808003000a3d1c1b48f43036a361c01883d930021f1c3c381ef01663adc046865488430b0478a44159a8e539c42f41b5836a08f473d41b584563adc2ef83d907fe351ca738ea503ba539c752857f04563adc2ef8553203e36fc02a9421084a3cec332860710e21f0c43381b531de16a21ffc55307b217bc3e387c910261decba386071e6619941fe8f3a86d33d1c0028003020219f42c183691d4a0ffc6c38421082a000c3c18004882b0404001800506d23a941ff8d870b0619f47a384151cf6108621482271d6e10846a38431076e1032210c10107b2009c2108785205910861c68ff712d6037479983b31e7510560808003000a0da475283ff1b0e160c33e8f4707b200c4c0087c70f0e07bc0598eb7011e3f4c6df84250a990ffe7a3823d0f0608f473d822b1d6e160c33e83971b7e14ac3df8945036e351c7998211076e4cea1cbcf151c5a19b41608f2e86d30014001804d840e541a002c003000a08fc0264337819e351a18dc1ef27ae52e20e5c10107b217bc3e38787102607bcba38f33080e361a026ce7b000a3d24001810107b209141168d871d6e32fc2f0982d03dd00167a48f470bb6000c08083d9000a3d0c2be865912ee21b42098843009a072c6a382271d6e4114a6e863d1b7e024420a80552842361a0e5c04d1e9204041ec897710e61e1c001810107b2089c75b823d1b0e024401380b2809b3d2408083d912ee21cc3c388710f8621b420987cb000639ec2f78d47009a3adc8228dbf03de361c0e58ea503ba1f120f7c0312059072e102805528425b6caad404d8cb2176c73d800302020f641158d8717aa52f2002cf471e92000c08083d9000a08f41068d87009a351cacf82271d6e0244a6e87d90f0e02cc01780331bde3cccaeb83b709fa447c044404d800608f46c3810107b2009c11381ca800b3d1c7a4800302020f6473d80051a8e00dc6c38031009a072ec178eb6809b39ec08080031e923d1c0028d47006e361c01883d9120e01346df808f01661e143e198153001013610880550142579444696db29f2021c04492910d0e42441374037842239ec2af85db07b208ac75b804d1d4a160401b8dbf302a407a01bc55f00aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ce75b8f471cf6094412b855f0bbe0004119860707b23c54161826e8397072c1ec92208587000c03f8f47000248846738f430d1207cc47a8639174d08ce7a4886d10e2104c3e190451b7e410c1378f430d121f8c2f78d4683731a64ac341a380be0604ae84101830259ba002c005094e34ca075c203077200f4ac4404f8372346a01bc1a3106d000601b81d500063d1c752807f0002040476b823301d6361c1618f430cce217c6df8c01009d0b0e7a38ed71b0e000c03f81d501a236fc0508259041e351c1f086551e9103ae75280eb04620852075c09b1dae3d1c16186570cba19a47a48f3b0b062da46df82311dae324c79980d51a8e253407542c39dae07542938dbf058630046a3423382023b5c001807f1e8e00dc0ea8eb70bbe08cc6c394b112a2104c73d80db0fba351c132820f0a6d08ce0808eb71dae000c03f8ea51e8e00dc0ea82331e8615fc2a986670726217c1d88d47246236fa119c10104a23a9476b8001000601fc7a3803703aa083c6a3834f0a5a0f841848dbf1e92455c1ad41018002099c01b40019d4a08cc76b80011b0e03446df876f1e2900060008f431e8e08cc76b86671d4a00dc0ea8395072e15ec3498f3b020208c47a38ed70cce154c2bf8eb70bbe0ec42268de0872f00041198215006d0e560008233043600da1c9cf471dae199c001807f084108ce7a380011e863a942bf8003006e07541198d870726082c73d8f1530021efc13482570f960e5432c86651e923cec51b94d51b7d0e56c0087c90ef6154c2ac81010df602c4a5e860b0bba422a1c9cea500023d0c2bf8f47006e07546a383931e2a0d9c32c86651e923cec1138eb70a5e36fc0de84252f1a09e42c043938466361c0008f4300063d1c01b81d51cf660043e482570ef6033c6df94cb1e9202c44bb423380023d0c7a38037046608ac1348b9f036a3d2432c8050846708f46a38f431d4a075473d83670cb219947a48f3b045606d47198eb7046636fa1b3c26900a100067a380370002171c2da83971dae0d9c32e86691e923cec1ca825904aa083c5b48392872b3d1c1cb8ed706ce19a479d865d1e9200dc00085cb0b8e0e541078d470a5a4df46df452d81aa3b5a1b3c0370002171c0284001806e0e5c76b80011b0e0964107804f81b6351a000c3971dae000c7528f47006e075400086570cba19a47a48f3b0b06324c799855d072a083c6a38fe51e2a013c016838d01aa36fc5b494031d6e0f642ef83671026205443987810c126244160875c872b324c79985831dae00dc1288b691b7e38b406a819f1a8e14b45b24001800601fc75280011e2a0e54642800300fe06f416c8c1e872b083c6a381d51dae000c03f8f4707c21aa2000cf471d4a3b5c2938dbf03aa39ec12882c31a8e51ac1ec94cb1e9200041ca8c931e750b0e001807f07c23d240708f3b0cf60b0a293c1d50a4e39ec1078a5e8a4f000c03f855f04ca1f843ef87c30eea2124a6081b729aa351c799852707b239021cbcea5006e08446a38f15072e361c0678dbf0edf0b0479789871c590e5e01b8ea5072e083473d82111a8e3d1c0ea8dbf046608ac75b475d857e3952384c36d19311ace62482e51471169eab487648aaf139c05286548a571d94b969142894f1d74768401f803e19521efc72128150b161c6847c8587160c5b442338a561efc4a241b99aca033c6ce41a3834636140678dba8347037406b8d5a80a31dbc5594037806e3d1c7528ed700a206e47a181e303460b0c01e82331b0e09546a080d11b7e28dc2538f49071a2fbc48f42339dae3d0c0f180511e8e199c0d182c30aa615ec1188f3b1d6e08cc2ef838d1bc10b0e76b81e31e8e199c001807f1cf609644328265071a1f84aad877512ca36fa0d1ced703c615fc6a382c3085e078c0278f470cce250c2a9857f0346010c11885a71d6e1d1c7a585df0fa22f04b6e98888587351c7a38ed70cce0b141ad41b9806e3a940288ed71e8e0b0c0dc8d4707be2e3c334865d1e7610c47a443df8372351c7a38ed7058639ec12c83df1e760ee464993051e6614b61ec80ea87bf08cc1c683b71bda3cca0dcc05107be1bdc0018ed71e8e06e421780e11e7601fc16183e11e9223a41d98f33005a15741c68e89008608c414185a71d6e3d2c2ef80d51b7e109423c83d906ce204440a888f0fa214b435941b99dae0b0c0dc43df9e8e3b5c00182c319fa01fc2ea838d0e12351caea83b71e763ccc33483df1bda2ea45d88e7b2522155cb6947099e8e3b5c00182c300fe06e431d8f4907c319740f741b99dae3d1c73d8251128a1efc3e5969501aa3d240708dbf0b062da479d40519dae3d1c32b81b90dee0f847a186930d1615fc2a981e300a216a46df88630f96104c384893b146e15ec75b86cb1b0d1c2642b8d4687c33b5c001807f0b8a0b0c1f08d470fb619ec79d870904aa0364a658dbe8e133cec76b8233aab608ca1f0c2c30e110e3e02b90f88373195c76b81b91e861a4c34581e307c224ec2bd8d87071e09522bdc0530af524ee76b81e3000601fc1288a371b7e217e802896487c3195c0dc8f430d2615fc76b81e3058a351c2178ed71e86078c7a385530afe1a4c32b83e1071a16ac118884510be3ada1f0ced71e86078c7a385530afe03546df8d9104620f641f045a7946a3c542c0c2bf1e010b166a38f470aa63b5c73d85ef0f92) (ReplayFast.packedGroup 6 0x340a119c0dd1aad08b617186a4840f01fc55a41fb80fe2ada0f7c07f13c907ae631844f18dd068e03f8a92805701fc5554003805600040c1826e800300ac0c18d47000601fc00082c31b7e068c0f58f3b18be03741e18d87080e51b20f5c1a31e8600ac0008d470306000c03f82451b0e02c411f8e7b0bde1f1c40997471e660fec5ec41a39a8e00ac00081a31e7603741cb41a3841a39ec6a382c31b7e410c7528001045a3adc1228d8708163d2421283928057068c76b81831a8e000c03f802b1e8607ec5c3402b8346544401541a39dae351c00081d50466036c0708d871e7661241038f33071a092c7008e7a8307068c0c18d47000207bc1168eb703d640e4821823f1e923d0c73d85e1048a17bc6c387bf197e4e9a0f7c267034507ae1ca81a283c30e342e941a38346060e6a380011d4a060c0f086790d063d2413c8f4283c3060c32b8ea51a8e000c03f8ed703c207ac0f78f4883d7351c0c18ed7000219dc1ad41839d4a351c00082390056060c7a181eb1e9209e61168eb704f20e5e1228d8684f307a40008cbf093d07ae6a381e9072a07ac79d81e904f22e3c5c68451171507ae00084251c6611ec1ec83fb047e0e3479989a51cf5060e01582391a8e3a940008397045a3adc0c18f4903d6091400041eb9b0e102c11f8e7a830700042b28d471d720e4c43d8879084a07ac1af8183126a4d5a1cbc02b072b351c1618dbe8727160c49b42c3800209144ec402b9d4a351c001807f1dae07841618f492d2a03843e68f3b0f8200ac7a1866103dd00ae76b81e100560002161c2331a8e3b5c1ad800101b653846c3423984ce08e213cc3d9000220347998407153508e66a382391e76038476b423984f23a946a3821b1dae075400082c31e925a543e687c1005700ac000847d07663ccc06d8d8704723adc12593c71cf50b0e2f38425258909e6133823396ea36fa103c40308f907b6642807f161107ae2f385832046194421583bc8397143c3b08556836b420483f41a582525e5a026c56500990406009939081d7003413c407983be078c7864053882a34cc6b980dd1da101368a185a6806f15b49c040258c4e4c42000c001004a00dc1138ed7009a08046a38231085d0136000802512ba000401b8025044e3b5c7a38f490cba01345c78001004a00dc1138ed700a636fcbdb8b8280a700dc01282311b0e089c0688ed6809b089c76b868b0d1e5edc075804c806f009401b80530be64fe2029c07900a6075473d8f47006e3b5c012800300023d240808f430d164ed4055857d0bb619742af807f04ca403460287e10fba1f7c27a87c310ce210c4248945036e362c31e97a9096a4272080ced704120d541a78d4701aa04046df4079806e009412c809b0caa00dc001807f1e8e3b5c7a4865d17be3d1c01b8ed71e92197402981d51cf6000c03f80010d1608246a388751289014e7a38037004a000403c825900a63b5c4ae8f490cba2e3a029ced712ba014a03cce7b03d63b5a029c68b0d1e5edc03c804d94be36fa01bce7b006e0094026822b1b0e00041028d472996345a026c2670002081c7a18f471e9219642ed82051a8e0754012800300fe09a463f822b1b0e52f4a0e83d9071a31e201bc001004a25747a38f49006e014c0268f430cb209ac5c7404d8002009482189071b7e351c11589d8806f000c03f8053170d00967a38001006e00940268ed70cce3d0c1019510809b009401b8f47000207fc0268f4929ce40e46a38dbf047a2762026c1ff0cb254447a1402584a200941338e7b000200941028d471d6e3d1c1038f430bbe000c03f825707fe18e45ee40259e8e39ec0008257004a3d242c7804d03a23d0c0da9220804b00dc75b8f47004a0002029ce7b03960002012c6590cb63d0c79d8079004a351a01bc001006e014c0d281ff0402068e76b8d4706aa0d3c2968dbf034610ba0d2c053006e099c12840539d6e000c03f8f47000208cc76b8053207236fc04981ed08263d0c3ee8b6d04c9014e1198f471d6e3b5c02985df034a000c03f8cf91e9207b47a185530afa0b0c5dc8943201a09943f087dd0fbe219c42e8843109216ac38c8fa302aa5ea425a97bc85872db476b41edaa220002029c2331dae07b475b800300fe3d1c0008255058640e46df809308261f7413280d901aa3cec6a3867b00a50b0e12a868b0d1e162403c8d471fea14b46df4233800200dc1358b8f1e2a54447a181fd29ea351a0f6c251006e39ec000826b171e072e78a81f103e608ca01bc001006e072c0ff820304023b5c6a3852d04aa36fc0f68e3906b507b63458050839700dc7a38eb70bbe000c03f80011cf6095c1288207040a09a47a18d4718fe0ffc31c40379d6e000c03f8f470002072c01b8ed704aa07b481c8dbf0126104c3ee826501aa03646a38f3b0862014e029879083db072c01b82551e2a000c03f8ed7000207b45d481f903ee08ce7a194f31a8d07b67a480431dae3d1c000868b0d1e01e46a381ed129d00de000950703963adc001807f17be3c547a48f470bbe000c000823d1b0e08cc37b87f51a8e00dc7a185530afa07f42d480b124f900de8218687006d08ce001807f1e2a00041198f4329ea351c0fe8b8684673d24001807f0b12410c343856b0ba636fc79d8433082e2f6a0e5cf471d6e177c0008e7b04ae0944119858f29ce07446a387830395)) (q (ReplayFast.packedGroup 6 0x3f6403b834721ae3ed4a40808b069606ac1858193015a04740b4824d15822bfc54382d7064a3c62126c44315222c4c8558aca82d32be45458ac5026b0b5c95c411d9f6a520427c8fd903260c2c056811d15fe4cbc543411d897a047c039837b30d61b34a9980ff0e260d948878597234a0e8a056cae715be2ba45418717017e42da03bc00700ee479c3769061061d01dea4090d7015a01dc0f789e9148e29245278a310c661d6a03bc0ad00ee144c0814077955252047da811d167a01da08ed0d700a102b60038f7f015901de13180772c222ba203bd23700ed02b6a4090d7015a03a44f489ef13ee27e44f982630c661c5c7e240ad800e02b408e84f5026a01fcc3586cd01fe155a09ac07f09f2148421b948121ae3ed46308c7730d61b3425e807301fe418438986d90b2e047c94284cb21bd047603f84f90a4210dca4090d71f6a321c63d8c8f18ca18cc1bd84bd00e661ac36680ff20c21c4c51d86d90b2e047c4199451250902b600390d709f23ed4a408ab7023a61ac07f8521086e02b456d872b167a19e208ecad52fba2c32056c71700ee5f242648ad080ef2b3431a8ade800f520400384f91f6a02b403b811d14ca295c08c830b256e282c0a98a7509ea0c1c00890870de20484824934301fe419a08ec077015a022c00384f91f6a142c7f790b308de064c1a5830b068e0464183801128ba1d9c3b486f30de217348248fb70b7e4a8c8fc978909ce0fd448495872b86094ca71821f10b6284c0b489fa80ef01dc003811d256e02b427c8fb51fde42cc21b830b068e304c27a830700221d9c3b4811f0db21bc4317904901fe4a8c227813502a605943d387ab2dc643fc8878c9a826b047c5ad8b6b0a5a249c25e910f0a0a0b5c3cd8cd3107501de03b800721660d1c1858fef023a4adc05684f90a160c1c00887670de241247db978909ce0fc446e4077800e0c2c601800721660d1c185834b1fde11bc21b84bf023a4adc04584f91f6a142c183801128ba1d9c3b486f30de218bc172904901fe3edc951978909ce0f1448487a52b0e570c5ae8b7b1642047c03b411d815a001c08cc513060e040a056c9e5156a001c18590d7000e04640568aaf256e111408e824d151504761bd84450a0a12fc08d80bf2572298c7df86f90f2502b600390d702323ed43ae9771015a16ac2cf901714c62a4208ccfb5155502b6543889915fd001ea40876101d21d8403f8be10ec201fc86b839d015a001c3ba8bda800f01fc63b85ef0a0a11141bd86e1000d02b63b0807f1f6a2f5a003c07f131e263403984bf07b205541868c1f020a61b409a9203015a02bc3cd87a1098220ec2eb8119023a0e941cf80070b3a618a3bfc30d02051d8686b8fb50ec22b4456689e915ae1dd456a476193ca435c1038fb51fde1d8421b84f905ee587c028476189f22b8c45f8ae4885701cc92d439780fe0e5a1ced481061e435c3b0842b15521dfc5248a4b073a29323bfc76117c21d8486b830f15521dfc3c1935518ee17bc282837b2eca33cc472478389f23ed429b8c608eff3ed46438c7b18ca1dd622d824d849a207c3bf93e68ec3081c03f89e509f220aa347c0730d1d10aea40842b17ca435c2158fb50ec22f8438d8fb50eea1e0c5248a430f3e291a3c1cbdf0f06405c5ed478398ba2d8c4604781a7ce31823bacacd13d22b4480b8ad48edf2d9c56a4761949a322c6438c7b202e3192215d48121ae01fc7da875d1fde10dc3b087170ede10ac17b915513e510ae03f842b07c11dbe03f81ed168242123b0c07f15d227e45888aff161a093417b881f100e58aa3aecb0b161e2c4c57389f7202e2bf238cc07f161e2c4cbe289f68d53319463d8a6f0e3e055c05f8633236e12949b84699a12e31ca02bd10300ae021202dc71f0605015e02b805b1fb9105e18684168d1f0bdcb1591990d2d1a0e4f5897513d919e6b3982dd30a114de17285368c7b098c31e467780fe0644548963314fd18f603f89008c7301fc55343ad875a1c7209eca91150e04f4541460b89ee615a304cb4900fe2a0a303c1570d2917be1728a488bc35c247c34557aa660d94289810312ea17846478c67237a116c2ab45e196de28ec9e7455791be1eaa1cec2a109ea0fb446a88d3148a155c38d86e114b2167c25d845b12321a9ca99903f21860d9407f91bd0f5647b41ce837906f6291c32592468bbb0b6460d45db8ca634722ecca5525ad174e56482d9161d16ae5868a8b2b3227ca2d4cacb05e227e22d3c8c70b3e0bc455e458196265664547457d922a2f922bdc71f2d7d159606d8d7e8ab30c8c592453789ea0fb429b86a7246a229c455859f267a155e5228975148514de27a83ed207e03fc8de87ab0bb2527499e87ab237914b60398b5a883f107c96044a7840e13e4c3d880105be129a293c1112465129e2ec807f21d625d4541449faaa22bc2226c133114904de30090a1026e11321f3c3c707cd113e5a18c2d121631021f3d11507cd113641290a12cad10ce0ab9542885f1804538442b8dba552445c8847223a2aaa210c07f14e5105e03f8b0d161258cc56240bd823e0c4c1398f9505920bf424c84a124c604ecb109217017a127a20ac07f1559101e8ad8bfc87ff220433943e180fe456c5864397a2b62ba21cac07f15650e4e56b8b6f19150d6e0c892da858701fc53e427980fe2ae211cc0d901be) (q (ReplayFast.packedGroup 6 0x1fc5ec40298052144c0b98102805300a4859830b03263fbca9e800702022c3c4fa8b1115e22a3438b84f1015e055c3da869521422bec234849f1611040601490b30616064ca9e800702e6045c08084f109ee3fbc0d381b303d611a478385ab0ef218047b685a71e5107ae0f589f92c7227ba0f5c4f111321c6c0ab869515fd06ce53f89e115220bc425f86dd2291069e23884650b56069c0d99225113227ba0d9c4f10b522bfc67989bc834f2a1c9128a90820300a4859830b032654f40038100822f42cc18581932a7a045a0b9c3070051045e2c089f6820327b457a8af311322a12057c19325822a32014c02917c2081c014c0af0a2604040148adb022e460c081411795b6001c6398c8f1fde42cc0c88b55314e31f42348237191100a608080af022e00a20b8c1452f8505a605887a710460584b0c9628822f460c85384fb0dba144c0818abb101245cc43e849b163a576cb1887f7159a167c56a4029820202bc0038fef216600a436e851302062b3c56c8abb10121c5c27886af20d6229441790bd24f2045c56684bb265a2464568859f08d22b5208bc47108ca1dba014c0af21663fbc27b8101000e0aa4150811105fe018cae48283032204bc19694eb1a9237c473e8f031e3207c401481b30f2e1582080c279015e42cc08091830cee045c3fb88a9082d045e36e807f2c6605c2080c0af216606440038101061e0444be0814b0c36045c914811c82031b74859819109ee3fbc003847108ca04040b484f1061e0c5c84d911e82d301fc0b4811c82e34b0c560413d817e5c9a080c07f150a2bbc0b98aea815f04040578c8d0e3e141c525800718de2b5c27980b102aa47043d387ab0f6204f40f58c6300e605c41868c21199a270c0828cd111be134c1b283db2a661d0468641718726323209ecad709e63fbc21b847108ca24fc0f640af8202287c05781010a260c340818abb0fe22b6a057c101015e04f456d8c8f09e60fb46448fef11c6481a09ec6dd015e040409e8be30e363fbc27b843702e20c0c0398325034e2b52192c4f1097e167caa88919115e415440e8c30860713c456683ed18c105c621b84f70e3611a40b880731552069e05888cf1432205c3ce8c3082e32b344718c5c827b2f8c7f7847108ca04f411b922515a104f656a88e318ed02be0578101840e07bc17b800702020c3409e839700e633346a1413d85ee13ec8f088ad07c104de27d850b286640fc3a2800d0c2a2e12080c00705ee101c03f830f0e323fbc27b82a9086e04dc1f097c522760e5c39587a31a862a9408097c330d209a415695fb17fd04de09b9366815f2f64003c1a700fe001cc60948117b60e741bd81a700fe001ca40808b09f2148421b98c1025e04f4376832502a64b443d383a3210e004414192eb129637a438a80bf02a6142c39c90f106224f244188171022e451c3dc937106020c0c41a863124ba130c1e5816702ca088405785548747069c7da80073182266209ec1a700fe04f400398c117c10e761bd81a700fe04f4003948109f2435c8d098c11f6a32141ce985700210e7603f8c85169e318463b86ed25f10dee0d3807f09f2001ca4091a131820dec5a6932f18f90dee00398c109f2468486b813d034e014403f851306f61dfcc2b830e86f732348eb8b50864b0dec0d3c00731822aa4a408aaf064a55b419280bf034e04f40039481011613e4290843721ae63047da81ed120a2b8c376815725a2421c3c487270e524d8497592e1153d069e00398c115520c94003948121ae6304557805102e62ae209ec1a7027a0e7403f8007290263041d193e118390e8e7da84f93182148421b80bf04be02fc03f87ef1831069e186800731820c3c1d1839d034e04f403f84f9000e5204c608fb5074a176463d43a580fe148421b83a50976167c5f184f527b21c6c91a8919114a1b6496843a580fe176463243a3827a0e7403f84f9000e148421b948121ae63047da8c6118ee02fc12f439d827a0dee03f800709f24684c608b24834f04f42898103073a04f42898fb509f2001cc6091a121ae52041bd830d00fe0e949ec83a318fa5cdc0d343a380fe1c6c27a8153074612ec2cf8919246a129492c88a4874b1aa464743a398ce222c632439d800e5204c6090d7027a01fc63b84f90a263ed48d0837b00fe58e4644437b80fe18245a68b4f16aa1e7c0818717061a047212fc37b0976142409086e10f263efa09ec13d000e6304554413d8dee13e4003948121ae4684c608fb507b20e741d1872d027a00447cf83a514fa18ac92586a704be0f142cf8f6d08661b947744433845208ec1208ebd1d023fcc6c943c59f3a2af21d2ca8b15c62be425d80bf2d3d0e8e1ce800731820c3a1cec00709f2435c55986f72342129a192c00709f2468453e413d89f2001c29084372902435c8d098c11f6a04f418a832515fe10cc58643258dba0c940b9863c864b4b0c57c416995fa05cc0b4413d9516098c09e424d961e01fc64541ab95fa01fc63d4169990e01fc585411d96a601fc54741199b9a034477840ad862653aa03bcd891e9a037c76c400789f23ed400390d70a4252047ec807703260d2c1858347015a10dc04581ab023227844fc89ef13d627cc4fb86330e2e02fcb7189bb1116229436c84c72e221c32056c4f9000e3f6403b834721ae3ed4a40808b069606ac08c84f9000e) (ReplayFast.packedGroup 6 0x29ca9e813d005204d400880a70616583c04580070a1602fa09ec0a7026a00a43768bb3027a442a05fd0b309ee626c4b6854b06960d1c458853520923ec47db95fa814f01dc01481350022583c003850b03d60a7c05f80af1fde13dcc4d896d02d2085c376910b2e82577c31f867f11a2029c129425fa0ca225a05fc13503d60a7c0148077000e02fc0b4960f00fe629c5ed4169b136583c03f8b4d0c1205a44179503087102feb07807f18d22d2c05f8fef313610dc12f8c5a853f468c18741eb853e02bc03b807f005204d400880070a1607ac52585e109ee626c4b68c63199a44c20f5c029026a004400381eb061d0a7e057807700fe00a409a80112c1e001c28586f71fde13dcc4d896d086e0c3c666829f0bc204dcbbb91312ec228c209ac3070052418c03b807f17c2001c014960f011604d40b584cf09ee0444c4d80632b96003c9504135800e01dc03f830d14a200a4b0780af055204d408e8b4d117610fc08882c2855302bc03b807f143e00a4c4d807700fe583c1548c5d02aa3cfa154c077061a1cbc7f78437000e294415492ab055a0b0e17f83651f8220b43d88d54855302c403b4135b00e11c409a421780fe2332057c007015e01da080c4f107cd02f68f3802880ef00a408080bd061601dc95b821704872ecc1a390b2842f2b1c58790ab151904f61a38feb0cf61c4205ec007005201dc080813d017a24ac55a40bd842e090c05e91e715ad02f655391a309f6479c1698b0913ea11541318313067228543fe880115ca1fa43f9882f21fe58c405e8afa8487479c578421780222ad40f5c4fb0c421d14972954b18a619fc00e800f035206b405c8252827b01dc187410182020c2c03b802902024adc003813d03d61b8410b82d904862f1c55b4243951e13c48a484bf2a7a278210bc007005201dc95b813d158a29fc54a8ac883d7001c03b802902024adc09e960f03d6085c24887ee842f4adc53e41eb94fe2b24560815709e21c6c34a953d13cd04f655f8af322962a12080caa9000e00a403b830f020213ec37b8aad027a552c21b82df042e090c13183430ffa32ac15481eb2c623e7c66d92d715050aa613183431002211c3fe882f0fe61fa41e3831304e63e4c37082c905fa126c251870509a2106c90b85990c62407a121d3e11515085e5628a7f04c641ba09ec077061e468c2ff802902021b945b083390ffa1fa409e86e1219a279209ec077061e468c2ff802902022d8437283391002211c27d801113ce3e2c3818ece8203004427d86210e8a04048f0960f03d604f49f08a7c83d72a1c9f08ac0827b2af40ba8a7e82031a9c8f091a3155610ac4f24077a1660c34183802920c601dc0b58197020200a4003813d09ee044488f96012d4a018c360800f0c960ca4a38413d827a01dc0b58101000e11dc64880cb09223712080c307064a04f4554807709221b940b580cb156e04046d982431b9218041ca413d860e01dc014960f092205ac06583291c32370a03bc077216504d6014960f0116001cc03833123420d6cc18805509ae51ac44680c92f5a06f413485bd1246094a03bc1eb00ee04d41838a80826b00a495b8aa880ef0b0c0c88ab509ee20ac4f2402985522ae415490b305ba04f40038195072600a44f089ed042e04f4014819500ee27ac16e89e1000e27b409a963713dd04d699688390f7a4bca014c393026a00a421788a5227e0b7453e4029827a0d1c0ca807705ba001c56e8a8500e600a466683231a9104d609a813d068e065403b82dd000e2b8c5458b9d023600a45628ccd074504d61c9813d068e065403b8007026a0e5c08d8029073a3fbc666846915be2b0403983a386464d6c8188d3b0f6e0a1cc67439d89e21c5c303439785ba00a45af413580ee0b740038add150a00a455f8fef08d204d45754393827a0c2c55b4077855242cc1cb839300ee626c16e813d032a278410bc21713e50e5e03b813d000e54f44f6439380ee42cc09e8195061627da03bc2a900ed0dee65e98a716f501de192837b0e2e01dc27882dd072610bc21e88a5227e2a1a1c9d89b05ba2a2c3038af886f704f4185807731360b745478b0b02360dec1928afc86f711541e3863302ae4b3a192c4f72c6101de154989b000e2bbc03b9215064a2baa03bc13d3136001c57782dd150a0d2c1a3832515d63ef41bf84652f460c8c03b4325800e0b7420f8a8486071c6c181431595e6366c61d430382aa20f216ed771027905ce0b989e300ea27aa150c07f183a629c59b41eb8d9a07ac150413d827a0aa6289802902050a7e03f8a4318323174058810505ae0584955986d0f561eb435380710fce20a414f8e012c510a8636682a8805300a436682a10553001c27b8c9d238d0a8601481eb9fde54cc1d98712834f0b7416989e6827b00a40d3813d121a07aa09ec13d11f600a40d381eb93b600a415081a6827b0aa409e81a703d627948d1871f2e322b144548a7e855300a40d3812f0543401c0f5c30d034f04f40d3810103d62b6c58989f9161a098c66a8a9115b60c549f641eb827a040455b8aa915661134217413d955258dc08081a703d627e457f843f19aa2a4405f813d08e22ba4c59932c827b2bfc09e8a9083d707ac9978a7c83d7069c66a89e483672ed468741a7834e09e456d41a7afb22aa20b9c12f00e2278a08bc6870e2504060038aac815f)))) (q (q (ReplayFast.packedGroup 6 0x560a1e5c08b26810f160458dd8874b0a0c8af429785060a5a1d1c2831ca50e761418fce80b7016c1aa43979f6627321cacfb30c3d0e4e68c8e6c8673001c797430d89d610ea023c283008d0bf627b90488593001c76b413b82760bf41644307811618acacd932285fb545460842c9945204ee09d82fd05920c2440d88531106022ca8a8c152392553c1a785970bf6096c22e867285fb0bf42778891145d0bf609d808b061228ac8e4954f08ba42fc1a785970bf6214c12d953e8593206c42890ff225604e2156c2611421057e04580ff0d9a0aea09dc15f1452206c42890ff09720c2409d948b171d057e164815f05590b2616482fd0612522c40d885121fe13bc04592ff17221a5c034800285930a0c16442fd8d9a206c42790a1097254540f7955122222ff2164c02f145d0b0e18897a085830b0475242ad89de28b497f8b9285430294a59408b861a022c17e4279a4ae425a045c3070115090e172815d86423c62045c15d011505a638687130b722fb20aec15d02d209e40b4830717ca0576276815d00fe0c5c9a782a10486497c546424384860a86150815d00fe13b416442a1867204940ae831700fe0c1c38d8f092efa126425a8755117a43940889853054258f42fb42a1aea62b720aec30702ba13b470e845908a60a84566415d860e473c0ae82ad16a2156492f42ad82ba090e18382c306710576183833904860554156897502ba12dc1aecf8518dd0ab60ae84b72f5d0576088972b0d4e0572121c339024a0c1c02d816906ba0444c2998571d365bf4366814b04860dc44e58b1f09aa135c36c835f076a43f45f693890726124c0aa871b09da140c003832b192e0ab42fc862f0ea622dc45e907b2142208487281671b625cd41ee87c487270c84892435db0a65bf43e9870686730ce41ae816904f10d760b48339060e2f9219cc339062e0d7403f88f311de1b8a1aec4ed062e01fca088e1d096a114c3414339860e287c25c95132cbd0cd60e78a3c826f0d4c1888136864b229477c88ae839313648b3408b800e25aa02dc05b0116001c02d83070391016e02d82fd860e1cbc55b42c9af9a2ad202dc16900b609e417e833505920c9452081ec864b13b4be642fd80b605a413c831709da1d5a16ec19f1c35016e183805a83f7439485f41efa6f2597a057d07b2222059202dc169015e016c0f78a411491016e0fd871b09da016c59e92e30dd222dca3e90a1159a5544150c975159d016e141802f89da425c45b90a11b620c840aa914700b6177c83d8b17140a545438d8503282238740b381650926111c048802f0ac220843ca835c83f72b6c0fd8a41149d07ee0aa8c8909da12e440d8929109e31cc83d91a930d502be18380ae835704940c798f2815f13b40b480af03da224464440af835605a40579097117a439422e84ed0a2e12dc56b82a1149502be6468a4f096e24a463984b70e3602bc14f41ef9912545456a41ab82d20c1c25c965f109a42f484b8be482d305a40d581fa82d305a452081ee859301fcbe889f283df07ec03f8ab72fa207ba0b4c1fb00fe05a455a42c3800e067445a42b9896a45b215bc1250dda3a6a156c1ad270a228a154c1cd1d210a860038c8109da04441f690bf18de213c9c590ee83f70c1c0fd429f89da428a0fdd06303f5090e0d781a9056d085e07192e083f705a45f041eb81c643c20d5c00712ad05a60d5800702d2255a0d5c007060e2f740b4c1ab02d207ea0d5c30717c605a6b348859100e61ec1838aa9060e59a442792050d4e12dc83d91bd01fe05768778e1717b104d609a91bc809b1844026413dad062b4a09bce272f4226a408ec1f91c8502fe19388a1031e04940c590f506a6139496f826d0ed2191c0ae40bd824a63ca057c4fd27b1029e19383528117001c5584077add259a2014c31f1e31001e03b8029000e029c121400780ee0c2c03b953d005201dc95b808b000e142c7f790b309ee0d1c05380110ece1da425786f120923edc05784232f12139a057cfb708ee613c27380f32866387c24388890dad029e183807780ee02f405f407780ee029c15c93e1026d029e08e80770a1602fc27d8029014e0044003808b053e552c4b6807f16a22d3c45d80af169a11947cf86090b3e364a057c07700fe029c08e829f16a204dc0038029002202fc27d954b05b222ec057850b12da10dc95597771af104de08e80770a1602fc27d8029014e0044003808b053e552c4b6807f183602c415084651f3e364c60f96151841047603b80a7017e13ec014801100fe001c28585e1019a25b409b8ccd17fe1a9c09e811d0162360a09ec07f183628c48988c18826f142c27d801112da01fc2f09631026e1a9cbbb82cd2ec2047209ad0dd0271047603f8a4518de12fc0828f5326dd02fe18780a78052418c03b82b9014e05ac27b80bf2306149205fc08b00ee02fc397823700a102fe03b90b3014e05ac0cb84f7000e447c353807f136e31c2053c08b00ee01fc00380bf169e2d2c27998a12306029a05fc30d000e13dc7a2808b00ee01fc52880bf023a0fb45248135016258c46aa90dd0f0104d67f78437011601dc03f8c7701624aac6aa82ad0f5a0bfc41498c4823b13dc03f8a4d02aa47043d587ad21fe20a49f3813918ca03fcb1882ff318a06aa05fc00709ee3d14045807700fe31b4522853718e1029e1f6811c8117) (q (ReplayFast.packedGroup 6 0x9cc008884d109e3e143f9907b18de438431180ff089a43bc72696c1241e0c44437852a829314440748125027600bc1d1814922161bb4a9c86c90c86191c62b831d257a3e9a0a4c4ef029212d4743884d109e42f483d90e101fe461403f84ef090a05547c2869921de1a9cb9593f3191d052603f814918310f6e08883da874703a408884470d4e630c87783a2888f04ec07491830222111c22692050e5d113603f8c63049a12d438d8e17053e4e7c637444782221b34b7e985307471f4c15d438b80fe5cf464743798116441a1b8d53910a90ade277807f18c6275c6464149a7e6319a083c07f002e15044b3838b27e612cc376899a805f00bc09d8050805f00bc25b8155027613bc03f814908ba145c427885120f64284423810722ba0adc7c290e118e20c3607f884b261d0ade27791a920b9041e277802f096e01fc074813b0292117428b8851108e213c83d810702aa049437096cb172e020415b8c1b273203fc0a542b780fe259c0aa905d06da43b47d993bf01fe042c3538c2302c61bf431584e882e341ec8ee905c829313bc01784b700fe04ecb7b851710a247b4423884f214241ec083815501d204945e2915d02e2167c8ee807f2466052427f8167016231c20b8c07f02762f5a0a4c149029648cc0b8410781d2460c083808b01d2144c15b808100050ade017813b00fe21ac426884f0fe641ec8508be304de111a083c10701fe00bc27784b700fe04ecb7b851726ee213a083c13b005e022c03f8107080a1a9c902873117c5041e37b807f0baa3d0cb26904118c100be09d807f17c2055409d80e9024a13bc03f802f0dda0c348f3810701fe0594906907b109e146c85f844918ed041e18682b70dda055409d80e9024a13bc289807f061e3e1482e920d2856306c6388c6d0e3609cc85f845d109a213c77d87f320f609ecbbb830502ce14d4ad3903d06e2087c0558106861b0adc3768155027613bc03f96f70a36213c83d91e7235201fc09d96f702aa3e1409d830f09de146c42891ed109e428407481250a2201fc0a5806909660de418686a7246a319463884b5073e0d940b6430da1de0e8c60d42b7856e03a2017c155027613bc03f830d005e130c8c2972901fe11340b244c389de01fcb7b851b0f52213a242c279184900be09d80e90a2601fc18780031c5a051478a8fb91ba2307c612802f184511363d3907b217a213cba9869886df06bc0d482b2861b290407442fb80fe232215fd3dd1c4109b613685c7274a0af6092818f307a4244a9289ad0b8e4bbc6c692ed2b5e1bac24385752712091c2a7868b0be21214320893283d3389c71082bf1c1104ee18480e92122063c09d90e31c4e38c415e8e2083571964770413b835603a2095c6ef243103a609d9405025603a20c6cd1f1c36036c6b4413b89a204ae26194050276130c26483272f362ecc00882fb27e21da432384df0c5e1bc4258881b10a243fc42384b909de479413580ff09a613640c6812b017660c41868c5728ce235c0f4844d06de2e6226fcc970de212c427e84d3286616fc7db8115090e510406494252852104217dc4c3027613241938bb32f360bec25c8c51189e385c08f86e128ce55fc61b93f718550bee277813b098613241938bb31036479407f80110a26117426f979b064e4fc43b4943b0962134c26c818d2806532c7828ebb05f63d3226fc4ef027613241938bb323ca03fcbcd801109fa4fc4269c6f1209113262619405099204ec261830b09a6099c8fd44d389de206c42890ff097209e4c548ba0899f333c22e95588993130ca0284c30276133c40d884f214212e462c8e17099207ba267d5150987130cbcd8a2d099e130c09d8327176623f2261c4cf02aa134c2618f8512a6137c53b84b710d62144423930f0d4e0c2c26544dfa7e6133a269c13b200e130e267815502763e144a984fd09a64efc26184b52e5647cc0f744d3a7e629e2186cc41061a30e2268c13b0599133e09d8a1c899718ac3a344c9a46a03fc9cf8c3c898728cc9f98a5a8983022c71643dd99f20f74181413b8116144c09d8fae894f022c29981c3094b18749fd44a3aa0e5444345413b861243dc09d449fa4163c52234c327069d07a634b91c308d207a4748449985c63c52234d1c50d2d111e25b808b09de48140f784990d4e03fc13882b4827704ec193948b08d2111c40d885121fe62a45c744699452111e24f844702760c9c16384a304ce28b42348c128947127c223813b064e0b1c27790bf10a243fc2518c1321f62e4a251c327058e28b224fc49f08ba5cd442790a120f604ec193808b0a2646f491a80ff0d4e0aec15a81c109463e84a1c8280894756c40c1449f89de1174b9a884f20f642846aa871b0e6a02ac8ba449982aa355438d873511f20c12237c5f30bce0942234c81b09721b84a0a844f8d4e0f2a226c11f21cd111e831813a8797214442382e52386165c1e5413b8a2604ea181c4f5060501de27680768887195c2be443b83c6217a1cbc1d5101d0d8e1b183968873001c7a143959a320e521c9c393217503de26f80f68867022ca48442f8116555a215c0071e29069e03f81a688535d642f0441f89ee234220dc08b0205105e21487d2880b022cae943ed8dd619d215ac08b05690aee04582ba8567022c15942b181160ac2187c08b061d0f9e391840487c3001cbad43db8116) (ReplayFast.packedGroup 6 0x47c1b144cfa65e27e4264c1212719130e90488b889832c0c5828ac30d5e075458082610b423bc4ade8ee8890b398458482611d8511fe5898ac90fe227da13cc9e7159612e413c44518dc23992226cab71f362a9a223cab7154e29f48a58ab4883b0c8455c43dd95122c14561914b16050d7e58784ed06be27d21edc26118090e8e1308ab2873b3b646a480db1b110ab61568a2886f70fec86d4363a4e246aa1afd2ff16110c3655b84ed15664bfc4f242b9965a1ffc60542b7977600bc55042b5960249d44f841fb988e29a4580883f198507bea4184ef09da2ada0b4d2c90271059eb3690ae8237006469a40e5b0664f0a03bc5e704a9000603b815500023e145fd407780ee059c017811b27be2c8a03bc1670002046c0459669109e41ec6aa8503109a1c6c03b83dd01c9046e0b3802f02362cc20b3c153023600047c2973f17f104b691390be823700bc0968b33025a046c831801125ca18bc3768001005e059c1b092fb0746430423f89b882cf04b408d906317660c4400892e5000200bc9758de907da42345fd816713a62754325837a82cf1144496967d0c92257a096c11b20c62ecc017812d235e1a9c0b3836112220e8a0b3d235115e43941888419005e42fcc14412da0c62ecc1889387246a5cac39b88a48237000408d81551f0a47445fe411b800205547c280e5805e2ca202dc11b239900060b4805b01ca00045e993e1182500060728169005e144c8e88001025a305a000cd3101ca05a402d84fd005e13bc289816703de143c0088bb30dda4bac97293630eda3ee41f681fb06c603fc1ce905d1bb60d1c808959f000107ee4be8c4283df474460b416782d24744072805b02ce31642678a7881cb03940b4805b277e07bc25b84b5056903960b4805b239e4efc0f780e5093612d43da933306222ecc5f84169805e2ccc27e802f09de4efc0f784b7096a2d6c48e891b01ca213c85f851b16b210dc22485ad16ae0fb4307816924261a9cb3040e5a0f642848de93a12469016e15b81fb0a2600bc02d80e5061a304a15bc1fb056e044427e848b06ca417488f86a70a2600bc02d80e501162dfc5ae886b08b2214498185970b4a09ac3118b21037a0ae49da41fb856e13f488f86a700b626dc08884fd20ba447c3538513005e03940fd42b984a202d41fe86550d1907ee01781ef240a1d42072c4fd30ae44ba02dc4ef005e07ec02d985309fa447c353811120ba122c1b280e505720c36913886a8573332c15c8ca281cb2dfc5bd8b5d088e0c3202dc1fb06be039482e80ff0a2600bc0cc805b182621ac42890ff00464e7451640e58a2600bc0cc84ef00b6304c01180e514590d7e0fd802f09de059c366986b21da397407f8365083a0d7c8e8887708b20f6c53c441d941a2d7420e830c83f713f415b9853223e0444353905d03f5111e22e859f260621420fdc1ef246a32840fd88ae856f144c01782b6883b11641edc8df10a10e8e18e91ae872b179469886cd21da1c4c1f69191279224bc219412d8dda418c1b0801122164bec0968fb3235e4bacba095a10cfa2822096d10b0c861bb4698850f09fa0e5400b80212d8a04b482e9330872b442c18e94352d9d0ad68558c2c82cf418c5d9831102ce46b4516855b01fe2c6c8774167a0c62ecc188802f09de059c15a871b277e0e5450189ff0a2a1fe48904395897207be0f793a12e550e2e13c8b4686e31c34c2d874686c743849ac87a685833c5416091be85f7119c17d435fa3a2329a1aec08b05763f9c128430d96f614545ae42fba182171434842b78332130215ac02f141a50145a241718102546a0b3c02f1a5d059635392d50d59052646583871f95041e7c8934681d30334310974f0d7a315c91686f3247a13fc9fa85111a3214ac8158235253a10440bd8487263500be0aa813b09de01fc0838149005e21ac7c2884f02e22612017c167029212dc083802f02aa04ec074807f056a21ac4268851217a211c0b28621056e5d3c3538f85261e306a15bc15500fe3e1434c416582aa01fc7c2854502c90ad61b189b482cf052408380e9022241748c184b7027601fc5ec8e170e5d05260838155027603a403f814913260f6c4b393f31f0a266c4c291e7277e265a0a4c0e9020e00bc0aa813b024a144403f8149072a0d748c484ff0b8a1b14095971d221a47aa0a4c149020e00bc0aa813b01d20494288807f1f0a05940b3812b056a54e43d942b580fe0bec15a93f318e50ad623684fd06da43b41b186b90839059e12693bf18dd059603f8c23277e306a0a4c107005e055409d80e9024a460c088905d02921b341b882b504e23e1403f8c73140a31c20a4c15500fe0d72083c02f02aa04ec07481250a2213bc03f83a3029206a40d689831d0e3e144278851130a41ec8f684fd0c46059c05596e704a6041c4c482691326465449c4149874600bc0aa813b09de01fc0a484b710d6213c428907b108e0c3400882b709fe188406693f50e8a1a9c35e8f8502ca315c07f922d09161b64379835f0e021bf48b285dd0b2e0f442fc82290d150ade4358851108e213c83d84b702aa13bc03f8f8502ca03fc15b93df18e24e7c987430d80fe04ec277814910d6213c83d8851108e12dc1d1848527be4384186838a856f055403f8c231f0a48149cf8c1a82930e8c0178155027613bc03f8149132a318c61082b71d0e))) (q (ReplayFast.packedGroup 6 0xea053c08906920b0c0ca9817014d02260c9819505820aa43768711055a07a4130807105c20ae46a18c0f01120edc46e42adb09a28f40d486ed0e22142cc5781e9055a435cc4d980314460224a2c8a208583064c1608333069d0b060c98195058201c41708ecf0572098460785d9165d0b064fe8ed7055a583c51580cb144a0b8c9c742a98552435cc4d85ad083e0cd2154c1e904c22cbc60891b5181d07a62858ecf039a0aa451e896903ce34dc77480892f56579401e83b91f6a36cc05c8ee301a635da053ca2d03d228ac51485a1014e3c947da95bb2436288a15ccd4301125eacaf284711b720364791403b807628b2037c0bb00de008c18f813b07b60ddc03882e11a8653d4160406f86a20c340118199017602548dd82b90a1e46bc975984d069a395c1ed81a906c2215403743a38642302a1bbc13b06bf063c5134351800202ea154cced05510c3605d80010932301a17cc9e505f22ad205dc351061a008c0c981951572279455b82e1023e1c5c53e913f216e1e6c05d849122663ef4555430d80460d7c558830d03320c7e184959485f7243c58992d7063e32acae3884d15fe527cb348ae905f61512181c3030e3e4d3c263889e86072c4c1818b0c86bf008c0c7835106be0ddc13584df2b2a0c4453e8ab11572038c89f95c7109a2abc17d949f15550dde55c8a7d0a962ada1afcab50a4a29f20f8ce811e4a07c46a6435180460d4495b835f04d6137cb07836106d21bb43888855254a5f5c72b977b25a618fc4b04369956a032c17185631b710d7e0ca92b70a1e0e8c1af86ed235e1c44c2682c306923b3c72b89691a6e00f41bb836886bf0d7c3708ab486bf2ad455989e523fa29f21a8c02306a2066419383bd06be27dc582851b16150ef6135846886bf0b0c1af43518046063c1a88a8f160a4b5c18f95c719562bf4426949f2ea62b9c579837f20ba0db422f814507790d46011818f06a209ac26f834f06c2106c42a984d00dd106e55a852b06c75cfc55843518046063c28782b5235e4baca8883a3069a0d24161434d9d9e395c4b48d37028600f41b442c3a0c62eca15ac2b508a22c0a15ac2b516120c0c54642b5ae7e126a0f7c2f905da2b1a0f4c2e31455029e0448b890baa34fa01dca2f236a27f2011d0b30076008c05381e9153a155c09b41e9800200ec54940a78076008c05380ec826f106c1a6403b826e00ecc6d8a26826f07a401d81370002636c4fb89f923ea27ca0f4c03b03d20d4419386ed03de0b0c12d83db2a620d5486080112216022497d950712f6032c1238a0e83df00ec0008e2705c227920f4c03b03d207bc15a841b06c6605c535436388360b8c71142b593e20ad458341ef800207bc4fa8b11056b120426141ef80020b8c1b181ef061238920f7c001083907a62648327088e00ec25281e903de0ad2264c4c9026f09ac09b44c980761324252c4a51c4d13260f482b5099e13242769482894b0b8c170800114d50d7e22881e986be2c0a01dc1e9004612540f4803b094a022c5e190912efe03fc2ac8001177a2efc5cd84f5229d15665e188eb11da41d22abc30901d9129625281e9a16607a22aacb1322d22c2a249c001181107a62498e2d000207a420d4493956e07a401d85550116124c13585ad06a60cd41999091208e5d522aad5b903d2124e2aa82a581c623c483a41e9807661348d781e909260a947dc4555957229f42a5cab1222e2aca2a2cb03161e2a34a788b108a8313b4a7d453783122c1c561852d86460bbc78c418989da0622223c26b06a506269ef934f159500ee2968007094a14b428584472daa2cc409292b72bde0c245fb835b007604940c497d52e96417c26c80170192554c043452d888e14b4935802320f914b62968001088e14dc1848b2c8a6f000429b8125290a062c26c812512aa0b4229bc001165914b655a8ab7088e14b4135845185c62ac42768451156514b61a989a30a570c9c53e444782d6111c011849501db49cc00080ec888f42cc2234495800e0d52223c447156a00046034447888e09ac24a800104b605ac04a97a0888f111c00095312f01111e0b59531088d149655884bfa7722ae2252c02306a9126e5478a8909da2a2ca418a88892b2ac40f7c1ef156507666dc8da903b23692249ce091bfe076471343458c2a22ca182c533037e1292181c34525ad0b3e5368a07229629aa14ec7f116210a667648b7282c330bc6cd8ca681d703aca0f41358002040a077ccc1188d025618f8b2c80df3b5c0c18ea503ae078c73d959f1e8501ae082811f026a27144e38cc51bc6055427a871b237a45dc90187a70f561254249806f00d61fcc07787e706060c147c68299012a1ac43bb4135823e0414747879d20f61f940b080b104e604d414e8299198632cc3538df921da513464f4275914e452445285990b36125424d84930fd21fcc13a82cf060a178c4304481897212fc581412b89fe1b14a5491851d8212043a4874728665b140248f9709ba18ac99b80f10255146e25c98a922025be228ac02f0205142625b85a123b25be2283ca89265e2c1a282c30b0c42137c62997848a07449c390850f061613fc4b6959d0bda15c2261c4c3212d13a60e0800b000e13dc4c0816689bf007400781a9035a0fbc05c862304a113461308ed8899327dc2648a8e899f27cc2648a8a86c7133c54889e1212e) (q (ReplayFast.packedGroup 6 0x1de7f78007192601dc05e40a78002008c133800706aa064c1a783330002008c133801109ee3fbc05384d305fa0bfc3b285350a7a150c05e989b21ae19eca5b40bd9fde1944a4084650fa601c2053c4f70022001c011826706aa064c0ca850b1f6e16fc9e9978909ce029c182960f3136435c5ff95b707ad029e7f7850b014e4c7cadb81d31b9e084cc6b821b03720eba053c4f7000e142c81f9533287e03cc273902b07ee0fc405340bb8cca3b4a057d3c521c60b2a053c96d04a901c627b800700e2002c0b340958326467a038c4f7000e142c3dd80e5215d01ae003802304ce06541aa404d80f648ba000c023009a01ac0008071012a029c0de83a302be02f204ac02300e206f40268001012a02bc07f80bc814f0c9c05d407180e20134000806b0046029c05d8102814f0004193810280e30134000806b0046099c0388199017e0ccc00886ed06aa4b9405381a9037e091c388959f141e032c00c83ed0c95029e0cc8e271bfe2f34142829680e30134000806b0046029c076800100e2040a076c02300d60134000812f017e0ccc59690ab088102fe13380bb026d029e08192eb1e2a060c7dc82091d1a3c02035c04d00d6008c0de948b062202f407f80a6817b395447082710d4e0aca053c2b1014e0aea057c095037a101415880a78d4e09c420c406b809a04d4026802304ce0044000806b0f32029c0578199064e4fc43b4943b0de2315c36b81a92d8a0a2c4b740af86a60c9c5e682cf107e0a62053c0bf012a02ba035c04d0002008c0ea80a7017a03b453582d700d503b641f81fb0d5e0b6411b88a714ba167c9df8a52817b28e46238c490d66047c9aa82370dc230a49fb8c34814f01340008023017a0c9c05340bd8046099c05e9485031e049426c983d031657a416840bd809a000401180a789ea075405e81532156311c11b80a6817b13d45b9892512422cfc5b886af02aa1c6c8ae827305b21b8413a40af815e42ac5e640af89ea2dcc59f86af1f1d029e4db92d7186a1a9c05787b48113163c2c6871d043501360118089014e013436692ec809b013401180a7037a02f40768b07160627c43708321212e047c17293b111721a9c3f69141056503b607680bd809a008c05381070a0e013401180a7020e13b407780bc820f099c0c7953081df22442a240bd809a008c1338089014e022c26f80ef017a0592077c18f02c903b6053802309da099c55a9473096e06244f240a78046022407692ed0d4e099c2e393a5135a029c02680ef12062c1c56182bd04e60c8437489f1219a0b5c3f587e5053606c4ad740ef89da008c04480ed25da1a9c053804d04ce03bc08396f112c62292083c9f909725caa077c18f04da03bc9778353121e23fc36c8311096a1164a0c40a7809a05740118089009a029c133810706224bb435385c7274a42b40b241078046022497686a704ce171c9d2804d06a6066408381650e2e5bc414f8325096a0c8c541416585f62a42053cab1009a1504053404d8112008c133850f03d2022c89481bd09be11a40cc974106c205c40b28ae115122c0c0ba8af726a2191c088842f002a0034091942f078a0134356416589da1c6c0b28a8d15ca4d7496b41718b9205c20b2c4ed037a099c25b96690dc2213c42890a1108e04441ae8405056240a40b241e9804607a419380bb01d907a6044802304ce0d840f485c725da4e9418e41e987ba029cb9f90ab158d0626370885126da0f2a0aeca89160e435456140ed889a2ac2044cab101da022420e8ab9054a5fea077c0812ea903b65588ab30046022419380bb04ce03b455a845d09da008c13384b70dc2145c4288847089a27942278f8a81db0c9c4d340bba9162eca044ca7d0112152c55c408994fa022401186ed268e4b5c655884d1562527cb9a845d15c5022653e8363156900ee0888356804700ec5c98089004602ec01d81930bb22c5205dc03b017604bc0118199011204ec5c640bb8076008c05d8195142102ee01d8023011202ec01d80ec8177063c09d8a16811300ec549407181160d1c5d9403b804600ec003808b06960d1c0448071000204d4008943b0ece1bcc19a822f179a0b5c78c94771ded01c601d8007004602241a3834b011602ec5d98071025e11fc0ae8b0701de2b0a0aec71b025e12e4276829f04f21a9c17687131a86567c72b40bb8076001c0118089068e022c05d812f08fe057458382431605057609784ed04f24f7c14e40bb804600ec1a58089011607bc1a38f19002250ec3b38ef70de60cd411794768113008c01d8347011602245d98135017629f40c789e713f203be16a815c8177008c01d8007068e022c0448bb3026a0d2c0b580bb0b5a0cd40d4824909462e54558832105f502ee5d980bb160e2c0419184d081772ecc18140a795122a3c53f93df15190226011803b0112001c053800106be2cb2053c0230076022c044800715622ad453e818f143a4f7c4fb4089804600ec1a3808b011204d40b5808b000e151429b8b130a5a2b22044c0230076001c045834b068e05ac04480110ed2029c323800106d102260b58089026a05ac2a284c103121552044c01128761d9c36c8089000202ec13080ef198502ee7678ec305c6378a053c591012a2e52044c2b507ba121458585d30a1101be36690610e261bbc9a5403b804601bc0c981950176022413580a7302e) (ReplayFast.packedGroup 6 0x24c2163c0e328e10b0e07186028583038c94642bd81c64e5a15cc0e306390ad607191f8804b038c01242b381c643f2156c0e311610a3e071828e8553038c93242a581c6478a14ec0e326150a6e07183cc8533038c9ab429781c65152149c0e32c4d0a36071925284f3038c5db427781c6277a13ac0e30e7109ce071934c84e3038c325426d81c647ba135c0e31f99099e07191428487038c451420981c6184a0fdc0e31f2d07c6071854e83df07c40f781f303ea350a0f7d1a71ce507a67bd8df483cb0a0c08141d3871a17420dac001061d06ce7bd8e628363272450d8baa834706740d18e268357397c76782851d85068e0ce82be833333d4674828519e1065673f82931ed102be71380af1bfd064e225845508ba32a20c7c00721b1062e376832a831312e4174948c830737fc710828d1c9505d60ba807f11e105d6000894a82e31a1412b416f80fe24320b5c53128b5059e26b941682cb038c0d6938482c30b34553415f854e3dec351874c806f038c3a3803709f65f2a0aed0971621046608c8d9882a7412c3884137862609cc19e87fd100a1fcc87281370a310506191857b24d104ee74881e51a6d04de26384c5060104d66df81811e5d03b612d80ed01dd04b60f38772825731ac03f8aec824313fc3678f0f06e615e208dc96b005e2a9a089d50300fe158a083c1a3170d0416017896a81f303e476e8ee50cb63b9a07cc0f90cca197c77540f983563b7a077cf5b0cc619a47b540ed8cc219ac7b140e581ca034406c8d7e81cb36d406f8d58819b0b9c1758aa0817f0bac55a40af8526392a053c7711e3501debbb911904f500a6280862b2b2602f200fc4ff2bfd000603b80cd0001006626e93c923dd00060008029003e0064363954f06de189c30a823f014d006603b800100520c2c00c818f0255006600f8019000200a4362826b02360004014830b0e8e0dc411f80af128d007e00c80bf00010066000802900ee0c2cbcd82c70e42449c97386ed0692474c7dc870d0e2237a428283e7211a0394076873f003211f423c9347051e007c95d4019a5ce0064390908d0dda474c4e7828f1fa64aec128934710d232446a58ee301aa3712076c72106161d2c31b8f9681cb007400780b907dd03360c9800128fe00a418580cd06660d3c133806f0255033636283e0817f0c2c07240bda3de50f204ac7cf28c256842444089a8c2509412c4071a23210ca014c089005201c403b809503262cc40008077032613ec0668277165e064c59a82e526aa2c9cb1886531e562caa04ac07100ee066404a8c0702762ad204ac07700e2066404a808900020c2c17280bd017e00041858c0524ea2564072c9a3069d02f604a82e500ee01c40cc8001061602f405fc26b0c425fac767874703021a9c6dc80d524b502f604a807700e2066409d800106162acc09d9275061226fc549409580ee01c40cc8a2702762792044c02900e201dc000979b058e449c1a4808907c21a9c4fe8b3105ca496c76780db01aa360c6dc92212ba1022603b80012f3601c40cc402982d601c4000830b0052022419993d1069e3c641338a2b05c22e42044c0010e4228ac55a878d1d922f42014c16b00e20224199809505ca00a204ad32f145d0226038807700021c849a283e10d4e4f8498b878d143901c6038808900ee063c04a4089811201c4000947f265e302a038c077031e00040388089017a033405f40bd80ee01c40c78a7c80e301dc0c780010112033405e8070819b0cccbf5408980ee0004185850f058e1c84893834909fe460c76080cd0e9618dc281896d0c2a0fbc8a1854f004a423404440bf817e2de4b9e8b7c817f13bc22e80bf1c3a2e0205fd0bf10a2211c427907b230613bc25b838b261e1a9c8ee9108817b04b425f8ab480e301c460640a7886614f42a481b4812b0004a3f8b2c80ef44e40004071a772304200cd5c100324a1a035c1f91a99016eb2480238366035406d8d5e8003016c000802304ce03bc24a81932916418c199405b80d603bc011800100b63fbc076811301c9016e03580ef004600040de85e504ce13dc05f807109d2018c05e400180022f4c077802304ce025424a8193032a001c0008fb900b62644506405b8046099c0778007012a0d3c1888495032a029c0008153024205bc3da87b721fe041c082805b259601dc07c83151f6a0582083d1470046099c0778095092a06540538001239601dc53c409580d6029c07780070002008c1338107147e315409a8095168904d627b913c820f041c003834f06aa0c440c98a0d16fe041408f90ca820f001c090834f06224ccc3db90ff020e041402d92cb1d1e32dc7da8ca2820f4f8453a406b80d603ba07cd3330f6e43fc53c810500b64b2c6538fb5197503be0008493156d029e0008ab68077298411240018002008c13380a7037a00ec7f780e5022603b40388395017d03b67f784f7037a001c13390d722761eec34089dc817f044c01182672a62064c7f781bd000e142c0388fb514b20dec05f953281cb13dc0de800704ce10bc17f8063001a0dec78e95c92a3502fe0de826713ba57ac0a095c2817b06f4158842f20ba03e4af589dc8077001c0ca803a814f0004003802304ce0d541a78193014e0ccc03bc02304ce001c1aa819531be13dc4d681930a16004437691af25ca4bbc9a38711295e01dc17f96c50999))))) (q (q (q (ReplayFast.packedGroup 6 0x52a21bbc6bd0d9e07c205dc3770cd202ea1bbcf350cce3b421b4caa3005e2ef21b3c04d021d03de69381f301ed0d8603f840715e10cee19182630eae131c262833a86af01fc7c1833d100a4f348728af5293e43b4574431b80020d9c5c341d788da075a173c4b7293e0bac83b41d786ee0db42d7971e836306c4124974f036906c6045977706460d4ca3d419983320ccc1d78001000e067419182a7057d06661918333036a0ebc15381990e7a1d0c0008007076e0b9c7be81b103aa075c1a9848706d1075e0d88323066606d41d782a705ce06643a1873d1efa05d41de810e836305d419982e7064606d41d782a703321d0c39e8f7d03620104146810f27920d5c910837720a106c6045817506660b9c19181b5075e0a9c0cc87430e7a3df4020828d048206ac0038001076e159c2df81b10d7a121c7398361279242640eb81f120b23a72173c2e706460ccc1d782a7045206ac0038001076e0c6c0ea83bd090e0d861918333036a0ebc15381990e7a1d0c124800102ea0d84087835306d10ef60ea80070646000419983af054e0edc009848706a20da218dc0010bed0b9e0038323000206d419983af054e0edc396824906360b9c1c480cd05de0d8a173cf291d6a360c04885df05ce18321dbc07f06c60b64a3d431b8492075419983af00020edc7398f291d6a360c2af831b090e55821dbc35106450ebe0da833304920c8c0458de51cc50e261918007019a0542192cbdd005e2aa2087c10f06490da61248e731e3637e41ec8f772ac10cce1918df501165ddc199427f84fe08921b0cf7d0602094a079c17501e605ecba6804d059d0d56092832c86a70d8456b82f113d10c2e03f800706150d4616982d915ad0b9e019855d07ca3ffa101c20305cd09361aa824c866f14540a882b72c662a9213ac43f04e90c060528fe283db001c7308b0303da0c4c8b842d586a23bb4777865b1dc50b065d3807f15390ac63a383010e910abea05862b13410a6612785ed04b1099e2f3826684eb13cc0588cb9195e03fc411861882e711c40b9425faf260ac40b041eb9b2635ac0ee8d6c83970e24aae416385a60b5416c8baa82a30da45d3414197562eb40a08b1881ef079c0fe8d208087000402183b704de05d407b815125ca37a41f6827081ef0edc0ba804304de05448c386ed02c60ca427b80f682c73fac9a3897e82a31bb43938729042e1c4207bc3b70dda143c8c392e502fe05ecb7a40e384221c42021c4f70085026eacf8710808709d40038043079609d4003804304a2096404d92e50e520892021c6ed0e2246bc2ba8fd90a4209d4147800102ea0edc37680070a1e0a6418880e30b6a172c16081eb0396095405580431efa0abc23b83f509ce05440bd80f7066e065c9bf92fd01fe058c03f86e50f0d058ea818db3075e1b9459284f504be058a157d4810171072e3c284230395038e0718de7235d038e8d781750aea1aec003800104ea3f6429082af01c607c414c8583077a143c1ed93c881c70a6429d872906a60b040bd843101c60954021819704f2052a147c007078909d613a86ed294646bc0ba83b7290217a435b828e84eb0f347ec86ed294600040ba850f0e2209d41eb81eb279205fc1edd823032d0f5e3768711076e4b948468912879b0edc26b852325c90f2e23793fa878b13ecace43bd8a1e05fc9fd93c90ad60b021dbc3b70dda43021dbd0d70dda13dc7938bff02ea0ae21d7d61317c50e8e7398e850df63a021cdc7632e090b2e088848a85770aec1658160872f57ac10c402d87365d1c016988a81070e3c041417182e2093a1cac63915750e2e343868104b108e629d854304710dde1b690ed13a2462435e83d103e1015e27b80568557078c15543538e520d4a176c17505d904863128120866b1a8c2fa40e3835a038a18fc1e31bc10b860ea8334854b239c1824239854a09b43a5423380e6287a116c22d196208e43524173846601fc0b9423985c2292a119c94111ed03960728d711b5a034c76340e181c2352c11c831f1a25038611980e085e706c417943718d8262121b7c62b08190da60178a96847308e46fd8d4a86c72b5c0178c80847337ec11c40e38b06038a1b0c07f05d60ba44fa41b185060e5c0d8435f800e0d121aec72124950d5e2b38e2a86ab1cb40da42bf857e389a1a9c50f1f924b921a8c3510cc619a47b943519eca19747b3434f8d8a0c3a1a6d4ed19c10d2e6fa83228693022c1a3c51515510d160a2819e80cb004c03282c28667376c191431f81b2034c683423381ae0c7a070cd5d01c208ca18cca7b06322a5a124c1b504920c8c04587411bea438c731432788a6115460240cd80fe0332192c10b26fd0c6618c832305a641c2191c0010645058600081608647022c0b0431f9bf635740678d74834f069c4f482d715750c76045862b0da61d1a0c3c6731d26147207cc28d030d03be1c4831481db03e4076866701dd0c5615984b2861b0604156430b805e2f72184c6eb0dde09b40fd874c860b000402843018e461cec18042d19fde001c8c286c529523b04181874700920fec16893368607001c69586cf2a650c0631382d085f760449bf42ed85661c3a173c5890b9d055e04c982a8283055c0a040e38be607c200cc0e30031007e071801e817b038c05e402981c600a2168c0e3068905260718148859f038cbdf42cd81c6) (q (ReplayFast.packedGroup 6 0x20043f488471f26024c94b409780fa001c0ce819f05160c8c1a88041014e096c124974f0d4e2d8455483431f062004423901301160a2c1918351002205d457880e903d9024e353974e80fb06d40208d69007a347c03e80cf1b4101f6396803d1a3e01046b4807d0476036c70d407d8492391c01e8d1f0282383c0208d69014e37fc03e8e4901260f646ea88710f8660040ea90392d41024e01e8d1f008235a40038e3301ba38f203ec40b1c12410c72181f50cb2563a020c03d0282001c1238041036a0904124872d1c1e347c6ff8e1b2ca6391c4a2855f0f7e1f24209877b01263e946ea8da10cce197433483d91c86392449e8e3c80830104000800700fa00f47ae40418002001c0ce8041048201f4145803d06460a9c0cc81ab076e08742fb40919fe2376a020c24100fa0004003819d024a0a2c01e8175012248841a58041316e3ddc0cc9099012e090cab1821d0582054415b831107120d5a048c24100fa0004003819d0516024404bc03d0646001c0cc9099043a06241b497f9056d0246191808b24961c8c0d9834a80fb0004003819f00fa091c1ed407d800e067c01e832301163edc81a8f770482091c1ec96531bfe060c6fc84871c6d00f6191808b000200f4048812d06be01f481a82be80fb0004096835f01220c8c0578091000204b4191800700fa0a9c0d1407d800200f4096835f00fa025c0ab407d800200f4096835f011605d416685110d4e02441458199048200e419180071eee056407d815b01e64dfc1db807d00b20e3c4b986d9056e0b040a882e715310566000812d06be05d4c158055021d04b61998091848e00f6000809102820c8c0458cdd19be35bc6c1816d047600f4acf8d771b2609246ca8321025a35b410095a11b321c4c0cd82f3028a35a2096c5530bbe07e42bf821f0fa20ec4a84877b108a0f240ac8605025a13c4151416d8122360c191808b1ad60a441428d611af603d470f8d68814f0504053409180020244191816d1bb60d7c15f416d82da022cbbb418980020c8c1c482ef049905b60008091064637d41af80ae82c7000420a8bd881bf0844055c00104dd029e12482528123022c04887cf007a568400080a706be123a053c0df0476022cacf803d049202443e781c70aa2029c70d8e471c8638dc2ef866700660f9423a40a7812202ac11d80010116058c05340df8282022c01e80912b423afc11d80ab00020c8c707835f1bba0a540534091815608ec00081410646029c0488eb119d603446d580551c1e0d7c6ee8295050e3afc759869d01f605b40d880df1d7505b6000835f000e067c145808102da062465641b1811652d41da83f907e24ac4273828b0e7a50da048c23b0156029c10081d50492022cacf8091042a3ba47488eed0afe177c0d8855303b60e6210ac657040208ec0488e910116567c774857f03aa001c00082491dda09fc29786651b663b8c212847b01020b72048c23b0116567c12480910cae09fc10a86670cd63d941248001000e03447238dc9084a11ec040819e842b195c12480071eda1b2c33484131ec203446e3842508f63f1c1da829c812308541248091047602ac05381d50116567c19182291eda087c110852905a609943f082d910ce04b2114c23b0156029c0ea83230d96087e20987dd05a6099210ac249012208ec05580a70402022cacf8ead1d5e199c2a985df03624ea40edc5df07b20f8c3e994b5071a3d84755831f1dc506c6045959f0646075410087711db63d5475485530d961f5c20988670fba04b41758264814f05040458ecf1d6a09241298f292b3e3c9433381b10f9e029a0d8cf290aa6199c2ef81d504023a742bf831f07620e341ec87d32ac1066e1918fbb1ac1062627f97c2828306c40cd814103120a2c1178229033225cca7283d68363066c0a0822f045242620cdc189051608bc0cc822f046a08a41eb94cb042a163cac2805a8283066c0c4828b0002087c0d8814100fe0c620d8c001000e0624145819b0646022c19b419b836a066c390850f20560a8432a419b836a1c843b286f303120a2c1178249045200040cc82e10d1609fcad781da831306d40008323000e066c0c48721075e0d2497283b703610d2604583af045e0c8c32a8fb71bb50626000834f03360c8c0458007205614541a98b3d069225ac4f281b5069e092411a832303125f1c2758437030a0d821a4c00106910f5e1248229069b1a2c13f8304833706d4000808b000e066c1ee8fb72f1213fc1eb832f069a00ea1ebc1b509fe0f5a1eec0070002066c11783dba9560c8a1d7c22f01165ddc1d743d78a1e00ea13fc3d71ede3db432e8ee8814b029413f426b8952163413543d7af163bb432c86671ddd0f3628982898086040a0b1c289069e01fc0b1428980fe3c540b181611e2a0f347a5870d05120a543758f011ef637ba1e6c3cb1cf65684aeb800d13550f2e14282910ebe3c020b1c163172e0b8c61043c58a7a14d4136901c85770d2c15d43bd85c62a5a1a7c28b0116401c0da428b80020d3c14543219b2a199c6c9429d9eae199c7aa402f967a01fc017832119050a2e14e808b06461c3438991910dd60a2c6eb81b285170c8c045814b2b3e09ec145429d86460a741de87132322052c1078df4877b00041a7429d836a1b140da83bd0dd626b40ba87130b961704136829d26710ef60da870d090e) (ReplayFast.packedGroup 6 0x42cc07b86852d1e04b407d82ef061a0142129c25305220d121b1c2f7017d0d7e0de821c85730c94148c2b905be02fa129c35f0e5a0d8c148802b04a6167c18242538dee048439082532c690d7e1f0828f0ada0a440ba8fef054e0b041af802486c70d8c192429182ea0a421b4c00117c10cfe22d95c48573081c021807f1562081c015949f10b2201c000807f16c20cfc37288f105710d8e03f8363156a01fc0218ab086c701fc55a802b096a01fc55b8eff06c60b4c31c4363800201fc09b906307290d8630080f286af58cc0b0402b80560d5a01bc6c7006d0d7e138847686af00045eb419f8002067a083c001020d0c960008324869f01d403e434b825a036c0a8434982a20b2406d807c868f05d415cc6ed05721c32074c00101d10d160008be28687048c084814a867b00044b5433b80022aa219bc1a9035a0082194c001065107a60f48e628397072c087433381e6048432c81408663014403e80cf02a10cbeb7d813f0b25001e00383c48657001c1e54323800e2ce205dc007017505c600381708643001cac94299800e0a6212fc00704bd0ac600382b0855f001c157431d800e11ba18cc0070fb10c4e003838a800b001c0024239800e08e2187c007209d0c2e00391808613001c53342f3800e0c22177c00709bd00de003803685cf001c1f74135800e04d203bc00700ed02260038088803f001c00f40bd800e02f2014c007005101c6003807085c3001c1bd42dd800e127a03cc00700f10b3600391f680a7001c029404f800e013a160c00707bd0afe00392d2856f001c1d242a7800e3b02151c0071bbd0a860038dd0853b001cace4297800e14fa13ec00704f909560038254852b001ca8f4291800e0a5a145c0071e6d0a16003981484ff001cbc14259800e096213cc0072d2509be0038e7684cb001c6954257800e4fea129c0072705093e003824e84a3001c751424d800e39d2124c0070e91091e0038f328483001c798423b800e1d3211ac0070e9508be0038dba8453001c76a4221800e39ea10fc00704ad085600382508413001c77e41f5800e3b4a0f6c0071e81076e0038f0c83af001c74541c7800e3b420ddc0071b0906d60038d0a8367001c6a241b1800e369a0d5c0071c09068e0038e948337001c7084199800e3c2a0c4c0071c45060e0038dbc82e7001c6d1416d800e356a0afc0071a2905760038ec482af001c6be4151800e361a090c0071e8503be0038ea4819b001c7a54051800e36fa023c0071dae3eb46c3403d800e09b41049180806b0f3c1c24021800e18ac01083d91d6e001c39687471bde03cc73d855f1baa00d443887c303760a0cbbb97928043001c315825700420c7401e800702ea0b3c36280ef203900f6003800100a20c74315825704a20084023811b016e048405a8175051a14440ab96c704d2075c71580cd06c605441778511020a0734195803c819b001cb63842104d2000408d80cd0d69055e003831d0c56014412b8021008e40cc0ba82cf02ae01ec0014157800e055a023c00702ea40cc05a816103220d9c0234051800e18ac028874681df1c9426e90330242049c077826c80a3001c0ae862b04ae00840ba800100a202dc1288cd704de00040ce80b506cd055e315800102ad057602880072d8e00040ce862b0e8e0cbc1538e0a82b3001c265415784de0942028c0070002435c315828f00a20944280826f2902194c0ae8157032e04fc0a2816d02be05640b0807f088639da0b6c7230c560a3c86b850b291e4dac46186c71f6a3cb41cb415d800e18ac12b80b5016e4bc2010c0212902001c01090d70c560a3c28980f50ca6057408182a51e910576003862b0002435c128826f0da64daa0acc0070ca60a9473b839482af18ac147800102ad008600383df000e03d400a862b04ae02d40008159004203240d2810b033d0086003800101ea0564010839302ba0caca074003800e000a0aec007068a000a0acc007000206741978e0a82af001c19680ad1c5105060038f48820b04145b0412d800e3b5a07bd60f000203dc0a0800721ae4da46c3815702b2223402a8d4701b604b20acc00704d209520abc00721ae4da46c381571a8e015406497ad2f5606449f44157800e03747168f3b032205ca0a0c00701ee010c0008dbf0662044c00380fb025b09a476b4113800e08b478a40fb800e435c06a80d101b2351c6c38f3b08e261a207bc0072c1e000406581131b7d03ce0038f4681d3067c04540bf800e3c52053c0071e75025e0038d1a8127001c3a3408b800e38b203ec0071a8d0106a128278805f03dc017403d9cd63a5c0ee8f16805f349c0178d2d1a4900be0fa898a80470e348bd40078002022c03e8007033a024c28a819f05160c8c0118ad3160658cc5834023811601f4003819d012614540cf828b0646008c05f807d000e06740458093068d008e187808b00fa001c0ce80930a2a067c1458041007a00bc053809704b6008c0c0839c814f001c017808b0a2a0c8c1b18adb31ba131cbf4409782ea3e0c19e833b06c21ff44028305217a43940eb815d293e3ce457440938126010411d803d00b601f4003819d0302022c03e8007033a50ec0498041033e08ec145803d06460edc1a88ecf1b06036c6a14093861e01f4003819d0616092402080a704b601f4003819f05160c8c1a8809715a62c0c1a183130ffa))) (q (ReplayFast.packedGroup 6 0xcf21d4c45906790e8eb1b81ba84e709cc18241e38bbe078a084c109309504760cd811d0311097e12f830487330ba42154397817614821c6c0950a410e2e138842c8713415440e86aa80b301640434385a1ae0c121c1c2a529510e06311830486db09a41824369854a122a0f1c66703c509463158250800300041d7403d866e00f2191c50106450d5635086f4830b18ac0c2430b8c560c2a043c38d010d0cbe1c6847a864f0e342ea402b877600aa179c45f00550b66233802a859b0ecc01542b1876a00aa152c36d00550a761d5802a84f30ea401542738b9200aa12fc5c5005509262db802a848716bc015422d8b7600aa101c5c3005507fe2d9802a83f70ee401541f3870600aa0efc3810055075e0ba81f083270e2c03f89ee82df0e5c03f8af4829b0e6403f88c4827305bc1b4412ba9be48fa08dc025053903b604080ec81fb01fc18640ed8ca60502072c5cb005502ee238802a8147044c7c596970271027e27b93d90d5e058204ac46b005501de6c497011b8501ae13681fb0475010605d80f2803f01ac3e98041136615dc0d4801e80d701042bb87d3035201ac3e7801f8b6e007a038c6690cb63b32035c1bd0fa6041c020880b00ee13fc0d482b1082e0b34a9082030c760c1498681931dc63c8c0ef8eaa808301dc020857709fe06a40388095003e027c04982490c42137405181bd060a044c08385a11e4a01ac77440a38f9e086c0728592813f15dc0d4801f09fe025403b804100e226cc369821b0b1e0f241a686212b560c1204ec68d01d90256362809c80ef08fc193823f00821f4c2bb84ff00e201dc243809280ef09a410681ff037a089c11f81a900ed0206152830480ef0a5414e801f0102221407e807681030e0425885950ca642940cf8885134651d2020c0710082460c0a5812300ef0adc0b040538a1e1bcc2594041a306012c2bb84ff012a1f4c0d48487008201dc12d80810476185402992a905d9020609f84dd0e4a0e24040405380ee096c020813f090e460c2bb84ff012a1f4c0d4805307665bec00f824909ba164a029c0530c42092c08980770082460c038819d0256046c16c85651a95014e03b825b0082460c2bb84ff012a06a42858053065e007a029c071090e024c125807704b6202c0294077808204fc243857709fe06a411684870aee13fc0d48077013b0bcc3874081865e09b203bc077047e024a03bd09f022501068c184ff012a01340d4810f090e460c27f80950fa601c40a684ad008201dc11d823f141e027c0514077a5be40f408981a90e4a1c8c139967880831f4c03892db029a06a4087918309fe025411e946d013a0104ab187250e460d54056827304f2086caf983b71b3d01c603880770fa613fc8c18081012901de03881d7090e13fc8c1807704bd075e0388e41012618543138621310e442404083b5028a041c1c28feb022604ac1d18f2303e63d82041c059063101c60eb84ff01061b4c03841d789fe020c0eb86c5079202fa0ebd4351cc60582041ce41007e15dca5a82430c2a020c0eb83c9070b1b1417641d78c423fbc0958f2281cb236c2464083849608fc0d485e5037a020cad881d701c9090e121820b064f26cc0494243a96a39047f786930256067c71e417782ee05e40bd824282570c9c095845d070907d6349830483470f2c55b415d88ca00aa03cc15d034601e40fa43dbafee1c3a1e2c6c50c42024a1dfc21d211e041a076c0ed06090ca6194876a871309cc34f8fd483772abc03f824681af035c06e816c836706cc0dd822e854b0a9403f83c48377035c06781ba863f0efc0154309871201fc57b42fb9f6a00aa128c26d231508b600c824883f311b401541f788da0c240154097a2c2025a0f1c553063d01ae0fb806a83af0acc11641a5824a069203cc07904a1068e0fc81e703ad05760ed815d03c6068a0d2c1a505f50f061e0802a849f0964adf824e87af08fc206437f86fe00aa1c9c04302250b4e2cb859f2d6200aa09bc2d3026d099e14783e10ada44d4133923c870b2bbc03f8392820b27b403f83848003000408240ad800202b208dc00102350d56000835486a700041a9435180020d421dec00107790f2e000872e872b00041ca422d800208b20d3c001034d062e000818a82570004095413d800204f21e4c00108510f1600084428787000452843b78002540a1d8c00116c10ebe0008e18874b00044c3439d8002608a0cec0010339065e0008196873300044694397800231ca1c9c00118d90e2e0008a468713000463a4385800229121bdc00113d10da6000899a868b00045ec432d8002287a186c00116490bbe0008a008573000419642b580023092148c00117c9094e08584fd021e0b3c800424780022f6a11cc2dd022508d627d823904490246048816084670f0c015420789aa138411a4155810200aa02bd17d00ad044e103836881f71b4ca9940f7879e0216986802a80af00041488aa904a60ae466a8001052200ac11982b901f60f6407b800109ee010c089807d025a07541058057220610ac11086f1010a10a46fc8433002a10bc243824681ef03ec15c84f701ee0a44021807d00ae440c37886f3254e02142e68051002e016409082b501de03cc333843a81f70a4415c80f7000213d40aa80fb148a08dc51440fb805612f4039807d2f8203fc08f90de81ef0ae466a84f71fde) (q (ReplayFast.packedGroup 6 0x18ac1bb8709251103c607e862b01560afcaec80f1016a0892078c0190c560dbc3e7825880e33b2c0388f1f1d8d01fe05582588033008c078839502b2006403f85010c560c3c18584dd1bb6121c4d080b50075045690e827682070204329826e81fb1b140ac40f1803208c41578023003208c4113839500fe03c41529185022603f486b83050b3e0d240119185072a567c1a881da81fb008c07e8351031103f60ce9243056d03c62438158816307e4055406380460cea01ec263067500663158093004618ac2808089004201fc0ba85750d7a56840318395016202d41fe823d0916043c03d81270c5605d4185803d09ba00642c981cb069a162c03040b18c560c3c19189c1090e0ada031c023004218ac28080892b421b14058839502260d4c078848b07fa09543fd820d00c503c6011862b0a020224ba6811501e20e5436283531f6e16fc08980b10042568407e848702620c142cf810313420954465820d019236dc69f80cf1b01040e011839506a602c40108175047a040a098d0d701d1040e08980210aea1a9c182859f0206142c97480190241040e011819f0336245c131837a81fb16fca4d40b180460084280862b07060a941b493ad2bae15d435e803d064609240588395047a055410080f3025a0d4c7928eb503c63a72058c1df04920c7a04fc26d06150096012811280ff5ddc0ac406399b60c12012c59f0241008e1dd80630a26008c144811280470eec0118025034601fc1f288d907c501fe01281a30e3613d41dd802321ae0c1427c83d90b3e12ec03f85512d1e598c33683730aea03cc3538241049a17f448c835903420dac36f86db26f501fe03180250dee0eec01190d7034613e4285807f1dea4f2429e931f05fa03fc0789433013e238203fc0250776008c86b83050b3e068c03186f702c21abc0f688a72006082414388e0804b008c16080fc804701fc1a2806302c2008c1dd84f700c6144c01294250172558c08140258162009403f832d077605d401182d102260bc40ab402582620eec03180230a260c0c153810302ea0eec1478271004904c61dd8131032205a2011c3bb09ee018c28581a30786008c0b1813b060a18040da811302c255c407988af278656cc3d7919a836b018c1dd851300fe010c0dd81e5087a0ad209dc163004604ea0b4c3bb00fe06ec13a830c82770eec27b80b1072e018c0b0807f037609d418691a1065a01cc16b986c81fb018c0b081b507750226a309425043d008e04483bb2c6e0c140d184f700c601fc1a2860101e60f34ad9968f207e008ca994089877658dc18281a309ee018c0ba850b0a2601fc0ae837f068a058430081e501e6569cb4793c309c60e2a031c3bb0112018c17d408981120eecb1b80fd00fe0d14c5381ba814705541af4089860a02240318203020e09840e080a30226168409d8ee9020e07ec2e7909882770c141018089020e0704130806302d207ec2c4813b1d9d05a61018107060a02240e080a3022616848d940a3820e098404480631d9e028c0ef81ff0dde26bc32285948147041c130808901463ba40fe81e71a6e53dc74840a3877605a4031815d03f6028a0e0c30500fe07041828203020e09840448ee284070c140b4808905ce0eec0318155037a559c1df858904060aa4169837103e10b4e0b4808900c60c74051837f07a90aa6031816902aa0c141dd815d0147028c03f830d068a06ec65c8f13232d070622a8344825f08ac11e8020811304bc1dd807f09ee0224165832c8113018c09780a3077601fc1528089032e0bbc0828feb04ea05740c9408980c60a941b2918303460eec305811304b6028c03f830d068a02c413a81bb2c6e0c1405584550c020b4cab583ea80c704bc1dd807f09ee07040ea80630636116c196860b23060b2cc42811303460d94353808880c704bc03f83a30776512c08996990346018c182903f0d4e0bfc1b2845b0113525c455923480c70eec81f86c105fe13dc03181c1037a435c01382e70112440c15485b1043907061dd84f70146041c1a7808b032e182c165811100c60b9401381c1220642621a7c12f00fe0d3c1d1c11106590d3e12d810701fa0eeca2581130f160e8c05542e58226041c2d283bb21ae0c1419391b2846f0c9c21c416987ba04be051812f032e04c685983ba81fb028c07e411fac6e0c1207dc17526fd028e098807f068a047c05182370345028e1dd96af023e05a422a83bb01460d9407d40a381620eec94788950f3a05d416883bb00fe028c196413187760b94a2583c7034604c407f88e08263047c1dd82e507be0f1c0d1816900fe1a9c1f380ff237a0d3c3d581bd085610cc29a854305da165c098832c87cf1a9c202834f820e25241a742e585ca0f7a1f2c2a52a650f8e15282fe87bf0bec1dd43dd80fe0cb21e3c3bb078e0a9407d43c79efe0b96089811f02d201fc9aa832c82d333541dd411f877633541dd830521ae58dc03f83dd0226047c81f953301fe0d941968345037610fc0b4411f8776435c67783c30d4e0eec27b90d72c6e01fc19683450376047c21f80b1078e0b94370933d22c6209c1f442e7803a003c05c82e687bb0c1462283ba8797195c0554131a3da43fc09843c981ca1c3a1ddc07f064a0ee60ce808a836b144c0f2415f836a034c0af43b788b20c221dac1df07810ece22d80a6875f0fec01343ab88ae) (ReplayFast.packedGroup 6 0x4c4c01540e18a2205dc2738335262627040b2811881b7054c00283fd027e03bc0c6405f8346058408986af0a1e004427383010042043c9bf897124861c6c0ce829f0279008603d818d003306740bc805a800b008c070801f000a068c0108160800b038401187cf000a055407283c9095e0f02002c0230f9e054c06d801901c215dc0d484fd21de094c03d804d0246150c0cd823d0292171cb7d805f000905261d98304824715dc1f681d681b7038409f8153004605842bb801f0f9e06a412586230c2e036c09182b30e19048e18281a302261abc1d58f6881b7068c0aa812302261abc06d412385660f22070c15301c2185c311857700461f3c08a86b9135a075a08ac13f0046007c2bb931303724c7c0a4800281c3054c01181610aee007c0918487262606e465682a5035e03843fd81e70609038601181530032052409f804b0f9e0384983811500c200120a4c13f01de052408ac511033903860d480e1016a0b3c08a9243033903860d4899f01c2076a0a4c13f02a6012c0d480ef0e3a0eb40a4819c8247008c0a98019027e1f3c2bb81a9090e13f435c92fd0336075c11e82cf0246612c0a5819d041e1444921899d013904fe0a984f9027e14820cdc0190336103a09fc153004604fc3e7816107fa077c24386b9085609ec15041df89f243bc7ec81452a8a0d2209fc15321ae0c142858023003e068c0b0857702261abc0ef859f03fa43bca97813f03e63dc20fec3050226167c2bb801f263e3bd421c41f3a7923bd20efc2fb02a5066e1e881d682a7054c20b815300461f3c2bb804b004e066c24381df03e31c4c08941df80461f3c2bb804b004e054c0cd81ab890e0b720cdc15502c2052c2588711035e10aa0a9c0230f9e15dc025802702aa066c08980e50e26121c0a9419b8046007c0d1816127be0cf200fc007003d03be01181610aee012c3e7836500d2082c1008155004e001c0d180ef086e0fec19e949f096a214442391ed03be0e7c250837d00c644b40cd80f3055606aa077c15500df0ea471e40238116008c03780ef033a04445e540ef81fa39040de80ef020d01be07e8023037a041c088944b02260b8c0f8402381d206f4037802283e313dc2bb804b004e105c1cb83050b423c920f6cfc90b1607c2011c1bd0046041a07ec2a503c6435c0de80fd00de0c9a07ec1e321ae0c1407e81bd020e168c4a495e083cf116c7914023804602fa0f2c70f053a12ca0f1c0e901fb03f415241df8742125c1d340fd89fa447c35381bd03c6077c083804b30a6044c2d284bb0bca021c1c786d901fa1bf20f1c1bd21ae0c1408382fb0b46614c11b41df89fa012c0de81df03ca078c04a83b5078207cc0de810703a206a41a18979059e4dfc11f900083c7041c03a81e283cb435c1529853064d078ec298d430226069e17a81a683bf04440a7814b024a06720edc9c126fd03bea7a80ef0242079c05f40e184aa028407041cd88ba112c18441cb84ba018a0e0c0bb060906d66dc80d51a85008e01182f8835f008c1a841a780460ef20d0c023034d06660118562827b008c09e4195804621020c4c02307610616011841c8167008c05941698046279209dc0231571037616280e5063e121c38740db9b32354c06e8f6880d706bc0d6827c808309a40df8258806b15ac189402b82a201f406d8ef08033001c03584fd263e1bbc02085b500320c140ba8169284a02d40c282c3006a00ac22d813a806b14ec298850d006a0c5402ec05d018906162c6828a82d301040038019060a01ac27e931f0b6a05d44cf840d081e15341ba82a507a6116c09d826b051504ee01186ef02ea0b0c0658563045d01ae011804100320c1429e853b000e05d40358249042e04ec1ca81a302261abc22d81951e4104ee035858300820064182820d05a901ae011804100320c1429d8531000e01ac1ca81a30276027410582ed076a116c089859f0d5e3d7a09dc02300320c141ca80070346162c38581130d5e029c7b886651ee901ae01183950a7a07a2020c019060a01ac09d8583008104ee00c82d5060901ae00c80aa8043044c35780cc8033435c82980190042090a00cd089003201ac27e840909b608f413480f1820e027e0e6831880d7435c82982a5004304c405340198d12422420687fb043e058429e80191bb6121c7314019a4461952003c62b0032001c1038184800f006401080070c5604bc8444007803214043158175013e001c925806b0e4a1d3c0b38577025e095a04fc01902ea027c0c283d106ed027e078802121ae0f140b080190c5604bc089809f013a04ec320813102d20c94175819882d3067471e413b82ea0dda04fc1750ace027a098c445076d03f644e90e5293e0cf2078c02102ea03c4116809e81e30064078812f054a0dba078c0210032514a010c0190c5603c4098809d01fa04ec01082c120b503f6315801901e204c404e858d060a03f4089803d304200ae152802a827718ac00c80f1026202740ba813b02af1404003835d0faa01aa09dc1750aea027a098c0f101fa044c1828019025e0dbc19f82a481e300640788131025e08340c2802107a20f4c112413181e204ec0df80fd060a00640ba815708b60924098825082af0c1401e8019038d04ee3158305007a006412c813b08b6071a01ec023007904ee05a85010c5609fc2b380f102ea092404f41318a02)))) (q (q (ReplayFast.packedGroup 6 0x5c01d81130976167c40c8673048e064c44382f7071101167ec8031828a122a015c12d02a2034409a4025a1ae0c14018810704c202542d1802509f2142c7ec8143005602ac7744031804a002427c931921ae118404a803f00f6468406381990061009604a8949007e13e4004841107a2435c2308024807f083c1088258804b005c4a48305007a009401dc0430566020432980e31ddd00c61828dc70062167c1c98652806337246e386591b95005e00b800f2935008e047802280574f240e940278c460062002c00507ad0066206800504b1005602a8086802339fc75581dd1ec1002600c8009002202ec182815d012a0b3413c82b1004e0054018803b0ca641e40d1802b1c8d00ee004801101760c141668015066500c605d830502ba147c0cb83330a164844329816b249a010c0c480310966014c0f6839b1fa6056c140827c806304a40bf817d050201dc115827c802b0064004801102ba02ec04a82790062244c00a865300a6162c83c913502fe065a018c027048a15bc0048011017600640ae80950a160ac421b808b0a3e065c2fd8305007a05d40dd8031010204ec3378d511b2e21fc067976a8063046c163817b2011009e004801101760254002805f004e15bc285824f008a02e404c84f72785009e008800901760c1401e815d004e0f8404098c6804f0024008805f0c2a13ec0ae80950a16001439d802705310066004801101760b3415880050032041c055908e804f011405c80992ce10066008800902ba02ec16682b1000a0064089835b0432032c0cc80270962049c92083290102372a013c1ab0295006602180810ca60d6c0658199015a0ae46e0401180120b34158800500220064083805f04d203a40318027033a0494018811302960444243816107b6398a018c063004e067409282b10dee052c0ce81250a220b3413c82b104320444243810b0966164c0b08e632aaa0d52013c33d0562000418282791006044c0a792df054a037200dc28d00b9006600482b100320b640014019800a002415882cd07f611e434283be802b15bc4ad4011800a002415882cd03dd002600880090116067c0ce8125002a01240a5401580220024045819f033a0494018805f002a0b145bb8027012209a41c385310186073c03340158062017c008808b001200141fe83f9043e06b41ec819d0a22005400d817700760234001867f04d21a1c083800b00ea006200dc19d0a22004c01d865509ca05ec3b4818500ed00560ce8511014205e401d4011807e0014004808b033e051415d8573004e00c4c46821f0906017c0ce8015065e05140ba803f015601ec0bb851121de232c01d80890d3617d400d842f00210056002803f0062017c1348687020e020c043400d801a0054c25949a8123009c2988f1d0062001402f8269020e021c0e8802e80bf0014170805e806315bc1d740199a1e34a46a78d5100620652005cd931b8e033c6a64009800a002c170805f0012001400582e10ade009c0068049207e5a64048400b80320c14004843706ca096c00585fb0ade18ac0138049230a40fc08986a7009502262b980270da6001a005c00b00120a3c12d8019060a10dc1b28089000e11847bf808102263bcc2cf888126061a9c0ac408980120994013400b800a011410f800b001213ec28582950075006600484fb21ae188413280270016003c11a80888013001400c830521ae58dc057805f0c3a009c004800b008a00fc05240af80320c1486b800504d21a1c0838075015e00fc0f740af804e15cc27b90b300fa12340a28948814b032402d405f84b20854022946880a30284993404b8b3e525c1ff40198032018a015c60102c5006600c804b00be01f403980a5004e0024005804500920544067802b00a1029632b85310a6615bc2b483330872193c2cf839280bf147c72095c90ae60b740f8404b800a068c00c8263009600fc01384f70ade15cc079848d0c0203fc02f8105097a224a02fd11f015e0582025c1a30032098c02580f30c025a0cba28113008605ba025d5dd0ade009c004800b008a0124027802b818a051c0b440198cae001417080ab000a0fec1fe821f05c211841f883f907b2195c00c802b02d21a3c089804301d900ae14181ad00420134b40810902ca4dfc02781a5011a08441028199030606c40b6817324c200c4011d3d7016500860c8801f8332032c028401988c2195c21581610a160bac089804302060cd405284e6800b15dc02580230f9e001400c801f004e435c182806304c60b24105807d00e605a200fc021086e0064011801f034605840028365012a02ec0ae83050056010c089805f068a091cab88601020100ae18281a30056017e131805f01e618041cc810480bf08fc164402b85220d1421e824680433fbc00cc0e9000b008c0a9813f000a00640108019027e03bc243814e80431f3c1f883f907fa0fec025801f090e067409281a925fa052c010820b00221a6c2fa825480430674288817709cd006601187cf0042054c00283f907fa0fec09f8577035200ac13485c704aa1c3c17690ef0956088c01d8367028a0062015c023004204fc389959f00050086011801f0346058408986af019a0454011801f0226054c00283f107f20ff41fd813f0aee012c3e781a904d207e412a84bb00be036c12a81a302c2044c357819d0a22038403d802109ce) (q (ReplayFast.packedGroup 6 0x6e1398385001601ba00cc00b047a0012006c00b014d001e00585010c56001c0978207081d001e00c8007001618ac006801b0052160c3638113060e06f408381a700e10066005862b003202d4280800704fe08ec07e81668053006c005862b003202d42808337005209fc2b582508053001c35f802d0051006e006862b0a020cdc003800b013a006c035829307a20c7407e8408803718ac005809d0032003405a800706f2179419b858b0b1a00bc14794c51fae006c259402f8c56002c04e802f001618ac2808007079e10240f18306805f003416094c4801b0e14003918301d1002e0068107001600860e5812c8017002c11e800d020e02dc010803100b200cc0178318806700341e54031801a02c2010c00b047a003408383cb005e07ba006c031012a0e1400680210226018c3478168804300c41c284610086531402e8140801b00c41c2809508c2002c05b80b5001200cc022804302c205d403085970086531402e803d004208a4c21804d047a4dfc02d80f50019018602e803d086e19c443f818503761d6409d4045806605840188385012a01cc0d181130b3e1abc02286ff05d6018a022c031070a00f4089809508c2226c44180631de601740108044806700c40198461004100ce00580b7016a042402680fa8063022c01980e900620514001403380161004004848a8063002c20180b506da0c84074803100660d9c0a74033806201d4005840306da0c840198073080202dc05a8009033a14441468061043a084c94a8dd309110186005823108060db419080b5033a00c4074807500e6100400480610046086c00580b708060c8405a828d0296002472e810f0d720194a47818b04f901860ce851102c2122c244810f037201840d781b51d9d00c6074800b0802002401880e9001602d4201840100120db41908367091501d6074800b080200241654073800e06f4005812f060d009e013830480db33bc182406b8cae055a034c6570c59019e32b82c480bf195c23c405d8cae020202dc6570205015e32b80de80ab0d1c1824053878a0c12028c0570609013e25383048007195c00140498cae1f52023c2ad0609010632b829a807f4d94182403b8cae569a01ac6572b6500ce2318304805f1a1c18240258cfa0c12011c5c7060900563448304801700940fc800b0c5201040838075006a118c01185311fea00bc0e2801500f900be10f8051005d00960058533004618a401281bf2eea087a012c305001618a42998531020e01fc2b585750242168c2d082f302261c2c376864d0665008e004800b0c52072401282590066008c27c84610a6204ac01d80df066100ee19983048047002c314802504b200cc024800b0c52009412c80330046067c00480ab03aa268401f82f302aa05ac01d966b063d00fe004800b0c5200cc0e489a111960cba019c023001618a401290d7006a01040ce851101e1008e005862900120724011846303f200d402080971b422524c1581988047002c00480250c5209641ec80ab03aa008a016c6d1000d008e71b80231ad10096012800b037e041c0e285750ad600b40fc803300b6016403c4033822e08e2016c00b037e02ac00581bf020e0c1413081c302c215ac0168095033e016c0a280eb054500b618282612371009600581bf020e15ac08e802508c602aa012c00b0a7207140048629039206fc083856b023a089c05480f90049008e0198dff1b42008c0db402583323682005c08b004a002c1828017807a04b2005c025060a00f40058017086e02ac0ea802d007e00ec2fd83f30c2e0bcc02381130976167c0c3833c808f02ac01689ad052e011c024c0df0005011e3889293056610d41d2806a807f00240e489a1004a02ac0ea800b002e00b4465803b80120f64040832f0ca63d644d28e82805b082c0014025802e002423181f90c462684016802502e209540d482690cfe1a1c083972d0076044c15e82b3013607da012c02504d2011c1a5805100f900960ce8511020e00943438227013d00ee34385a505ea3c92016c3250339009612e812c8017005c00583a500d60b1c1568425249a532c13e978d0501002e00b800b0b2e009401681f925d6044c2d2810704d2011a016c32f005a02ac023402d833e055400140258b2e0bcc23183050b3e4bac089400b8016118c0168025024100b60058463002e000a012c0df008d002e00b8009001607e431189a102421a1c846805b068e00fc0f0400b833e0c14197803d004a3ba40058155015500960fd8002802f002421b90d7012a11841828017004a00b402181130b3e00ec0058ef50b0a161c2c180530ed605fc1ce81968077435c1828095086e00242308017004a00b402181130b3e13e406581790302062403582c71e9e160c095402d860a00f404086531b2e610c6a88f59019e165c03983911b961df4065819103250096012803b012a01b403981d521ae0c142308009086e0f6403180450102194c024802d1c690126031803d214e068c338887f026604ea022c0432d06044a01dc01708c200ec6a180630086044c17b804f019612740b4403ba1ae118404085da804b435c182810704c2025403a8017015634da00bd0d7060a118404a84f9086e01a401285fb002e041c4a485a304c2468433988870f1e06640734017804a185c2fd806921ae0c14230809509f2002421b803d008a) (ReplayFast.packedGroup 5 0x10c09c802f00620b440d1401b807e0c5c009802300360d044b187fc8037006c1748161084e068c01880068037053400d8031034600dc0d0403f8046044c83681688073004c01180390591004e01f8013004600e4767403f80260b6c0834013867a00fc00980a6807f022c0cf819d024a144419e8013007e0104004837f02aa011c18f81130b2e12dcbb68851108e1b9a023c0e502aa052c02383c1046612bc24381e4808f00fc004837f063d00061b08000808b012c00040038002000c03440418006019c000403f8002000c02f403d800602e201dc05d000100e61e58000806b000cb3a403380920002018c9b1000100be0018bfc805b11cc000402b8002000c0204029800600ec00040278002000c01a40258002000ca68402384c60002010c6010001007e00190250001006e001810480331154000401388ba0002008c66f0001002e0008455000d0006031800b000205d409d833d0022068c168806d06ae044a008c00300160cf4000808b00263fbc0b184f1001254cc35384212af2096c008401380160cf408f800129fa066406582b91b8500460018191026a00ac06a80d900fa029c01c93ff0382004ca4d400b8006002c0898053034600040b187330275002e001800b02c6114cbb7400b8276000602a811300c6007c25b8001026e0582000c001025a000c005808b02ea0064000804f008e0604028801f00aa044c00d80630396041c0b1801108a60b7c5bb8f228003007c00181632ea62164403836d00aa044c00c8063020e00048ed401f80320cf200dc0e90033002c66a80430226018c00ac4f7105605a2008c36d04e6028a005c3b9023e007a003c00302c50016021813a8007002c0018019004e00541b68005000e041c00d801129ce07ba008c00b000600640138005000e00440f580d303b1006e00c83810006002c0138005043e532c00ac0190702002c00380148033002c00c80a68007002c003800300360e040fa401b8006002c01e80191dc5000e00184f900161482001c00306da041c122823d000e002c00a81ef29ce0c62001c00b07660f2c00181cd06fe03a4003800b02aa0f02001c00b1c7a0f2c0cf81550005005e0c282b90671001e00b80070016000c05384f908b60e3200cc45d08b60bec19e40178032084400b80068033001c083826100ae04b2006c1b301ae057a003c3850016001c012836d020e0064089833d001a116422480f7048e0bd405f401984be0034003838500320db40838025026200fc8218284800f001c011801a800f001c00dc021020d001e1c2827307520e1400d819f067a044c13980070346165c9ef944f02c2214442391ed0a4d))) (q (ReplayFast.packedGroup 3 0x87a000c0070e5a000c01980250001002600380210e5a0064009802302c203cc00480bf025a08fc1958220801300a40b08009047e07a2004c1c7001254ca001c00700421cb40098043022603cc0018161004e0bacbfc4003800e008407980130086044c396801900720014011800b03220b2412284f7310a1b5400182cb0d4e00942f5836500120114042815501960032005c005006a004a002c1690016004c00280148017008c00597450345002e00980150016165c0ba801b031e024c38587250c4e0aca00dc015002605d4005859709f61b0c35b9717017900561b181128017002c0098023003600bc00a8112805f) (q (ReplayFast.packedGroup 2 0x68c00291a3002d000e001816102ea004c00081a309f6001c00c802300860a3c133811b022617ec188862f05d60044abe802c80070014000918303450006002872d007200240de800b0026001c00c80030002005c0928191021a013408481a500564dfc060803b1c75002e29c801d001e06b42a3803d003e) (ReplayFast.packedGroup 0 0x18c00180130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38061 : (runProg 6 (evenMask 217) (s38061,get4 s38061 0) p38061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  intro h8 h16 h23 h27 h29 h30 h64 h72 h78 h86 h87 h92 h93 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u91 := (R u27 Z1360 27)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s38061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z4927,Z1018,Z1018⟩,⟨Z1984,(R (R Z5569 u23 23) u87 87),Z1984,Z1984⟩,⟨Z2748,(R Z7308 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z187,Z3828,Z187,Z187⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5063 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5780,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2878,(R (R Z7482 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z460,(R Z4160 u78 78),Z460,Z460⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5183 u78 78),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2363 109),(R (R Z6669 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z758,Z4468,Z758,Z758⟩,⟨(R u107 Z1818 107),Z5311,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z6996 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4970 u23 23) u87 87),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2022,Z5614,Z2022,Z2022⟩,⟨(R u86 Z2775 86),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1339,(R Z5085 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2222 43),Z5811,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z7532 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4233,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5206,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6779,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u109 Z3134 109),(R Z7757 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,Z5351,Z1860,Z1860⟩,⟨Z2646,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1135 86),Z4990,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2054,Z5635,Z2054,Z2054⟩,⟨Z2816,(R Z7389 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z341,Z3942,Z341,Z341⟩,⟨(R u27 Z1365 27),(R Z5120 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2298 45),Z5863,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2982 106),(R Z7634 u30 30),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z593,Z4296,Z593,Z593⟩,⟨(R (R Z1650 u16 16) u64 64),Z5243,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6844 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3202,(R Z7789 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u86 Z926 86),Z4666,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1888 u108 108),Z5413,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2669,Z7149,Z2669,Z2669⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1220 8),Z5034,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2077,Z5757,Z2077,Z2077⟩,⟨Z2847,(R Z7434 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z372 8),Z4112,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u27 Z1421 27),(R Z5160 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2325 109),(R Z6264 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7675,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4416 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5288,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3252,(R (R Z7836 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z995,(R Z4904 u78 78),Z995,Z995⟩,⟨Z1956,(R (R Z5548 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7238 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z4933,Z1025,Z1025⟩,⟨Z1990,(R (R Z5579 u23 23) u87 87),Z1990,Z1990⟩,⟨(R Z2759 u22 22),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z192 u72 72),Z3833,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1311,(R Z5068 u78 78),Z1311,Z1311⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),Z5785,(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,⟨(R Z2887 u128 128),(R Z7502 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z488,(R Z4180 u78 78),Z488,Z488⟩,⟨Z1558,(R Z5187 u78 78),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6721 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3080,(R (R Z7733 u30 30) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z773,Z4562,Z773,Z773⟩,⟨(R u107 Z1830 107),(R (R Z5331 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1123 86),(R (R Z4975 u23 23) u87 87),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2038,Z5620,Z2038,Z2038⟩,⟨(R u86 Z2779 86),(R (R Z7362 u16 16) u30 30),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1350,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1350,Z1350⟩,⟨(R u107 Z2235 107),Z5818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,(R (R Z7551 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z551 107),Z4238,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R Z5227 u23 23) u87 87),(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,⟨(R u49 Z2491 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3145 109),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4612,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,Z5378,Z1864,Z1864⟩,⟨Z2650,(R (R Z7094 u64 64) u128 128),Z2650,Z2650⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1139 86),Z5017,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u8 Z2058 8),Z5644,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2827,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4056,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u27 Z1381 27),(R Z5125 u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2306 45),Z5868,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2986 106),(R Z7647 u92 92),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4372 u23 23) u87 87),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1659,Z5268,Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z936,Z4700,Z936,Z936⟩,⟨(R u45 Z1899 45),(R (R Z5513 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2673,(R (R Z7169 u64 64) u128 128),Z2673,Z2673⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R u86 Z1240 86),Z5047,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨Z2856,(R (R Z7444 u30 30) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4124 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1425,(R Z5164 u78 78),Z1425,Z1425⟩,⟨Z2329,(R (R Z6348 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7681 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4432,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1755 u42 42),Z5294,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2551 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3261 u128 128),(R (R Z7842 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z999,(R Z4911 u78 78),Z999,Z999⟩,⟨Z1965,(R (R Z5554 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z7255 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,(R (R Z4938 u23 23) u87 87),Z1034,Z1034⟩,⟨Z1994,(R (R Z5583 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u86 Z2764 86),(R (R Z7334 u16 16) u30 30),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R Z5072 u78 78),Z1321,Z1321⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5789,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R Z2891 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4198 u23 23) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1572,(R Z5191 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z7738 u30 30) u92 92),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z810,Z4576,Z810,Z810⟩,⟨Z1841,(R (R Z5337 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2616 113),Z7027,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1127 86),Z4981,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2046,Z5624,Z2046,Z2046⟩,⟨Z2790,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u8 Z262 8),Z3879,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1354 u92 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2240 107),Z5828,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2964,(R (R Z7577 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z573,Z4248,Z573,Z573⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z5232 u23 23) u87 87),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2506 113),(R Z6819 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7777 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z883,Z4624,Z883,Z883⟩,⟨Z1873,Z5393,Z1873,Z1873⟩,⟨Z2661,Z7112,Z2661,Z2661⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1143 86),Z5021,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2063,Z5648,Z2063,Z2063⟩,⟨(R Z2836 u87 87),(R Z7402 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z356 8),Z4072,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1385 27),(R Z5150 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2311 45),Z5953,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2990,(R Z7654 u30 30),Z2990,Z2990⟩⟩,⟨⟨Z618,(R (R Z4392 u23 23) u87 87),Z618,Z618⟩,⟨(R (R Z1674 u92 92) u128 128),Z5274,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2522,(R (R Z6882 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3211,(R (R Z7816 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z985 u87 87),Z4712,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z5518 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2677,Z2677⟩,Z3506⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3813,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1254,Z5051,Z1254,Z1254⟩,⟨Z2092,Z5766,Z2092,Z2092⟩,⟨(R Z2865 u64 64),(R Z7451 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,(R Z5169 u78 78),Z1429,Z1429⟩,⟨(R u45 Z2337 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3037 107),(R (R Z7687 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4451,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u106 Z1772 106),Z5303,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2555 113),(R Z6972 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3318,(R (R Z7848 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z1003,(R Z4916 u78 78),Z1003,Z1003⟩,⟨Z1970,(R (R Z5558 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u92 92),Z4948,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2017,Z5608,Z2017,Z2017⟩,⟨Z2771,(R Z7340 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1328 u30 30),(R Z5079 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2213 43),Z5798,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R Z7525 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4216,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1578 27),Z5198,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6767 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3111 45),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4584,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1852,Z5343,Z1852,Z1852⟩,⟨Z2633,(R (R Z7036 u64 64) u128 128),Z2633,Z2633⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1131 86),Z4986,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2050,Z5629,Z2050,Z2050⟩,⟨Z2808,(R Z7384 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3883,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1358,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1358,Z1358⟩,⟨(R u43 Z2249 43),Z5836,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u106 Z2975 106),(R (R Z7611 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z588 u16 16),Z4274,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5238,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2510 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7784 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z907,Z4642,Z907,Z907⟩,⟨Z1882,Z5408,Z1882,Z1882⟩,⟨Z2665,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2665,Z2665⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1147 86),Z5027,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u8 Z2067 8),Z5652,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2841,(R Z7424 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z363 8),Z4092,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1417 27),(R Z5155 u78 78),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2317 109),Z6077,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R (R Z7666 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4406 u23 23) u87 87),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5281,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6891 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3236 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z991,Z4720,Z991,Z991⟩,⟨Z1943,(R (R Z5543 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2681,Z7200,Z2681,Z2681⟩,Z3524⟩⟩,⟨⟨⟨Z165,Z3821,Z165,Z165⟩,⟨(R (R Z1301 u91 91) u93 93),Z5056,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R Z2099 u72 72),Z5771,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2870,(R Z7459 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),(R Z4140 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,(R Z5174 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2357 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3061,(R Z7697 u30 30),Z3061,Z3061⟩⟩,⟨⟨Z752,Z4458,Z752,Z752⟩,⟨Z1784,Z5307,Z1784,Z1784⟩,⟨Z2574,(R Z6982 u92 92),Z2574,Z2574⟩,Z3327⟩,⟨⟨Z1007,(R Z4920 u78 78),Z1007,Z1007⟩,⟨Z1980,(R (R Z5563 u23 23) u87 87),Z1980,Z1980⟩,⟨Z2731,(R Z7295 u16 16),Z2731,Z2731⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,Z4928,Z1019,Z1019⟩,⟨Z1985,(R (R Z5570 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2755,(R (R Z7310 u16 16) u92 92),Z2755,Z2755⟩⟩,⟨⟨(R Z188 u72 72),Z3829,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1307,(R Z5064 u78 78),Z1307,Z1307⟩,⟨(R u106 Z2198 106),Z5782,(R u106 Z2198 106),(R u106 Z2198 106)⟩,⟨Z2879,(R (R Z7487 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z470,(R Z4172 u78 78),Z470,Z470⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5184 u78 78),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6713,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3076,(R (R Z7711 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z764,Z4554,Z764,Z764⟩,⟨(R u107 Z1819 107),Z5312,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1078 86),(R (R Z4971 u23 23) u87 87),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2025,Z5615,Z2025,Z2025⟩,⟨(R u86 Z2776 86),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1340,(R Z5086 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2223 43),Z5814,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7534 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4234,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1588 29),(R (R Z5222 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2483 u108 108),Z6781,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u109 Z3137 109),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,Z5373,Z1861,Z1861⟩,⟨Z2647,(R Z7073 u30 30),Z2647,Z2647⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1136 86),Z5012,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2055,Z5636,Z2055,Z2055⟩,⟨Z2818,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z344,Z3962,Z344,Z344⟩,⟨(R u27 Z1368 27),(R Z5122 u78 78),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 Z2299 45),Z5864,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R (R Z7642 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z596,Z4299,Z596,Z596⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5244,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3203,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u86 Z927 86),Z4696,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R Z1889 u108 108),Z5415,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2670,(R (R Z7151 u64 64) u128 128),Z2670,Z2670⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),Z5035,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2078,Z5758,Z2078,Z2078⟩,⟨Z2850,(R Z7435 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4116,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u27 Z1422 27),(R Z5161 u78 78),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2326 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3011 43),(R (R Z7677 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4418 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5289,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6920 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3255,Z7837,Z3255,Z3255⟩⟩,⟨⟨Z996,(R Z4905 u78 78),Z996,Z996⟩,⟨Z1959,(R (R Z5549 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u49 Z2699 49),Z7246,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,Z4934,Z1027,Z1027⟩,⟨Z1991,(R (R Z5580 u23 23) u87 87),Z1991,Z1991⟩,⟨(R Z2760 u22 22),(R (R Z7323 u16 16) u30 30),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z193 u72 72),Z3842,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1315,(R Z5069 u78 78),Z1315,Z1315⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),Z5786,(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,⟨(R Z2888 u128 128),(R Z7503 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4184 u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u86 Z1560 86),(R Z5188 u78 78),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6722 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7735 u30 30) u92 92),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z775,Z4572,Z775,Z775⟩,⟨Z1833,(R (R Z5332 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1124 86),(R (R Z4976 u23 23) u87 87),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2041,Z5621,Z2041,Z2041⟩,⟨(R u86 Z2780 86),(R (R Z7368 u16 16) u30 30),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1351,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1351,Z1351⟩,⟨(R u107 Z2236 107),Z5819,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2950,(R (R Z7556 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R Z5228 u23 23) u87 87),(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,⟨(R u49 Z2495 49),Z6794,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3153 u93 93),(R (R (R Z7767 u64 64) u92 92) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4614,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,Z5379,Z1866,Z1866⟩,⟨Z2651,(R (R Z7106 u64 64) u128 128),Z2651,Z2651⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1140 86),Z5018,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u8 Z2059 8),Z5645,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2830,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4066 u23 23) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u27 Z1382 27),(R Z5126 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2308 45),Z5869,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2987,(R Z7648 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z4382 u23 23) u87 87),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1665,Z5269,Z1665,Z1665⟩,⟨(R u113 Z2519 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z959 u23 23),Z4702,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1905 45),(R (R Z5514 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2674,(R (R Z7171 u64 64) u128 128),Z2674,Z2674⟩,Z3498⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3800,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u86 Z1242 86),Z5048,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2086,Z5763,Z2086,Z2086⟩,⟨Z2859,(R Z7445 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z406,(R Z4126 u78 78),Z406,Z406⟩,⟨Z1426,(R Z5165 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2331 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3028 107),Z7682,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z724,Z4436,Z724,Z724⟩,⟨(R Z1756 u42 42),Z5295,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2552 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3262 u128 128),Z7843,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1000,(R Z4912 u78 78),Z1000,Z1000⟩,⟨Z1966,(R (R Z5555 u23 23) u87 87),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u92 92),Z4939,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1995,(R (R Z5584 u23 23) u87 87),Z1995,Z1995⟩,⟨Z2768,(R Z7335 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1322,Z1322⟩,⟨(R u43 Z2210 43),Z5792,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2892 u128 128),(R Z7513 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4200 u23 23) u87 87),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R Z5192 u78 78),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨Z2435,Z6736,Z2435,Z2435⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7739 u30 30) u92 92),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z813,Z4578,Z813,Z813⟩,⟨Z1849,(R (R Z5338 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1128 86),Z4982,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2047,Z5625,Z2047,Z2047⟩,⟨Z2795,(R Z7377 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z272 u22 22),Z3880,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1355 u92 92),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),Z5830,(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨(R Z2970 u42 42),(R (R Z7587 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z579,Z4252,Z579,Z579⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R Z5233 u23 23) u87 87),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2507 113),(R Z6820 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z904 u22 22),Z4632,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1875,Z5394,Z1875,Z1875⟩,⟨Z2662,(R (R Z7117 u64 64) u128 128),Z2662,Z2662⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1144 86),Z5024,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u8 Z2064 8),Z5649,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2837 u87 87),Z7405,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z357 8),Z4082,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1414 27),(R Z5152 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2312 45),(R Z5989 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u106 Z2991 106),(R Z7655 u30 30),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4396 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5275,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3232 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4714,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1925 109),(R (R Z5519 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,Z7191,Z2678,Z2678⟩,Z3517⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3816,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5053,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2096,Z5767,Z2096,Z2096⟩,⟨(R Z2866 u64 64),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,(R Z5170 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2338 45),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u107 Z3042 107),(R (R Z7688 u30 30) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4452,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u106 Z1774 106),Z5304,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2556 113),(R Z6973 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3321,(R (R Z7850 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z1004,(R Z4917 u78 78),Z1004,Z1004⟩,⟨Z1972,(R (R Z5559 u23 23) u87 87),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u92 92),Z4949,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2018,Z5609,Z2018,Z2018⟩,⟨Z2772,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1329 u30 30),(R Z5080 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2214 43),Z5799,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R Z7526 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4218,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1579 27),Z5203,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6770 u16 16) u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z826 u78 78),Z4586,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,Z5347,Z1853,Z1853⟩,⟨Z2639,(R Z7056 u16 16),Z2639,Z2639⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1132 86),Z4987,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2051,Z5630,Z2051,Z2051⟩,⟨(R Z2809 u23 23),(R Z7385 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R Z1359 u92 92),(R Z5117 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2250 43),Z5837,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2976,(R (R Z7622 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z590 u16 16),Z4276,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5239,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6840 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3189,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z908 u22 22),Z4644,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1884 u108 108),Z5409,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2666,(R Z7139 u30 30),Z2666,Z2666⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,Z5028,Z1201,Z1201⟩,⟨(R u8 Z2068 8),Z5753,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2843,Z7428,Z2843,Z2843⟩⟩,⟨⟨(R u8 Z365 8),Z4102,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1418 27),(R Z5156 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2319 109),Z6085,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3002 43),(R (R Z7672 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4408 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5282,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6892 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,Z7833,Z3237,Z3237⟩⟩,⟨⟨Z992,Z4724,Z992,Z992⟩,⟨Z1949,(R (R Z5544 u23 23) u87 87),Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3525⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5057 u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R Z2100 u72 72),Z5772,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2872,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z449 65),(R Z4150 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1477 29),(R Z5175 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3067,(R Z7699 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z753,Z4460,Z753,Z753⟩,⟨(R u43 Z1789 43),Z5308,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R (R Z6991 u64 64) u128 128),Z2575,Z2575⟩,Z3328⟩,⟨⟨Z1008,Z4921,Z1008,Z1008⟩,⟨Z1981,(R (R Z5564 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2734,(R (R Z7298 u16 16) u30 30),Z2734,Z2734⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,Z4929,Z1021,Z1021⟩,⟨Z1987,(R (R Z5577 u23 23) u87 87),Z1987,Z1987⟩,⟨(R Z2756 u22 22),(R (R Z7311 u16 16) u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z189 u72 72),Z3830,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1309,(R Z5065 u78 78),Z1309,Z1309⟩,⟨(R u106 Z2200 106),Z5783,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨Z2882,(R (R Z7488 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z471,(R Z4174 u78 78),Z471,Z471⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5185 u78 78),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z767,Z4558,Z767,Z767⟩,⟨(R u107 Z1827 107),(R (R Z5327 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z7003 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4972 u23 23) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2032,Z5616,Z2032,Z2032⟩,⟨Z2777,(R (R Z7354 u16 16) u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1342,(R Z5087 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2224 43),Z5815,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2942 u105 105),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u107 Z545 107),Z4235,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1591 27),(R (R Z5225 u23 23) u87 87),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z6783 u92 92),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨(R u109 Z3139 109),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,Z5374,Z1862,Z1862⟩,⟨Z2648,(R (R Z7081 u64 64) u128 128),Z2648,Z2648⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1137 86),Z5013,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u8 Z2056 8),Z5637,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2819,(R Z7392 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4050 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u27 Z1369 27),(R Z5123 u78 78),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2300 45),Z5866,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2984 106),(R (R Z7643 u30 30) u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z602,Z4308,Z602,Z602⟩,⟨Z1653,Z5245,Z1653,Z1653⟩,⟨(R u113 Z2516 113),(R Z6850 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R Z7791 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u86 Z928 86),Z4697,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1890,(R (R Z5511 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2671,(R (R Z7162 u64 64) u128 128),Z2671,Z2671⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5039,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2080,Z5759,Z2080,Z2080⟩,⟨Z2852,Z7442,Z2852,Z2852⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4120,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u27 Z1423 27),(R Z5162 u78 78),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u109 Z2327 109),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7678,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4420 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1731,Z5290,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3258 u128 128),(R (R Z7839 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z997,(R (R (R Z4907 u23 23) u78 78) u87 87),Z997,Z997⟩,⟨Z1962,(R (R Z5550 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u49 Z2700 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,Z4935,Z1028,Z1028⟩,⟨Z1992,(R (R Z5581 u23 23) u87 87),Z1992,Z1992⟩,⟨Z2762,(R Z7324 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z194,Z3845,Z194,Z194⟩,⟨Z1316,(R Z5070 u78 78),Z1316,Z1316⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),Z5787,(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,⟨Z2889,Z7506,Z2889,Z2889⟩⟩,⟨⟨Z499,(R Z4186 u78 78),Z499,Z499⟩,⟨(R u86 Z1563 86),(R Z5189 u78 78),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6727,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R Z7736 u30 30) u92 92),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z776,Z4573,Z776,Z776⟩,⟨Z1837,(R (R Z5335 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z7023,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1125 86),(R (R Z4977 u23 23) u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2043,Z5622,Z2043,Z2043⟩,⟨Z2781,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z249 8),Z3877,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1352,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1352,Z1352⟩,⟨(R u107 Z2237 107),Z5821,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2957,(R (R Z7560 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z559 u91 91),Z4244,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z5230 u23 23) u87 87),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2496 49),(R Z6796 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z5381,Z1867,Z1867⟩,⟨Z2659,(R Z7108 u92 92),Z2659,Z2659⟩,Z3455⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u86 Z1141 86),Z5019,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2060,Z5646,Z2060,Z2060⟩,⟨Z2834,Z7399,Z2834,Z2834⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4068 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u27 Z1383 27),(R Z5148 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2309 45),Z5870,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u106 Z2988 106),(R Z7649 u92 92),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4384 u23 23) u87 87),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1672 u92 92),Z5270,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2520 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3209,(R (R Z7807 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4704,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1913,(R (R Z5516 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2675,(R (R Z7172 u64 64) u128 128),Z2675,Z2675⟩,Z3500⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3810,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1245,Z5049,Z1245,Z1245⟩,⟨Z2087,Z5764,Z2087,Z2087⟩,⟨(R Z2861 u64 64),(R Z7447 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4128 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R Z5167 u78 78),Z1427,Z1427⟩,⟨(R u45 Z2332 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3031 107),(R (R Z7684 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4440,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u106 Z1768 106),Z5296,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2553 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3263,(R (R Z7845 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1001,(R Z4913 u78 78),Z1001,Z1001⟩,⟨Z1967,(R (R Z5556 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7263 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u92 92),Z4942,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1996,(R (R Z5585 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u86 Z2769 86),(R Z7338 u16 16),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1323,(R Z5075 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2211 43),Z5794,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u49 Z2902 49),(R (R Z7522 u30 30) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4202,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1575 29),(R (R Z5194 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2456 u64 64),(R Z6739 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3105,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z822,Z4580,Z822,Z822⟩,⟨Z1850,(R (R Z5339 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2626,(R (R Z7033 u64 64) u128 128),Z2626,Z2626⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1129 86),Z4983,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2048,Z5627,Z2048,Z2048⟩,⟨Z2801,(R Z7380 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u86 Z283 86),Z3881,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1356 u92 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2247 43),Z5831,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2971 u42 42),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4258 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,(R (R Z5234 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z6824,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7782 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z905 u22 22),Z4636,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1876,Z5395,Z1876,Z1876⟩,⟨Z2663,(R Z7131 u92 92),Z2663,Z2663⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1145 86),Z5025,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u8 Z2065 8),Z5650,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2838 u87 87),Z7406,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u8 Z359 8),Z4084,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u27 Z1415 27),(R Z5153 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2315 109),(R Z6037 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2992 106),(R Z7657 u30 30),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4402 u23 23) u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5276,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2524 49),(R Z6885 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z989,Z4716,Z989,Z989⟩,⟨(R u109 Z1930 109),(R (R Z5520 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,(R Z7192 u92 92),Z2679,Z2679⟩,Z3519⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3817,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u27 Z1258 27),Z5054,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R Z2097 u72 72),Z5769,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2867,(R Z7456 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,(R Z5171 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2339 45),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3047 u91 91),(R Z7695 u92 92),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z750,Z4454,Z750,Z750⟩,⟨(R u106 Z1775 106),Z5305,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2557 113),Z6976,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3322,(R (R Z7851 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1005,(R Z4918 u78 78),Z1005,Z1005⟩,⟨Z1973,(R (R Z5561 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u113 Z2725 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3658,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u92 92),(R (R Z4966 u23 23) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2020,Z5610,Z2020,Z2020⟩,⟨(R u86 Z2773 86),(R (R Z7343 u16 16) u92 92),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u30 30),(R Z5083 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2216 43),Z5801,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4220,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,Z5204,Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6776 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3117 45),(R Z7755 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4588,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1858,Z5349,Z1858,Z1858⟩,⟨Z2642,(R (R Z7059 u16 16) u30 30),Z2642,Z2642⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1133 86),Z4988,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2052,Z5631,Z2052,Z2052⟩,⟨(R Z2810 u23 23),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z304 8),Z3885,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u27 Z1361 27),(R Z5118 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2251 43),Z5848,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u106 Z2978 106),(R (R Z7626 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z591 u16 16),Z4284,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5240,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6841 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3191,(R Z7787 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R u86 Z920 86),Z4648,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R Z1885 u108 108),Z5410,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2667,(R Z7140 u30 30),Z2667,Z2667⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1218 8),Z5031,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2069 8),Z5754,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2844,Z7429,Z2844,Z2844⟩⟩,⟨⟨(R u8 Z366 8),Z4104,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u27 Z1419 27),(R Z5157 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2320 109),(R (R Z6097 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3005 43),Z7673,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4412 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5283,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),Z6895,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3248,Z7834,Z3248,Z3248⟩⟩,⟨⟨Z993,Z4728,Z993,Z993⟩,⟨Z1953,(R (R Z5546 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u49 Z2686 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3545⟩⟩,⟨⟨⟨Z176,Z3825,Z176,Z176⟩,⟨(R Z1304 u91 91),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2101 u72 72),Z5773,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2873,(R (R Z7467 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z455 u105 105),(R Z4152 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5176 u78 78),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3073 u64 64),(R Z7700 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z755,Z4462,Z755,Z755⟩,⟨(R u43 Z1793 43),Z5309,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3337⟩,⟨⟨Z1009,(R (R Z4923 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1982,(R (R Z5565 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2736,(R Z7299 u16 16),Z2736,Z2736⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1022,Z4932,Z1022,Z1022⟩,⟨Z1988,(R (R Z5578 u23 23) u87 87),Z1988,Z1988⟩,⟨(R Z2757 u22 22),(R Z7312 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z190 u72 72),Z3831,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1310,(R Z5066 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2201 106),Z5784,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2885,(R Z7492 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R Z483 u42 42),(R Z4176 u78 78),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u86 Z1556 86),(R Z5186 u78 78),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6719,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7732 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z772,Z4560,Z772,Z772⟩,⟨(R u107 Z1828 107),(R (R Z5330 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1122 86),(R (R Z4974 u23 23) u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2034,Z5617,Z2034,Z2034⟩,⟨(R u86 Z2778 86),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1343,Z1343⟩,⟨(R u43 Z2225 43),Z5816,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R (R Z7545 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),Z4236,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,(R (R Z5226 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u49 Z2490 49),Z6788,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3143 109),(R Z7763 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,Z5377,Z1863,Z1863⟩,⟨Z2649,(R Z7086 u30 30),Z2649,Z2649⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1138 86),Z5014,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2057,Z5643,Z2057,Z2057⟩,⟨Z2821,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z348 u72 72),(R Z4052 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1371 27),(R Z5124 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2301 45),Z5867,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,(R Z7646 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4370 u23 23) u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1654,Z5246,Z1654,Z1654⟩,⟨(R u113 Z2517 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z933,Z4699,Z933,Z933⟩,⟨(R u45 Z1892 45),(R (R Z5512 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,(R (R Z7166 u64 64) u128 128),Z2672,Z2672⟩,Z3495⟩⟩,⟨⟨⟨Z139,Z3795,Z139,Z139⟩,⟨(R u86 Z1238 86),Z5041,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2081,Z5760,Z2081,Z2081⟩,⟨Z2853,(R (R Z7443 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4122 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1424,(R Z5163 u78 78),Z1424,Z1424⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R u43 Z3016 43),Z7679,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4430,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1754,Z5291,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6926 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3260 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z998,(R Z4908 u78 78),Z998,Z998⟩,⟨Z1964,(R (R Z5551 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z4936,Z1031,Z1031⟩,⟨Z1993,(R (R Z5582 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2763,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,(R Z5071 u78 78),Z1317,Z1317⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),Z5788,(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨(R Z2890 u128 128),Z7507,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4188 u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5190 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7737 u30 30) u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z809,Z4575,Z809,Z809⟩,⟨Z1840,(R (R Z5336 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1126 86),(R (R Z4978 u23 23) u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2044,Z5623,Z2044,Z2044⟩,⟨Z2787,(R Z7374 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z258 8),Z3878,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1353,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1353,Z1353⟩,⟨(R u107 Z2238 107),Z5822,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2959,(R (R Z7563 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z565,Z4246,Z565,Z565⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5231 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3179 u64 64),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,Z5382,Z1869,Z1869⟩,⟨Z2660,(R Z7109 u30 30),Z2660,Z2660⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1142 86),Z5020,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R u8 Z2062 8),Z5647,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2835 u87 87),(R Z7401 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u8 Z354 8),Z4070,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u27 Z1384 27),(R Z5149 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2310 45),Z5871,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u106 Z2989 106),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z4388 u23 23) u87 87),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5273,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4708,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1918 109),(R (R Z5517 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2676,(R (R Z7179 u16 16) u30 30),Z2676,Z2676⟩,Z3501⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3811,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5050,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2089,Z5765,Z2089,Z2089⟩,⟨(R Z2864 u64 64),(R Z7448 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z429,(R (R (R Z4133 u23 23) u78 78) u87 87),Z429,Z429⟩,⟨Z1428,(R Z5168 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2333 45),(R Z6497 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3033 107),(R (R Z7686 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4450,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u106 Z1771 106),Z5297,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2554 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3317,(R (R Z7847 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1002,(R Z4914 u78 78),Z1002,Z1002⟩,⟨Z1969,(R (R Z5557 u23 23) u87 87),Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨Z2006,(R (R Z5586 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u86 Z2770 86),(R Z7339 u16 16),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z5078 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2212 43),Z5795,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2916,(R Z7523 u92 92),Z2916,Z2916⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨(R u29 Z1576 29),Z5195,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2457 u16 16),(R (R Z6747 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3108 45),(R Z7743 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4582,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1851,Z5342,Z1851,Z1851⟩,⟨Z2628,(R (R Z7035 u64 64) u128 128),Z2628,Z2628⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1130 86),Z4984,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2049,Z5628,Z2049,Z2049⟩,⟨Z2804,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u86 Z292 86),Z3882,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1357 u92 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2248 43),Z5835,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2973,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4260 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,Z5237,Z1630,Z1630⟩,⟨(R u113 Z2509 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3183 u30 30),(R Z7783 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z906 u22 22),Z4640,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1879,Z5396,Z1879,Z1879⟩,⟨Z2664,(R Z7132 u92 92),Z2664,Z2664⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1146 86),Z5026,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2066,Z5651,Z2066,Z2066⟩,⟨Z2840,(R (R Z7410 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z360 8),Z4088,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u27 Z1416 27),(R Z5154 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2316 109),Z6073,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2994,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4404 u23 23) u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1678,Z5278,Z1678,Z1678⟩,⟨(R u49 Z2525 49),Z6889,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3235 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z990,Z4718,Z990,Z990⟩,⟨Z1939,(R (R Z5542 u23 23) u87 87),Z1939,Z1939⟩,⟨Z2680,(R Z7193 u30 30),Z2680,Z2680⟩,Z3521⟩⟩,⟨⟨⟨Z161,Z3818,Z161,Z161⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5055,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R Z2098 u72 72),Z5770,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2869,(R Z7458 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z443 65),(R Z4138 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1432,(R Z5173 u78 78),Z1432,Z1432⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6581 u30 30),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3052,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z751,Z4456,Z751,Z751⟩,⟨Z1780,Z5306,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3325⟩,⟨⟨Z1006,(R Z4919 u78 78),Z1006,Z1006⟩,⟨Z1975,(R (R Z5562 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z7293 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z4969 u23 23) u87 87),Z1042,Z1042⟩,⟨Z2021,Z5613,Z2021,Z2021⟩,⟨Z2774,(R (R Z7344 u16 16) u30 30),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z231 65),Z3864,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1333 u30 30),(R Z5084 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2218 43),Z5809,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2930 113),(R Z7531 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4224,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5205,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨Z2476,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2476,Z2476⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7756 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4589,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1859,Z5350,Z1859,Z1859⟩,⟨Z2645,(R Z7060 u16 16),Z2645,Z2645⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1134 86),Z4989,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u8 Z2053 8),Z5634,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2815,(R Z7388 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z309 8),Z3886,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u27 Z1362 27),(R Z5119 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2252 43),Z5851,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2979,(R (R Z7632 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z592,Z4295,Z592,Z592⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5242,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6843 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3201,(R Z7788 u30 30),Z3201,Z3201⟩⟩,⟨⟨(R u86 Z922 86),Z4656,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1887 u108 108),Z5411,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2668,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2668,Z2668⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1219,Z5033,Z1219,Z1219⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨Z2846,(R (R Z7433 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z369 8),Z4108,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u27 Z1420 27),(R Z5158 u78 78),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2321 109),(R (R Z6099 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3007 43),Z7674,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4414 u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5284,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3250,Z7835,Z3250,Z3250⟩⟩,⟨⟨Z994,Z4732,Z994,Z994⟩,⟨Z1955,(R (R Z5547 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z7229 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3546⟩⟩,⟨⟨⟨Z181,Z3826,Z181,Z181⟩,⟨(R Z1305 u93 93),(R Z5060 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5779,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2876,(R (R Z7478 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z459,(R Z4156 u78 78),Z459,Z459⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5177 u78 78),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3074 u64 64),(R Z7702 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z756,Z4464,Z756,Z756⟩,⟨(R u107 Z1815 107),Z5310,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z6995 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3339⟩,⟨⟨Z1016,Z4924,Z1016,Z1016⟩,⟨Z1983,(R (R Z5567 u23 23) u87 87),Z1983,Z1983⟩,⟨Z2745,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2745,Z2745⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38061 ok38061)
