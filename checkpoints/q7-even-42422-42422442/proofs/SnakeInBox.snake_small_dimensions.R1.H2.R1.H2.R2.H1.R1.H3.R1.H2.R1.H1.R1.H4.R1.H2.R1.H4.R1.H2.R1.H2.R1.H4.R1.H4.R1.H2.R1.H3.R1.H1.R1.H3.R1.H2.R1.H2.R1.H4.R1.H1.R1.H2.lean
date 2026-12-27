import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s18530 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371900836136794882072) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1071979320820219984) (lf 22542605918217) (lf 22542605918217)) (lf 15101206729) (lf 9445872513900345131228)) (node (node (lf 110512261177481) (lf 139653010145376) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466515) (lf 140749836845104) (lf 1466515) (lf 1466515)) (lf 1827037) (lf 3244337)) (node (node (lf 88520417992841) (lf 1004379691844468744) (lf 88520417992841) (lf 88520417992841)) (lf 1432179870104240158) (lf 7047258181) (lf 3449251)) (node (node (lf 3959644179) (lf 17181696160) (lf 3959644179) (lf 3959644179)) (lf 110514274869385) (lf 17114718415) (lf 1008911880586788928))) (node (node (node (lf 7158066364012550996100) (lf 102265856147496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 1071944681372106760) (lf 128104447385737) (lf 128104447385737)) (lf 9003002018649834406084) (lf 17249050849)) (node (node (lf 11476885643) (lf 9297996775047603634216) (lf 11476885643) (lf 11476885643)) (lf 1098979476094877844) (lf 8389402717) (lf 3440961)) (node (node (lf 46730922074117) (lf 1004396184787566604) (lf 46730922074117) (lf 46730922074117)) (lf 175926223028280) (lf 7047274535) (lf 3506559)) (node (node (lf 8191210140627843072142) (lf 1004403883113906214) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1679437) (lf 7986896947) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 17047060606) (lf 13221601413) (lf 13221601413)) (node (lf 11611234445) (lf 9002947931467330224136) (lf 11611234445) (lf 11611234445)) (lf 1777815) (lf 3293453)) (node (node (lf 918828891447050372) (lf 1144016571477246010) (lf 918828891447050372) (lf 918828891447050372)) (lf 1405158271937216536) (lf 2089183) (lf 3490133)) (node (node (lf 10268893319) (lf 122605076348942) (lf 10268893319) (lf 10268893319)) (lf 117111747322053) (lf 15638012073) (lf 1597612)) (node (node (lf 8265006124671624741008) (lf 122608700391472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 100949364644900102929465414) (lf 974951) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 112163608428616) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040583311) (lf 936849888300892216) (lf 16040583311) (lf 16040583311)) (lf 729161) (lf 3178789)) (node (node (lf 13892837519) (lf 9298059838636526469184) (lf 13892837519) (lf 13892837519)) (lf 9224227823600260169882) (lf 9445746397716005126304) (lf 3260771)) (node (node (lf 88520954929289) (lf 140752454844436) (lf 88520954929289) (lf 88520954929289)) (lf 13893181639) (lf 15906726061) (lf 17046986878)) (node (node (lf 11611218085) (lf 1071979319209607224) (lf 11611218085) (lf 11611218085)) (lf 53331750395921) (lf 8523833459) (lf 954857689203769368)))) (node (node (node (node (lf 155659) (lf 92369580261406) (lf 155659) (lf 155659)) (node (lf 31339370061861) (lf 1099008066416705644) (lf 31339370061861) (lf 31339370061861)) (lf 8265082710607389065360) (lf 14093884496544365527102)) (node (node (lf 7379454317793297612932) (lf 9371702681051725103134) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515699) (lf 1153025970560024632) (lf 1515699) (lf 1515699)) (lf 1827019) (lf 3227955)) (node (node (lf 114909770817677) (lf 1004393985495842824) (lf 114909770817677) (lf 114909770817677)) (lf 12953575583) (lf 7315693605) (lf 3219847)) (node (node (lf 12550627475) (lf 1004400584444756004) (lf 12550627475) (lf 12550627475)) (lf 128107132035209) (lf 16040927441) (lf 954875284275494988))) (node (node (node (lf 1409392645) (lf 116559507521576) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962452104) (lf 7674593206973476683784) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 9003002017000365523092) (lf 1157564759124213952)) (node (node (lf 42332338626571) (lf 7600923341861002149928) (lf 42332338626571) (lf 42332338626571)) (lf 12819259559) (lf 15101305045) (lf 3211591)) (node (node (lf 10268876947) (lf 950363984375562252) (lf 10268876947) (lf 10268876947)) (lf 12953575585) (lf 15638257863) (lf 10939990040)) (node (node (lf 123705863954585) (lf 1099000915765919782) (lf 123705863954585) (lf 123705863954585)) (lf 44535388872717) (lf 68727329415253) (lf 7084306408210998558736))) (node (node (node (lf 7231862348606289805445) (lf 113262180548666) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218149) (lf 87970460073998) (lf 15906218149) (lf 15906218149)) (lf 2023623) (lf 3277077)) (node (node (lf 43431850270727) (lf 8265006138411358617658) (lf 43431850270727) (lf 43431850270727)) (lf 12953526441) (lf 12986944728738600517712) (lf 3490135)) (node (node (lf 10671546503) (lf 1044957718626762766) (lf 10671546503) (lf 10671546503)) (lf 117111747289221) (lf 7315742795) (lf 12886237248)) (node (node (lf 352291) (lf 130856849883184) (lf 352291) (lf 352291)) (lf 8781650092566125297806) (lf 2089207) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 139651399532616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130854635782286) (lf 1098979474886524984) (lf 130854635782286) (lf 130854635782286)) (lf 14564368585) (lf 3309861)) (node (node (lf 26939175854093) (lf 9371864829330008408128) (lf 26939175854093) (lf 26939175854093)) (lf 2072763) (lf 942181) (lf 3244397)) (node (node (lf 101715631349897) (lf 14966587440) (lf 101715631349897) (lf 101715631349897)) (lf 1646665) (lf 15906480301) (lf 954870333990141982)) (node (node (lf 8412490009117514285188) (lf 1004417078864248894) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 123709085573321) (lf 17114816755) (lf 7379535382582227583000)))) (node (node (node (node (lf 1138821) (lf 109961766567966) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 720654014831771656) (lf 57728185999397) (lf 57728185999397)) (lf 1990867) (lf 9445881521099733975230)) (node (node (lf 1006739467) (lf 7527109338470707314718) (lf 1006739467) (lf 1006739467)) (node (lf 12013838485) (lf 1153055658985029712) (lf 12013838485) (lf 12013838485)) (lf 2056403) (lf 3211577)) (node (node (lf 936836693155233932) (lf 1004407179635572744) (lf 936836693155233932) (lf 936836693155233932)) (lf 12819325087) (lf 15638241477) (lf 3441021)) (node (node (lf 10551960965571011592206) (lf 1004417077119418404) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8560262142083443769480) (lf 17248919761) (lf 11543904272))) (node (node (node (lf 4630683653) (lf 12483657786) (lf 4630683653) (lf 4630683653)) (node (lf 1342130965958639626) (lf 140746615554056) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 778263) (lf 3252619)) (node (node (lf 112709673787531) (lf 7527172394363048755240) (lf 112709673787531) (lf 112709673787531)) (lf 1107986675349635222) (lf 16980353237) (lf 3457353)) (node (node (lf 14295441557) (lf 1044957718492545036) (lf 14295441557) (lf 14295441557)) (lf 1153027620231119008) (lf 1908841) (lf 1143997876691820568)) (node (node (lf 106113677861009) (lf 1004407181917274154) (lf 106113677861009) (lf 106113677861009)) (lf 130305886822541) (lf 16980549875) (lf 9297996761853464100880))) (node (node (node (lf 2617368583) (lf 139650460008506) (lf 2617368583) (lf 2617368583)) (node (lf 11476983951) (lf 140748495519780) (lf 11476983951) (lf 11476983951)) (lf 1777753) (lf 3473689)) (node (node (lf 113809185431691) (lf 9298077849736501100602) (lf 113809185431691) (lf 113809185431691)) (lf 12953526425) (lf 141302345474257) (lf 3375457)) (node (node (lf 31337759301653) (lf 1004392886789505044) (lf 31337759301653) (lf 31337759301653)) (lf 8412634141899923931268) (lf 15772246187) (lf 13691805772)) (node (node (lf 1400995) (lf 1004407182454145074) (lf 1400995) (lf 1400995)) (lf 44535523156041) (lf 1693418338862825528) (lf 6862900447727854010392))) (node (node (node (lf 92918464454791) (lf 139651667968076) (lf 92918464454791) (lf 92918464454791)) (node (lf 167129056083984) (lf 140750643003460) (lf 167129056083984) (lf 167129056083984)) (lf 14564270233) (lf 3227943)) (node (node (lf 26939175837705) (lf 8265096213702441074752) (lf 26939175837705) (lf 26939175837705)) (lf 16980123821) (lf 106994141370981130044981282) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 122608298491966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 57729259970569) (lf 17114718443) (lf 1008913530189774888)) (node (node (lf 10847144904496058220550) (lf 1099000917376532542) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 123709085573265) (lf 16846250171) (lf 7379562404179991855128)))) (node (node (node (node (lf 1335431) (lf 123155906297886) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 882793497022201864) (lf 57727649128457) (lf 57727649128457)) (lf 102762974726248130400632900) (lf 141304359002337)) (node (node (lf 9597722763) (lf 7822284265248361283614) (lf 9597722763) (lf 9597722763)) (lf 16443187365) (lf 9224371956932425629850) (lf 3162431)) (node (node (lf 10403094675) (lf 1004380791624548364) (lf 10403094675) (lf 10403094675)) (lf 17114325151) (lf 16443547845) (lf 3383707)) (node (node (lf 88521357582479) (lf 1099000915631702052) (lf 88521357582479) (lf 88521357582479)) (lf 13893214411) (lf 140753462198480) (lf 113259361976336))) (node (node (node (lf 11074084997) (lf 13825835086) (lf 11074084997) (lf 11074084997)) (node (lf 15772115115) (lf 7674728314962298044424) (lf 15772115115) (lf 15772115115)) (lf 103367511432038938879508502) (lf 3318163)) (node (node (lf 112711552868493) (lf 8265096200508301541416) (lf 112711552868493) (lf 112711552868493)) (lf 35737953443865) (lf 1040479) (lf 3375445)) (node (node (lf 2080563219) (lf 140752454778892) (lf 2080563219) (lf 2080563219)) (lf 1663171) (lf 15638257865) (lf 11275624488)) (node (node (lf 864779649745617040) (lf 122607492284464) (lf 864779649745617040) (lf 864779649745617040)) (lf 8707854109071898132620) (lf 16443547861) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (node (lf 16040419471) (lf 936846589766008882) (lf 16040419471) (lf 16040419471)) (lf 5973385241) (lf 3440927)) (node (node (lf 113810124972175) (lf 9371954898024021098554) (lf 113810124972175) (lf 113810124972175)) (lf 11585104751532957909018) (lf 141302345375905) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 1004403881905946644) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 5302198343) (lf 1639378441399517284) (lf 15033720928)) (node (node (lf 1315106069458231330) (lf 1004410481391730744) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 44535523123217) (lf 2056315) (lf 8264898033328603856920))) (node (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (node (lf 1378164162030886946) (lf 140753864228980) (lf 1378164162030886946) (lf 1378164162030886946)) (lf 679963) (lf 3309867)) (node (node (lf 10035389090457605750792) (lf 8265069196502723313736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35738356244511) (lf 1990851) (lf 3252619)) (node (node (lf 7969822190145161560200) (lf 130856850292846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99135754527523827993837576) (lf 1958119) (lf 1135009371618508858)) (node (node (lf 1892519) (lf 1062972120760156228) (lf 1892519) (lf 1892519)) (lf 114912724066449) (lf 1711436586065756252) (lf 7822320290746845429784))))) (node (node (node (node (node (lf 155653) (lf 9298167903037351002136) (lf 155653) (lf 155653)) (node (lf 31339370061863) (lf 1062977070374420584) (lf 31339370061863) (lf 31339370061863)) (lf 123709085524113) (lf 2089087)) (node (node (lf 110512261243017) (lf 139654889193596) (lf 110512261243017) (lf 110512261243017)) (node (lf 1990835) (lf 140750239547440) (lf 1990835) (lf 1990835)) (lf 1810635) (lf 3309873)) (node (node (lf 114908697059465) (lf 1004380791356112904) (lf 114908697059465) (lf 114908697059465)) (lf 1581247) (lf 7047258149) (lf 3473785)) (node (node (lf 10671579283) (lf 1004393987374891044) (lf 10671579283) (lf 10671579283)) (lf 114912455598217) (lf 17248936173) (lf 1008913531800387648))) (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 1098966279136378888) (lf 828755251310133384) (lf 828755251310133384)) (lf 8117540287063797563540) (lf 17249050817)) (node (node (lf 13624500363) (lf 9371783751342576058408) (lf 13624500363) (lf 13624500363)) (lf 12819308711) (lf 6241820749) (lf 3506497)) (node (node (lf 1243006692703223812) (lf 122604942131212) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 175926223028272) (lf 7449927719) (lf 3539327)) (node (node (lf 8191210140077751713934) (lf 1004410480183771174) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 59928551710789) (lf 9224480056519836713138) (lf 774706006990241808))) (node (node (node (lf 11074183301) (lf 105565599039546) (lf 11074183301) (lf 11074183301)) (node (lf 15906218155) (lf 1153035862943596552) (lf 15906218155) (lf 15906218155)) (lf 1827015) (lf 3293455)) (node (node (lf 918828891648401540) (lf 918844286689706056) (lf 918828891648401540) (lf 918828891648401540)) (lf 1581241) (lf 1826975) (lf 3359063)) (node (node (lf 1253527) (lf 1004400582968360974) (lf 1253527) (lf 1253527)) (lf 125908377215173) (lf 1049465172316979368) (lf 12483584058)) (node (node (lf 1008911880453030032) (lf 122609505796144) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 100948774286038799349235726) (lf 17114783987) (lf 109961363914776))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (node (lf 104465014505614) (lf 1044936279357980728) (lf 104465014505614) (lf 104465014505614)) (lf 5973286937) (lf 3195173)) (node (node (lf 7600770206283894702214) (lf 9371846814931498893376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1581243) (lf 9445746397715736690848) (lf 3309923)) (node (node (lf 88520954912905) (lf 122606553661476) (lf 88520954912905) (lf 88520954912905)) (lf 15503843527) (lf 15906676941) (lf 17046683715)) (node (node (lf 11611185285) (lf 1099000916973879352) (lf 11611185285) (lf 11611185285)) (lf 53331750363153) (lf 8523833451) (lf 1008900884732313624)))) (node (node (node (node (lf 548883) (lf 11544018974) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 140753864745076) (lf 26940786647049) (lf 26940786647049)) (lf 696403) (lf 14093884494345342271550)) (node (node (lf 7379454317793767399558) (lf 837764099294576670) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466533) (lf 9002947964452679057476) (lf 1466533) (lf 1466533)) (lf 2056415) (lf 3277107)) (node (node (lf 114909770817673) (lf 122604673695752) (lf 114909770817673) (lf 114909770817673)) (lf 1564859) (lf 7852564517) (lf 3375485)) (node (node (lf 12550627467) (lf 1004403882979688484) (lf 12550627467) (lf 12550627467)) (lf 8560262142083443769540) (lf 17248936145) (lf 83572547584016))) (node (node (node (lf 2483134469) (lf 123156577386536) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 7674611221371986198536) (lf 1400875) (lf 1400875)) (lf 974937) (lf 3162371)) (node (node (lf 42332338626565) (lf 7822284270745919422504) (lf 42332338626565) (lf 42332338626565)) (lf 855785096216887446) (lf 15101305037) (lf 3375433)) (node (node (lf 14295408787) (lf 1004407179904008204) (lf 14295408787) (lf 14295408787)) (lf 12953526433) (lf 15638257831) (lf 13087473688)) (node (node (lf 106113677910161) (lf 140752454991910) (lf 106113677910161) (lf 106113677910161)) (lf 59928820162573) (lf 8389566565) (lf 864785696119324688))) (node (node (node (lf 1105927) (lf 116560715481146) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 828740400520232974) (lf 15906218125) (lf 15906218125)) (lf 1630359) (lf 3293461)) (node (node (lf 43432789811215) (lf 9298023806540972556346) (lf 43432789811215) (lf 43432789811215)) (lf 12953526425) (lf 1585320401457348696) (lf 3359067)) (node (node (lf 1302679) (lf 1062972117136277518) (lf 1302679) (lf 1302679)) (lf 125908377182341) (lf 7315742763) (lf 12885450816)) (node (node (lf 417827) (lf 134155384815664) (lf 417827) (lf 417827)) (lf 8781650092566125265038) (lf 2023655) (lf 123155503644696))) (node (node (node (lf 79791760605869319544422404) (lf 113263388508236) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130854635749518) (lf 140749837697080) (lf 130854635749518) (lf 130854635749518)) (lf 14564368537) (lf 3326245)) (node (node (lf 26939175854089) (lf 7822347334334842257472) (lf 26939175854089) (lf 26939175854089)) (lf 16980074669) (lf 876647) (lf 3342701)) (node (node (lf 119307817394313) (lf 122607493185586) (lf 119307817394313) (lf 119307817394313)) (lf 57729259987013) (lf 1957999) (lf 864783498371137576)) (node (node (lf 1324080283297005574) (lf 1044957721847988286) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 14027448521) (lf 17114816747) (lf 8264979098121896673304)))) (node (node (node (node (lf 1335429) (lf 112160789856286) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 7674485120582419595272) (lf 57727112224777) (lf 57727112224777)) (lf 1728659) (lf 9445881518900173848766)) (node (node (lf 2885787659) (lf 7600896314765679738910) (lf 2885787659) (lf 2885787659)) (lf 1515685) (lf 2056395) (lf 3359035)) (node (node (lf 936836693155233928) (lf 950373879711924232) (lf 936836693155233928) (lf 936836693155233928)) (lf 1564831) (lf 15638241445) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 1044957720103157796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8560262142083443753096) (lf 17248886993) (lf 102264245534736))) (node (node (node (lf 4630814725) (lf 12886310976) (lf 4630814725) (lf 4630814725)) (node (lf 12550774955) (lf 7674647250169005228040) (lf 12550774955) (lf 12550774955)) (lf 974919) (lf 3260675)) (node (node (lf 112711552835723) (lf 7600959370658021179432) (lf 112711552835723) (lf 112711552835723)) (lf 1107989974287171734) (lf 16980353229) (lf 3391821)) (node (node (lf 14295408773) (lf 1062972117002059788) (lf 14295408773) (lf 14295408773)) (lf 581699) (lf 7047274569) (lf 1143997876692082712)) (node (node (lf 123705863905425) (lf 1004410480452206634) (lf 123705863905425) (lf 123705863905425)) (lf 8707854109071898132676) (lf 16443662549) (lf 9371783738148436525072))) (node (node (node (lf 9597689991) (lf 109964048269376) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 140748629737510) (lf 16040419495) (lf 16040419495)) (lf 6510288981) (lf 3490073)) (node (node (lf 9731956871) (lf 8265096210403906191418) (lf 9731956871) (lf 9731956871)) (lf 12416524441) (lf 141302345474209) (lf 3408225)) (node (node (lf 31337759301641) (lf 1004393986301149204) (lf 31337759301641) (lf 31337759301641)) (lf 8412670170696942895236) (lf 1941613) (lf 13826023502)) (node (node (lf 1466531) (lf 1004410480989077554) (lf 1466531) (lf 1466531)) (lf 53331750412365) (lf 1693418338862694456) (lf 9371657641756916432920))) (node (node (node (lf 92919001325703) (lf 116562057658446) (lf 92919001325703) (lf 92919001325703)) (node (lf 167130062790672) (lf 1098992669026058320) (lf 167130062790672) (lf 167130062790672)) (lf 1007709) (lf 3162411)) (node (node (lf 44533509398541) (lf 9371900858127027437632) (lf 44533509398541) (lf 44533509398541)) (lf 2072749) (lf 1876163) (lf 3342703)) (node (node (lf 7969822190145161576596) (lf 122609506451536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 57729796874249) (lf 1958123) (lf 116561320181844)) (node (node (lf 1384615) (lf 140752455188542) (lf 1384615) (lf 1384615)) (lf 14027448465) (lf 9372081034555501134010) (lf 7527136356769936703512)))) (node (node (node (node (lf 1597575) (lf 138549069316126) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 936836692550746120) (lf 101716168335525) (lf 101716168335525)) (lf 102762089264516544363790356) (lf 141304359002305)) (node (node (lf 11476770955) (lf 7084387486198430908456) (lf 11476770955) (lf 11476770955)) (lf 1351829) (lf 1810525) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 1004384090159480844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581121) (lf 15369543845) (lf 3408255)) (node (node (lf 8191075032088930599054) (lf 140752454975524) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 15772262603) (lf 140753462165712) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 14228488276) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 8560226073697495678984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1827033) (lf 3350935)) (node (node (lf 774698310208405636) (lf 9298113868637915480104) (lf 774698310208405636) (lf 774698310208405636)) (lf 4362543145) (lf 778271) (lf 3391829)) (node (node (lf 2080563207) (lf 122606285078542) (lf 2080563207) (lf 2080563207)) (lf 1613893) (lf 15638257833) (lf 13087604776)) (node (node (lf 1008894837821472912) (lf 122607894986800) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8707854107422429315212) (lf 1135041812513980628) (lf 92369177608216))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819161231) (lf 140749435043890) (lf 12819161231) (lf 12819161231)) (lf 6510288969) (lf 3473695)) (node (node (lf 13892722831) (lf 9372080998813587701818) (lf 13892722831) (lf 13892722831)) (lf 11585104751532957843482) (lf 9445746397716005191888) (lf 3539297)) (node (node (lf 10330573028832560988180) (lf 1004407180440879124) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 6912860231) (lf 1639370194860933196) (lf 15033983072)) (node (node (lf 10773348921001831055364) (lf 1004417078461595704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 53331750412305) (lf 8523849851) (lf 9297915701458217795608))) (node (node (node (lf 110511187370117) (lf 138552693194836) (lf 110511187370117) (lf 110511187370117)) (node (lf 1378164161560985618) (lf 828752495148138532) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 614427) (lf 3326251)) (node (node (lf 10035389090457605734408) (lf 9371954905720602493000) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 69823350956091) (lf 8929278100447367282850) (lf 3375481)) (node (node (lf 2080595987) (lf 134155385176180) (lf 2080595987) (lf 2080595987)) (lf 99135754527527676485877768) (lf 17114718415) (lf 1135014320964337722)) (node (node (lf 1384489) (lf 1071979320014913604) (lf 1384489) (lf 1384489)) (lf 15101206733) (lf 1711436586065690716) (lf 9298059816646293913624))))) (node (node (node (node (node (lf 90119) (lf 9371954879332323426328) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 140753059438696) (lf 26940786663433) (lf 26940786663433)) (lf 14027399313) (lf 14093884496544902529118)) (node (node (lf 6198790635083801870468) (lf 6862945487022662680606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550824083) (lf 936856480001851440) (lf 12550824083) (lf 12550824083)) (lf 2056413) (lf 3162419)) (node (node (lf 114909770817679) (lf 122606285029384) (lf 114909770817679) (lf 114909770817679)) (lf 12953575583) (lf 7852630117) (lf 3506553)) (node (node (lf 10671579275) (lf 1004396186398179364) (lf 10671579275) (lf 10671579275)) (lf 128107668906181) (lf 16040960209) (lf 918844288233209928))) (node (node (node (lf 1409359877) (lf 112161460944936) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 140748226887688) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9003002018649834406036) (lf 141304224555201)) (node (node (lf 7453250302387237781643) (lf 7379562412976084877352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416508055) (lf 8389369941) (lf 3522881)) (node (node (lf 1243039678253408274) (lf 1004400582834143244) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 1441187619047669808) (lf 16040927463) (lf 13087408144)) (node (node (lf 88521357598865) (lf 1004417077253636134) (lf 88521357598865) (lf 88521357598865)) (lf 59928551710733) (lf 2007157) (lf 7526983229984559317008))) (node (node (node (lf 13221666949) (lf 109963645616186) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 720654015100207116) (lf 130303739125901) (lf 130303739125901)) (lf 2023647) (lf 3522833)) (node (node (lf 1171471) (lf 1008922876307046484) (lf 1171471) (lf 1171471)) (lf 1515689) (lf 1843297) (lf 3408215)) (node (node (lf 10671546515) (lf 1004403881503293454) (lf 10671546515) (lf 10671546515)) (lf 117111478853765) (lf 1925227) (lf 13087752250)) (node (node (lf 303139) (lf 127558314950704) (lf 303139) (lf 303139)) (lf 8781650092566125297862) (lf 2023667) (lf 112160387203096))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (node (lf 130854635782310) (lf 1062950677867495480) (lf 130854635782310) (lf 130854635782310)) (lf 729113) (lf 3227941)) (node (node (lf 1187857) (lf 7822338327135587500096) (lf 1187857) (lf 1187857)) (lf 16980123835) (lf 843877) (lf 3342697)) (node (node (lf 101715094446217) (lf 122606687879206) (lf 101715094446217) (lf 101715094446217)) (lf 13893165191) (lf 15906676909) (lf 17047249022)) (node (node (lf 15369347237) (lf 140752455139384) (lf 15369347237) (lf 15369347237)) (lf 123709085573325) (lf 8523833403) (lf 1135001674298916888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265185058846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 7674476113383164837896) (lf 57727649128485) (lf 57727649128485)) (lf 1745107) (lf 115457101795695841518534718)) (node (node (lf 7379454317793767399556) (lf 1144008873956327454) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466517) (lf 1153035866970128452) (lf 1466517) (lf 1466517)) (lf 1826971) (lf 3309875)) (node (node (lf 720655664502898824) (lf 1004400582565707784) (lf 720655664502898824) (lf 720655664502898824)) (lf 12819325087) (lf 6778560549) (lf 3391869)) (node (node (lf 837756402512576650) (lf 1004407181514620964) (lf 837756402512576650) (lf 837756402512576650)) (lf 7969930299079227113608) (lf 17248919785) (lf 774702708455309328))) (node (node (node (lf 4630618117) (lf 138549740404776) (lf 4630618117) (lf 4630618117)) (node (lf 1342104577679573002) (lf 828737101985349640) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 729111) (lf 3187075)) (node (node (lf 9887797105876965343236) (lf 8265006128515753967656) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1107989974287270054) (lf 16980386013) (lf 3408201)) (node (node (lf 10268876933) (lf 1004410478438940684) (lf 10268876933) (lf 10268876933)) (lf 17248559289) (lf 16577781927) (lf 1134990677302861848)) (node (node (lf 123705863954577) (lf 122606955397162) (lf 123705863954577) (lf 123705863954577)) (lf 59928551661581) (lf 8389566549) (lf 900814493138354192))) (node (node (node (lf 1006706695) (lf 123157785346106) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 140747018207246) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2023575) (lf 3375385)) (node (node (lf 9961593089371192508422) (lf 9298059835337991585850) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12416524441) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 1237127) (lf 140752454795278) (lf 1237127) (lf 1237127)) (lf 8412670172896167502018) (lf 7449960491) (lf 13087801408)) (node (node (lf 1351843) (lf 17181696048) (lf 1351843) (lf 1351843)) (lf 8781650092016033906830) (lf 7852597305) (lf 138548666662936))) (node (node (node (lf 79791760605869320014209028) (lf 116561923440716) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 35737416572945) (lf 140750240350270) (lf 35737416572945) (lf 35737416572945)) (lf 15101272265) (lf 3162407)) (node (node (lf 44531361898505) (lf 8265069192104676802624) (lf 44531361898505) (lf 44531361898505)) (lf 1581229) (lf 942183) (lf 3162479)) (node (node (lf 119309428007049) (lf 101165807853624) (lf 119309428007049) (lf 119309428007049)) (lf 57729259986953) (lf 1648386740300103782) (lf 878307491728326696)) (node (node (lf 1324114368224616482) (lf 1062972120357503038) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 114912858284177) (lf 17114816699) (lf 9297996766251510611992)))) (node (node (node (node (lf 1597573) (lf 113260301500446) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 7674512142180183867400) (lf 31339370061833) (lf 31339370061833)) (lf 1744981) (lf 9408965512754617893054)) (node (node (lf 2885804043) (lf 7822257243650597011486) (lf 2885804043) (lf 2885804043)) (lf 1515669) (lf 1663131) (lf 3391803)) (node (node (lf 936836693155217544) (lf 1004417075240370184) (lf 936836693155217544) (lf 936836693155217544)) (lf 2089151) (lf 16443613413) (lf 3539325)) (node (node (lf 10551960982613777399822) (lf 1062972118612672548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1663051) (lf 140753462198504) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 13423181896) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 7674674271766769500168) (lf 11611234443) (lf 11611234443)) (lf 581655) (lf 3285391)) (node (node (lf 95117487743109) (lf 8265042157312772997160) (lf 95117487743109) (lf 95117487743109)) (lf 1107989973884518550) (lf 794719) (lf 3359055)) (node (node (lf 1237015) (lf 1071979316256817164) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 7047028777) (lf 10940039198)) (node (node (lf 123708011454617) (lf 1062972119015325738) (lf 123708011454617) (lf 123708011454617)) (lf 8117504253868195217548) (lf 16980549861) (lf 7379562399781945344016))) (node (node (node (lf 11208302727) (lf 112163071557696) (lf 11208302727) (lf 11208302727)) (node (lf 12819193999) (lf 101165807632432) (lf 12819193999) (lf 12819193999)) (lf 5973385289) (lf 3359007)) (node (node (lf 113809185431687) (lf 9298113878533520130106) (lf 113809185431687) (lf 113809185431687)) (lf 1531963) (lf 141302345441489) (lf 3440993)) (node (node (lf 31337759285257) (lf 1004396185324437524) (lf 31337759285257) (lf 31337759285257)) (lf 8412670172895966150788) (lf 68726792478797) (lf 14228414548)) (node (node (lf 1351717) (lf 1062972119552196658) (lf 1351717) (lf 1351717)) (lf 44535523155985) (lf 1693418338057388088) (lf 6862945483724127797272))) (node (node (node (lf 84122371432581) (lf 138552290541646) (lf 84122371432581) (lf 84122371432581)) (node (lf 1466419) (lf 140751448309840) (lf 1466419) (lf 1466419)) (lf 761883) (lf 3195179)) (node (node (lf 44533509398537) (lf 9371954901322555981888) (lf 44533509398537) (lf 44533509398537)) (lf 138551351525548) (lf 1990887) (lf 3482023)) (node (node (lf 7969822186296669536392) (lf 127558315409512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99135754527527676485877828) (lf 17114718439) (lf 123158389948512)) (node (node (lf 11342766215) (lf 1004417079266902084) (lf 11342766215) (lf 11342766215)) (lf 123709085556937) (lf 2072701) (lf 7527172385566955733016)))) (node (node (node (node (lf 1597579) (lf 139648580960286) (lf 1597579) (lf 1597579)) (node (lf 128104447402149) (lf 1044923083607834632) (lf 128104447402149) (lf 128104447402149)) (lf 102762974726248130400632852) (lf 17249067233)) (node (node (lf 10403045515) (lf 7379535391378320605224) (lf 10403045515) (lf 10403045515)) (lf 2007205) (lf 6510321749) (lf 3375425)) (node (node (lf 1220629) (lf 122606285062156) (lf 1220629) (lf 1220629)) (lf 35738356228145) (lf 9003074085041038983332) (lf 3441023)) (node (node (lf 8191210140627843104918) (lf 122606686961702) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758980235) (lf 140753327947984) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 15033794656) (lf 10000375941) (lf 10000375941)) (node (lf 11611234469) (lf 8707800026287440527368) (lf 11611234469) (lf 11611234469)) (lf 1777863) (lf 3227913)) (node (node (lf 918813498284261508) (lf 9298167911833444024360) (lf 918813498284261508) (lf 918813498284261508)) (lf 4362543129) (lf 1843423) (lf 3424597)) (node (node (lf 10268893331) (lf 1004392886386851854) (lf 10268893331) (lf 10268893331)) (lf 46734412161093) (lf 15638241481) (lf 1409059)) (node (node (lf 1008911880453079192) (lf 122608297689136) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8707854109071898083468) (lf 974963) (lf 11543969816))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (node (lf 16040583335) (lf 855785095008075832) (lf 16040583335) (lf 16040583335)) (lf 794713) (lf 3490079)) (node (node (lf 10671480971) (lf 7527172407557188288576) (lf 10671480971) (lf 10671480971)) (lf 11585104749883086422042) (lf 8302034753247350751392) (lf 3162467)) (node (node (lf 10330573028832560988168) (lf 1004410478975811604) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 5302181895) (lf 1639378441399517260) (lf 16913031292)) (node (node (lf 10773348921001831055364) (lf 1044957721445335096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 53331750395977) (lf 8389615731) (lf 837764098891923480))) (node (node (node (lf 92919001391241) (lf 139652204838996) (lf 92919001391241) (lf 92919001391241)) (node (lf 11289920815357025861650) (lf 936849882931986480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1007643) (lf 3178801)) (node (node (lf 79724190736521) (lf 9371900864724097204300) (lf 79724190736521) (lf 79724190736521)) (lf 69823350956063) (lf 1876069) (lf 3408249)) (node (node (lf 2080595979) (lf 17181179987) (lf 2080595979) (lf 2080595979)) (lf 99135754527527676485861384) (lf 2089199) (lf 954868685058244672)) (node (node (lf 26940786663461) (lf 1099000917779185732) (lf 26940786663461) (lf 26940786663461)) (lf 123709085556881) (lf 17249050869) (lf 9371846792941266337816))))) (node (node (node (node (node (lf 155655) (lf 9372080980121890029592) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 1071986468652433516) (lf 57727649128487) (lf 57727649128487)) (lf 15101206673) (lf 14093884496544902398014)) (node (node (lf 7379382255801213173892) (lf 7084306415907579953182) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16308986035) (lf 7674701319752812838968) (lf 16308986035) (lf 16308986035)) (lf 1810587) (lf 3195187)) (node (node (lf 88520417976457) (lf 1004392885984198664) (lf 88520417976457) (lf 88520417976457)) (lf 17114341567) (lf 7315693637) (lf 3187075)) (node (node (lf 12550660251) (lf 122606552743972) (lf 12550660251) (lf 12550660251)) (lf 128106595131529) (lf 17248936169) (lf 954875282128011340))) (node (node (node (lf 2483101701) (lf 113260972589096) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 7674584199774221926408) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9002984002601856041108) (lf 17248821441)) (node (node (lf 1155085) (lf 7527136365566029725736) (lf 1155085) (lf 1155085)) (lf 16577405095) (lf 8389369933) (lf 3547567)) (node (node (lf 1243039678052057092) (lf 1004403881369075724) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 175926222979120) (lf 16577798375) (lf 918841536031588368)) (node (node (lf 106113677910169) (lf 1062972118746890278) (lf 106113677910169) (lf 106113677910169)) (lf 59928820162629) (lf 8389566579) (lf 9371657637358869921808))) (node (node (node (lf 13221798021) (lf 112162668904506) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 140746883989516) (lf 11611185293) (lf 11611185293)) (lf 1826967) (lf 3178773)) (node (node (lf 43431850270731) (lf 7822284280641524072506) (lf 43431850270731) (lf 43431850270731)) (lf 1515673) (lf 12986944728738600517712) (lf 3424599)) (node (node (lf 1237139) (lf 1004417075643023374) (lf 1237139) (lf 1237139)) (lf 125908377247941) (lf 7449976939) (lf 12885426211)) (node (node (lf 319523) (lf 129757338239024) (lf 319523) (lf 319523)) (lf 8191291231262545068174) (lf 17114783975) (lf 113259898847256))) (node (node (node (lf 40134926082057) (lf 138551887888456) (lf 40134926082057) (lf 40134926082057)) (node (lf 130853293572238) (lf 1071957877122252856) (lf 130853293572238) (lf 130853293572238)) (lf 15101272277) (lf 3260709)) (node (node (lf 9346855575561) (lf 8265060184905422045248) (lf 9346855575561) (lf 9346855575561)) (lf 1532077) (lf 876645) (lf 3178861)) (node (node (lf 119307280490633) (lf 122606956314666) (lf 119307280490633) (lf 119307280490633)) (lf 8486430125394151096454) (lf 16980484301) (lf 918841536971112478)) (node (node (lf 15369281669) (lf 1004410481794383934) (lf 15369281669) (lf 15369281669)) (lf 14027448525) (lf 17114833147) (lf 1144008873553674264)))) (node (node (node (node (lf 1106053) (lf 105563719991326) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 1152998479547695112) (lf 31338833158153) (lf 31338833158153)) (lf 1728707) (lf 9445881521099734106334)) (node (node (lf 1138699) (lf 7379535385880762466334) (lf 1138699) (lf 1138699)) (node (lf 2007219) (lf 1153055658179723332) (lf 2007219) (lf 2007219)) (lf 1728715) (lf 3326259)) (node (node (lf 936828446616682632) (lf 1004403881100640264) (lf 936828446616682632) (lf 936828446616682632)) (lf 17114325179) (lf 16443580645) (lf 3416479)) (node (node (lf 1302559) (lf 1004410480049553444) (lf 1302559) (lf 1302559)) (lf 8560226109437932765320) (lf 15906709713) (lf 86871082516496))) (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965346338) (lf 936823494652854280) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 679959) (lf 3219847)) (node (node (lf 95117487743115) (lf 9371810772940340330536) (lf 95117487743115) (lf 95117487743115)) (lf 1107989974287270038) (lf 14832804045) (lf 3424585)) (node (node (lf 117108257235077) (lf 1004417075508805644) (lf 117108257235077) (lf 117108257235077)) (lf 17248559265) (lf 15503777959) (lf 1134990677303123992)) (node (node (lf 123708011454623) (lf 1004403883382341674) (lf 123708011454623) (lf 123708011454623)) (lf 100344237589254090412032012) (lf 13724936101522781798484) (lf 918828891647868944))) (node (node (node (lf 2617319431) (lf 138550948364346) (lf 2617319431) (lf 2617319431)) (node (lf 12819194023) (lf 140748226986004) (lf 12819194023) (lf 12819194023)) (lf 9076798002143725928598) (lf 3424537)) (node (node (lf 9731956875) (lf 9371846811632964010042) (lf 9731956875) (lf 9731956875)) (lf 12953526441) (lf 1585320401457315920) (lf 3318163)) (node (node (lf 1253401) (lf 122606285127700) (lf 1253401) (lf 1253401)) (lf 7822338331541218279556) (lf 15906726059) (lf 13423370312)) (node (node (lf 1368227) (lf 1004403883919212594) (lf 1368227) (lf 1368227)) (lf 1712209) (lf 1693418338862825560) (lf 139648178307096))) (node (node (node (lf 84122371432583) (lf 138552156323916) (lf 84122371432583) (lf 84122371432583)) (node (lf 167130062790696) (lf 936856485370658884) (lf 167130062790696) (lf 167130062790696)) (lf 15101272217) (lf 3211559)) (node (node (lf 44533509398543) (lf 9371873836529263165504) (lf 44533509398543) (lf 44533509398543)) (lf 2072769) (lf 942187) (lf 3244399)) (node (node (lf 6789122479188201341064) (lf 122607895838776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 57729796874309) (lf 1648386740300103758) (lf 918841537642201128)) (node (node (lf 10847144904496058220550) (lf 1071979319612260414) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15101206735) (lf 16846315707) (lf 9371783742546483036184)))) (node (node (node (node (lf 1204359) (lf 116558836432926) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 828750301493657608) (lf 57728186064937) (lf 57728186064937)) (lf 64327135043605) (lf 17249067261)) (node (node (lf 5033287691) (lf 8264979101420431556638) (lf 5033287691) (lf 5033287691)) (lf 2007225) (lf 2056347) (lf 3506491)) (node (node (lf 3422724115) (lf 1062972116733624328) (lf 3422724115) (lf 3422724115)) (lf 17114325151) (lf 15906676933) (lf 3359103)) (node (node (lf 10551960982613777367054) (lf 1071979317867429924) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 5302231115) (lf 130857723298000) (lf 112159850332176))) (node (node (node (lf 10000343173) (lf 13691617356) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 7674701293364533772296) (lf 15772000427) (lf 15772000427)) (lf 974871) (lf 3293443)) (node (node (lf 112709673787525) (lf 8265069178910537269288) (lf 112709673787525) (lf 112709673787525)) (lf 1515577) (lf 778319) (lf 3457359)) (node (node (lf 2080579607) (lf 1099000914021089292) (lf 2080579607) (lf 2080579607)) (lf 1630403) (lf 13282128667113555558440) (lf 13087522846)) (node (node (lf 123708011454609) (lf 1099000916034355242) (lf 123708011454609) (lf 123708011454609)) (lf 8707800064226900869260) (lf 16980549845) (lf 9371864802941729341456))) (node (node (node (lf 13355786375) (lf 113262583201856) (lf 13355786375) (lf 13355786375)) (node (lf 16040583339) (lf 134151156957232) (lf 16040583339) (lf 16040583339)) (lf 729173) (lf 3408159)) (node (node (lf 10671497359) (lf 9298167921729048674362) (lf 10671497359) (lf 10671497359)) (lf 34638576115755) (lf 141302345441441) (lf 3490145)) (node (node (lf 10330428896601853558792) (lf 122605479002132) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1630279) (lf 68726792429645) (lf 14228676692)) (node (node (lf 1315073083908046852) (lf 1004407182856798264) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 53331750412361) (lf 1693417238545760312) (lf 7379454317788934766616))) (node (node (node (lf 92918464454789) (lf 139651802185806) (lf 92918464454789) (lf 92918464454789)) (node (lf 1378133375235407890) (lf 140753058922600) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 1007699) (lf 3244331)) (node (node (lf 10035389073414974177288) (lf 9372081002112122585152) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1564735) (lf 1925315) (lf 3309941)) (node (node (lf 7969822190145161576584) (lf 129757338665068) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99135164195684672269221896) (lf 16040911055) (lf 1008908577555300387)) (node (node (lf 1368199) (lf 1044957722250641476) (lf 1368199) (lf 1368199)) (lf 14027432137) (lf 14020088513050675347548) (lf 7600959361861928157208)))) (node (node (node (node (lf 1597587) (lf 11544100904) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 1062937482117349384) (lf 128105521160359) (lf 128105521160359)) (lf 134704470204565) (lf 17249067201)) (node (node (lf 11476787339) (lf 8264979106917989695528) (lf 11476787339) (lf 11476787339)) (lf 2007189) (lf 6510321741) (lf 3408193)) (node (node (lf 46730922074131) (lf 1004392886252634124) (lf 46730922074131) (lf 46730922074131)) (lf 1441187619047669808) (lf 7449944167) (lf 3473791)) (node (node (lf 8191210140627843104910) (lf 1004400584578973734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 13893197963) (lf 7852679219) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 16912842876) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 8781587002582412951560) (lf 95119232770189) (lf 95119232770189)) (lf 2023641) (lf 3293449)) (node (node (lf 918828891648401546) (lf 1135009372222488634) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541145) (lf 1827023) (lf 3473749)) (node (node (lf 10671562903) (lf 1004393985898496014) (lf 10671562903) (lf 10671562903)) (lf 46734143692805) (lf 15638241449) (lf 1409091)) (node (node (lf 1008911880453079184) (lf 116011630624816) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 61028331806735) (lf 1040503) (lf 102264782405656))) (node (node (node (lf 22541666164743) (lf 139650862661696) (lf 22541666164743) (lf 22541666164743)) (node (lf 16040386703) (lf 882806692772347960) (lf 16040386703) (lf 16040386703)) (lf 6510288921) (lf 3522847)) (node (node (lf 10671480967) (lf 7822320312737077985344) (lf 10671480967) (lf 10671480967)) (lf 12550758555) (lf 9445746397716005191840) (lf 3228003)) (node (node (lf 10330573028832560971784) (lf 1062972117538930708) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 98531217785703672605851654) (lf 15906726093) (lf 17046683683)) (node (node (lf 1315106069256880132) (lf 1062972119954849848) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 44535388905489) (lf 8389615675) (lf 900814493675225112))) (node (node (node (lf 110511187435657) (lf 138553498501216) (lf 110511187435657) (lf 110511187435657)) (node (lf 1532083) (lf 1098979471933243440) (lf 1532083) (lf 1532083)) (lf 104576584825608356753915930) (lf 3211569)) (node (node (lf 88520417992845) (lf 9372081019704308629600) (lf 88520417992845) (lf 88520417992845)) (lf 69823216705567) (lf 7852597349) (lf 3424633)) (node (node (lf 3959676955) (lf 17181597856) (lf 3959676955) (lf 3959676955)) (lf 128106595147973) (lf 1958095) (lf 954870336271843392)) (node (node (lf 31338833174565) (lf 1044957723055947856) (lf 31338833174565) (lf 31338833174565)) (lf 14027432081) (lf 17249050861) (lf 9298086838244058185752))))))
set_option maxRecDepth 524288 in
private def p18530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfc3458a390de200cc13940bf817e28a4003ca2f0436289c0fe80c3146602840e280230cc21c1c336868503d6001c13b40bf83ba28bc1958a43017e1be434082708657095c51b8a2f063a28d405080c31466086c51381fb041a28ec14a8a15005e045c195432d95c61982195c52b018628cc10d8a27038a244c48a82a5054e09dc1bf868b14721bc428682738cce077a0eeca4303ba1be405f41dd945e1a0413940bf814228bc10d8a270cca1a24011820d1476030c519821b144e163451e850909d5028612b8a37018628cc16b8a2b03ba094405f810f145e086c5138a0d142603a41958209146a028451e85090056071419682730d021be433281de865b086c513825703ba28dc0618a3305ae28ac12880bf021e28bc5068a1301d20cac0fd8209146a083451d80a104a60be417d8a3d0a5628344898915054a0a9c1bf8a39076e0eb43d2832d0f6d0dfe288837f0a850cb630a84970345028651b80c314660b5c51581d1122a153c12180a1054a068c3d182f9065a1eaa195c023145e095c51b80c314660b5c51581dd04a2284c05f8a0d01d207b633187090cfe09c205fc257146e030c51982d71456077412881d105aa28bc10d8a270c5a09042b08a3d0a8a142419586630cca1c2437c867f0dd215642ad85f5074202fc137831b05e902fe517821b144e09041048a3505ea07b405f432b945e086c5138257146e030c51982d71456074416a862d147a07140118209146a154414a8a1483db0cac08941dd84ae28dc0618a3305ae28ac517821b144e071451481fd0c62284c12c8a3f0a4607740f64631945e086c5138a2903fa071402881dd03d515860e8809b048208ea275c1c504ee000c0ef43b1838a0b5c56e425784ae086c5138a2f041207f451a82a31451095e10d8a27038a095c514824f04ba096c5158a3f1426139433b86f90cca008a12bc2571456086c513802303de1984509870704c2158212bc257147e148c32581dd8cda1c1c33080238436289c0e281d703b2008c019802f005614242858a39142a283451e8a4107622aba061c1dd1452030c33087070ce619b41448a350436289c5178209038a2bac0f681eb145613ac31841dd83ba28dc06186610e0e19cc10d8a27038a093c12e825b0cea28aa316c54f0136091411d41dd851228d4517831d0436289c104862d01870a2451a821b144e28bc10481dc817f02fc00880c283bb086c51381c5051e0a345208a150a1600bc0ee4675947e284c272c54d158907be02881c50cea07bc27284eb03b21bdc5624675838a19b433787070e12198433a81d909ce2b1604a8230958712a421246f7959a1982343c52709f518be04a822c8c5b198c570826e8ac328fc291854d0ded08b60e2822c877b158427d421b853a290456183bd043628d410e8ac48317062c0c48020865b0cb452143bd8c5a28a451581c9158607ec1de828b146607b4337862f0d0e18b451581c90536285408b827b0b3e2b9a37bc1c90cda19cc0f78631800a08c21dec4ed158618b45148a2b039207ec145829b146628541de8117000a1bda1dec62d145228ac0e48ac303f613ac27682310cea19dc31786310cde1a241de81ea8def09ec56581ea8c5718ac006462d958607ec5178293146a18b418e8a3705360a741458a15148228cc08b859f03962b5c514827b0d0e18bc33786f703d92b5e1498a35145e18b418e824f146d18b6577862d0cda2b0c0fd8aeb15ad2bbe56181fb145e19f41374aed83e6089a37bc5230ded2bae0e381ed03d6148c0288a3f04b2284a574c1cb0b3e09e21aac33507620d52573c29d14812b963238ae38e0e1a1237bc257147d16be2d781270c721bda569c6890df219da561c29d148207341498a35158600fc1238ad2958728345718ac314720a74520829b142a00a420b828b1466045c572862d0c8e049a572c29b142a0a2c5198117053a29042cf81cb0d0a09ea571c29b142a0a2c5198117053a29042cf81cb047a09245158a3d0a96024c11886770c621a2413d46eb8a9607243754ae18e1219fa375c093075a156c373862d0ce608c231dc63b0dd52b7e383866c8ce318c43384add8a9608ba56dc31d04dd2b6633687070cf92b5e0f98a2895ab1c2433a4ad383d2144c5624ad1822e09da31ac6350d15146e19a80470a360d42567c335008e146c1a9464b838e07b231cc6390c952b363838672959719bc564c7090d0d2b1e0e583bc958b173451d43bd800e09ea1dbc3bd09060eda320c6cf0c812b0e0e680470a3607a2560c6f90cc91546284802f03bd028e2a880a304752afe12c85968dbf18c436f84f0957b12a423384dc95771c6432a4ab98b7e175455bc325156b1bfc38086a095671bd43584ab1897a11b420184dc954712f41f28399078d0e1625f8aa286ff0e141bf844e937f27044df844e925324a4495844e8be317c42f784fa95332a640d18393830a00821c7c393087a0e3a557c335083e14641aa4aad88e205d2555c47102ed2aa63698aa78e1e1aea552c70f0da50ebe1cb83ae886310dc218860687d312f41f48aa386c20f2a550c4bd07ea12ac26d4a9f8caa1c643264a9d897605fc2f2819505bf181c32e86d90e4105e62a8849882df05e4220816e81430b7c050823a9537152c2ac4a99828a060c0d14a97830e067254ac4b508a6127426544c788be131a549c1c503b5) (ReplayFast.packedGroup 6 0x14c41c543f5897a12ac1fa84dc8ccb050c55646538d821c4a328c4bd1475149626085ed0a49193e25a86650dae1b5436c87010e0a193c5904421881a019c23282bf16a610dc219815d0ca2194c37a86d90d621c141bc85d7067616942104b2188ca0afc03385351641132e25a84ca96ab177c2754b0f826e2c3a5a9c40d08ca0afc29a8b510baa10d438187050dea1b64358865306f2055c19d811d08452d4623282bf00ce14d40ae82570ba92d3e0d48172969b12ac1f283b29697115c2d685d30e1b1bf4387870d0bf12d2637e85ce968f0b1c0988af6968b12ec09b819296870aec193431f823a05ca13cc279063d2d0623085350ba92cfe35086af8e021aba300c6170bce12cc3004b17895a2c5a59ec4ad147d2c86590815c967704fc0d2807f02e1166e2ea856b0a62166a59cc0d7022518062b386010b6216d42b84b3785762bc625c85e515e12cd62ea86fb0e2f1c6425c87170c0d2cce3108b248d131be4344452d8a5a2cc6216842b05bd2cbe0d28b2d827e130c24380d7033528fe25e81ad147d2cae2f3861700151aee2f384c10b921aea51ec4c10af6183c22480db14792ca622e85e505fe14b2212c46b0849002e261831700152c9e35a86aa816f02dc010441b8816106a592c4c3095a11bc0d484de964712f426f84db080e06e2577c4bb15dd2c8621b85d48cab0d641bd421985fa16fc15d84bb026e119410c86548c6f0034367863696230c3c5884a35897628d2212c5b708492c7e09b815a963b01840ae4af389822bca555c14315552c6e0a1844e9633050c0b847df8dfe1c0425846c18db21b02353c4bd147d191635386448d6b1c6435a478d84da2a02032c06100ca1f7a0afc7ad00ce1e320abc15f085a055a58bc621155d08be25e81a9045d1ede20687b683bb10340ee4b158a6a1184032835907b20dea589c4b30ace1802588c27f04e512c63508326884b1034258842484331c6434e86fb0c9a0c942ea821902b92c3e2ef85bf160d0a9625d82a484e70b1c1394b0d881a1092585c2450ba60ab6156870c84fb0be409b832104fa1582584c62d0d3d008e25e830f0c3a008a583c2ff05bf12e416f4b059596174a32ec4b90cb92c0e099812b00412c06261814b030e068a57fc44b08920aba573c5c909822b9a57ec39909312b9e1878ae695f3172426085e7062a2be257dc4c1061e185c0114af98c2e1842520c4b50942176c52046558caa1c5c0c9847d0c0d0ab638786fc85570aac22682ac85bf0b7c0c9461b8b92186a57bc143154b11ac0b9461b8982186c5524af5881616b420e4af3861e008a578c5bf05f61972577c19304fa0c92575c27906452b9e2f68ae6801315f426085c900112b9e2be861495c3159c1dd468b890e12043454add80fe2aaa56bc4bd0c4e28fa565caa70df92b1603a806f00412b0e2df852e89d712d422e84a109d51a563878694957b19cc37d46c38e321b0c21c45c38b86171c27d4aaf897a100423684da8d4b1a9c35246b78dea1ada552c5e70c212a5e031815c9483181c33a84ca947f101c27046258c4a12b426f44258262109251ec3f3079528ee25583fb09b51a4626183050d2206140c180209473035c0e146bd8d3a1a8c38c86d90caa1b5c35e8192946f10345614a358cca04dc36d81930cbf1a9c32f4a3386160aba517c4ab07fa1372515c6d514531c0432742a5854a064a13cc2790e2d289e34e831e9437130c1888a96942b130c117c311045d284e17b83308d331a6432a47a388be12d40bf87a3032528362f585e909f5245620684af0849244e20684248f6f0d0421047ab881a10823d2c6d90dad1e8e54f815a811b04dc2b0408b8116003c04646e9898215f418c86128dbb1a7419146bd885a132a35dc57d0c1d1ab62ef85f88ae315c42ba84fa8a5b12e429646998e321b42348c4c3060a1a2e0a5819c8a5b132c36887190caa1c5c2964685952a0c8436b86d90d4519d636886738e321c5a336c30d0986052c54b466783f20ad2332c45f0995197630387170e3218c634e83208c5b1c3c386456189760be40bf81928ab30df435d870f0d59153e38086bc8a8b0a3c157452f8972176c12286070e1a1c3c38d452d832610dc3034525861e1842277c5250c1d13ae2fc84cb06ff2a94386432b828605ca180c5a50bf10b0636c865c854f1b5c36c8704854b0c8413ec65504f31c6434e42738286172415742458bb617e2117c13f152d08b625e8abc830b06140ce41db8066076a0eec4af0682108a05fc2bd08ca0572050c52f0a5a113a011c5ed0017172430840098c2e184a003c0a1145e030c519821b144e071405f80e5000e28a40ee8a3b041a140c01186610e0e19cc34286dd045e09f40058009022e08b450a8a2b04a6094451f8a130a3e03a42788a0d0a8e026c01e8a3d048602ea117ca2f0436289c0ee8a3b041a008c33286f90dd2198438386850ce602840618a33038a13bc5688a15000e28a405f80e5014228bc10d8a27038a08bc5158251142603a4506803d013602ec05e8245074228f4284855a84af1c1410fc6d90ca5077605f80e5014228bc12b8a370436289c0ee8a3504120c7401186610cc61c1c38486990d220c04160818f029e286c521832f037107760618a33052e29042cf821b144e142c0038a290142087c29580c31466086c51381c51226245415282a704f2)) (q (ReplayFast.packedGroup 6 0x1752009c013002a170a315c4a908ce137a23cc45d09950f2e21f86e882fb127c26440478082026405e40438086011c211417b804a2d140cb847902fa05ec0268439024e0ccc315439388ca056a0eec3cb0792112c24a81a2833f11a40ee403d807a01042114149828a06840cf814907252f0622f84ca977f02040894bbd8a6e1b2c335473f83562ef21b2c5e50e7d060e0c3819e81ab0d9406a83c6828b060c0a2819c8e1f060c3874b3d82922cf25dac4ab17691fe622b84610ff12ef61848bbb81ae0682582c5ad16092b562558ad4977311b420184e2976f1b342ea4bb587fa13825d9c46d0802138a5d8c33d0b5a2a3a5d7c33d14e12c165828418975b08ec12c85eb0c2914a623984ca8a4f14a4293844e8e7f1cfc264441b867a106a5d5c6530489171e2ed85c70c0d2c762e982a7854e1322508c0cb14212b561fd84e0949311b426f4a4595aa19fa508ca45142203c45244aab81060b3455548c38522088a39fc7170da11cf615f806102ad1b0e2598567076518462d685d2896b16b42fc445981c20f32063c833018e06bc3de82ef101620fc171862710621b64420830707d7172430940c790660bbc063436b857e2c72090c3e107c6230a08fc3390931031e22c88330f7a20ec41e873d0e7e20fc205849d096a184442085db152a1b4436986d50db619cc553862d0d9a19142d68aa90b7e10742fb85d30b9e1814090811f02a2154c15f81550a6215ac361836b106a165c1e783eb07ee101441c88370f220eb40634611907e20ec30f83070b9218442ec8ba98b5a13aa309c57d0c252e9e1538a94974b106419d83b497471a6454a4ba183e6207a5cfc5bf0ba508960f98224973b087c0ae48c58b0218523f1c0cb03211f8631684a50bf109be0bf826e88b311643f0845f1189116622c84530fc52e6e28b835097330fec1164b9786ce113a5cac70b0bed2d860658b6097271064565cacb0b9d18ce31686329723177c23f4b8f88de2e3625583fb09b92e2e16981768d531aa4382434d8a320d32519c27f14652e2638287a509952e1e2f686148ccb020c1668664970b11340b94b83819606525c0c35907812d4e24e845307ba0cf45a94b7f86a6145c1dc4b7d83462dee06e80df00412de61f3839916b1180630b860084370dbc298837104352dde03e816e96eb0a1c2084b73889a05da5b4c13f02ed1a0e02a82248ab30cf42518559083518de065855084df0bfc5a240fb8d5e0dda07bc4630b4a10a419d837d16d20dda064c03b010d031e07b80fb0192031c13786370d05196e35b865a96e310dc2e94b6f807600d41db46018bce18043074b6d876601041a94b6b86260aaa35dc5c50506104230cc6190d751b9623386e495a3176c2df8604828f051c5684b69886a17340ae4b678bca2d962df860686c30d841e34b63867a2aa2520c5bf14812d861ac83c28437086c1144b5f80760d3a5aec33b08311b8e0408541022a044c1c78041013203020a6c14d0dc52d6e06d811296b315fc1e44aa9893a16b454a8aa908312d5e33a84ca96a7106c55386d309912cf60a28020965316fc2ed8606961f12541e64ad18502046a54ec51906a12a6656584188e330e641e2447b88f60f0a387c14502351b1e31b86c6865b0cb413b470985aa0bd2383c1f304d5191e0f982b28c5718ac32347018da209ea1e0c39707810876148821d05611bfe29882288df309fc1554045808a0d42379c0d716011bc60f982aa8ddb00dc01d84228dcb12a426d46e3828e0082348c14b0d211af625a86bc8dc3130c54c46d982fe2c3a367c17f1651154617f8a9c83b714340ed44cf83962b420f5c1c50aa1065625d8194838f071c0f5427b896a133a13bc1cb04f508c60e582768393072411841d9838a07620efc1c503bd0f0e25b83c2883b102c20e441988161062266c4b50999181e25c8606832312ec0c841978976065a304c4b90c11181625c86048c1b12e430643c1896e0f020ebc1c503ad1aa636c86a88c7b1be431e46638e12198a21cc70108711b3638086fe8d8b1c3c36246b38e1e1aca23fc71908fd1a4e38c86928d371a6c37946cb8d361b92321c6cf0c8518fe367863e8c931bc4324462b8e0e18aa364c7070dd913c637084f08d8f1b8c278447f8d9611fa362c6cd08fd10e636384388d531b2421c46338d8a10e21afc6a906bd0036319800c967716fc583c5e502fe2c1a0f8c1c703e1064e25d81929643117c264c4b509911ede23484af0f6d182e25c860a89df13042774a2f897a28ba56bc621167918962388b3a830b130c0c245a3836e2b5a272c4bd0c49104e0e484e4869b0cd41a64353866a0d4a208c4110b45046e209811a83d307340f444e1897a138226fc4bd09bd137625e84dc89b712f426d4429881a10a2211c40d0845109e2068426869f0cd41a74351866a0d421e3c4bf078d138e25e84e286cf0cdc1b3423b83a208ea1e4c4bf07910f1625f83c4879712fc1e543cd897e0f3230ac4c10c29183e260860e8343130c0d0419b8986066a0cec4c30339067e261819e8c23130430846138982184a1fac46d07e92c061868b008c370c1c30d40a383a2028a550c46d1541068e26181a2898f117c25a815d1456131a55ec39907711e8e09b87a28b8f2af42e944ef8b8e13ba210c535084128ee29385428deb017419d838c8daf0c340a582ae8d63) (ReplayFast.packedGroup 6 0x266a002c2ed0002029c0ea802b138a19a431f800500d2003c1268553006a01344a0400f80d2001400089c50cc619fc0ea82ed014e09340078011004d003e02e89c50cd218fc320866115c62b3456f802b097e12f422384c3087626b4007809901e6024c0358969037a06fc0a7817505a6041403689c307ba0f4445b4069800a00044e286690c7e198456f802b05da023c04889c901fe267402682511281013625e84c3009a039c034814f037a25a207fc04f03750246129841f1339023e0028001138a03c40f6400580022714331867f05da12fc261800501fe0244047827101ca2f5c0aa40ff83da12f426180e5037e2412048c001014e075407f855305da093400282350121055625e84c302a902b625e84c3015a055607280e9037e24ea048c9c50cd2190401584bf097a130c04880ad01ca03a40df8bd7127502460e889c50cc619fc240843b07420eac1d6809113ea0cd411f803b13fe05541b4834f06a214644898b0304e2014c074894682ab2f545e88a010a42094c4d24091875a0e84340836907120e0c4fb8bd517a227ec29082531345001600082ed00562714334864101fe05543308adf097e110c22284bd088e10ec48589ad000a01ac1d083ab075a270c4df83830812042c4b4406b897a130c03580ac800b0014048894104b2094431e89c882ab27143308acd0a962f3a07fc035138e000401a805901262714334864100560bb42218445097a111c261843b1216026405683a112d206f40df807500fe042c4e183a9173626fa079c29f051a272c4dc82d715d1026625e84c300d703940df896880b3271c12189ac806b00044e286630cfe0bb425e84c30022009c0f680e5037e25da013c2430131004600089c50cc619fc0ea82ed014e12f4261822b049a004413880e501e608440df858512e5000607f82ed004e0164125824102aa198456f8acd00d6003c0008917136a27b43b7894b03de104c4d3400f935a19f44de400184960554331867f0cd618ec3308acd048202642a581c9012a023c28482710ab603941d080bd001e00d40008902813312f426181c480d70554331867f097a130c0358099038b09c407281bf12cd02660aa86630cfe198456680990ede245c1d8890d05122b6c48740998132252c1d8894305122b6c4a24155838a076c0eb81d9005e140c28582ce8133012c31784e70a960b5c0ec89d50cc60a2433f8adb13bd01ae48589c7135a1dbc284854b1282076437b804a80b30794331867f1136248a000c4bf0986023c00080e303ae03940f6404b812a0722013c04b1246012c07f802703ae19845668adf049609044e389ad0cfa26f42a58509004e075c335863b0cd218fc3308acd097e12f40e480050ab60e841d889b9051a0a244ab89bb02aa01ac034836901ca221420489c2809703fc01381d70cc619fc176889b004e075c331867f0cc22b7c13884bf097a130c07280eb037e24ec04c80e3009601640e38964913709c425e84c301ca06fc48e476f897e130c04c876e859f14241674681897e12f43408408910b12fc25e83e107aa0f7c47c476f81fa2f5a340c0e504e10b3e1678a0283cb075c0ec850b126e140c498850d125a009c017890103ca246a33ec67d13920974130899d03de250233ec54d082607244a0800504b618f60dd899c883f192c0e3852300a2272412c89408723226c44282fd11450b3e48b895f141227e40f2c41f070d04263308adf038d03fe0f2891f1266042407f892f132d03fe17682cf0ad612fc261826904ca026402c80ff01c50b3e4c289870722096c49e8095097a130c1678a448723261c25e84c31306148c3258adf0cfa09c4167c0e517bd07c616381768377148c0f841098376079448f84bd0986277408489628377079425e84c303760bb45ef41bb83ca247c499814f130a261c5f080e50a9609c4340867d0c7a2b340e48001000a0254034876f1279042625e84c3021206ec1678107045104264c984bf088612f4261843b12c606ec05c8109020e26441c8890706e622d445983d311612f860f2891f049626525efc1bf12c527760de8962844b0b14112493383ca090448f492f8b0e266a3b7c0fd120d03fe07f896283cb08f45ef824713ba07840f281e3039a123424484bd088e130c240843b05da0924145829d053606f40df89330236244c03f806f0202042c1a980a5125e0ee44968021074e1dba5efc9dd097a111c261843b05da0a4c14d8bdd82ea06f25edc45d04f52f6625e84c3037d2f5e02980e2934f281c12e89a693bb091c48e40118a9a12fc25e8447098610ec5e9809301ca03a407881c9037e24ec482867700a62b040718011138a258c149829b03c205cc04249c58056075a108c4bd098603940df8978841b08444ee89bb041a262a26fc46f09bd08465eb89c50422261a5ebc209042e264a5eac51f17a12f4e0498a4497a3140c5de802b152529162a68271148a072256cc0510a4209c456c81f0979f024c0e44bcd88de06cc517478986b20f5c1e147878f121e1c0104bcb88de06d40b9457781c22c021b1c57706c60f125e4c4af07320f9c2b1834707650e1e1c3851100760d4a08cc45b07ae132204ec119013a00825e3c45b04f508fe01d8511070e0d4201fc23f007e03025e2c10702160ed25e1c01d002a0302374c1a70339170e1f284da89cb06d427242a7854e))) (q (q (ReplayFast.packedGroup 6 0x7a40f581ed83da06fa0f5c31b0132016406281e9019a000401c81eb098212f40f7c2e90c5107ae18d800105ea17f405681d9103d00e62898038819b12f426180cc83d32f642c9810e8073088401c41df8216165a01cc03903d103360b181bc80b301644958927063a248a02cc05913e601b64e6831d13c9016618d8489088a12f422384c3090207ac0f781df05d217fc0df81bd084a00b415781f305160a3400281c5041a042c1c383b900da016406682fd05f622420efc31b03bd07be22284470a8907ae18d84c1097a07ac31441ed80fa06f20f5cbd9000217fc0f589ed0912120408589e907720eac41b41eb897a111c261843b17ba111422381db851a0aba082c0010982130c16282c7103e1ef44058219108102664c0891d01320a4c14a8289052e258c4a7896b020a25ea04cc0c503b604444b480e50002164c4ba8099103e2b640f9896483cb082440f41df898212f431441db923a25a407480010f2107564de89d7042a24420e2c1c503aa261c107890a83ab08541048906838b26ec4c5820b121d06ee4f28217140905560aa82a312e105564b281fd12c503fe163808e80d706fc0838174800703fc4b440018002130417682e705e6000c035815501e703cc42f41558986203a079c2ff1085033606680f30412270c1d4892281e7249c1d489da819b247c1d4899080db110c22284470876263c4df820913b101ae17b84bf0912111425e84470986120421d806b037a0b1c157828b051e0a34106891302ea0e1c02c81bf021601fc5e282fd05f6225c4498895111e22441eb833d13e9016621d8447097a130c0de81750902244c24484c100b2042c0838bc5019a0c7449389e312b2276403689da819b120421d89130982272c4ab89c11386248c036c417075223f2035c4c1097a18a44c04059898212f426181bf12d209b43d382f90f6500b62228447056a0a24159400385da06ec1798001005a016403589871246092c12089c7135a1424066806d04b6097415489411392000c4dc40cd80b2248c12089ad0496271c0168987000203cc4e5825b04ba0a7c4a089c912ae0554209406b83760164016800100d6082406680f304b6093c12e82a3135e278c493894513c20a7c125841312b2277c0aac677158207aa066c001041200b417682f300da142c12d824f04ba0aa415189af139e25144f080038b3e104c33b8ac10d12077c001827680d706ec02c802d05da0bcc000891f049609044ca89850a9601ac282806d04b60974151893d132e08344c58413042a19ec483863b0ab60e844cd823f0b26263c1d38990815b0aa415182a080d706ec0168059123e092c4ca8241130a152c00080f31332096c12e82a9053e24f44cb898912a2104c08b86770cf61a2431d869b04ee13a427685a11536156c2b684a70a5d016601684c305da000425e81d5019a03cc12d824f04ba0aa4151820d00b205544c58999127a26144cb8215053e0254209890712a219e40148641015a0e8411f8963131e06fc1d4806a82ab00040158209139e278c4a289e1135e0a7c209815512b101664c389b9139601644a089c900560a7c209895702ab19dc08b8ac10d12077c2748276819b00b426182ed000212f4066829505120a8c16381bd02aa261c4ab89b9020b00ac08241558002258c015850b03fa077c4cf89530cc2167c08b81c4819b029c10681d904b6093c12e82a9049a076c0aa81e5127a265c4c48985012a167c20986770cf21a243218ac7019a0efc2c7899083cb00ac285820903be26bc4a289e10cc22b3420941db930e26b44a089c90056142c20986f703bd07660ec89bb130e07fc4ce41d983b2260c10489a083b3080c0fe898a83ab029c01682ed05e600042a9824d049e01b2079c0f3052e26644e581fd135103ce222844705620a3c07989ca80db130425e862900d900b6176848d091211142238481087607340f1823d04920a2c149829d0536091c15880110236244c12e81f7014a008419a83bb005a271c4ab89cb124607544e0402d890210ec489802d126e26dc50489fd0a0e1baa016c48109120eec24680a5088e046c0168955136a24844d981d5882e0eb43c3402d83b200b4492891b126a075448c41d993aa281c4af894b03ab167c08b841301272b4c13b402d8126152c0e486770cf21a2432081d5005a0eb405641d593a625742cf811704ed06ee0008443088a111c240843b0376263411e824905260a7414d8247137a26c44f689d713e2244c4948217042a14144f589110dd60e1c4f341bb800206ec4eb829505120a5c4ad89d113e200bc082c59f022e142c08241c595c609da0ddc2091379041619681de81ff2594101896e81e7278c10189a8813325d410b896e812302440fe8205120d0246484820b1305023e25e84c3037901b64d589cd03fa266a035c10b132101a604f84bf09860944111810117ad01360f98222806b0b4c0de4027893a1b3a002c4c109860e4426084c3000a221c17f88ae800b13042618026800311142238001000a0a2c1498011055d009e17c82fb11110046222844704b60ac2007c6710c95000600282f305ce0bb400080a7091a12240e681e303c208f41458293053602944118447091a046c26084c3001e2024410882f105a05fc17c85e5094214b2007c445097a111c3b8802103ee0ac2002c00505e60bb426084bd0c52) (ReplayFast.packedGroup 6 0xe4221dc1f304660992129c53509460cf412941f583ea008220fc41f045110be1bf86ac88571b345cf441f8d06021a20dc541044b078411243eb860e187c1f543a38c5a2a9c25384570b5a106413883a30bed104e09b820a877711940ae85d500ba14c411343b1893e2f021b2c2ff06c90eb658f8a2b17810eae3768170855b0ab412a43a9826e2c1a1d3cb0906450e8652e84d9150d0e4e17e8361085a2ae21c8c3970196064432d83c286d70bf41b5835f957619cc1af438985fa0a9423e865c870305fc17c8aee86d70af431843618b7e0bf41928aef0d3a11f438b435f85fa0d565b2847d168909e617d827903d10cce53e84d915010cb617c813704062a7c05f431d957619cc0ca847d16c90b7618586f885af119415e85d4859f07cc0f082b907120892131c53b0a7e283211ac57d062a09aa0a6c1f3029a08d413142b9858a07841114285866e103c22740b5815e02d4010425388ae094a09ec285023704f408d4141887e2e1202dc14100b50aa61f98b5a8527074c0e782b08377050c0dd81768517100426e42718816128c36242618eaa1d5c01041f1828607c212ac5d10856175a129ca990bad093e0bf8b908497050c03e8b8a84930c542e48143059a191a123c2d316ed060e1888182847b0bec11e42438b7e0bf4297424187da0d8211ec5bf094616b42974221894e0cf4582421782960c4c0d04211880a2efa107c3f109ba10f422083c7092a066a106c4a30835027e04f8bac841711941b5420988b62d8a102c4550ab108062298aa883ff0ccc1af41fd8956170a0f7c13f0dd100fe04d803e83db11943fc403588ce00d20f5c46f09c907a62f282fb16c9079613a82dd04560a2c12641df8596050c5e5410585b21a5c34a82c10e3604120ecc1b50c55075655d84bb0bbe15840bf842f08fd07162df8b0a80af015c1c0836683830e5c3c441bb887e0ac20b4c33506722d320aac46709521eaa085c33508d604c421141098be61262036c40500d904160bf80ff85fe181c078c4370325033603084c68183005400e80bb018202b61ff808e814b172458d409985fe2e0a048c3e7011f0cd419c86c280db0cd419b807f08e20e32035c335067212cc570406982960aca02cc1e10451014615e8392809f03441cf83c6807315ac2988594806b12a4211402d83e60c2c159402b88e611f451a40118af215cc27d400f83e60ac2000c105000211142238a32800b167c2d7400380aa0212000c0030636003c002802b053600040e280cd12de258c104896880030c6c0078447088a000c002802b051a0ac40f98001103d001600280030636120421d8011005a0a2c147828d1226023c4b882a9129e258c4b2802f006a2a4c3308adf038e013c02889050ede24ea01ac4fd0a1a142c28489fd141201041aa402d8022003c0008445088e2e841584011801e0c6c25e84c3037a0aec4b74005801e000c18d8445097a111c26182f705660abc0f9828d000a00ac00882b9037a25ba015c4bd088e130c21d806b02e50046260801100530bf417c87ee8023130426187d105f61f4a007c2b700020b14163881f0982003c26084c30022223413e88c080230864578888a801f1f7457887e6800700ac014802d002224ec48e8971001e096c001400f84aa098412d896712f225942a68523179e003c33b4011805a00ac014831b002225044a6803503d2251400084bd098606f401c81ed03ca24f201ac941128a00044a481ff042e207a008c31b097a130c01a89bd037e04040084035863612f42618035020206fa01ac31b000212f422384c3087601640de8175053600d2008c00100220aa414581d90446207a02cc31b0886111425e8447098610ec4948bdd122203c400081d5103e0a6c03482231362097c5e989ee806b071440f825b044500b60158001005a0c6c26084bd05d218a4036402b805200ac02c893a805b1304261809080570a4c015831b0002130426182c5006a00b4048c091111a0be4460409185fa0bec445402d891a122c13f802d04a20b8201ac971131a0294488881f041626f2015c29300520c6c015891d12320264491402b815a00ac01a89691282029448580910402096c4ce409183ae198456f8acd04aa19f44d64035800212f42618091127603fc01a881e81ff07f4151893e81230bdc07f8155014a096c04840ff80020b1440f40ad92c624f404c8986814b12f426181690202070204cc001097a130c15182c5058e207c0e08101012100a6014809900b30c6c07f40298132000405280ad103e02b402c8445088e07cc158828d05160a3c154893912c2282c4cd89ab0052142c5498051021102b602c831b015a07ec25e84c3037e06f401c81d9038a14ac15480cd00fe0a84287854280730004223843b053600e40ba40ad83762732052c09900b20c6c26084bd098607ac0df81bd014a083431485ff03bd0296062809900b207ac052831b097a07fc26081ef1041029618d84bd098606f40df81ff0002122c2448445088e120421d82d505ea17fc2fe84250d76077c10680a50562074c1468175021601d403f83b90b2e0d3c2bc85730a3a1cec27d40a5891a12240e780ad03ee093c0968129014a1cec01041df888a111c21d828b05360ac40ba825d03bd080e0bf8b4483db12f426181ec83ff12f426181bf037a01f457641eb8132031418d84bd0986)) (q (ReplayFast.packedGroup 6 0x48c5a382c714d60aec0ad81f30286050415882750bb60a3c53c85ad11a605fc082415b913e22e4093c4a5024b16b435641238a5a1c843d2864b024609fc52d81cb02b61f2a091c52d0e421e943258123098e1f2a091c77702b61faa018c52b06410096018800d11020094018800d02460aec124882a824700941638b11168e00c40068123094a16b42a6884c82470c6c2728095862a2972018c025001a0c6c5a381c9012a2c4413f862914b6117431d86d3154e12840a78031091221f2018c4cf022e1a3431c8125024600c410040958392009442881270576072404a412783922d1c22e863b0daa1b343698aa70942212c2d6848904aa04740f68471108a14d404ac249104100960f082bd04fa009404a8851057a119431d86d514522c7c08e850b092e051c09b827d08ca0af431d86d51452057402e84a10e861d1441882631042193c10588450f261014089811501a602d204ac025057a09f4006884c804b0af413e8465026e09fc208863b0daa1b345148b1f02ba009404a8a6b14b6045c267868d0d1e18e436581270b5a080453c82550ba6140414c83710b8229441098536882300342fb8af311010cfe2dc834708510cae2d9841083c300340f087cb0f7e072622e863b0da618b43688693157612840bf81c8863f176428542638a16098c11241e1812a2bcc0f0425780620caa0f0c2e70fcd02562fb800d801a11bc0f0852d0e362a9c5c6809504a7129412b8488812b16fc296871b0c5a1a542ed82fd168e21b4253883b05ce212c0bf8b070aa2041416d86ad0bf604e404a854b0c3d0786006846f03c2094c18f841508de07b4428812d0c3a2ecc56a8845069e2ebc423431f8b5a1294356854d0e161c4c15b8abb0d82158418f848884a707840068b47058e212c43e82f904920c5441482bb14b9072617c85df0d5a07542b082db032a0b642fd85a70a9204e404a81c883c3003423781e1171a12942378b1103e20b1c0f68871023a122435c86b5067e094c555807f105e1e8415d826d14a9094e0f6812d10e210541298869069e0aec19e882f14de092c1ef87a0867f101c1f784010f4221dc29088688657045c1188ae50245095e08e81ed858e0caa0f0c00d03c22c4443e41e1968e003204cc17f0131003600681e1057a17f20f0c00d005a07845cc87c883c3003401681e10f9208b41f787c50f1615643e341e1801a00b427487c8805b12942d6824280471ef40f087ba801b008c1fa83fb15aa08b430e802d001a025e15e827d10a100360f687330e6220043fe87ef094a16b40bf82f90d5a1c2c3898abb03aa1b042b08195012e122420c813902760cfc006402d804612ac1fd84dd088210fc1fa822d03da2b5430e8661026e21f42d6886904ae20bc162802c84af0af4033853504ad19860118ad50c3a1f3a011c0230f9e0af413e85af90a20d36173884084a721f42d68869067a094c41782c514d20d3452f40238b5e1f1415e827d0046211a10fc46d043d16be33082bd04fa18745d9862b14d62bcc1628845109616bc4104049868a1bb401e80430091198630e8bb30c561f0c3e4833d0b5a29c41a68a788cb70f445c0463d83e6172418a82b28057117417e85bf026e0d7c01586d10c7a0b7a325c45d0c75192625284888c8f0c2c427464386161fb2320c6c1072a2e9231fc4a50d590e9e2ef83a70bf10c7e09a831e8c7b11d4265463b8942132a31bc4a108ba2c722e1c5c315e5142e2be850a8c63187456a462f885a2dc2295c52b0549187e2d381c984ee2b4c0e44613886e2eda295c6a1085a14aa2ffc4070c3a138a2fec5bf05fa176c32e45f78636175a2f9c2bb04da0c922ebcae70c5110ee17b843a8ba30cf42e8455b85fa156a2e8c4570946106207dc5bf03d2154407d8b0681cf291c51880e71499156e2df8361085a156a291c0cb072e148a2e1c6290b1617241878b868b5f16b412945a182860b340ba458f894e1ab22c2c46109460cf420c85cd06e903ee38e843501d603ea2bdc5bf0c6d15e622b8b928a47065c32d85228ae71724282c3150a09156e55b85d28ab3032c1cb82fd0a5a1c7c39086b70582148c21a81968a9b0be43568b09064115161ea83ae893317c424c452d85fa2ca2295c6cd16e1148e1ea83c28a430f7c1cb8b6086db119c51b435786da10e210fc40b08ca087c2e983570d51147616281f305b90e262df8388843f11942e986fd0e0a2a9c10f84190dea057228cc33d11a9143635083248a17172418a86148a13172418a861284af175c12b80be8a0f07cc16282228a0b1874309423583e608d211fc225047e0d5206ac3f101a913b62d2815489d3101c116400d801a19240914271872e09c21aac1f3057105ee2be861482b70af409b8465097616fc17e85db0c0e0d5438e87210df6193416085d3017e056c2d6817a86ab2aec339835489cf139c46482fd11b1139e17c82ff11e90f262bd83c889cb23c417c88d2898f0af413e410989f213dc19c8108874712ec0bf85df074512360318a24891716fc2f282ff16690fb61f68b5a8707119c51b8a9d00690d461c186ed06a1122622b8af4890310fc22082ae83eb110421f82b1052607d223fc1370fc5028e2ef824f1729026e26080a3013612642f5823a849f12ec127444785262b120bec3d302f9111630f833087930fcc1e444438b7e0ea21c8c3df06b2) (q (ReplayFast.packedGroup 6 0x17e02c82e900be0af43e140af85760af43eb405f8f8609f44224059801a217402c814d179a017c057800d02ba214c22b85ad0392036c4218b1110be16fc5d385ce81b7115c2d684a503221bf436985cf0232215c1cc80da83930b1c1ff874d0a6214d4411807d0392091c1258115045204a4058829103e9036e06d85bf0792217a0c8c5df0fc105760a7814c815f05345a3800d10b1016602c800d015e05740c887f311ca07fc46e846f0bfe23a42df84570b5a129412581ed114e047429a8acb15e907fe237807f03e10646057814d08de101c26e84830bfe057400681910496129c0f881ed00ba01d4037807f023a04a4429846104022bd419e86bf1566087c0ff80d1044214d43b6876b00410886230857908660de210fc35907a20dda0ffc8ef03fe22a2100c4610efe1df447988ab004216fc29a80d10b9e23ac38183d1156619520ffc5350b7e15e20c8c15d001a16b442c40d181a22d620aec4e9015f02bc02f414f80fe11c40f840af829a02bc0068855028600341638add06c1053602c800d0f8104ee28b85150f5502be02c800d168e1f0202cc059001a217202cc13b00b2017c057863107ea04dc006885f0b7e214c5a88076827702bc02c805f0c62003442f86d9108502be02c805f080e0034057885f0c3a13845d98a7510aa121442983d1147a215a057c05900be101c00686d91086026c006805900be16fc116885508ca04dc25d84a710b216b4110821f10a5017e006885a80b3003442e805f001a016404dc2bf00ef1474411405988ca18ec36a84c5029e01641ff805f0d9a1b44339800d0bae2bcc42f85db0b7e166c302405f88ca18ec3688abb001a13140a78059094204dc421820302fe1b3c17b819110be03142e4817b090a124424b857d07fe09a408880b90135016600687c110aa017c03b8843015e214c0068855080a04ec15f88230102150402c86e2827729ac530862907a617b418785c9118a215a057c00d094214741834077894200343e08bc10da22aec09b874d0e9205fc59d82030322217c41982f7018a142c2498077060e208c42982bf048225b442b8397049d01de31e835500ee0532053c4850a15017e19282b70942117400688550f8204dc5e086d30daa1b34514815d00ba017c42c85ad04020e8c12a85d30676210c29885bf071e170c42f405f88ba0adc00687c1026e12845e086d51452057402e86d10ce602bc08e84bb014e117415b8a2902ba0174162882300be210c13f874d0e920da4202813b0b922bcc2f6830f170e0cac2c3857106860e3a09dc6cd08ba18a442f897d14ea296c2df85db0c0a10e41e981170462175428f8ac903fd029e23484a1001a1f045e086d30d661b4455d813702fe2cec0c8885f018a142c1f68485021a044c42b8423014e04ea1b0c8590412214a192c00d10a6128416283079046193c3e042a3860e111214cc2c7028605bc0a0844684ef0ffc08a426386920ed20fdc5ad16a9071e2d986ba82770cec1e783ae81f7093c1ca83b8815f12841d6409588ae1842012c29702dd00360578095001a00945a38aab027611bc1258b8f0a3a0bf43cf884f03d21c8c35283230b7e213c59d8551085a03bc433821301f504ee04a8603063618a405782fd14da07cc529802502860b140fd800d0c8e05fc59d85e5027204ec08281c704ea19bc1588ac9028209dc14f859f14f1095e162824700fa0a6c111420785fa078657581e8804b003401281e10636025430180af058a29ac314800d168e11bc0e48aab171a0d3c52f8af10a3a081a109c87b10ce0cf44374207919a146446841e1815e147404a80af058a00340f981e115e21fb20f0c5bf026e0d7c37d864d077504f62948b64819f062409e40af801a033c057809505fa16fc006832504f20d842ad83930d3a1a8c2168137027213fc339831d0f4a2d9430584730bc6178426581e1058e29520f0c51f0ad6031440187db0fda1cb4397853504fe13c43fd863508020fa41188a59077e1ffa057c00d015e033e15d882c815f0254578809504260b1c10382fd14ba00340f08095058e11bc0f6812905fa29740f8800d04da0c2c3bd8779117e1ec45628407019e02bc0884213812a2bc404a800d0426086441642138fda0b9c3f24207812a003410382bb117a095c5a388bb093a1b3c45082e7103d081e04a82fd0c060c6c3148a6d001a29ac16382a314a6095c10c82070426200c22e848a84af22f401587da8427086432141e1861622820e5cb7f0769025600688830b92141404a41c980f204b40b7415b87fa08b204ac00d012a23fc0ad82bb057a22f4124880282b7003404a88ff15ce235c17c817f04fa0c84401869d0d26072204ac00d02b6025444141c9862a142c13985d904ea0b6204ac00d012a0aec124882c812b0b1c00680951622213a0adc00d02b62b9c441415b801a056c40384c711b5056e0ad800d03920be43e6887b1746080a0e4c00d109d056e006815b023a1f3442782bd05f21e8a0adc00d004a00340ad82c5109e025617c809482b7003442782f90f9a20b4101832d1576019c36888670762067c4374123892e142a012c2bd0f99003618d800d004a180c314852d0e421e94325871b154e048c0a78b47039207b4527815b08a20b5413f887914b612942d682570831072608e864910f1056e17e852d0e3618b439087a50c96) (ReplayFast.packedGroup 6 0x47408641cb81422e5a0e4c49f07c213320b3c5c90c29036606c8167035a120c24383c70896066a0ddc13f0352068204fc2f902fe11741968b45013e2aec07a8700832f05fc17c819483270bf418e416d82fe1794598827a82cf06b4107414f8b8a2dd20a3c4a1085e18ea07fc17f0ce62aec2f280fe82830f8c5e340f1957619cc304860b08fa03c208fc5db0bf5046635a8abb0196065c0ca843508f5034e29e80d281fb0f3c1c240d38a7213ea068c40f023d027e09b82bd070101d62b483b880df050c166800e80b70dfc2fd405984da207a027c5410715008620684bf07320f9c1b18020807f12fc57e4027813e0992010cbc90931001602c802b004e045c1b48bcd000a008402787830f020b1c0a1842509660ffc2b3805b007e02c421f8167158a0a040a382b1055e12541d9825d070e165a02dc07503960ce424a839d007e2b140b38146809f00140158059084a009c42c849d0e921d340108075022e11841b484b307fe00fc21e843f02ce180442f85bf009e072c24a839d028e0a62027c74d016203f414c80cf028e210c24a8365078e0f5c42b402180560b1c0b7812d0252050c0c9829303e210f402c802707fe023c13b80b10042034c0fb805a807f07c40f6807500de04a4010839d0162072a013c05900be001408b803f0232239c0138005005601f4456853500ba016421288f10f021e0c027811d0252081456283cf07a223b41cf80d0809f00ac1638143000a016421288f1067a01f4456853500ba11840b98141087a013c1be86ab0ce60ba40a7404f858e050c3c08783079e0f44476804f158a0a040a382af0562125412d83c6829f23d42738b671191009e002803f023223d42df811711ce00ac02c842511e20cf4230836902860b1c0b78193023a04b4106834f0d7e2a9c55986fd029e05b401388ac82db118429a85d506ea0df41ac821511da0fcc542414f87a205b208cc117000a2154015805902320014230849f07ba132436a86af00fa01742128859067a053c1be4119805601642128005058e04640b74193887e2dca0b6c2a911d9053e29a88228233047442a8b5310b1045e002802b029e214a089c30b0ccd036e179883280e3244c21484690a35015e1a48428805700fc02c80050f82217c09b8b3b05d2210a002c0db0009009e0f98056800b0164002802b057a2be401387cf00e214743df40718b7e1ca4395805f0f96118436781e90aa2126c24e849f0e4203143e487c50f4a16dc1ff827b022604441eb807101621f1c5818399122610f41e3402b8056036e08c800480af089c10e82228057001428e803f00b2017c015805706d62bc43f5405791b209f4402402b807e015c0158af10f7d015e428827d0f9d00262118a9d1225001602c82e901b6016402f8005001220bc41588210d9e109424e88288013036c0a1805900be001401384c10bce185c2e48a3d0c1e15d408b8a7700120adc2e6829314f216d42d8873b0ae100260a1800900be1184535805706421a8c3d2827b1055015e4bf837306de2894538816d00ae113a08bc6170b1229d441583d7104d002617b82f905fa002457d882e8013002445140af83260c82002c059000a009c057805f022e0bac41e411783760aec29a846102ba045a0ddc2fd022f0bac42040af80b2017c00282bb004e14d406d8461022e02bc440848b109902be2fa80ae83270a9430986a082bb16fc0ae85d508e62e220aec5bf166902be15d8535058e29ac53185930b0e16345308a6714ca0f5c1ee85470aba1b9c36480af0add045e002803385f20bf4428400580b20aec013853506d2179c2fa861714ee29ac277854309fa1444289850f14e2294453c8033052a0a245278a5b022e105c00240db80b2017c06d414d857a04dc23084bb0b7e0d7c17e82df0df619345a284770baa02fc1ab865881b7036c01f8027029a0572057c0af064105763dd84610a6a057417387bc82bb1f3c24587be829b00fc0138059029a20ac015882e829b0864033832d05d2214209ec2f90d32080a06dc2bb057a1eea013c02700be0162067c129019d02be22e80ae804f01641748026815f1a7435186730f4a04f2014c1d3039e0ad2013c029029e00a402c842515f202bc15b82bb01b6009c45a811983e6095a06dc89d00fa091c0f988c3037502be02c802915f21094422802715e223ea013c869004e218a040c6bd0641017e25686210d4d00a6014805901020ba42568ab10fd2017c0bf86190ffa16fc57885e503d22cec2a882b7015e041438d871f026a10d406281f304ea1a5435b82b105b610fc1158a2f09ba099c3fa83cf07e215ac1e087f68103046409b802900b212b4558808101b504362d2836c81b7211459d88688103016430c802880bf0be417e8619119d00a608c802900be016404087eb15f220142df8af10aa20aec06282110fb1020609b82bd007e131c1c488d8807f2be402c40298232036c02f805902ba1b4436d86730d4a2be40a68029086e064c15b82bb007e07a43e7403f8ce61fbc3ea831d0c1602040f980c50ad60434089822304ce0fe401f419380520c820aec45d152a132c3e4849f0b6e1edc3e2414d8ce62aec2b087ef05fa2d9423e819281b7017c06d811985d2016206dc2bd080a036c13e802b10a1036e15e80590c2e179c5358a3d14ea036c13e884907a6211a06dc2971625))))) (q (q (q (ReplayFast.packedGroup 6 0x2c313875309f213cc044804f036e2ee45da840700be18ac27185bb08821d4404f873f0ed1027e3a7833507a20cf454585ad0eb9013e395804f002a006c04380bb0112002c313809f014a06bc39b40a5802a006c0438335003e0074315874f04c21c9419e80631431027e3b387850e4e06bc246408980161d4c04481b7009e02ec3958751026e05fc3a783910e49022604f8015001609dc0c78753003a006c04480e3010e28443924089813e002c13b8627002a006c203811501120b24181409f801609741768bc2811b0c24005c00b0e9a02343a9409d8b5a0dea046c0a5013a027c23484c5002a007c00e801b0e56098424e808d06e6093c39b87130eca2cac092875c813f13141b4872b057a02f42e48285037a1cdc04f81170e4902f622e8335066e1d9405e82fb02ba1014358404f866a005419b801b08da013c2008380813b0cd400a833700361d6c395846d009e100415e838d010a09f439b809d035a12ac2ff81530ea10296207833708e201b405280bd0eb61d9458b80bb0eba04243a840bd8e4a0ac43b2408f834a04fc56e4027834a2eea005c74d0ea6009c3a7808f06b2005400e801b0e4a02ec1ec80bd0ea20e5c005876503d2042438f875d0d6e188429083c30e6e031459280870e56039c03180e9141d002e05d84bd05aa18740ad84ad0bce002a0adc751066a034401a829f02a903463ae833509f213cc3ab85bb1761023e16a833509f213cc203808f0c3a088c372872b0eae0af4068875d0b7616b45488a8f0c7e0dbc15640d1897a0342047c08f02a7101c3b281e90e420b04084875d15ae188439b822304de1caa084c1e90e3618b419a8015003e007400d823d094e09142768260811f039425e82d5002a103c00f801d00360dd439584630ea21d94255808f057a0bec084875d02a606340ad826082fb0bec14940d195ae12b42f380d082cf17d413c40bb866a005419c801d0175009e3a7875b004e1d4c3a6845b02fa1b4435a865b0ad607040628673093e0e5c0f487650a1219cc0f487650c2e1d740ea81670e6d009e3a9874d0eb60e141eb845b0e4a09ec0fa86d50eca1abc58a873b05aa005400d8249062a17240f980870572009a1c2c3350ea21d04110c3ff017208821c1c40f066e11ac0524381810a0e32152c3f70ad20a920adc1ad02b50dfe20381ad04590df626281bc82cf0c5c0b3400b801603421bdc5f90c5a2d2205dc4ab07f60ecc05d83b4809f0cd419b846d0802013a05dc56901750dde0bf847e86eb1d445e6872486e30e5c3a8408d811a2aec368837086e71e941b8ca950eb5023e1fd808e832302542d681910df90dae254810a869311ac1a442eb83560baa142c4c302960a121b1c4ab09b50d862b283bc86bf12b426d43538bea0bd210fc359067a0e5c10f8b2707850b960988aa484f320fc13c8619108109e641f862106a60b941a0879105de20cc15e831305d220c417d827906be2a22172c80b06a616fc1d4883106d60b94419435386a61ef21afc2c500b10d4e1a9835f06c20d8c28e883086c716fc23784ad0aa2032c41c862107de136a1b0c1eb10660d4c1af8059103e20cc15d8393162e14d441a435f9666202a1abc0ff15e22cec35586b9086a16121a9c4ad0c4208643c84123862e052c0918228869304c4213433188de06a45c6428b906a09dc41a833106ae0a2c4198b1700190a2e41983f506a60a2c25684a9069220fa1abc83517661874420428b88de0a2a1a9ca1510150d46149879a869320dc418823d1075035e06b819a83c30bec0f04331906a11b4198883317662c5c200861d045a13743de883f10820af4232883b001a054c40582f70d150cc641a831b0c4e0d22090c1210f5e0f743d6417982f20b82181c303066108e611c82e0869f06ac19842a780fa06fa10ac2a704290d265d98aaf0952031a010c4af0041034600e801f031a03420afc50f0b7613d42a1406580ca057a111c1b304450d0e20086e4800b06cc00241cb83ee072a1a0c1ad05d50cb65bd86e08657055c086862e864b0694175431d835a19b2187c5a503fd0c1e38d86570bca10c42b0430185f60c4c53642eb81ae085a16fcb3d089d0ac61ed81f482a716b42df85c6805706f40154051857a18bc02840498266012207cc26d01f103de07b811d02ae05642e68152855301f40ba42a79452143201bc13f006d074e0e981cf05550a96257834107650a6618c80e10c2a124c24b83cd0896068a149c4a50b5a2b0a11ac5db15d62d92013c1f3046a15f401340a589820292148c1a9044509de3138bb284bb189c56a425b8606069c19841058bca05fc17f810484af11745204037835211bc0dd80370339093e22e8b5703d1034e0698596849716fc15e865c82db05b407f86d0848f0af457840f185fa03c436e42418ac613ea004c6ed001108c625486ed070508a60ce8a390345089e28883528097152c025422388de138a110c569076d059e0a58167092e068a10ec40308da136a10cc1b309bd08562318a9683bf04740ef421181c2070c10b420f836a137a06cc3f101b105be0b78351045905ce22e82a6813b06b4558405386020db201bc17702e6014c01b809c841b0c24198412f88d604bc1d54205827e1cfa100cb0306d9054e231843502a60dea0ffc46b16190126234804883eb2f6c33a81e883e3119415e85d2821b) (ReplayFast.packedGroup 6 0x1e7c19a878a867321dc58a8868866f0aec2df8b4110ce14b44084335831a1e6a188c53506220afc3f8431784f20034405431191be238c47081c5894a16b422b81c486130384204416b811605ac0e043078f9e018c434410b8216217216fc4c305bd09de13b843d03f9053e0d4813f029d0bfe42182ff0f810c0e4098811067a205a0a6c851108a092c23e814c85ff110c42f42f190e20cf443440f3806603ca172c7950196215a16ec5ad05610ab62d682ac85a7129c08f4071853a0a6c038409d8b7e176c04e4045808a14fc20f42cd88de0a1a165c8c70b5a232a0b7c03508ce12a40b74287827e2d3a142c653019909a62ed836d00a61694215871084c3189c328406784c21ea403387b484c3018c03088a483ab171414386d6825f0c4c09f868b025d034e20280d280d3052c18b85c900d106ee166846b050a2bda094c12905021c3a03cc2c7062604fc03c41778bd612141c1846b026205da02bc133095e015a013c62107de009a01bc31303a606ec0ea803684a709845c6423188ae16b4138410f8ad208c405c810e84831c4c360825280b31474173805880d309a4034419b8fbe174a0a7c19b029d04be097813f06260902164c321156a07c2084c1a5021108e619b8238857317bc5ba42b182ca216207bc46101ed0aa617f830683bb07fc14b82e483170bdc050c4a903fe16cc2dc813108ce12f42068143058e09fc0ee80e70df202843768055031509862b48260854f0dac2548467028607fc09882c70b7216cc07386ed036309fc18581b1011a073c0ee818a821b11943668a29173e043439e42a3862608120cfc19f053e1eda0e3c3d9000d05e60c384a908ce12f4206827f02960c340ee80a10bde071a01fc311016100860108497030e00fc0dc40a182f2172c05040e78286039a131c26d1685077606a81d283130a34147836c81ab0a5414b836c816303842bf83ef03b900fe1fe84a9081a0e6401f80d5031202c4131818a850709fc36b417782ba13ea021c321056e05da01ec03d0086093211cc4f309f20a0a0bcc5f102f213ea0e7c27f05ba0c2c0e7823885330d142134223880e088a10fc45507a2087a084c46f021101d625580748213101c59684dc81f30b1c07c40738ad212ac1fd814308de12f41128355083614fc29d838700e604241b383b3091e0e6c068844e851315fc13b4285854e1682141c01106721164005427b86260abc159828103ee0cb2084c4ab021109de1f2871884e32eac20e426f830e0c44114426b80c60f64521426985120ad2034c5c9062e01a20cdc487033509961fe8362822f053c243811680eb0fec03a420583e60b1411286f10a7614fc14184fb046e0812130c59709b21652089c1131491096e0708aa284b3063c0dc800c847317c411c84fa8477159429e859c82cb0bb441d40418b3a0ecc02083b8822b0c6c17680c682230ffc05c81a5047604540b28110848305145bd81a0822315a41ff8221034a1894088423b8ad204fc1ff82210172069456e8111847604540888387157d08ee567824c84630ffc2b48221070e1672087c10f0499089e173883a80f31bc41aa828100f201cc19640b78abe0902058c0b1016d035e0d68a3f080e121c271844101ad087625485a282e311bc0d4813f02e100fe255803e801311ac0b2800883af0ce40eb4205802209920fac33706720f1400541ef802216620ebc33703ae002a008c57f001600420f5c4b704e1043e08782590b31075e1f983c682932dec0a441d581c2002a0e0c5270a8501060208226836309fc0cec1f70555063625285db057a16fc5a5408182fe0be4040416d82960c4c5be416982aa01141b6415d8b72244a0adc1cf03a20992050c0a10569054e288850f0f55053e0d484de824b20240d4882a822f04fc0d4819c822708740dc410b84da1e7a084c3e507322db455e40f9862600da074c35304f1039e163817481c70b9c41940d18b8a1a1a066c5ad0ba1030617c816c81230244300409f894a027a05ec18f06f902b62338230801b17d400640a582d2002a048c0910015027e22b8b04811b172c08940898bde053a017c503005e2ef40eb408582061e7a036c5ad113101ae2c0813f0632038414c81a308922c3a02fc2d30551009e25684e106be11bc0dc401d827e009a005c01d00161d12027c1c30cd9007e0db8bb8803b0b9c3a0401b80fe2ab200ac06101f1002e027875b0016005424f84a10ea21d7403582f10181005602f872b00161d4c046872507b62c843688abb06ee1cdc184806d0e4a1cac1ed8b210da22aec1bb873701121b5451486af0d9a19cc35a82d5002a006c2df86050ad6007c062801d04ca07cc042873b057e03340308b15086a001c3a783c307ee0dc200ec2d509ee0074176823a803f052c19a801509ee007c00e801b04d209ac0d1823b03e6121c39d82f1057e01843ae81570c6e025408e85a508520982046c2eb0e6e1b3c036c3eb0ec9017e005875300be01b4046845d0e9e0f5c04f87650b7e02941b282050e6d029624f84a10ea202b43ae409f83620b2c151408d809e1d6a02fc04f00be002c176877480bf002c3a9872500be0fac39b857b0ec9017e005808d03de017c243862302160bb441f81fb0ee502262f285df0eca186c3ae405f80160b2c12d404f8016189c02781b504ba09dc3a8800b03b207ac068874e809f)) (q (ReplayFast.packedGroup 6 0x5540ab8159067601242e6843506f2214a001c2f70556081400140558c4e014430e816f0f8217d417a809d06fe0624254846700421bb40cf808b010e01541628b6a813b119442f82b1094a071404e82bf0a620894411416f8c4e187442f85db00a2051403b82b082c30adc14a826881d712a4038846700421bb4200859302dd01de0d4846f04820cf2028c627101e187407586270c3a217c407874d00a212a40ff85a500ee215425382450e1619cc07f8b290316210a03bc627101e187442f8051095207fc2dc85b3052e11bc01086ed000a1d345c6816100ee06c442140778b7e15440628b7905c9014623785db05ba0ac422b84a5038a014404e833d056e0474298870b0e2619cc07f86c11652210c20c82f700ee07b413f833b0a6a136457f838b10a505be056808b052a107a0a4c62701c5051609f81a909520772004c1b3179a01fc254800908de12a4098815d02dd03ee5a381648147177c20584a5067a028c2a980fb0e15028e2ef840b094a16b419e80a30c821c4a09dc8831036110c4274119894a0cf408c87130a621b045ae838e82330ab419e40f5828a0522077c31b068902ce14a81da814b0a5414686f081370c743cf409585e61ef203ac86915e22112022c7a115e21e4a012c0f304fa0532010c0250c3a189c42f809b06a60094313809b0c4218740108075012a0dfc254807108ce215425387c1014a0a7c1468295025605540248133008a214c21088228093052c3a4874d00920c4c0ce832c814b11942ed85bf06da09a42d28297057e0dec37f8822812b176c04a82b108020cf4329835e80eb009431380638c422172010c0250c3a189c010885e80870e74059807480430fec31086270c3a009404d83310086217404a822d06fe1d243e08795033e214c03180a50042071c42b40a5804a189c310861d07f6026c198885d012a119c3e084ab033e214c21080a5104502562ed85bf0562115c2d684a5067a027438987110a621b043668419012a0cec15b838f062214c419d838f10a6086c41140a586aa0bd204dc0250c3a189c310885f01de026c23780a48137026c42e40ef901e03ae07182fe814b04c4073409b88de0ac4028811d01cd010e1fd80a50b0607d201ec46510ba176c2d6833d0e22203c36682ff01362e7a017c2850489009630e86270c4200bc01e8043001a00940b8881c804b1884313861d005e00f4021846f01de13440b880eb026200940ff40ef88de08b40b880eb801a205c028811d1631010e2378b8d110621bc07583cf0802101c1f7886710ea0d6402181711035010e3cf82fd0232148c34e8135008503ae0b8881b000a220c23780ea807b00bc30e8621027600f43af87630f9e060c43884a701de1004203858b0b22164c43487a100c6287c5108a1d0aae1554299856d0dde1b7c2d385bd0bba1c340f840ef82761f3c15e800d103a08b443e85ad01de2ce43d040ef81de0a5c52a8a1701ea29820c1c00d103a0fec1fa822d10fa16b459c87cf057a1e8418380ef052e285a01ec6210c4e1874017813b033608041058401080e0fbc2c884d509a2081c01e866d01bb043417a403d881a002c39487c70f7a085450d81830466112c22680dd007a0b7a10ac7c5094e1f0c3c585bf0f7e01c417d81e90a5e1c742d286af06da055458a8295026601143dd420b845a081e103818d057a2bc4336884a840f19b40be42018bb600343dc8179057a08b423384a90802162c4088af10842092c18b880d087620220cdc13b001a0fec1168179167200341fd822d02f22e342208a1b03330bd4086817d8f9205f43df41798f72063440b413b91061f341b182bd15e219b442740ef94e6295c07a8a2281db129c436402f8c3a188426c84d7005e06cc0d480eb103a220c42082e710a200cc0bf80e706aa04c4417887d057616b401840eb800e03ac17380e7023a0a6c098805110962bc415d8507105103ae073811d026220ec028c4570b5a129413840078b7e206c3cf827905ce213c103855101d603bc003402f89a6135c26c861d0c4e18841b381ad027605e40cc82e7021a1e84017826d06aa20ba017c2e7035a043442887a1057a0c9c34f862d024e21f401787650ec20d5406e80df105e08040308297145900be15e83270d4228a435786cd035a1e840cd82f701da0db42d2829d052e0b24317825500a229ec2e0820b042a00ba076c11d052a055c19980ed1495066e0a581a3092a02c41aa8877105e018419c8007054a0f54438410d857a176c0c68af10496212c3c987450e860bdc102882104da0434258419982f20af431086270c3a136426b84d306ce04ec4418af105ce213a0bcc6210c4e187426c84d709a60d9c09d87cf0e521cac18982e7040a1efc59b87ba82770bd43de8279108202260d68b010332022402c879081130af40c685bf08ca066c19385a50d3a1a7c35086730c5a1b3456882d70ad614c40fa85970aa60b4c13f808906d204ec0bc43698eaa21b404680b686cf1874310836706d20d8c1b5881d098e0b9c428436b857a176c578824b05fa0b9c40643698f9a1f3c3dc85bf0bb60bf432e82bb0046141c3dd43678f7a0d8c42083658bb6092c17e880a86c70af4441881b026e0e221afc855019a214a1a9c1a902e311bc0b8829516d1064e416881b05760bf40c98a26868b1f3412c87b8867b129425a43358f42) (q (ReplayFast.packedGroup 6 0x21bc43680210b5a08c40e28243023a0adc1438812804b00d43e0802505e600d44194025806a0094072800305ea00fc0dc862b05620124028403f804a0bd401a8003007e217402486e50952119c1f788530842002c3a482a3104500fe42e8343009100d60128035012a1f3c3df81e90e461a9438d862d05f6005c3e2800305ea1f342538019048a119c25485a5155e05a42f98153044a1eea01ac041004a0af4072800305ea010c01a862b08ce12a40dc810d155e1d943b0807508420a8c41740358086119415e801910fa21442d680350bbe01740308307105e0b3c08c402581c6009407280590bea096401f82e700c6210201fc0e5068a00fc3e340638bb6092c17b88390162202a02cc02505d221d43e6857706c50096012803385ce016428e881f05762c5459f8326804b0ba40018025155e12a4173803280a708ec0f7403390761ef4420818d107d00961738834802f000c00b846f0ca1005e001801707fa1b941328025176a06dc25581ad087e114401982e905e603a2007c7c10f721efc3e78af1020a0adc15d8275001e1eea019c7b90f821f243e685ad094a090c3e7852505ea1efc05c80a2804b005c01982e900060ff437280250562102c30c8bb5035a06dc407813709762a84429884304ca1144079885f040616fc2f286590cbe10e439183590c1a014c42b402584ca10fc5da81b715420af4031802504fa1d0c0484025857a0092031c265087e2ed40d6880d0e6a2bc4048881c80ab203c0bc881c80a715ac13b4033802e000c5da81b700662a841fe86e500c500ce0298003002e00cc132405380aa000c00b8bb5035a06dc1fe86e51542018c00186e505ce01cc158805310f901ce037803d10bd01be029884080ab000c00b8bb5036e06b413283fd0dca21ec028843f15420154031c2f504422b3c087405580061492028c363007a23da00bc01704ba09842338114802f005c020c2f302cd00ce21f8524802f005c00186310ca20f2c0dc40178956000c0208033002e0fec42e80030dca0bd4024c09d0f8100ce00183fb0dca2b540dc8651001600ca020c3e503fa138421e825b037100662ed817d0496063417d884a802f000c328843d0512005c00183fb0dca2a8400c804900820662024c8690f9e1e8413588768083000c56a81b907f61b9432880bb006712ac5508187088210fc580830d005209fc24082b5052e094415c82e10926023405b80408033219c3e6879f04d621d200bc0030ca210fc56a81b907f61b9405d84ab154200cc17a856916de01040438495002e00640b64043909e220c12387cc8067022c162828280431294076400986b2054431940038c3a00241a680028013000c0248627004216fc019804300a2002417380538bb6014c1b287b880a70bf412587bc80a300cc18e8002808700cc001861d0c420124313831d1036001401bc3630f9900ce019800305ce09e2019c003006e19b426984d709b200cc02482e701121ef201bc0330092189c12c81b900aa05e2019c0030c420124019879f045e206c18582fd058e016428e80f1064620b40c9856b0d3a1a8415d80c5019619cc36683a110ea03f419b403380060124173802305260a9c41d4023858e09fc11782f705fa0aac39b81f30142202440b82bb0389000e30e86210092000c42788830bca0bec011824b0f99008e31080030c4e008c00281091035008e024861d0c42000c008c84f11060b1c0088037103500463cf81e90e461a9439082c10e361a542df82fb0bca05fc2a880990be60b6c0628875105a08ac031400380460d04024861d002200cc3e782bd10a21d843b286270c420bd4010805d006a21f423384a90dda062406a800306421a843668a29065602fa01ac465057a049c0c88713086e2e72019c0230682008c00886270c420bd402480dd0e521cac3df878b0546078413687ba8047004430e8049004600c63e780971039008e313862105ea004402884070c3a012401085db00620624116810702020dac0eb87290f721efc019817f05522bc459d8695056e0aec09a82db0f76008c115800f049a17142e583608063176c0bc817d0066092a008c2c7006e11bc313862105ea1874024802100221d943b0881d10a200cc006817f000a134c0b187a100a607fc0c4803502ba169401882bb008620ba029c7610eca21f425284570b5a049c1d3871304da1b044178419010601cc17840118c4e012401085bf00220026002807d00fe2f3400488090606205c15d809e802311bc313862105ea18740248021002220343a287430f2600cc006829309a6058c11a884b006a057413681891042010e0378225008608dc06840118bb601240f482fb0e360a4c34a862d01d612a40ff81310b4a014c2c78af108ea0aec16d822b0c42189c0988035095207fc2dc85b3028607740c4840d08de0bd401084bd00861ce4412801104a6067c0b5404380de07cc112823f0892161c021828917ae099a075c1e90e461a9439082c10e361a5417d88170f3605fc0ca82db0be60264062822b105221cc031c1f30afe099a02ac467045a2e3407540518c3a1884024862701de096406e881c8093189c03181490c4e05bc3e084650c3a217c2ed85bf0e9a1d2402885f50042017417a809d08ce12a41bf86ed0312015442a84a702c2000c303871b0e3a18b43578a29048a014c2d2811d0256) (ReplayFast.packedGroup 6 0x20f200dc87b10de067c43340138c4a0a54047400b8006002c00d887f0016006c41f881b05ce004c42784c705f21f3418a82490a1609cc4168485051e0aec0ff868510f5004e005801b07d62172005c003001621fc005801306320fac0018759024600743ce82c70492142c0348273105617a40fc828f057609b40bb88790b5a29fa005c01307d6002c18c801f00d6007443a879f07b62f6c36d86a5049220b40858b428017128432586d30c5a009c0128b11001600b4425400b826211ac206806b00160c6409f84c10e860b1c03485c904e609ec0e5828f0021009618c8027003a192c36d86a50da618b425080130d5a049c2d2802b0f360924131882880270fac01283eb10ba0fac41982e7002600a2016c31f096900a61f588428027117431d86d30c5a1acc36886b50d260c64013801d00d604fc25083eb1066177c35684b5001e16942d385ab0aa61d2c15887950e8e215c235813103fe0d241ed8915090a121c19d885502f6068c2a28555074a031402380ab01520f0c009835b06ba06043634013802607340e8824c802701ac005813f0632079408d8b7d03c60d2c12682370025009e1f5801f8006048a00dc029003e202c173880d0bbe009c1f5801b09d616942d688170057029c0ff402987d6007c00d864b0da618b401384a115ce17240a182c70492142c18a82af090a176414781ff067a212c41482bb0101009e1f5801f0036009c250880b0e6e1cd43dc82e70c960af440686db0bbe1a9400783270aa6142c18a85e90bd600a43c7857d040a202432780d3102100a639a873704da08144044027817a003200dc029001a009c0148003107a06fc173884d02fe0be42e48143058e092418a80b3003620ac43282bb08c214d4057402980062062013c003037a003200fc01f004e0fac419802b05ce17240a182c70a160c5401482b3055e12142ec81f7051e0a040ff84a10c96003c27586d10aa616b4165806d0d261dfc0bf80b503c9007e1f580030056007c407402b87d6000c0df80270056142c5a385d905ba13aa015c3eb004e203c1f588330c961b54514802b0f2a104c3e0402b862a15f40ad874d040a208a013c3eb004b000c42d402190b6003440c401f831e00aa00cc1fb01f5005e2d285ad00ae0592008c4690531003e02d864a801316e42578007068e0a3424087aa800f12bc19f4005858e050c096807b02e9000e2b98007002e000c004800505de0b8c176800f0f2206dc10e884106360ac42d680210bb609140e2870b056e19cc5098b64801f1e7c40d8883109e110c11187cc800b00140048007002e000c00786e50c5612a420387970f1e1e843ca81b9094e0c3c121400f800a00240038003001e088c3c787a10f2a00b43cd400f800a17d400480550022003c00c80970f9d00463e0885f007a0ac2007c2e700dd001600480070022003c21280048023002400380170006003c00284ad05d208643c987970f1e1e843cd879502fe179415481eb004e1e62002c79f000a206a007c00900060044174800f05fe203a007c031095a044c591843f0882003c15e8af1101a0bf40a64011806e2172004c007000600243158145035a06bc3ca878b057a011417387908013001c00b800300220084012831b05c60bb4158800905a20a440a78353059a040c08e82310f410026003801700061e4400f80d90b5a0024017885110d21ab432985d0805f16b42ed81c5048a0adc385867316ca0bdc1a740098b5a115c20588710f8a218443584b90b7e08c40e28009048900960088007000600941488117029e0d4c17b810306a21e82012c0110bea001c1a083350f2900460038003004a004417780d70f3d00960018b250522053c04283528023001c00883410f2a1e2c15e80448047010c42e4011800e0ba404d4007800e000c008862b05de06bc0ec82e305da008c41887bd10821b64405402382761f32008c017000e0044001820f09360594012803305da16b40da8023005e0a2a019c87103be08c2012c00705da09e2008c0110047001c17688408023001c0b28011000e128c18d82ed04f2176c2d685f90e261b0406680c70515004600382ef002e21c40088017000e1f1422182e3108d004600b8871002e21b4003800310de204c0e281af056e0832003c00710be004400380da802300940018011002e0094003802310aa210c42e82b10946179416e824500ee1c2c07f880e8047001c0714011802e1b9423784010045001e012800708de005c0088023826202b4073401180060d0a003c011000e008c17988408047005c438886910fa220c2d680cd0a9e1c442c785ae800f0104008802501ca005c01a8007004600cc43d884b0bb603aa019c06110ce206c42783df06ad008e0018025002e00d40088117029e0d4c17b80230eaa1d5c07c402380ba03141498867043e038443a4007804a0044117822700660fbc0118003002e00d4072886704260f7c5468b5f000d00ce01f80330047008c14940338066219a008cb17004a004443e846f1106014442881270e261c5436086a50c9204740f68665035220bc40e80f30be501461a68011962e000c01280e5002e00d4028801110f6212c2ed8401052203aa008c02501ca01640088061894616b411e82431019016600184010521014611380250006100414882e7107e00b4405403f90ea00b440a403588de)))) (q (q (ReplayFast.packedGroup 5 0xbf412b4005801600141a6800900162144002c00b0006003418d800f002618a4067813f030e0b1c580830d04fe075436b848103a61be42e5851d04722df412f8251039e04b400282e103ce1214150815d02be14542ca40138026003c006831b0006013a009c6f3001f003c009800d06360024005800305ea1d143a18793058e01e4410862905761e32009c00f0026003418d80170012212c17a884502220824423400f801a0c6c004800b000618a42ed84a10f7e16fc325800f0da21b542a986730d9a2b4401c82d6801b0034008c00910860bb40048830801b0b9c17188328013128400580030012004400a801f004a207400c8081001a050c2358131057606fc02f882e8033207400c887c804b002c00a8011004e04c423585df0ec21d9427585a503fe0d2424381290049005e09f81a5002d009e00a85df00162ea443e401f8016002400a885e80330be40bf85df0942114c54a81470da21b4c2d48abb0d2618b42b0819705b60b642fd81390126012a00ac01f0012128400a80090e9a1d2400885df025213ac2d282dd08d604c401381fe802f2cbc0ee40118942002c008801700321f3c40e813d17810066005802d002f128412784a10012004400ac6cf101d004600b80090016000c0088029038600643b087cf0eca1e8422f863b0db6191410882a3042e21dc41780c507b60052016c00910bd00a600880170012177c250800b000600643b087cf0eca117c31d81470da61b6c2d2814b0c5a1a942fd85530c520af419082f704520a8c24b882f0d76193c434840500a5006600880090016217a008c0090016000c314801903860c0400b8003001200640e1800b0c5212843e0845f028e18ec2d286d10da61b54339862d0d5e28a408f855300921d243a6825715a20bdc2b580f50b3204cc00883cf10a61a2c151806701ed0066250824f0942002400b800b000618a43e0845f0c761b4c316811f0aa61b4433987490e9a2b442b582a30b32208c202864f10a5005e384800980160bb400b80091082069c176802c80130bb4005802f05da002c420801703560cbc18d82ed018e0ca42ef84a1000616fc23c800f09d61b442a9867315a215ac2cc8595079e14c40b987bd0e820afc0048029103d005e00c82ed0016005c017c841005b1284367880a802f000c17682eb0bbe052c1618305030a06840e9868b01be038411c869109d616942d6801702ca01c45818011054210a409080c90812030c0268065103d00a63838541061100262d2814b0586074c00b819f001209ec21f8029147500ae0de80208053029448a40278692121c012c0e7007605b200fc4a1049d0076001884d05ce) (ReplayFast.packedGroup 3 0x24002884f001a07a439087a5064a1e7c54a81410392006a007c2e7107d0036004800500161f341b1800500120c6c0058003029609bc0114009800a217400282ed107d00160058003000a22042ed800500060024006802b1032216c2df802105fa06fc149865d10f20aec0a1846b0262017c415400d800a0074001800500121d643ad800b0c52176c16a82f510b60bec1498879001e1e74006818f06260a8c0978a8304da0492006c003001a216a007c003000a002442d82fb052621e42ed8017001b092c3e5400985da0014001883c800b002c00485af000a003c17382e310660034405400f800a0024008880d001b)) (q (ReplayFast.packedGroup 2 0x1174002800105e6132c239800b04962102005c09500010026002800105e60bec4204007857a1f3a002c00105de036a000c003000a21fc002800b11060014007800900020c6c00680050016000c17a884f0022206c06086cf079e127424f887b10de050c206846b026206ec003819f0ad218a40e0859c8023) (q (ReplayFast.packedGroup 1 0x400282f3107900160008af900020bcc1748831000a00041798007084a2104127849d1075001e002800900161b4436d86730d4a07a400383208017) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18530 : (runProg 6 (evenMask 217) (s18530,get4 s18530 0) p18530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h64 h78 h87 h88 h90 h91 h94 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s18530 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5046,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z6664,Z992,Z992⟩,(R u120 Z2092 120),Z3205⟩,⟨⟨Z186,(R (R Z5186 u14 14) u78 78),Z186,Z186⟩,⟨(R u91 (R u90 Z1283 90) 91),(R (R Z7651 u64 64) u88 88),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,(R u109 Z2313 109),Z3547⟩,⟨⟨Z384,Z5956,Z384,Z384⟩,(R (R Z1593 u23 23) u27 27),(R u49 Z2525 49),Z3861⟩,⟨⟨(R u45 Z637 45),(R (R Z6292 u16 16) u64 64),(R u45 Z637 45),(R u45 Z637 45)⟩,Z1867,(R u87 Z2833 87),Z4570⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5077 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,(R Z6776 u16 16),Z1031,Z1031⟩,Z2202,(R u120 Z3304 120)⟩,⟨⟨(R u65 Z237 65),Z5371,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 Z1357 90),(R u45 Z2332 45),Z3616⟩,⟨⟨Z474,Z6052,Z474,Z474⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u49 Z2579 49),Z3885⟩,⟨⟨Z775,Z6364,Z775,Z775⟩,Z1943,(R u49 Z2908 49),(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1129 94),Z6872,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R u107 Z2230 107),Z3378⟩,⟨⟨(R Z298 u78 78),(R Z5463 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1434 u26 26) u27 27),(R u109 (R u107 Z2420 107) 109),Z3713⟩,⟨⟨(R u107 Z547 107),(R Z6124 u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1768,(R u120 Z2673 120),(R (R (R Z4132 u14 14) u22 22) u78 78)⟩,⟨⟨Z828,(R Z6468 u88 88),Z828,Z828⟩,Z2017,(R u60 (R u43 Z3007 43) 60),(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5157 u14 14) u78 78),Z158,Z158⟩,⟨(R u87 Z1194 87),(R Z7356 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u60 (R u43 Z2250 43) 60),Z3488⟩,⟨⟨(R u87 Z346 87),Z5759,(R u87 Z346 87),(R u87 Z346 87)⟩,Z1518,Z2485,Z3771⟩,⟨⟨Z596,(R Z6232 u64 64),Z596,Z596⟩,(R u107 Z1815 107),(R u120 Z2764 120),(R (R Z4186 u14 14) u78 78)⟩,⟨⟨(R u90 Z920 90),Z6560,(R u90 Z920 90),(R u90 Z920 90)⟩,Z2064,(R u45 Z3117 45),(R Z4960 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5057 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1000,Z6696,Z1000,Z1000⟩,Z2097,(R Z3235 u64 64)⟩,⟨⟨Z191,Z5207,Z191,Z191⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z7747 u64 64),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u109 Z2319 109),Z3557⟩,⟨⟨Z394,Z5976,Z394,Z394⟩,(R u87 Z1606 87),(R u49 Z2529 49),Z3868⟩,⟨⟨(R u109 Z663 109),Z6308,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1882,(R u120 Z2872 120),Z4628⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5082 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),Z6800,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2206,(R Z3313 u124 124)⟩,⟨⟨Z251,Z5375,Z251,Z251⟩,(R u91 Z1397 91),(R u109 Z2356 109),Z3644⟩,⟨⟨(R u90 Z488 90),Z6070,(R u90 Z488 90),(R u90 Z488 90)⟩,(R u94 Z1654 94),(R u113 Z2604 113),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z810,Z6396,Z810,Z810⟩,Z1956,Z2952,Z4789⟩⟩,⟨⟨⟨Z87,(R (R Z5141 u14 14) u78 78),Z87,Z87⟩,⟨(R u94 Z1139 94),(R (R Z7056 u16 16) u88 88),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u107 Z2238 107),Z3417⟩,⟨⟨Z307,Z5712,Z307,Z307⟩,(R u91 Z1444 91),(R Z2457 u16 16),Z3722⟩,⟨⟨(R u107 Z556 107),Z6152,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1775,(R u49 Z2687 49),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6484 u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2046,(R u107 (R u91 Z3044 91) 107),(R (R Z4915 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z5164 u14 14) u78 78),Z162,Z162⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7360 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u107 Z2270 107),Z3495⟩,⟨⟨Z356,Z5767,Z356,Z356⟩,(R u94 (R u90 Z1552 90) 94),(R u49 Z2492 49),Z3813⟩,⟨⟨Z608,(R (R Z6248 u16 16) u88 88),Z608,Z608⟩,Z1837,(R u120 Z2776 120),Z4232⟩,⟨⟨Z932,Z6608,Z932,Z932⟩,Z2080,(R u109 Z3143 109),Z5003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5064 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R Z6732 u16 16),Z1004,Z1004⟩,(R u109 (R u107 Z2140 107) 109),Z3260⟩,⟨⟨(R u1 Z195 1),Z5260,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1341 90),(R Z7842 u64 64),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u109 Z2323 109),Z3582⟩,⟨⟨(R Z403 u88 88),Z6000,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u87 Z1612 87),(R u113 Z2551 113),Z3876⟩,⟨⟨(R Z746 u16 16),Z6328,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1888,(R u120 Z2880 120),(R (R (R Z4753 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5091 u14 14) u22 22) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z6828 u64 64) u88 88),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2221 43),Z3322⟩,⟨⟨Z277,Z5382,Z277,Z277⟩,(R u91 Z1410 91),(R u109 Z2361 109),Z3656⟩,⟨⟨(R u90 Z501 90),Z6084,(R u90 Z501 90),(R u90 Z501 90)⟩,(R Z1676 u88 88),Z2628,Z4117⟩,⟨⟨Z820,Z6420,Z820,Z820⟩,Z1988,(R u90 Z2979 90),Z4857⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5147 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1186 87),(R (R Z7306 u16 16) u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2242,Z3436⟩,⟨⟨Z330,Z5730,Z330,Z330⟩,(R u90 Z1451 90),Z2475,Z3758⟩,⟨⟨Z568,Z6176,Z568,Z568⟩,Z1780,(R u113 Z2726 113),(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6504,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2050,(R (R u60 Z3074 60) u64 64),Z4926⟩⟩,⟨⟨⟨Z173,(R (R Z5171 u14 14) u78 78),Z173,Z173⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R Z7382 u16 16) u64 64),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,(R u107 Z2277 107),Z3501⟩,⟨⟨Z365,Z5774,Z365,Z365⟩,(R u94 Z1560 94),(R u49 Z2505 49),Z3823⟩,⟨⟨Z613,(R Z6264 u16 16),Z613,Z613⟩,Z1853,(R u120 Z2815 120),Z4296⟩,⟨⟨(R Z960 u27 27),Z6624,(R Z960 u27 27),(R Z960 u27 27)⟩,Z2084,(R u109 Z3151 109),Z5012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5068 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,(R Z6772 u16 16),Z1008,Z1008⟩,Z2176,Z3293⟩,⟨⟨(R u65 Z221 65),Z5271,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u90 Z1348 90),(R u109 Z2328 109),Z3606⟩,⟨⟨(R u65 Z437 65),Z6032,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u87 Z1618 87),(R u113 Z2556 113),Z3881⟩,⟨⟨Z755,Z6344,Z755,Z755⟩,(R u109 Z1918 109),(R u120 (R Z2890 u88 88) 120),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1083 87),Z6863,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u43 Z2225 43),Z3326⟩,⟨⟨Z289,Z5403,Z289,Z289⟩,Z1430,(R u45 (R u43 Z2394 43) 45),Z3707⟩,⟨⟨(R u43 Z525 43),(R Z6100 u64 64),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u113 (R u65 Z1723 65) 113),(R u120 Z2660 120),(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R Z824 u78 78),(R Z6452 u88 88),(R Z824 u78 78),(R Z824 u78 78)⟩,Z1993,(R u90 Z2992 90),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5151 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1190 87),(R Z7347 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2246 43),Z3463⟩,⟨⟨Z335,Z5746,Z335,Z335⟩,(R Z1489 u30 30),Z2481,Z3763⟩,⟨⟨(R Z587 u16 16),Z6196,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u43 Z1789 43),(R (R Z2756 u22 22) u56 56),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z6544,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2056,Z3105,Z4947⟩⟩,⟨⟨⟨Z181,(R (R Z5178 u14 14) u78 78),Z181,Z181⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z7397 u16 16) u64 64),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,(R u45 Z2308 45),Z3524⟩,⟨⟨(R Z378 u16 16),Z5797,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1575,(R u113 Z2518 113),Z3854⟩,⟨⟨Z617,(R Z6284 u16 16),Z617,Z617⟩,Z1861,(R u120 (R u87 Z2820 87) 120),Z4546⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z6640,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,Z2088,(R (R Z3181 u30 30) u64 64),Z5023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5049,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z994,Z6676,Z994,Z994⟩,Z2093,Z3211⟩,⟨⟨Z187,(R (R Z5192 u14 14) u78 78),Z187,Z187⟩,⟨(R u91 (R u90 Z1284 90) 91),(R (R Z7666 u64 64) u88 88),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,(R u109 Z2315 109),Z3550⟩,⟨⟨Z386,Z5960,Z386,Z386⟩,(R u91 (R u87 Z1603 87) 91),(R u49 Z2526 49),Z3862⟩,⟨⟨(R u109 Z657 109),Z6296,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1876,(R u120 Z2868 120),Z4572⟩⟩,⟨⟨⟨Z35,(R (R Z5078 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1036 u88 88),(R Z6777 u16 16),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2203,(R u120 Z3305 120)⟩,⟨⟨(R u65 Z239 65),Z5372,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u91 Z1391 91),(R u45 Z2334 45),Z3618⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z6056 u88 88),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u49 Z2588 49),Z3886⟩,⟨⟨Z776,Z6376,Z776,Z776⟩,Z1949,Z2942,(R Z4769 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5138 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1130 94),(R Z6873 u64 64),(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u107 Z2235 107),Z3388⟩,⟨⟨(R Z299 u78 78),(R Z5473 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u91 (R u90 Z1440 90) 91),(R u109 (R u107 Z2421 107) 109),Z3716⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z6128,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1771,(R Z2678 u124 124),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R Z829 u78 78),(R Z6472 u88 88),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2018,(R u107 Z3037 107),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5159 u14 14) u78 78),Z159,Z159⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7357 u16 16),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u43 Z2251 43),Z3489⟩,⟨⟨Z348,Z5760,Z348,Z348⟩,(R u94 (R u90 Z1546 90) 94),Z2486,Z3773⟩,⟨⟨Z602,(R Z6236 u16 16),Z602,Z602⟩,(R u107 Z1827 107),(R u120 Z2772 120),(R (R Z4187 u14 14) u78 78)⟩,⟨⟨(R u90 Z926 90),Z6564,(R u90 Z926 90),(R u90 Z926 90)⟩,Z2067,(R u45 Z3119 45),(R Z4961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1001,(R Z6712 u64 64),Z1001,Z1001⟩,(R u45 (R u43 Z2103 43) 45),(R Z3236 u64 64)⟩,⟨⟨Z192,(R Z5211 u22 22),Z192,Z192⟩,⟨(R u94 (R u90 Z1338 90) 94),Z7821,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u109 Z2320 109),Z3559⟩,⟨⟨Z397,(R Z5984 u88 88),Z397,Z397⟩,(R u91 (R u87 Z1609 87) 91),(R u49 Z2531 49),Z3873⟩,⟨⟨(R u109 Z664 109),Z6312,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1884,(R u120 Z2874 120),(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5083 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z6812,Z1042,Z1042⟩,(R u43 Z2213 43),Z3317⟩,⟨⟨Z260,Z5376,Z260,Z260⟩,(R u91 Z1407 91),(R u109 Z2357 109),Z3652⟩,⟨⟨(R u90 Z495 90),Z6072,(R u90 Z495 90),(R u90 Z495 90)⟩,(R u94 Z1663 94),(R u113 Z2605 113),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z811,(R Z6400 u64 64),Z811,Z811⟩,Z1959,(R u60 Z2957 60),(R Z4803 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R Z5142 u14 14) u78 78),Z88,Z88⟩,⟨(R u94 Z1141 94),(R Z7108 u88 88),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u107 Z2239 107),Z3418⟩,⟨⟨Z309,Z5715,Z309,Z309⟩,(R u91 Z1445 91),(R (R Z2458 u16 16) u64 64),Z3733⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z6156,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1777,(R u49 Z2688 49),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6488 u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2047,(R u107 (R u91 Z3045 91) 107),(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,(R (R Z5165 u14 14) u78 78),Z165,Z165⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z7361 u16 16) u64 64),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u107 Z2272 107),Z3496⟩,⟨⟨Z359,Z5768,Z359,Z359⟩,(R u94 Z1554 94),(R u49 Z2495 49),Z3817⟩,⟨⟨Z609,(R Z6252 u16 16),Z609,Z609⟩,Z1840,Z2787,Z4274⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z6612,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,(R u120 Z2081 120),(R u109 Z3145 109),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5065 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z6742,Z1005,Z1005⟩,(R u109 (R u107 Z2141 107) 109),Z3262⟩,⟨⟨(R u1 Z200 1),Z5261,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u94 (R u90 Z1344 90) 94),(R u109 Z2325 109),Z3589⟩,⟨⟨(R Z404 u88 88),Z6006,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u91 (R u87 Z1615 87) 91),(R u113 Z2552 113),Z3878⟩,⟨⟨(R Z747 u16 16),Z6332,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1889,(R u120 Z2883 120),(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5092 u14 14) u22 22) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1070 87),Z6833,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u43 Z2222 43),Z3323⟩,⟨⟨Z283,Z5383,Z283,Z283⟩,(R u91 Z1411 91),(R u109 Z2363 109),Z3672⟩,⟨⟨(R u90 Z505 90),Z6088,(R u90 Z505 90),(R u90 Z505 90)⟩,(R u49 (R u1 Z1694 1) 49),(R u60 Z2636 60),Z4119⟩,⟨⟨Z821,Z6424,Z821,Z821⟩,Z1990,(R u90 Z2982 90),Z4858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5148 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),(R (R Z7319 u16 16) u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2243 43),Z3437⟩,⟨⟨(R u87 Z332 87),Z5738,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u90 Z1453 90),Z2477,Z3759⟩,⟨⟨Z573,Z6180,Z573,Z573⟩,Z1781,Z2734,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6508,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2051,(R (R u60 Z3075 60) u64 64),Z4936⟩⟩,⟨⟨⟨Z175,(R (R Z5172 u14 14) u78 78),Z175,Z175⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z7386 u16 16),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,(R u45 Z2300 45),Z3517⟩,⟨⟨Z369,Z5778,Z369,Z369⟩,(R u94 (R u90 Z1563 90) 94),(R u113 Z2509 113),Z3825⟩,⟨⟨Z614,(R Z6272 u16 16),Z614,Z614⟩,Z1856,(R u120 (R u87 Z2817 87) 120),(R Z4348 u22 22)⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z6628 u64 64),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,(R u120 Z2085 120),Z3153,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5071 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1017,(R Z6773 u16 16),Z1017,Z1017⟩,Z2177,Z3294⟩,⟨⟨(R u65 Z226 65),Z5363,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u94 (R u90 Z1350 90) 94),Z2329,Z3613⟩,⟨⟨Z455,Z6036,Z455,Z455⟩,Z1625,(R u113 Z2558 113),Z3882⟩,⟨⟨Z772,(R Z6348 u64 64),Z772,Z772⟩,(R u109 Z1924 109),(R u120 (R Z2891 u88 88) 120),(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,Z6869,Z1093,Z1093⟩,(R u107 Z2227 107),Z3328⟩,⟨⟨(R Z294 u78 78),Z5406,(R Z294 u78 78),(R Z294 u78 78)⟩,(R u60 Z1431 60),(R u45 (R u43 Z2395 43) 45),Z3708⟩,⟨⟨(R u43 Z530 43),(R Z6108 u16 16),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1731,(R u120 Z2661 120),(R (R Z4128 u14 14) u78 78)⟩,⟨⟨(R Z825 u78 78),(R Z6456 u88 88),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1994,(R Z2993 u124 124),(R (R Z4905 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z5152 u14 14) u78 78),Z139,Z139⟩,⟨(R u87 Z1191 87),(R (R Z7352 u16 16) u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u43 Z2247 43),Z3464⟩,⟨⟨(R u87 Z336 87),Z5752,(R u87 Z336 87),(R u87 Z336 87)⟩,(R Z1490 u30 30),Z2482,Z3764⟩,⟨⟨(R Z588 u16 16),Z6204,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u43 Z1801 43),(R (R Z2757 u22 22) u56 56),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R Z906 u22 22),Z6548,(R Z906 u22 22),(R Z906 u22 22)⟩,Z2058,(R u45 Z3108 45),Z4950⟩⟩,⟨⟨⟨Z182,(R (R Z5181 u14 14) u78 78),Z182,Z182⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z7424 u88 88),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u45 Z2310 45),Z3525⟩,⟨⟨(R Z379 u16 16),Z5810,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1576,(R u113 Z2521 113),Z3858⟩,⟨⟨(R u45 Z631 45),(R Z6288 u16 16),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1862,(R u120 Z2821 120),Z4548⟩,⟨⟨Z989,Z6644,Z989,Z989⟩,(R u120 Z2089 120),(R (R Z3182 u30 30) u64 64),Z5027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5050,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z6688 u64 64),Z995,Z995⟩,(R u120 Z2094 120),(R Z3232 u64 64)⟩,⟨⟨Z188,Z5197,Z188,Z188⟩,⟨(R u90 Z1286 90),(R Z7667 u88 88),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 Z2316 109),Z3553⟩,⟨⟨Z388,(R Z5968 u16 16),Z388,Z388⟩,(R u91 Z1604 91),(R u49 Z2527 49),Z3863⟩,⟨⟨(R u109 Z659 109),Z6300,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1877,(R u120 Z2869 120),Z4592⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5080 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),(R (R Z6778 u16 16) u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2204,Z3306⟩,⟨⟨Z244,Z5373,Z244,Z244⟩,(R u91 Z1394 91),(R u45 Z2335 45),Z3619⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z6060,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2602 113),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z808,Z6380,Z808,Z808⟩,Z1953,Z2946,Z4776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5139 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,(R Z6885 u16 16),Z1131,Z1131⟩,(R u107 Z2236 107),Z3399⟩,⟨⟨Z300,(R Z5494 u22 22),Z300,Z300⟩,(R u91 (R u90 Z1441 90) 91),Z2435,Z3718⟩,⟨⟨(R u107 Z551 107),Z6132,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1772,Z2681,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6476 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2043,(R u107 (R u91 Z3041 91) 107),(R (R Z4913 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z5160 u14 14) u78 78),Z160,Z160⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z7358 u16 16),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u60 (R u43 Z2252 43) 60),Z3491⟩,⟨⟨Z353,Z5762,Z353,Z353⟩,(R u94 Z1549 94),(R u49 Z2490 49),Z3800⟩,⟨⟨Z605,(R Z6240 u16 16),Z605,Z605⟩,(R u107 Z1828 107),(R u120 Z2773 120),(R (R Z4188 u14 14) u78 78)⟩,⟨⟨(R u90 Z927 90),(R Z6568 u64 64),(R u90 Z927 90),(R u90 Z927 90)⟩,Z2077,(R u45 Z3121 45),(R Z4964 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5062 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,Z6725,Z1002,Z1002⟩,(R u109 (R u107 Z2129 107) 109),Z3237⟩,⟨⟨Z193,(R Z5221 u22 22),Z193,Z193⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z7822 u64 64),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u109 Z2321 109),Z3560⟩,⟨⟨(R Z400 u88 88),Z5988,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u91 Z1610 91),(R u49 Z2532 49),Z3874⟩,⟨⟨(R Z665 u78 78),Z6320,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1885,(R u120 Z2877 120),(R Z4736 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5086 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z6819 u88 88),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u43 Z2214 43),Z3318⟩,⟨⟨(R Z270 u22 22),Z5377,(R Z270 u22 22),(R Z270 u22 22)⟩,(R u91 Z1408 91),(R u109 Z2358 109),Z3653⟩,⟨⟨(R u90 Z499 90),Z6076,(R u90 Z499 90),(R u90 Z499 90)⟩,(R u94 Z1664 94),(R u113 Z2616 113),Z4113⟩,⟨⟨Z812,(R Z6404 u88 88),Z812,Z812⟩,Z1962,(R u60 Z2958 60),(R Z4804 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5143 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R (R Z7117 u64 64) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u107 Z2240 107),Z3432⟩,⟨⟨(R Z323 u23 23),Z5723,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u91 Z1447 91),(R (R Z2459 u16 16) u64 64),Z3735⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z6168 u64 64),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1778,(R u49 Z2694 49),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6492 u64 64) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2048,(R u60 Z3067 60),(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨Z167,(R (R Z5166 u14 14) u78 78),Z167,Z167⟩,⟨Z1218,(R (R Z7376 u16 16) u64 64),Z1218,Z1218⟩,(R u107 Z2273 107),Z3498⟩,⟨⟨Z360,Z5769,Z360,Z360⟩,(R u94 (R u90 Z1556 90) 94),(R u49 Z2496 49),Z3818⟩,⟨⟨Z611,(R Z6253 u16 16),Z611,Z611⟩,Z1847,(R (R Z2809 u23 23) u56 56),Z4276⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z6616,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,Z2082,(R u109 Z3147 109),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5066 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z6758,Z1006,Z1006⟩,Z2155,Z3263⟩,⟨⟨(R u1 Z206 1),Z5262,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u94 (R u90 Z1345 90) 94),(R u109 Z2326 109),Z3591⟩,⟨⟨(R Z405 u88 88),Z6008,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u91 (R u87 Z1616 87) 91),(R u113 Z2553 113),Z3879⟩,⟨⟨(R Z748 u16 16),Z6336,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1890,(R u120 (R Z2888 u88 88) 120),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1071 87),Z6842,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2223 43),Z3324⟩,⟨⟨Z285,Z5385,Z285,Z285⟩,(R u91 Z1412 91),(R u45 (R u43 Z2383 43) 45),Z3680⟩,⟨⟨Z512,Z6092,Z512,Z512⟩,(R u113 (R u65 Z1714 65) 113),(R u60 Z2648 60),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z822,Z6436,Z822,Z822⟩,Z1991,(R u90 Z2990 90),Z4859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5149 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1188 87),(R (R Z7333 u16 16) u88 88),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2244 43),Z3460⟩,⟨⟨Z333,Z5741,Z333,Z333⟩,Z1466,Z2478,Z3760⟩,⟨⟨Z579,Z6184,Z579,Z579⟩,Z1782,Z2742,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z883,Z6520,Z883,Z883⟩,Z2053,(R (R u60 Z3077 60) u64 64),Z4941⟩⟩,⟨⟨⟨Z178,(R (R Z5176 u14 14) u78 78),Z178,Z178⟩,⟨Z1254,(R (R Z7387 u16 16) u64 64),Z1254,Z1254⟩,(R u45 Z2301 45),Z3519⟩,⟨⟨Z372,Z5782,Z372,Z372⟩,(R u94 (R Z1569 u78 78) 94),(R u113 Z2512 113),Z3830⟩,⟨⟨Z615,(R Z6276 u16 16),Z615,Z615⟩,Z1858,(R u120 Z2818 120),(R Z4352 u22 22)⟩,⟨⟨(R u91 Z970 91),Z6632,(R u91 Z970 91),(R u91 Z970 91)⟩,Z2086,Z3158,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5072 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1019,(R Z6774 u16 16),Z1019,Z1019⟩,Z2178,(R u120 Z3298 120)⟩,⟨⟨(R u65 Z231 65),Z5364,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u94 (R u90 Z1351 90) 94),(R u45 Z2330 45),Z3614⟩,⟨⟨Z459,(R Z6040 u16 16),Z459,Z459⟩,Z1630,Z2574,Z3883⟩,⟨⟨Z773,(R Z6356 u88 88),Z773,Z773⟩,(R u109 Z1925 109),(R u120 (R Z2892 u88 88) 120),(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1126 94),Z6870,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u107 Z2228 107),Z3353⟩,⟨⟨(R Z295 u78 78),Z5410,(R Z295 u78 78),(R Z295 u78 78)⟩,(R u60 Z1432 60),(R u109 (R u107 Z2409 107) 109),Z3710⟩,⟨⟨(R u107 Z542 107),Z6112,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1742,(R u120 Z2666 120),(R (R (R Z4129 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z826 u78 78),(R Z6464 u88 88),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1995,(R u60 (R u43 Z3002 43) 60),(R (R (R Z4906 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5155 u14 14) u78 78),Z141,Z141⟩,⟨(R u87 Z1192 87),(R Z7354 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u60 (R u43 Z2248 43) 60),Z3465⟩,⟨⟨(R u87 Z340 87),Z5753,(R u87 Z340 87),(R u87 Z340 87)⟩,(R Z1491 u30 30),Z2483,Z3765⟩,⟨⟨(R Z590 u16 16),Z6208,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u43 Z1802 43),(R (R Z2758 u22 22) u56 56),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨(R Z907 u26 26),Z6552,(R Z907 u26 26),(R Z907 u26 26)⟩,Z2060,(R u45 Z3111 45),(R Z4955 u22 22)⟩⟩,⟨⟨⟨Z184,(R (R Z5182 u14 14) u78 78),Z184,Z184⟩,⟨(R Z1279 u26 26),(R Z7646 u88 88),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u45 Z2311 45),Z3545⟩,⟨⟨Z380,Z5827,Z380,Z380⟩,Z1582,Z2522,Z3859⟩,⟨⟨(R u45 Z633 45),(R (R Z6289 u16 16) u64 64),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1863,(R u120 (R u87 Z2822 87) 120),Z4566⟩,⟨⟨Z990,Z6648,Z990,Z990⟩,Z2090,(R u94 Z3197 94),Z5028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5056,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z996,Z6692,Z996,Z996⟩,(R u120 Z2095 120),(R Z3234 u64 64)⟩,⟨⟨Z189,Z5198,Z189,Z189⟩,⟨(R u91 Z1293 91),Z7742,(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u109 Z2317 109),Z3555⟩,⟨⟨Z390,Z5972,Z390,Z390⟩,(R u91 Z1605 91),(R u49 Z2528 49),Z3866⟩,⟨⟨(R u109 Z660 109),(R Z6304 u88 88),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1879,(R u120 Z2871 120),Z4626⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5081 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),Z6787,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2205,(R u120 Z3310 120)⟩,⟨⟨Z247,Z5374,Z247,Z247⟩,(R u91 Z1395 91),(R u45 Z2337 45),Z3620⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6064,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2603 113),Z4020⟩,⟨⟨Z809,Z6388,Z809,Z809⟩,Z1955,(R u60 Z2947 60),Z4783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5140 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1138 94),(R (R Z6981 u64 64) u88 88),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u107 Z2237 107),Z3412⟩,⟨⟨Z304,Z5711,Z304,Z304⟩,(R u91 (R u90 Z1442 90) 91),(R Z2456 u64 64),Z3719⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z6148,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,Z1774,(R u49 Z2682 49),(R (R Z4149 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6480 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2044,(R u107 Z3042 107),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z5163 u14 14) u78 78),Z161,Z161⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z7359 u16 16),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2269 107),Z3493⟩,⟨⟨Z354,Z5763,Z354,Z354⟩,(R u94 (R u90 Z1550 90) 94),(R u49 Z2491 49),Z3810⟩,⟨⟨Z606,(R Z6244 u16 16),Z606,Z606⟩,Z1833,(R u120 Z2774 120),Z4224⟩,⟨⟨(R u90 Z929 90),Z6604,(R u90 Z929 90),(R u90 Z929 90)⟩,(R u120 Z2078 120),(R u109 Z3134 109),(R Z4965 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5063 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R Z6730 u64 64),Z1003,Z1003⟩,(R u109 (R u107 Z2139 107) 109),Z3258⟩,⟨⟨Z194,Z5259,Z194,Z194⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z7832 u64 64),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u109 Z2322 109),Z3561⟩,⟨⟨(R Z402 u88 88),Z5992,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u91 Z1611 91),(R u113 Z2550 113),Z3875⟩,⟨⟨Z724,Z6324,Z724,Z724⟩,Z1886,(R u120 Z2878 120),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5087 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z6823 u88 88),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u43 Z2218 43),Z3320⟩,⟨⟨Z276,Z5381,Z276,Z276⟩,(R u91 Z1409 91),(R u109 Z2360 109),Z3654⟩,⟨⟨Z500,Z6080,Z500,Z500⟩,(R u94 Z1667 94),(R u113 Z2617 113),Z4115⟩,⟨⟨Z813,Z6412,Z813,Z813⟩,Z1965,(R Z2971 u26 26),(R Z4805 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5146 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1185 87),(R (R Z7187 u16 16) u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2241 107),Z3434⟩,⟨⟨(R u87 Z329 87),Z5724,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u90 Z1450 90),(R (R Z2460 u16 16) u64 64),Z3756⟩,⟨⟨Z565,(R Z6172 u16 16),Z565,Z565⟩,Z1779,(R u113 Z2714 113),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6496,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2049,(R (R u60 Z3073 60) u64 64),(R (R Z4920 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,(R (R Z5170 u14 14) u78 78),Z172,Z172⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z7377 u16 16),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,(R u107 Z2275 107),Z3500⟩,⟨⟨Z363,Z5773,Z363,Z363⟩,(R u94 (R u90 Z1558 90) 94),(R u49 Z2499 49),Z3821⟩,⟨⟨Z612,(R Z6256 u16 16),Z612,Z612⟩,Z1849,(R (R Z2811 u23 23) u56 56),Z4284⟩,⟨⟨(R Z959 u23 23),Z6620,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u120 Z2083 120),(R u109 Z3150 109),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5067 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,(R Z6769 u16 16),Z1007,Z1007⟩,Z2175,(R u120 Z3292 120)⟩,⟨⟨(R u1 Z207 1),Z5263,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u94 (R u90 Z1346 90) 94),(R u109 Z2327 109),Z3595⟩,⟨⟨(R u1 Z414 1),Z6016,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1617 91),(R u113 Z2554 113),Z3880⟩,⟨⟨(R Z749 u16 16),Z6340,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u45 Z1892 45),(R u120 (R Z2889 u88 88) 120),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1072 87),Z6857,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u43 Z2224 43),Z3325⟩,⟨⟨Z286,Z5398,Z286,Z286⟩,Z1413,(R u45 (R u43 Z2393 43) 45),Z3684⟩,⟨⟨(R u43 Z519 43),Z6096,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u113 (R u65 Z1720 65) 113),(R Z2651 u56 56),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z823,Z6444,Z823,Z823⟩,Z1992,(R u90 Z2991 90),Z4882⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5150 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1189 87),(R (R Z7341 u16 16) u88 88),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u60 (R u43 Z2245 43) 60),Z3462⟩,⟨⟨(R u87 Z334 87),Z5745,(R u87 Z334 87),(R u87 Z334 87)⟩,Z1477,Z2480,Z3762⟩,⟨⟨(R Z586 u16 16),(R Z6188 u88 88),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1784,Z2751,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z6540,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z2054,(R (R u60 Z3078 60) u64 64),Z4943⟩⟩,⟨⟨⟨Z179,(R (R Z5177 u14 14) u78 78),Z179,Z179⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z7391 u16 16) u64 64),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R u45 Z2307 45),Z3521⟩,⟨⟨(R Z375 u16 16),Z5788,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1572,(R u113 Z2516 113),Z3848⟩,⟨⟨Z616,(R Z6280 u16 16),Z616,Z616⟩,Z1859,(R u120 Z2819 120),Z4533⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z6636,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,(R u120 Z2087 120),(R Z3179 u64 64),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5073 u14 14) u22 22) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,(R Z6775 u16 16),Z1024,Z1024⟩,Z2201,(R u120 Z3299 120)⟩,⟨⟨(R u65 Z232 65),Z5368,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 (R u90 Z1352 90) 94),(R u45 Z2331 45),Z3615⟩,⟨⟨Z463,Z6044,Z463,Z463⟩,(R (R Z1647 u30 30) u64 64),(R u49 Z2576 49),Z3884⟩,⟨⟨Z774,Z6360,Z774,Z774⟩,(R u109 Z1931 109),(R u49 Z2902 49),(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z6871,Z1127,Z1127⟩,(R u107 Z2229 107),Z3357⟩,⟨⟨(R Z297 u78 78),(R Z5462 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u60 Z1433 60),(R u109 (R u107 Z2419 107) 109),Z3712⟩,⟨⟨(R u107 Z545 107),Z6116,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1746,(R u120 Z2667 120),(R (R (R Z4131 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z827 u78 78),(R Z6466 u88 88),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2006,(R u60 (R u43 Z3005 43) 60),(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨Z149,(R (R Z5156 u14 14) u78 78),Z149,Z149⟩,⟨(R u87 Z1193 87),(R Z7355 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2249 43),Z3467⟩,⟨⟨(R u87 Z343 87),Z5755,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u94 Z1500 94),Z2484,Z3769⟩,⟨⟨(R Z591 u16 16),Z6220,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1807,(R u120 Z2763 120),(R (R Z4185 u14 14) u78 78)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6556,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2062,(R u45 Z3115 45),(R Z4957 u22 22)⟩⟩,⟨⟨⟨Z185,(R (R Z5185 u14 14) u78 78),Z185,Z185⟩,⟨(R u91 (R u90 Z1281 90) 91),(R Z7650 u88 88),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,(R u45 Z2312 45),Z3546⟩,⟨⟨Z381,Z5868,Z381,Z381⟩,Z1588,(R u49 Z2524 49),Z3860⟩,⟨⟨(R u45 Z634 45),(R (R Z6290 u16 16) u64 64),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1866,(R u120 (R u87 Z2823 87) 120),Z4568⟩,⟨⟨Z991,Z6656,Z991,Z991⟩,(R u120 Z2091 120),(R u94 Z3199 94),Z5040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18530 ok18530)
