import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s41356 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326245) (lf 846773498109460518) (lf 90119)) (node (lf 101716705222793) (lf 927825091356770328) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101460469257547055112) (lf 864791188308672558) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807751488355205487820840) (lf 950357389318963242) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261111941) (lf 3211625) (lf 1062953977476120638) (lf 110512261111941)) (node (lf 34637770711055) (lf 8855364980474223640600) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920488879339945998) (lf 7822284278442500816950) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826572574799) (lf 792724803009429512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704458261) (lf 102265520603166) (lf 1071984268622545000) (lf 5704458261)) (node (lf 136901614297257) (lf 1116994970222805022) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023641) (lf 9150485886046581620800) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 882806691430170636) (lf 8523817079) (lf 8523817079))) (node (node (lf 103364428988556) (lf 1080966176089964602) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216672799) (lf 7600923341861002149928) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556818520) (lf 9150666041026793046100) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114816759) (lf 9002812830075578630164) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 801737502104109098) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 9371720692151699734552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013001) (lf 900825483422728238) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835670185) (lf 116011228856382) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624270987) (lf 3252619) (lf 1098979476094484530) (lf 13624270987)) (node (lf 3959873587) (lf 837761893560287262) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 8265069186607118663734) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788341966) (lf 936846588155150344) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2080563207) (lf 136350381572126) (lf 2080563207) (lf 2080563207)) (node (lf 94905178124558541550665754) (lf 927853678659469342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 9371900858127027437632) (lf 5973385241) (lf 5973385241)) (node (lf 1693419988264583272) (lf 7010501416418004992014) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1400995) (lf 1116998271643877440) (lf 1400995) (lf 1400995)) (node (lf 21475369020) (lf 819749693805674540) (lf 21475369020) (lf 21475369020)) (node (lf 1892515) (lf 1071972718918615048) (lf 1892515) (lf 1892515)) (node (lf 17114734817) (lf 792724804888477732) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 7010609518202224869418) (lf 11074117765)) (node (lf 59926403964941) (lf 8855256894083166552088) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 954875276826345518) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 130856850489454) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3506559) (lf 114362364133444) (lf 918828891447050372)) (node (lf 7852154901) (lf 954857684640038942) (lf 7852154901) (lf 7852154901)) (node (lf 696403) (lf 7822284280641524072506) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 1098992667415445512) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715094462613) (lf 109964249595950) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224218816401005428890) (lf 1117015860944044062) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 9150539933640156676168) (lf 761931) (lf 761931)) (node (lf 136904835801273) (lf 7010609502809062080526) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811120685952352403462) (lf 954876383787122766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 116012436537358) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 114361021792292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 103366442483772) (lf 13355835527)) (node (lf 103915728511117) (lf 8265006119719660945432) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1144037459110920238) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 1099000917376532542) (lf 15906726061) (lf 15906726061))) (node (node (lf 149534520999944) (lf 1080953530968047640) (lf 1044949475376562236) (lf 149534520999944)) (node (lf 101717107859607) (lf 837769590141796382) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070630109332) (lf 9150512904345811009594) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846315699) (lf 6936741460621285212172) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595979) (lf 927841584031490102) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 864783491727212584) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021966727823514) (lf 9371954907919625748556) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2056437) (lf 936838892378947604) (lf 2056437) (lf 2056437))) (node (node (lf 1333122667058085896) (lf 1117015863829921888) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8412670170696942895236) (lf 8265060173910305767468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 950357388916310052) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 7010609514903689986084) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1062946280223637542) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1116976278524903448) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 1008906378532012078) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 950367284923760682) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812293645844612) (lf 3195245) (lf 1062957276011003972) (lf 900812293645844612)) (node (lf 11142112669538808283150) (lf 8855392002071987912728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912858300559) (lf 9371810780636921724982) (lf 114912858300559) (lf 114912858300559)) (node (lf 110620845065368920025317422) (lf 792727002032717832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408787) (lf 109962102112286) (lf 14295408787) (lf 14295408787)) (node (lf 864792845495894168) (lf 927847081589604382) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728663) (lf 8265060184905422045248) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 936852085981806604) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777367054) (lf 1144016570873266234) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565935583414) (lf 9150449844055423057960) (lf 105565935583414) (lf 105565935583414)) (node (lf 843877) (lf 9372026976508780085344) (lf 843877) (lf 843877)) (node (lf 17114783935) (lf 1062950677062189076) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 882802295396925482) (lf 2483101701)) (node (lf 129204227498123) (lf 900803493190025240) (lf 129204227498123) (lf 129204227498123)) (node (lf 7969930299079227113608) (lf 1008911876090232878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150634525732254580904) (lf 127557510234216) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3449251) (lf 9002857882564526833714) (lf 1155085)) (node (lf 133603213631667) (lf 927833887449874462) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 8855392018564662329398) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662171752) (lf 1062950676256882696) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12282175639) (lf 774711505823563816) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 1117004865827602462) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 9150666030031676768320) (lf 8120901705) (lf 8120901705)) (node (lf 16712130805) (lf 828755799454334990) (lf 16712130805) (lf 16712130805))) (node (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575601) (lf 954857684640055340) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 122607358803980) (lf 1990851) (lf 1990851)) (node (lf 1974497) (lf 792727003911766052) (lf 1974497) (lf 1974497)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 936853187506716714) (lf 13221798021)) (node (lf 59927477723149) (lf 7379535382582227583000) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 1144026463994478638) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 116012436914236) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080497671) (lf 107212584632344) (lf 134154378739828) (lf 2080497671)) (node (lf 7852040213) (lf 1144008871808172062) (lf 7852040213) (lf 7852040213)) (node (lf 1728659) (lf 9371810782835944980538) (lf 1728659) (lf 1728659)) (node (lf 16175177905) (lf 792723703766220812) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268876937) (lf 123156241842222) (lf 10268876937) (lf 10268876937)) (node (lf 4094124077) (lf 1144050653250650142) (lf 4094124077) (lf 4094124077)) (node (lf 614427) (lf 9371954905720602493000) (lf 614427) (lf 614427)) (node (lf 8523833451) (lf 8781505941087655018510) (lf 8523833451) (lf 8523833451))) (node (node (lf 127005875298439) (lf 1117005970372755534) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 9371783753541599313964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1071979316391034894) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 828760198977306660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3318163) (lf 129754721550444) (lf 1122313)) (node (lf 6936768500368374268044) (lf 7600959361861928157208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 7084387493895012302902) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 130856850686062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 1144003925751349272) (lf 8781695117560772362300) (lf 1204243)) (node (lf 135802505322675) (lf 927841584031383582) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 9371900854828492554298) (lf 974937) (lf 974937)) (node (lf 8121131109) (lf 801737500090843148) (lf 8121131109) (lf 8121131109))) (node (node (lf 1532059) (lf 1008913531129298998) (lf 1532059) (lf 1532059)) (node (lf 69823350956087) (lf 1008898681950552104) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 8855392031758801862734) (lf 794719) (lf 794719)) (node (lf 16846266557) (lf 801737500627714068) (lf 16846266557) (lf 16846266557))) (node (node (lf 128104447402149) (lf 1117024662070427760) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 8265069181109560524844) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1004407181514620964) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 9002857874867945439268) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 7010609516003201613862) (lf 1204359)) (node (lf 8560118009301034123400) (lf 6715371531134182948888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 864793387331960878) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1062965521945559082) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3211631) (lf 134154378674292) (lf 2885787659)) (node (lf 132503030833321) (lf 9150593950447406153752) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405532717255) (lf 8855337975369133785142) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 801737499822407688) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 116559171977246) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120665752) (lf 1116998268757737502) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2023623) (lf 7822347334334842257472) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 8560145011103226118156) (lf 17114783987) (lf 17114783987))) (node (node (lf 1843393) (lf 954868685058244672) (lf 1843393) (lf 1843393)) (node (lf 139650863194294) (lf 8265060171711282511912) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892581) (lf 1004393985495842824) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 936852086518677524) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1098975077511102506) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 1008889885857529880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 918844280247222318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 130856850423918) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 1062963873214988338) (lf 9887797121270128132100)) (node (lf 1089971177395601554) (lf 1116985074618007582) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 9150593966940080570422) (lf 132506252353741) (lf 132506252353741)) (node (lf 202317723697256) (lf 936852085713371144) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1253401) (lf 864785697394393132) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1080977167783411742) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 7822338331533634011208) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 846773496498847758) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8412490009117514285188) (lf 1117002669690388552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526449) (lf 1144008871808188460) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 1004392886386851854) (lf 7852597349) (lf 7852597349)) (node (lf 16712081601) (lf 7010528450110397169700) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 1062963872678117418) (lf 2617319431)) (node (lf 130304007577771) (lf 8264979098121896673304) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285601153092) (lf 1117005965339246638) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 1071972722408276028) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863667727) (lf 864780748853870616) (lf 936853188714676284) (lf 43433863667727)) (node (lf 11437512784544503480342) (lf 109955994992670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762089264516544363790356) (lf 8855337977568157040698) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 936838891842076684) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007061) (lf 139646432821283) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107373) (lf 7084324435803647606824) (lf 12685107373) (lf 12685107373)) (node (lf 2056415) (lf 9150512914241415659596) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 1071971070053826574) (lf 2056435) (lf 2056435))) (node (node (lf 8486322021408760414342) (lf 1080980471888609364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 950357387842568212) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 9002812838871671652388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4899151881) (lf 3473761) (lf 882808892869345340) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 9371846792941266337816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 7822257256844736544822) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 6936606350433440595976) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 3087294494) (lf 1062963874020294718) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1116992771199516702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778263) (lf 9150666026733141884986) (lf 778263) (lf 778263)) (node (lf 16443662549) (lf 882802293383659532) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269901) (lf 864793393975787578) (lf 1269901) (lf 1269901)) (node (lf 34638576148527) (lf 8264961092519480180776) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 9150593980134220103758) (lf 1843423) (lf 1843423)) (node (lf 16443613373) (lf 114361021661204) (lf 16443613373) (lf 16443613373))) (node (node (lf 101716168335497) (lf 756688302966554648) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 9150539918246993887276) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1062965521542905892) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 936856485638996004) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 8707709970787567370278) (lf 1335435)) (node (lf 25841543503883) (lf 7084324427007554584600) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107668906181) (lf 1008908577555300398) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 14161477808) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3457393) (lf 846777896961278002) (lf 11476770955)) (node (lf 131954281685164) (lf 9372062965723380514840) (lf 131954281685164) (lf 131954281685164)) (node (lf 8191291231262545068174) (lf 8855355989767643299894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 114361021562888) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 123151745310750) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487979) (lf 1008916274136809502) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 9371873836529263165504) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1044949472155336716) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 9150593959243499175976) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 950362884595482632) (lf 1876131) (lf 1876131)) (node (lf 2089153) (lf 9002866873271107174420) (lf 2089153) (lf 2089153)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 882806693443436586) (lf 10000343173)) (node (lf 24741897609229) (lf 7084369463003828371480) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 1080973869248479278) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 116011094704188) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3383707) (lf 1071960077756121148) (lf 11610988677)) (node (lf 4094058517) (lf 837764092583575582) (lf 4094058517) (lf 4094058517)) (node (lf 1080978823360118984) (lf 9372062982216054931510) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074417) (lf 936856483759947784) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261056275853262856) (lf 102265520603182) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 7010609527555859234970) (lf 1080980466318344222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711950553) (lf 8265069196502723313736) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 7010564466812788293646) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88858040197222780681601030) (lf 954875284275494988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 7600878308063751618604) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 122607358820366) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 801737501701455908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 114361156108338) (lf 11208302727)) (node (lf 130303739125901) (lf 7379562404179991855128) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 1117009263874179118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177963) (lf 1044951124778221630) (lf 16175177963) (lf 16175177963))) (node (node (lf 13825597578) (lf 927848735823216664) (lf 9002866895261339729980) (lf 13825597578)) (node (lf 135802102669491) (lf 123151745138718) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 9150503897146556252218) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 6936723446222775697420) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 864791194952532022) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548461) (lf 9150359772062875484200) (lf 1548461) (lf 1548461)) (node (lf 1728667) (lf 9150539935839179931724) (lf 1728667) (lf 1728667)) (node (lf 17114816747) (lf 6567779561946705330196) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727112241189) (lf 1144030862041055299) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377182341) (lf 9371810775139363586092) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 1004393987374891044) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 1044936279626416164) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 1071960077219250236) (lf 110511187370119)) (node (lf 61026049810471) (lf 9150503878454858579992) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027648652) (lf 9371783759039157452854) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8855504637150434525356) (lf 936830095480487944) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677893651) (lf 100059182293022) (lf 1062963874422947908) (lf 1677893651)) (node (lf 106115288719529) (lf 918836583665713182) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038938879508502) (lf 7600959383852160712768) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 1098975075497836556) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220749) (lf 927848738104918074) (lf 1220749) (lf 1220749)) (node (lf 69823216705583) (lf 8264979106917989695528) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348696) (lf 9372062995410194464846) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 828760197903564820) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104984289445) (lf 837753097467183128) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 9371954890327439704108) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 950362886608748582) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 792727004045983782) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 855780697364217894) (lf 77978150488493595035746308)) (node (lf 128105521225897) (lf 954846689523646488) (lf 128105521225897) (lf 128105521225897)) (node (lf 12101532535098123534344) (lf 900819985864507438) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807456308923179341512744) (lf 116010826154026) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 3309929) (lf 1071961176730878014) (lf 110512261243017)) (node (lf 61027123585063) (lf 9150512885654113337368) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920488879339913230) (lf 8265006136212335362102) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826572574767) (lf 828753600028393480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182981044251920580612) (lf 107214866432030) (lf 1099005866386817128) (lf 10182981044251920580612)) (node (lf 136901614297241) (lf 1144016568389681182) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777815) (lf 9371846814931498893376) (lf 1777815) (lf 1777815)) (node (lf 8121147495) (lf 114361558466572) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960965571011592206) (lf 1080971125435793466) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216607263) (lf 7822284270745919422504) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101272273) (lf 9372026969911710318676) (lf 15101272273) (lf 15101272273)) (node (lf 17114816751) (lf 846777894948012052) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1089541) (lf 3391803) (lf 101166882308138) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 819738698689396760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 918839882200645678) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 122608298623038) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3375481) (lf 7010609522600271380530) (lf 11476885643)) (node (lf 3691405331) (lf 864783491727163422) (lf 3691405331) (lf 3691405331)) (node (lf 123709085573325) (lf 9150512902146787754038) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 846777894142705672) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 136352529055774) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550600218) (lf 954875276826345502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 8855446067257749012544) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988264583256) (lf 936838891976294414) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1466531) (lf 1116999922857476160) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 837764092583591980) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 1004380791624548364) (lf 1990891) (lf 1990891)) (node (lf 2040049) (lf 828753601907441700) (lf 2040049) (lf 2040049)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 936852087995072554) (lf 13221601413)) (node (lf 33538124849165) (lf 9150404799263056248856) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1008918473160097838) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 134154580066420) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3539327) (lf 1062957276547874884) (lf 1171471)) (node (lf 4093943829) (lf 1008900880973791262) (lf 4093943829) (lf 4093943829)) (node (lf 1745107) (lf 8265006138411358617658) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 936826797213990924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893321) (lf 112163272884270) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 1144037459110920222) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 9371900862525073948744) (lf 1007709) (lf 1007709)) (node (lf 9187586568371679461560) (lf 936852086116024334) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 100616656707719) (lf 1008919579315667022) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 7084387488397454164012) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 122609506304014) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 1044931881579905060) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 104465954111550) (lf 11208417415)) (node (lf 130304812916909) (lf 8855301930079440338968) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 1117024657037197358) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 116012436979780) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 18253725708) (lf 1080971123154092056) (lf 1062963873886076988) (lf 18253725708)) (node (lf 135802102669479) (lf 864791188308672542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 9371873833230728282170) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 7010528436916257636364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 927848737836482614) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 900812289283047464) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 9150666036628746534988) (lf 6510321749) (lf 6510321749)) (node (lf 2056429) (lf 9002749779680795328532) (lf 2056429) (lf 2056429))) (node (node (lf 97318121824421) (lf 1117015865977405536) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 116010826104868) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 7231970443788607258660) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 846777896155971622) (lf 1335429)) (node (lf 8560118009301034123428) (lf 1143997876691779608) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 1080963973643681838) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 116012436766762) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900812294652502150) (lf 3244397) (lf 127557308907624) (lf 900812294652502150)) (node (lf 11142328850567594852366) (lf 9150539907251877609496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405666967751) (lf 7600959378354602573878) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 828755799051681800) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876933) (lf 109964249595934) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120780456) (lf 954868679756480542) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827015) (lf 8855355995265201438784) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 8707709956493916209164) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572064459407374) (lf 1144021520219095098) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019871287689398) (lf 9371810772940340330536) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 876645) (lf 9372063005305799114848) (lf 876645) (lf 876645)) (node (lf 17114718399) (lf 1098979474081218580) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 114361021841450) (lf 4630585349)) (node (lf 837764100167843978) (lf 918817891967942680) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560226109437932765320) (lf 1080969471201902638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579047833768) (lf 127558315540584) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5167489035) (lf 3473785) (lf 936853188043587634) (lf 5167489035)) (node (lf 133603213598867) (lf 954855485616750622) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353743) (lf 9150539923744552026166) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662171752) (lf 1071957875511640072) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12282159251) (lf 1144006675268616232) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 1144026463994478622) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 9372026958916594040896) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554745) (lf 6936741461720796839950) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581247) (lf 1008900880973807660) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 116010825908236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1974465) (lf 6567806592340562624548) (lf 1974465) (lf 1974465)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 8707718980185845383210) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 7527109335172172431384) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 954876376337989678) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 122609506680892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 878301993096364056) (lf 1062977067757174888) (lf 3154370575)) (node (lf 1499191) (lf 100059182383134) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7600959380553625829434) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 828752500785184780) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393365) (lf 123158389325870) (lf 12416393365) (lf 12416393365)) (node (lf 4362575917) (lf 774711497971826728) (lf 4362575917) (lf 4362575917)) (node (lf 1007643) (lf 9150666034429723279432) (lf 1007643) (lf 1007643)) (node (lf 8523833403) (lf 936856484162600974) (lf 8523833403) (lf 8523833403))) (node (node (lf 819747502366670982) (lf 1144027568137027662) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 7379562415175108132908) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1098994317085540366) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 6936777502612443775012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1677795335) (lf 3375457) (lf 130854233178222) (lf 1677795335)) (node (lf 8707709976289488486564) (lf 7822320290746845429784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 7379535399074901999670) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 134155385569396) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 8781713131959281877052) (lf 3422724115)) (node (lf 100617327796375) (lf 954863182198259742) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 8855446063959214129210) (lf 729111) (lf 729111)) (node (lf 8121131093) (lf 101166882062348) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550627475) (lf 1144014369366392867) (lf 12550627475) (lf 12550627475)) (node (lf 35738356146207) (lf 1116985074618056744) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 9150539936938691559502) (lf 778319) (lf 778319)) (node (lf 2007277) (lf 101166882127892) (lf 2007277) (lf 2007277))) (node (node (lf 101716705222823) (lf 1144046259834699888) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503794375) (lf 9150512896649229615148) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 116012436717604) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 936853187104063524) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 7231970444888118886438) (lf 1335431)) (node (lf 8560118009301034107016) (lf 7084306412609045069848) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013061) (lf 900822184887795758) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388457) (lf 1071972721200316458) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885804043) (lf 3342703) (lf 1062977067220303976) (lf 2885804043)) (node (lf 132504104607913) (lf 9371954879332323426328) (lf 132504104607913) (lf 132504104607913)) (node (lf 113813078204559) (lf 9150485880549023481910) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 101166882029576) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954846693886673028) (lf 116561319460894) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 1144019866924613662) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 8265069192104676802624) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 8707718963693170966540) (lf 16577880247) (lf 16577880247))) (node (node (lf 15101075609) (lf 954870336271843392) (lf 15101075609) (lf 15101075609)) (node (lf 139650796044470) (lf 9150503887250951602216) (lf 139650796044470) (lf 139650796044470)) (node (lf 1925349) (lf 950352988990685192) (lf 1925349) (lf 1925349)) (node (lf 2089209) (lf 8707709960891962720276) (lf 2089209) (lf 2089209)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8707664936990316838954) (lf 4630683653)) (node (lf 1053944578863022218) (lf 1080947480969199640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 927851479636181038) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 116010826219570) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 3219847) (lf 855787295641944124) (lf 11610988683)) (node (lf 1089973376418857106) (lf 1144006672784883742) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353737) (lf 9371954895824997842998) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 8707709954294892953608) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261021641035644936) (lf 878307491996762156) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 138001528610987) (lf 1117005965339246622) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 8265060189303468556360) (lf 16711885013) (lf 16711885013)) (node (lf 16712114409) (lf 855780695753605134) (lf 16712114409) (lf 16712114409))) (node (node (lf 1026913085091496068) (lf 1117002671837872200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953526449) (lf 6863008545114027376684) (lf 12953526449) (lf 12953526449)) (node (lf 7047258181) (lf 950352989393338382) (lf 7047258181) (lf 7047258181)) (node (lf 1144050660901912768) (lf 936842191987621924) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 101167016575026) (lf 2617368583)) (node (lf 103915460059301) (lf 8855274908481676066840) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249052438445024641036) (lf 1144027563506122798) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429734148749317144620) (lf 1098994320172548156) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9597698182) (lf 878307490654584856) (lf 8560145037491505184828) (lf 9597698182)) (node (lf 105015777091763) (lf 112155286683678) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 9150485882748046737466) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16174948529) (lf 8707601870102859120652) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393353) (lf 139648916504622) (lf 12416393353) (lf 12416393353)) (node (lf 1548475) (lf 7822194198753371848744) (lf 1548475) (lf 1548475)) (node (lf 1826971) (lf 9371873843126332932172) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 1098992667818098702) (lf 2056427) (lf 2056427))) (node (node (lf 1035927981061849222) (lf 1117009268907638868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 8265006130714777223212) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 950362885400789012) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 846777896021753892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899282953) (lf 3490145) (lf 114361827196988) (lf 4899282953)) (node (lf 8707709976289488437388) (lf 7822338305145354944536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 8264979114614571089974) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676909) (lf 936825697433911304) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 10939121694) (lf 1071971073275052094) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 1144014369366392862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 9372026955618059157562) (lf 974919) (lf 974919)) (node (lf 16712114405) (lf 114361021595660) (lf 16712114405) (lf 16712114405))) (node (node (lf 1548443) (lf 878307492936286266) (lf 1548443) (lf 1548443)) (node (lf 34638576148511) (lf 9150404808059149271080) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 9371954909019137376334) (lf 1827023) (lf 1827023)) (node (lf 137455329968316) (lf 1044931880506163220) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 128105521160359) (lf 774702701744472088) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503777927) (lf 9371900847131911159852) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642343) (lf 1098994318561935396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 1044949473765949476) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 8781496947082539794470) (lf 1597579)) (node (lf 58827026571307) (lf 7822194189957278826520) (lf 58827026571307) (lf 58827026571307)) (node (lf 119310502109321) (lf 1080966172666970158) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 14966784176) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3482023) (lf 114361558777906) (lf 13624254603)) (node (lf 131954281685160) (lf 774711497837576222) (lf 131954281685160) (lf 131954281685160)) (node (lf 8781650092566125297806) (lf 9150503894947532996662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 1044931879700856840) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1677910023) (lf 123158389325854) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232299) (lf 1080973869248479262) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288981) (lf 8265096213702441074752) (lf 6510288981) (lf 6510288981)) (node (lf 9372063017957968363702) (lf 1062963870664851468) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 175926223028284) (lf 9371954888128416448552) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 116012436488200) (lf 1925351) (lf 1925351)) (node (lf 17114800369) (lf 936856484565254164) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 114361558712362) (lf 11074084997)) (node (lf 59926403964965) (lf 7379517368183718068248) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1117002666804314158) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 116011228921918) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758472325) (lf 3408255) (lf 1098981675520393276) (lf 13758472325)) (node (lf 7852236851) (lf 864785690750451742) (lf 7852236851) (lf 7852236851)) (node (lf 1080987069898670284) (lf 7379562422871689527354) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194321) (lf 1044949471886901256) (lf 16175194321) (lf 16175194321))) (node (node (lf 1261056275853246472) (lf 107214866432046) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9224227824150620029098) (lf 1117009263874179102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 9150512912042392404040) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 936846588557803534) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88859811120685952419553314) (lf 1008918479804039244) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 950363984509779982) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 101166882258980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 1044932981896839218) (lf 13355786375)) (node (lf 103915728511141) (lf 7527136356769936703512) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601103884) (lf 1144030862041055278) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057873101) (lf 1044957721847988286) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13825597574) (lf 954870333587488792) (lf 936856487249608764) (lf 13825597574)) (node (lf 105015777091751) (lf 131948911902750) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 9371864826031473524794) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 936839991353720844) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822186296669536392) (lf 878307492667850806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 9371720700947792756776) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 9371900864724097204300) (lf 2056395) (lf 2056395)) (node (lf 17114816699) (lf 828752501322055700) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112241161) (lf 1144030866671910996) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 7822320301741961707564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 950352990869733412) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 1062950678135930916) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 1098981674983522364) (lf 110512261111943)) (node (lf 34637770743823) (lf 9371864807339775852568) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 7379562420672666271798) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 792723703497785352) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 100066497314846) (lf 1071971073677705284) (lf 46730922074131)) (node (lf 106115288719513) (lf 954865381221548062) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777875) (lf 7822320312737077985344) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 828760197366693900) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1548437) (lf 954870335869190202) (lf 1548437) (lf 1548437)) (node (lf 69823216705567) (lf 9371783751342576058408) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 8855446078252865290324) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 6936777493816350752788) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101716168319113) (lf 864774695634059288) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 1044957720237375526) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 828755801064947750) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1106053) (lf 3211559) (lf 114361021808678) (lf 1106053)) (node (lf 128104984289417) (lf 1008889885857398808) (lf 128104984289417) (lf 128104984289417)) (node (lf 12101532535098123517960) (lf 918834384642424878) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751456828358694338600) (lf 950362886877184042) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 756688309476966532) (lf 3342697) (lf 114362364067908) (lf 756688309476966532)) (node (lf 61026049777679) (lf 9371873814539030609944) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 8855301946572114755638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 6936723444023752441864) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268876947) (lf 105564055535646) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184537) (lf 900825483422728222) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728711) (lf 7600977398250670227520) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 1044936278015803404) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613777399830) (lf 1116994973108994106) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405495) (lf 8265006128515753967656) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843417) (lf 9372062998708729348180) (lf 1843417) (lf 1843417)) (node (lf 17114816703) (lf 855785094202769428) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 872488965) (lf 3350935) (lf 846773498377895978) (lf 872488965)) (node (lf 102815948431499) (lf 837753097467314200) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906121) (lf 927847081589604398) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063144) (lf 13960085587) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3408249) (lf 936852088531943474) (lf 13624500363)) (node (lf 7717969971) (lf 900812289282998302) (lf 7717969971) (lf 7717969971)) (node (lf 132505178595533) (lf 9371873831031705026614) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 114361558433800) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 139648916504606) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559987) (lf 1008918473160097822) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120967257) (lf 9150593972437638709312) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264484952) (lf 6936723447322287325198) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1351717) (lf 1144019869408149568) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 864785690750468140) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 950352989259120652) (lf 1925315) (lf 1925315)) (node (lf 2040033) (lf 6936723459416915230756) (lf 2040033) (lf 2040033)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 8707709972986590625834) (lf 11074183301)) (node (lf 59927477723173) (lf 9371765728147973521432) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772246155) (lf 1080976068271767598) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 134155385372788) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080497675) (lf 89620398456856) (lf 127557308973160) (lf 2080497675)) (node (lf 7852236837) (lf 1080958476085461022) (lf 7852236837) (lf 7852236837)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 792714907673067532) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393367) (lf 113262784528430) (lf 12416393367) (lf 12416393367)) (node (lf 4362575931) (lf 1117024657037197342) (lf 4362575931) (lf 4362575931)) (node (lf 761883) (lf 8855446071655795523656) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 8707709957593427836942) (lf 2056315) (lf 2056315))) (node (node (lf 127005875314855) (lf 1080977173353726030) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 8264979109117012951084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1062972117136277518) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 1062946280089419812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13960151216) (lf 13356032135)) (node (lf 130304007577741) (lf 9150449835259330035736) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1144046255204073518) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 127557510496360) (lf 16175177957) (lf 16175177957))) (node (node (lf 18253725704) (lf 1116982327987077144) (lf 1071971073140834364) (lf 18253725704)) (node (lf 105015642841255) (lf 900819985864507422) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 8265096210403906191418) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 936842190377009164) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 954870335600754742) (lf 1269907) (lf 1269907)) (node (lf 35738356211759) (lf 918826688060964904) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 9372026965513663807564) (lf 6510321741) (lf 6510321741)) (node (lf 2056381) (lf 792727002838024212) (lf 2056381) (lf 2056381))) (node (node (lf 101716168335525) (lf 1144037461594194016) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 122607895871524) (lf 16577847527) (lf 16577847527)) (node (lf 3424537) (lf 936852087592419364) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1044936279760633894) (lf 1597573)) (node (lf 8560081976655523119240) (lf 6346436649659320827928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 1116992771199516718) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 122609506533418) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900812294652502148) (lf 3309933) (lf 129756332163180) (lf 900812294652502148)) (node (lf 11142328850567594819598) (lf 9371900836136794882072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858267791) (lf 7822320307239519846454) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 6936741458422261956616) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295441557) (lf 112163272884254) (lf 14295441557) (lf 14295441557)) (node (lf 1116998273120780440) (lf 1008911876090232862) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2023647) (lf 9150503900445091135552) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 8781496932788888633356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1581209) (lf 918841539252813888) (lf 1581209) (lf 1581209)) (node (lf 1144019871287689398) (lf 8265042157312772997160) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 876647) (lf 9372063014101892137072) (lf 876647) (lf 876647)) (node (lf 140204578889919) (lf 7010609506107596963860) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 1044931881982558250) (lf 2483134469)) (node (lf 1053944578930204834) (lf 927825091356901400) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262138234951729288) (lf 1116998268757737518) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052578913616040) (lf 129756533489772) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5167489029) (lf 3506553) (lf 8707718984583891894322) (lf 5167489029)) (node (lf 837769598262853778) (lf 1008898681950502942) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556937) (lf 9371900852629469298742) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317723713644) (lf 7010609499510527197192) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 12282159239) (lf 107213926809644) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 954876376337989662) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 9372062987713613070400) (lf 8120901657) (lf 8120901657)) (node (lf 16712130793) (lf 936842190511226894) (lf 16712130793) (lf 16712130793))) (node (node (lf 774711505958748292) (lf 1008916280780783688) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115557171377) (lf 1080958476085477420) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 116012436520972) (lf 1876069) (lf 1876069)) (node (lf 1843393) (lf 828755800930730020) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1105927) (lf 3539277) (lf 936856486041649194) (lf 1105927)) (node (lf 103915728511147) (lf 7600896311467144855576) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458639373) (lf 1008919572671741998) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1062965523153518652) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 837759151089598488) (lf 1099008063799459948) (lf 5301854223)) (node (lf 34638307680295) (lf 102258474074142) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 7822320309438543102010) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 6936714439023520940044) (lf 16175145169) (lf 16175145169))) (node (node (lf 14563877013) (lf 136350381572142) (lf 14563877013) (lf 14563877013)) (node (lf 12953559227) (lf 6715389554328785485864) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608356753915930) (lf 9372026963314640552008) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8255266875) (lf 1044949472289554446) (lf 8255266875) (lf 8255266875))) (node (node (lf 1035927981128999074) (lf 1008922875703066708) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 7527136367765052981292) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 950349691261059092) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 7010564478907416199204) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1677795333) (lf 3408225) (lf 134152768061556) (lf 1677795333)) (node (lf 8707655931444491223180) (lf 8855337958876459368472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7527109351664846848054) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 792710509358055432) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 92369915805726) (lf 936856487383826494) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1008906378532012062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974931) (lf 9150593969139103825978) (lf 974931) (lf 974931)) (node (lf 16712114419) (lf 846773496364630028) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550627467) (lf 1144014369366499382) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956079) (lf 1144006672784932904) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 9371900865823608832078) (lf 1040479) (lf 1040479)) (node (lf 2007229) (lf 846773496901500948) (lf 2007229) (lf 2007229))) (node (node (lf 97318121824393) (lf 1144050655733727352) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 9371873825534146887724) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 122609506484260) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 8707718976887310499876) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 936852087726637094) (lf 1597575)) (node (lf 1400875) (lf 8264898033328603856920) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 918836583665713198) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1071979318270083114) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 3375473) (lf 1099005864239333480) (lf 9597722763)) (node (lf 105564995944616) (lf 9150666008041444212760) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405532717199) (lf 9371846809433940754486) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 846773496096194568) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 123151745048606) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 927851479636181022) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 8855365002464456196160) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 8781505939988143390732) (lf 17114783975) (lf 17114783975))) (node (node (lf 15033958552) (lf 1008911876090232867) (lf 15033958552) (lf 15033958552)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 116010289004552) (lf 1990885) (lf 1990885)) (node (lf 2089201) (lf 9002857866071852417044) (lf 2089201) (lf 2089201)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8781451913285289263146) (lf 4630814725)) (node (lf 1417261) (lf 1116976278525034520) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 954873077803057198) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 122607895986226) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758472331) (lf 3416479) (lf 114361827262524) (lf 13758472331)) (node (lf 8929061901273685835922) (lf 94561087356958) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906966728) (lf 9150666024534118629430) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107217) (lf 8781496930589865377800) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573011789929414664) (lf 1008900885470511148) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 1144027563506122782) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 9150503904843137646664) (lf 14564368537) (lf 14564368537)) (node (lf 16712114393) (lf 114361021612046) (lf 16712114393) (lf 16712114393))) (node (node (lf 1026915284114751620) (lf 1144024267454660680) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581241) (lf 7084369473998944649260) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 1004396184921784334) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 8707628904894762926116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 846774598292176946) (lf 9597689991)) (node (lf 95119232770189) (lf 9150422813661565763608) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 1008922871206674478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016382146554406048989228) (lf 114361960652862) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113259295359110) (lf 900827138058944536) (lf 8707718990081450033212) (lf 113259295359110)) (node (lf 101717107957927) (lf 113254932529182) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 9371846811632964010042) (lf 134704738771141) (lf 134704738771141)) (node (lf 8892402629997261095088) (lf 792724803277864972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877001) (lf 139646432993326) (lf 14563877001) (lf 14563877001)) (node (lf 12953559213) (lf 8264916056523206393896) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 8265096220299510841420) (lf 1728715) (lf 1728715)) (node (lf 2056379) (lf 8781695092272004923406) (lf 2056379) (lf 2056379))) (node (node (lf 1384489) (lf 1144030862041055267) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 8855301941074556616748) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1004407180440879124) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 855785095276511268) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 1044938479454978108) (lf 79791760605869319544422404)) (node (lf 34637770743847) (lf 8265060162915189489688) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062963875027697804) (lf 8855274924974350483510) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307497500845) (lf 936826796945555464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 4496670750) (lf 1098992671039324222) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 864793387331960862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 9372062984415078187066) (lf 581655) (lf 581655)) (node (lf 16712114389) (lf 1044931879969292300) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684845205) (lf 900827140340645946) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 9371765736944066543656) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 9150666037728258162766) (lf 2089183) (lf 2089183)) (node (lf 2089087) (lf 1062946279015677972) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222821) (lf 83565970964504) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 8855446056262632734764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 950352991003951142) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 1062963872275464228) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 936856485773213734) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8264916047727113371672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595131529) (lf 1116994970222805038) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 116011094638652) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3506545) (lf 1062950679075455026) (lf 10403045515)) (node (lf 1080969475564863656) (lf 92362064068638) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125265038) (lf 9371864823832450269238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 1062946278210371592) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691192343) (lf 131952334995486) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 1117002666804314142) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 8855392024062220468288) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 1071971069919608844) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 1080969474624847936) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 9372026945722454507560) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 122609506254856) (lf 1990887) (lf 1990887)) (node (lf 17114800353) (lf 1062963871201722388) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 1044936280029069354) (lf 13221568645)) (node (lf 33538124898317) (lf 7527091320773662916632) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 1144024264971190318) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 122608298688574) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3441023) (lf 114361961480254) (lf 112711552835717)) (node (lf 3422855189) (lf 900814488306286622) (lf 3422855189) (lf 3422855189)) (node (lf 1080987069898670280) (lf 7527136375461634375738) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194289) (lf 1062963870396416008) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893333) (lf 105564055535662) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 1144030862041055262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 9371873840927309676616) (lf 14564270233) (lf 14564270233)) (node (lf 16712016089) (lf 855785093800116238) (lf 16712016089) (lf 16712016089))) (node (node (lf 88859811084653856798556166) (lf 1080976073842098252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 8855256905078282829868) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1004407180038225934) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 846773497975242788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 1062947380406353970) (lf 10134610055)) (node (lf 97318390243469) (lf 7600923333064909127704) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1080987063388209198) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 1062972120357503038) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113259295359110) (lf 1008895936929988632) (lf 8707746011679214305340) (lf 113259295359110)) (node (lf 105015777091735) (lf 136347495284766) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098997070630109380) (lf 7822347331036307374138) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443662515) (lf 792727002301153292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 918841538581725238) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 819747494782418984) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 8855446073854818779212) (lf 1663131) (lf 1663131)) (node (lf 16846315707) (lf 6936714443421567451156) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727112224777) (lf 1080987066810892384) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 8265042159511796252716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 116010289233956) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 1071957877390688292) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325701) (lf 3342691) (lf 114361961414718) (lf 92919001325701)) (node (lf 61027123585067) (lf 7822347312344609701912) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322920488879339946054) (lf 7527136373262611120182) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826572574827) (lf 828752500516749320) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5704425491) (lf 100060054863902) (lf 1098992671441977412) (lf 5704425491)) (node (lf 136902151184567) (lf 1008908577555300382) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827033) (lf 8265042170506912530496) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 846777894411141132) (lf 2023543) (lf 2023543))) (node (node (lf 1548429) (lf 1008908582051905594) (lf 1548429) (lf 1548429)) (node (lf 34638307647519) (lf 7379562412976084877352) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401457348696) (lf 9150593983432754987092) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884494345342271550) (lf 7010564470111323176980) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128105521160357) (lf 900803493189894168) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 9372062976718496792620) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 116010289283114) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 6936741474914936373286) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1138821) (lf 3227943) (lf 1044931881714122790) (lf 1138821)) (node (lf 128105521160329) (lf 1080947480969068568) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 954863182198259758) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 1004407181917274154) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900803497552822404) (lf 3178861) (lf 1044942877501489220) (lf 900803497552822404)) (node (lf 61027123585039) (lf 8265096191712208519192) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967755) (lf 9150449851752004452406) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 936839991085285384) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108257235091) (lf 107215269134366) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614182553) (lf 918839882200645662) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023635) (lf 7822338327135587500096) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 1062950676525318156) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777399822) (lf 1116999922454822970) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866551) (lf 8855301938875533361192) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843409) (lf 9150666047623862812768) (lf 1843409) (lf 1843409)) (node (lf 17114783983) (lf 114361558532116) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 855780697632653354) (lf 1409359877)) (node (lf 129205167038635) (lf 864774695634190360) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769540) (lf 954868679756480558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 14161674416) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 8707709977384637136946) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 918826688060915742) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 8265096208204882935862) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 1044936277747367944) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 139651063988254) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 1080976068271767582) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288921) (lf 9371954901322555981888) (lf 6510288921) (lf 6510288921)) (node (lf 1693419988130267224) (lf 936839991487938574) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 918828887084220460) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 116010289037324) (lf 1925283) (lf 1925283)) (node (lf 2040001) (lf 936839992964333604) (lf 2040001) (lf 2040001)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 8781496949281563050026) (lf 13221666949)) (node (lf 59926403915789) (lf 7084387477402337886232) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634004080183119200394) (lf 1117004865827602478) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 1004407183125233724) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 107212584501272) (lf 129756332228716) (lf 5301723147)) (node (lf 7852236821) (lf 1116987273641295902) (lf 7852236821) (lf 7852236821)) (node (lf 1990867) (lf 9150449853951027707962) (lf 1990867) (lf 1990867)) (node (lf 16175177937) (lf 6272631652368769122316) (lf 16175177937) (lf 16175177937))) (node (node (lf 101715094462601) (lf 116561319460910) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026797) (lf 1144046255204073502) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007691) (lf 9150593976835685220424) (lf 1007691) (lf 1007691)) (node (lf 8523833459) (lf 936853185627668494) (lf 8523833459) (lf 8523833459))) (node (node (lf 127004935774343) (lf 1117005965339246627) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115941660810297348) (lf 9150422824656682041388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1071972719321268238) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 1098975077108449316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 127555698294888) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 9371810764144247308312) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1144050653250650158) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 129756533751916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 18253709320) (lf 1116999920173121560) (lf 8707908141265799938108) (lf 18253709320)) (node (lf 105015642841239) (lf 918834384642424862) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 9150539925943575281722) (lf 729159) (lf 729159)) (node (lf 8121131123) (lf 8707628891700623392780) (lf 8121131123) (lf 8121131123))) (node (node (lf 1269899) (lf 1008906383028650038) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 954855485616799784) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 9372062994310682837068) (lf 6241820749) (lf 6241820749)) (node (lf 16846332141) (lf 936842190913880084) (lf 16846332141) (lf 16846332141))) (node (node (lf 92919941079177) (lf 1144037463741677664) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 7822347323339725979692) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 950362886474530852) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 8707709969688055742500) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1062950678270148646) (lf 1138823)) (node (lf 8560118005452542083208) (lf 756688303369289752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 1144014369366392878) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 1044951123436044330) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1138699) (lf 3342701) (lf 130855843790958) (lf 1138699)) (node (lf 106114751766697) (lf 8855446045267516456984) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 8265042165009354391606) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 936842190108573704) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235077) (lf 113262784528414) (lf 117108257235077) (lf 117108257235077)) (node (lf 9150449853405433495704) (lf 1080969471201902622) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1826967) (lf 9371864829330008408128) (lf 1826967) (lf 1826967)) (node (lf 16712130743) (lf 936853185493450764) (lf 16712130743) (lf 16712130743))) (node (node (lf 1843353) (lf 927848738507571264) (lf 1843353) (lf 1843353)) (node (lf 139650863194298) (lf 8855337967672552390696) (lf 139650863194298) (lf 139650863194298)) (node (lf 106994141370981130044981282) (lf 1004392885984198664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578824383) (lf 7231970434992514236436) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 1062946280492073002) (lf 4630618117)) (node (lf 1053936882281627786) (lf 954846689523777560) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 1144019866924613678) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 129757338796140) (lf 1925227) (lf 1925227))) (node (node (lf 5167751181) (lf 3539321) (lf 9002866889763781591090) (lf 5167751181)) (node (lf 1089973376620322978) (lf 1080956277062172702) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178579145) (lf 8855446061760190873654) (lf 132505178579145) (lf 132505178579145)) (node (lf 202317723713640) (lf 7231970428395444469768) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 819738705199775878) (lf 878301994438541356) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 138001528610995) (lf 1008919572671741982) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 7600977402648716738632) (lf 15101272277) (lf 15101272277)) (node (lf 16712130745) (lf 101166882078734) (lf 16712130745) (lf 16712130745))) (node (node (lf 1026915284316102818) (lf 1080973874818842696) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1581245) (lf 1116987273641312300) (lf 1581245) (lf 1581245)) (node (lf 7315726437) (lf 1071972719187050508) (lf 7315726437) (lf 7315726437)) (node (lf 16712081633) (lf 6936741473815424745508) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1044949474168602666) (lf 1006706695)) (node (lf 97318390292621) (lf 7822257240352062128152) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 1080977167783411758) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 1062972120223285308) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 878304192119652376) (lf 7231979464182001549372) (lf 5301985295)) (node (lf 11437512784544503578646) (lf 105557411610654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632900) (lf 8265042167208377647162) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145137) (lf 7010501415318493364236) (lf 16175145137) (lf 16175145137))) (node (node (lf 101715094446217) (lf 136352529055790) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107373) (lf 6862963506918730334248) (lf 12685107373) (lf 12685107373)) (node (lf 1827019) (lf 9372062992111659581512) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 1062963870799069198) (lf 2089211) (lf 2089211))) (node (node (lf 1035920284480454790) (lf 1008922877850550356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713432342661) (lf 7600923344060025405484) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 950352989795991572) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 936846590034198564) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751668233) (lf 3440993) (lf 855787295105073212) (lf 2751668233)) (node (lf 8707709976289488486540) (lf 9150485864056349065240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 7600896327959819272246) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 828739306377019400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 107213926793246) (lf 1044949475510779966) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1080963973643681822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 9371954898024021098554) (lf 679959) (lf 679959)) (node (lf 136905641320661) (lf 855780695619387404) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269909) (lf 1144021519950659638) (lf 1269909) (lf 1269909)) (node (lf 69823350956063) (lf 7084369471799921393704) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 8855446074954330406990) (lf 778271) (lf 778271)) (node (lf 1941693) (lf 855780696156258324) (lf 1941693) (lf 1941693))) (node (node (lf 128104984289447) (lf 1144050657881211000) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 8265096202707324796972) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 1044957720103157796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 9002866882067200196644) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 8560136018197622521894) (lf 1204363)) (node (lf 32438747504683) (lf 774702701878804504) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 954865381221548078) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 1098994318964588586) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 3441009) (lf 1099008063262589036) (lf 10403029131)) (node (lf 1080969475564863656) (lf 9372026936926361485336) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125297862) (lf 8265060179407863906358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 855780695350951944) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1677910035) (lf 123156241842206) (lf 1677910035) (lf 1677910035)) (node (lf 34638710399019) (lf 954873077803057182) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002143725928598) (lf 9150512907644345892928) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 936856484028383244) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 8855446054063609479208) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 122607358771208) (lf 1876163) (lf 1876163)) (node (lf 2089185) (lf 936853186030321684) (lf 2089185) (lf 2089185)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 846777896424407082) (lf 9463472261)) (node (lf 33538124898341) (lf 1143997876691910680) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181279307) (lf 1008916274136809518) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 950362887414054962) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835723) (lf 3359103) (lf 1062952878501363772) (lf 112711552835723)) (node (lf 4094058533) (lf 819749693805658142) (lf 4094058533) (lf 4094058533)) (node (lf 1008921229322191048) (lf 9372026953419035902006) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194345) (lf 936853185225015304) (lf 16175194345) (lf 16175194345))) (node (node (lf 1261056275853262868) (lf 1008913530458210348) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 138001260109995) (lf 1008922871206674462) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 7822347338732888768584) (lf 15101272265) (lf 15101272265)) (node (lf 16712114361) (lf 1071953477867782158) (lf 16712114361) (lf 16712114361))) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 1581233) (lf 7379517379178834346028) (lf 1581233) (lf 1581233)) (node (lf 7852630117) (lf 116010289053710) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 8781415881189735350308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 855781797546934322) (lf 10134560903)) (node (lf 130303739125925) (lf 9371783742546483036184) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 1080980466318344238) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429720636300764741676) (lf 116012436930622) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113259295359110) (lf 918841536568459288) (lf 8781505966376422457404) (lf 113259295359110)) (node (lf 101717107957911) (lf 116553870065694) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 8265060181606887161914) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 828753600296828940) (lf 1990771) (lf 1990771))) (node (node (lf 14564139161) (lf 139651063988270) (lf 14564139161) (lf 14564139161)) (node (lf 1581245) (lf 8855211866882985787432) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 8855392030659290234956) (lf 2056403) (lf 2056403)) (node (lf 17114816755) (lf 792723704303091732) (lf 17114816755) (lf 17114816755))) (node (node (lf 22542605918217) (lf 1144030864524427348) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 9150449846254446313516) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 122609506353172) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 114361558663204) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 1062952877964492860) (lf 92919001325703)) (node (lf 25841409253391) (lf 8855355973274968883224) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 9150422830154240180278) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 792714907404632072) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 13086605342) (lf 1044949475913433156) (lf 1220629)) (node (lf 9076653868811560468630) (lf 900822184887795742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 7527172407557188288576) (lf 974871) (lf 974871)) (node (lf 136905641205973) (lf 1062946278478807052) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12684845197) (lf 918841538850160698) (lf 12684845197) (lf 12684845197)) (node (lf 34638576082975) (lf 7084387486198430908456) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843297) (lf 9372026966613175435342) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 1098975076034707476) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 97318121808009) (lf 819738698689265688) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9150593961442522431532) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 122607359016998) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 1098992669294493732) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1044949473900167206) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 9150359763266782461976) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668971721) (lf 1144016568389681198) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 122608164405308) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 3539313) (lf 1071957878330212402) (lf 11476787339)) (node (lf 1466419) (lf 819747494782369822) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 7822347328837284118582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 828760197098258440) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2080563219) (lf 131954482479134) (lf 2080563219) (lf 2080563219)) (node (lf 94902964506261946789871642) (lf 1144024264971190302) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 9150539929242110165056) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 936830095883141134) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 21475369022) (lf 9372062974519473537064) (lf 21475369022) (lf 21475369022)) (node (lf 1892547) (lf 1044957718224109576) (lf 1892547) (lf 1892547)) (node (lf 17114800321) (lf 1098992668220751892) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 1062950678538584106) (lf 10000375941)) (node (lf 59927477723179) (lf 8264961083723387158552) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 927853678659469358) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 14966980792) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758734477) (lf 3473791) (lf 1098982775032021054) (lf 13758734477)) (node (lf 7852154917) (lf 918828887084204062) (lf 7852154917) (lf 7852154917)) (node (lf 1080987069898653896) (lf 7600923351756606799930) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 1071971069651173384) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84122774184073) (lf 107215269134382) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 1080987063388209182) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711884953) (lf 8265096218100487585864) (lf 16711884953) (lf 16711884953)) (node (lf 16712016057) (lf 114361558482958) (lf 16712016057) (lf 16712016057))) (node (node (lf 88859811120682653817520134) (lf 1117004870861127756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 9150404810258172526636) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 114358739427342) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 855780697230000164) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 1098976177425383474) (lf 11208351879)) (node (lf 130304007577765) (lf 7822284261949826400280) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1117015860944044078) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1071979319612260414) (lf 15906726093) (lf 15906726093))) (node (node (lf 1006739465) (lf 1008913529116033048) (lf 8781532987974186729532) (lf 1006739465)) (node (lf 135802505339063) (lf 139646432821278) (lf 135802505339063) (lf 135802505339063)) (node (lf 972894631594852500) (lf 8265069188806141919290) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577880243) (lf 828755799320117260) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080595987) (lf 927841584031383587) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244527) (lf 837761893560336424) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056347) (lf 9150593979034708475980) (lf 2056347) (lf 2056347)) (node (lf 16846250171) (lf 7010501419716539875348) (lf 16846250171) (lf 16846250171))) (node (node (lf 1333088032240467976) (lf 1080987068958376032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8412634141899923931268) (lf 9371846803936382615596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 122607359000612) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1098979475154960420) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370117) (lf 3178857) (lf 1044939578966605886) (lf 110511187370117)) (node (lf 61026049810447) (lf 8265069170114444247064) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322848423038629232654) (lf 7600923349557583544374) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856929839) (lf 936838891573641224) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46730922074117) (lf 107214597963806) (lf 1062977069367787624) (lf 46730922074117)) (node (lf 101717107875993) (lf 1080966172666970142) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777863) (lf 8855337980866691924032) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 855785093665898508) (lf 8121147507) (lf 8121147507))) (node (node (lf 12684796045) (lf 1008913531397734458) (lf 12684796045) (lf 12684796045)) (node (lf 69823216672815) (lf 7527136365566029725736) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556818524) (lf 9371954912317672259668) (lf 193520556818524) (lf 193520556818524)) (node (lf 115457101795695841518534718) (lf 936846588960456724) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447385737) (lf 918817891967811608) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532535098123534404) (lf 837769590141796398) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108807751488355205487820872) (lf 122607359049770) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 101166882275366) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p41356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c39c8eb1230e189431582b70b3a16842f085df1d42441c37d82d7242f14c428b5215804639fc162920b9d62098c74c41418ff2008c73f802d033e050475d85e324163a8490a910503aa485a8cbc3b9004639fc3fc802d220a075444388350c6a465c22785b70d4a0f1476083f70b86189a90bc5e3033e3a9416a81cca42b008c73f85bb0b7a16fc75e8ec11d721b741dd9120a417050475d85e3110e008c73f82b7057e3a947588ec10e7207cc2e186250d4a485475c920b0cde3af431a85bb0ca548560118e7f0b7e465c8e44141910e1fe40118e7f005a16d488281d51d323a949048263075a3af40a092138d4a0a6a0a0c635033e008c73f8d9b1b3a19548cb84491d72482c75082d506160c2429f920f1d820b2473c910702821cbc2ce8517242301940e8520f85aa067c36e872b0562004407881d1241b17b428b520b804639fc15e82bf1cf23b048afc04722bd48260cf80231cfe3ac48c382b7058a3a8476082d50dba441a903c16d02d60082902c78f0d35480e45c88a2a3c3168c34d47b58f6a000a35bc5dd0d6e47823dcc7b90005480636e8ec0a3ff191c2b051fd9142222a884c3bb08de0f8a3f5c19d2211118e23185608f931f243f551fb8ab611d28fcc6310bae47e20d9c19d036547e632991f78b1e221c45888788367171c0d951f58b9a47ce0ce81b2a3e3018428b51ef87760f8a8f6c0650a2d2e9e23c844f174d465e31a819b0122113c8cb51eb80be073a8f4c09f0d41479e2e881af833a06ba8cbd197044146860ce91a0a32706748c9488f81de46ba3e2c7c5111d47964588802900f067402485d3036516de2db844f0cad008e0118e988f7f1efc403487d8b1e1f1443e51a3a3463a3a8f1c635043d47863c5869aa3bf18ec31e8560a3bb1b843b951db877e15828ebc5ab004207248eb51d99ce63af41dd8eb908f2113c4a151d78b56008438c91d5825a0bd28e9c3f3004146b600b8225056506d60ce85d10dba06d400482b08047008c8d68ea4a3a320148e7c8b3101d473675e8e8f239718fc11751c98ee23af28cdc27523363a3a8e3c19d000e06d28e2c1690679466e14182812335470e0ce81b4a32b06748ca51c1877601242e983dea37f0eec02485d307c146f60ce85c7035d46ee458880c8daf05e47394023833a097c12d825d04963af47588e731d1e008c36b8eb90ba606cc0fa8ea4a3730eec1f18021236f10fc23a51b580220fb4089853d085d46ce8a88180a33f14c427047b7914220e236bc25d1ce600bc12f8ebd089e16e41dc825b1d62092c7478023012218d40cd8235033a1b5c0d985950ba23b0432b888711161edc3df880d1072088c1e4831306321334750919f1cf11b5e12e8e73005e097c75e844f04b6092c7478091046a06740ea81e303f23a1c75d85d90dae1edc8ce46d79d7a39cc2dc83b9012218d40cd8eb11006203443c91910446163c73a831306321b5c75082b32363004400b80d28047024431a819b046a067400480230092011475c8e79077216e422780b10fa21f4c3db87bf101a20e411183c906260c642668ea11d8246be36e82b2a35b07d40ce91ab1d7246b40d780451cf201047398023000e0ee40ce85930b5a17342e88ebd1d82113c26683c910721efc3e9822f1d1e024412080b0a35b07d40d6c19d035946ae0ce80490ba606c28d4c88b234f22843fe51a58c92029411851a386523ac28d0c5d10dba0acc00481b4a33f03bc159519d8fa202c28cdce751d7e027c8ccc645045d465e32a880d1162221a8cac32523270ab415780090b2a06d28c8c19b00a609dc0de518f8faa463645c87ec81b7032c61540d981b2003c06d518b8dba1bea8c4c2d30619461e73f8eb1058639e28c2c1a302ca05a4159518380a217640de51818c4607e42e08270a2ff13f427d917d82ce45ee0528560a2f302842b05177813e18fc11951758c721a8a8b9c7010e4a45c61cf8aa5914e22a4415462d8c5a2a9458e85f91635211644d8844a2df005400285cf07c118b63168ab10bee2aba316c5fb0bfa2d12315c62d0b2218aa8b6c6d3053545ae2b884c30a5e145a8b4c571094610ec24c51438ae6450a20cc4190812145a8b3c6450d3945968ac8698a2c70d048b0c75f0eba16aa218c5d9037d10ae21884ff0855457e1dd84db0b9e0f8a8aec19d0ba606d28adc7890f65454e0659152a2b3190c3208560a2af11042b08641093d455629e815aa2a727d40678a00a2a305940b38020a29f21b48a6c8b510b9452e1d59062a29310d42294857833a067c10747818aea145c3c085608f1b15d428b878d0ac11f1e3e3885689e313dc2788778a28f15cc1f4843b094212628a2c571094e450e1f4849ca2830fa42b884a7093144fe3aa8772a27b10ec23846a18c8a08ca34fc6a10b361a7a89dc13922731fb445c87e0a26f1c5c1c751358ade058c3a5818722671de4898c7f510ea2302897c7190b5544b6115822f225705a4323833b8c921582195c32b014608c219cc33b0abe0ce2894c6350ca5449e2e18622a24b0d141cd51238cbe19c42d551218cc219cc2d5511f85420b3a88ec0830859446e2968722a2330d9c88951178ad2146c2b1857ca22b15942bf511382460612888c56508a5443e2b485270b0144362b2910b8ad215e62938578812f025c04d8560a21301140da510781de0ac2882c197034d) (q (ReplayFast.packedGroup 6 0x39fc0cb8d9b1b3a069c90482c503aa3aec76081518e7205420bfc0b1011e3ac419282d51d0e0b4c75b817705520b2c74c80231cfe065c1e085bf006a05fc747823703761fe445881c19006203490a41bb9d62008c73f8197034e482416281d51d763b0439c86c50b8206ea0bfc1a3016205dc19a83370c7e366c6ce917b045d02c60478eb1064a0b5474382d31d6e05dc15381a3004639fc75e824502f239cc058919b02fe2e9c75c417f808e05fc0a5811282ff3ac401182cd1cfd02c60118e7f034605dc19282d705a60a9c16a8e87011e3af413187f91162200c0bc8e73005a065c1658eb1048a203475b92151d1e1ffc434883b0b760b646cd8d9d044a07041408e750162132c0bf8eb90776011c26b91f1004102c60118e7f032e0c94165808f1d62091413187f91162203416a8e8705a63adc40192151d1e05dc11281a31d320a9c0bc8e730ffa22843e9888b016211242278eb90776011c1f183dd004217148da40b1804639fc01681970162000421881bf03aa076414d86cf1d7510c60118e7f0b7616342ec86551d761a941e4c203053507060118e7f032e0c94165808f1d623af412282630ff222c440682d51d0e0b4c75b8803242a3a3c0bb822503460b5c15381791ce600b43ff886910761ff445087d3111616ec16c91d9079210c475c844f0162000432b858d038110c60118e7f032e011c010804d086207042e285d91d750f260118e7f005a3af42dd8eb1099605fc75c82cd89b64872131c0231cfe1b5c0478eb1004639fc12285bb064a05dc1548e99032e366c6ce81a724120b140ea8ebb1d821ce42e181510d9e06ee37d86250c5613642f0842882ff0ee422783c8811f0c9416a8e8705a63adc0bb82a905b20b5c1898e990346008c73f81970f760ca41d68e8f04ea1cec0478ebd23c6204445087fd04c639cc0bf80231cfe065c6cd8d9d1cf200c416481a71d82076475d85c30375098e0118e7f032e3adc743827523c6204445087fd101a22c41d6802d0282069c0ec8ebb0d9e0a62047c3ad004639fc0cb8263059a05fc739802d011e087440888a10ffa069c0ec8ebb0d8a0a62166c0231cfe39e43b882cc8e7705dc3e88768864b05dc0118e7f064a3af439d82450476468a39dc3251d7a008c73f873b24423b042de817706263a640cb92251ce600b49008eb106520eb474786350122088c40882c9114239e43fe81a703aa052c18452018e764802912c73b24423b040118e7f24020b24758817f1cf147e68dd87f8864b05dc8fc81690649488e00280d2a443068c36e82b0a3f31cec0d186e105610c9639d81771d32068c0118e7f1b3636748fc844908c6119c75c8e730b7e00d404787d10649487e434883a8fa3008c73f82390486468a192c3130346008c73f819701621f4c3e888a111621ff440681a703aa48041588eb10b3a0ca41928e8f1d6e087413a81cd1d0d023e04780911d1e09448e551f98e763a648fc82631d6248060d180231cfe0b1490082b0a43347943fc5209804639fc2da81972411483e0d18595056148260d3920923d147e639d8e9903460ac42ca85a3239b1b2433c473b82ee008c73f80170e764734758832923f23a3a8e6c2350346008c73f8237048a4732233c4670ac11cee01180ef0e76461a8cbc3eb085d1cee0118e7f01de39e4018817700220c4c74c81a3032e366c6ce87bb06520c941d68e8f1d6e465c1648ec10ee23af48f1881111421ff40d381d506161ce439d8ebb241e47a60ec8e86a32f09d474381eb039506ee1018739232d05de74c83b302ee068c0118e7f032e486416582d305aa3adc743921f24423aec2da85d903b2069c3fc88b1100606fc0dd805304ea0a0c73a8e8f23d23afa910d21905b20b5c74c81a31b36367410192211d821b748d787390b8603bc8cbc6fb062214d48cb84dea443008c73f82c505923ac40bd8e78a43f068c0118e7f006200b473c8e7301de05fc8d78eb1243b0b14760521b88ca1582218c0231cfe065c6cd8d9d07c60f8422484191d7617640ec8431037600048cd80b1017e39ca90cc1a3004639fc15782ad0dba03bc76082c91cf105de0118e7f03463a640bb8e8f046e3ac48fcc2390ed305f47394177846a008c73f8d9b1b3a469490c8eb102ee39cc1238ebd0c7e1da4195856082ef02640bb91ff23f148660118e7f048609147398ebd013218fc8fc521584ea0c5c10f821d0b1a00040e0520b8bbe16aa8fcc24f046116de35385b6a3931a9c8fc512987da0082443c3b9099a0f1a407c1a300220ac23ddc0231cfe16f476080231cfe16ec8e446d7805a1b5a2dbc6310ca50b361648ec0828302440118e7f1d6e065c0a08221043a18d418b920b1d7905060a08e87101e1eec40288870ff208540118e7f005a02a475b8d9b1b3a0b3475e826d04e218d42dd910503aa07647528ebb075a44a476082bf059216dc7508e791d721cfc0a8c5c506160c4416b82d902a2465e20c85170bc218a2894ce87004639fc3fc802d0b7644140ec8ebb1d4a07544438d9b1b3a1ce42e1830b062204a48948ea105ee0af438c87131cf2465c37d84db1d7144a609485c30e721b7416c86fb0a6a145c89485e10d4a1892166c0231cfe065c90a8ec1243244142c481bb05960b3475081a30dba441c1578351230d48662e480231cfe366c6ce81d503b23a647528ebb0d8a) (ReplayFast.packedGroup 6 0x4a5a91fcb5b169a2d4491f875512514a8695a8722925305a4494833ea51314949504929953624a45a582950196388c7108f33013e44b25a6cb5516a22d341ad928916b60e1c54d8b4f25a72d2c0b185690196061c96987eca5130d6c17e8b5916aa2d442b4870125122d3c3a59297a5aa1de2944cb5515360bf45ac835b16a214942b49297141a046494452d78fda22dc0c2854b0ef14a5e5a58a9b16a20a5406592970ae603646dc52978eaa05a494b8b4b1536032c70c8f2f0ac203642449064a52f2d343aa816906b624a40a582d3073e06041a0882f013221d4896887309864a5a177c13710761c8a176c2ed0a2a0bba94ad2950e3d44ce8998184a5ab22dc969c8b9104e4492968c70106c648f2967c185259b47341cf52cb891e0362964d14d11494b1e0b192c6a33f130c8cf52c7859e0c8440d92c5916a208a961c4c10786133a958c0370181206645c8818969b4ac45a692c18f322d6a5a6cb4d25622a6c95fc381076a0eac95ec3b720c548ce2608563222e1bac91952038e46480c40c52bba48e228a95cc7110e2a16aa958d2b105fa063c18785870f524ade14e9064a5634ac45aa52b5858e04da959c35306794ac65a88b4d15360d9c17e8b590ad214940919288a55f152c92052ad89860434955c53509c14aa63728722a54f229c2b288a910de15f2952c0f72547158c375922e906320cc41852a1a22e21cc43a88ad253f1bac391529d917e215644d8854a4fb01c409c511f8e0a447a933c52924cb17dc39242fda4fa1e9c17e525b8ada0e0c92d42fd85fa14fc90ec57703292d4e891885d898e158217ec85d141a149c17e485d90ba0bf428d8b5316af130c93242fd8f462d5c5a8879316b60bf442e9267169a1c3c3a18a9b06de17c42b6858110e621d4417889d073a1ac41a1864d0ee61d5490e8b4ea4cf2d443c98b5b06d2499c54d529b812e008290ec79316b615b43a58163243a22e44358580a53313242618112a52f445c5a9529589e6100a949c071026915ee291857aa4bf209c41788b910ea1fb4439925f030949fe2bc811910ee06143fbc8330fed0bf693f819116aa0bf45a6879316b62a6c1c09266a5230b3c40ec8a910394a3e09b928d90de1f9645487e4a5171c3438485aaa4ff2a6c5a8927f169a0c0c50681190f262d6c1b7856d0f4a2d542939289a5020e7a93fc79316b60dbc93e92678f262d6c2b6885d24fe490445b88c1117221d443587f524ce1514889528787361d2c0b1882711724872942d1d903094a0e14f833ca503209c41788b910ea1fb443981850a8a15f293fc79316b615b442e854b0a86444c92c9266a4fb1e945aa527b86d249e691d9244a347468c45b52778d26125a92bc56902c615ec43588b902320ddc92b5259a4b21fb293ac5270ad2058c89c81848eaf1d643ab85aaa4e7131c3ab86e2a4e3130c270526f87961372933c569222e15f45a985190a4e130c933526d905e48340c3526b89861372934c87510e5499e5069265821a1382931c0ef055944e689c8136811b0464918408b8116001404652618cf61aba92fc4eb0af9217642e879316b54976260810109a5496e341877aa49715b49255259917221aa90ec56d2439495e3f68184a49715f443588b9243b1fb445b921c90bb1bd45a9885d141a2a6c9258b5106de063c5aa9255a22e494e4398875105e0e7a42ec6f516a6492c5a88a9b06de15b4372885ca44f14842609226a4a3445c927c39b249b21cc43a882e90bb13042908119020204dc3f087e3117222d43f6885d030a1514269524b831a283437a8b5303222d543729234a49321ac923c8b9116d49162b6870706d21de2921c86b222d49062b6870707021de291fc36d169548f63bc923b916e22e4413839aa473042c0828020a46f0fa421752358a4248b62608563245948ce8a784d2a46315bc1b08163030948b6080922c9083217445a8840a45f130428d922d89a648ae8a79116a45322d445d522789a604dc912c85d116a1f8a90ec18509ee1de290ac0cd01c9484637686f30b55483643a87f4a4130d6c0c252018e4647c64398875115947661cd91cd8fda468e45c8826a33704a438b82f0a30f2a6c1b58b4a834f00d40d34ec18a62137a743c3cb09bd39e629681389b3b110c8a045ed813246622f5c5ed0bd6145a5d3c6450d35223e0cf85ed242105460cf888f05c6145c2f68150911f067c0e6830b0e1a4832445c5a30b4e03cc159483b915a1fa643a87e8901b170431248038b8618923fec5c5083218a23e9c63f0132096411847d1814615823ddc53b0a2d023e0478ea48ed318fc116473ba30a158236bc1a3111d1b1631c827089af18dc13f8093044110c62f181ef23d50f8e0508493064b034c166c05d0a2d098e2ee869a8383024c13b822083771af41d4829a82ff1c3c0bbc53b0c421d0a0a8c065039d02c604f822e811f3a641d9808f0162050601191868163023c758832505aa3a1c1698eb705963a640118e7f032e02c40a8823504a209947478e7304ea0704458814082a302c40478eb102ee3a640118e7f1b3636740bf8eb904c63a3c11b8d9d1b363a640bb808f016205fc75c82631d1e0c9416a8e8705a63adc75882cb004639fc0cb81c111621fe416681bb241216f475d8ec104060542166c0230dae39fa131c5cb066a0cdc31f8463239906ee0478eb10046))) (q (ReplayFast.packedGroup 6 0x138a3efc7b50fbd4cce08c9332a6bf4d7409c515d809245729aec7e526a94d6e8f88580a6b313cc1ff53578bee1c9a9aac86f0b014d4e8c6935190d616029a7c75525654d3642188690bee0ffc2798724a69710d423e53498dd6134a994c04707bd4c160548452a50310ec24c52778d060dfc3be525f88be158292bc6f524d548be3878742a3c70fa421351b989322f3a8dac039007a137a8d6c12d2307016c28b5181825600828abc047237144d68c0862a90c715ac43151158ad24452896c569250122e62b4925e916b00148da48b3834244b2458c163260922a62939256914f158c91748a18ae6455a44dc37b2269224e1639328911312a493b41a78b7e069a2dbc5af0b6d1da60d08768838306640e04885803246b243dc1db23051de60cd91e2830f15bc0c341b9833206e20dec199037908860cd8220843b066c10e42238336088a10fc19b043d0f161dc83c4878f0ee41e3447f8ad611fa269c4c109a5133e26084ce8aff15a42bf456d8ada1de20c5c56f0315060e2b78182831315bc0c4477b8ada1dea3bbc56d0eed1dfe2b6877e890b15ac24244838ad6120a23ec56b08f912062b584808f7b22843de47b991661ee241bc8b3106d1fee45987fa90f322cc444484b9136212a3edc89b0fb5202e454880a90d322a445347c3916a1f0a424c8b51091153645c854c904322e4410481591722052412c8251125219e4128884907b209441e47cf90d21f3a2c7c8b10b1d1ed645887b48b1f21e42c7486590f6163a2a6c8650a991f0e433854c80071f0c00147bd8f7a000a9a3c70115371d2c0b18a9aa68b17640dfc199037d15ee2b4857aa687048c0c2c56f03094d06196822d0b4608ac99fc01705654cf636e80f105ae0ac2937c53124dd1df62b6877ca6771c1488d51198ade4462931c1a324c53b062618ec089af066c26b40b1834202c20bfc30102fd47ae0cf91ea8bdb06842f65177834245da8c5c5d1231546be0d191ae9d4317a48b346a183421a821edc3bb07b50f861dd83e08dc7131c371432b83420caa07ac4c901e906c60ce81b083a3067c0e841d3833e074a115c1a10455073e0cf81ce839b067c0e641cb833e072a271c4c309c5137e26184de888f0efc22343dd87760f721efc3bb07bd12662b9849887eb0ef41fa4233834208ca116c1a1045908c60d08230845f0684117449b8ae6126a24bc573092d12762b9849c893f15cc24f47918aea1e4273fc0231cfd023e0478ea08567068c15942b583460ad2158c1a305610ab60d182ac855f068c15751078346441a939c71124e51f4e0d087d28863067c21851a58342469299cc03d01094cde05480e6a66b19341e080a9089e4b6c5e64ba586ee2e92999c101026d4c9e1f5851690c7060c2a4847e89f321ac45c8863098213e43839326a663004408945798a4e15a409c928d0af14cbe21d8474a4eb046493a52a780de04ca743c59d0c49137626186f909b9138638084c30ad23a1c27086e5179a4a9c39152278202489a996c70125114cae2b983e90a2d4ca61648fd2a3fb4b143f744118822145a41cd1fd10714c9e3cd8bd8a64b04a40ad532390820ffa990d2c90e4d15f62b4857ca63f04e441d8724a63b128c238531b8ade04640c24aa5954a0e6298cd1a3073d4c5e07b92708fdb13ac3f653158ea61d442d553138abe1dca421c8a910854c469468132a61f0d841af8ab4969f15b45a7530d8e4a228c45bc8b90ada22dc3bc530ba3e21c92914c74b0ada0dd43838778904748a4411524ba4964c2627584e914194c1e3428ba4a60b14943a5837b24954c0e3828724a60302a422b44d18982134297fd2d90741489e3759226a59f15bc96752fd8aaa145a3f6c56f073e209c41588b911521fb4453818525f713dc39252f98d62229c4548896a5ef03345e752f581ee4a162999284a5e701a407252f1a2261e4c5ec52ef87062e92976d147179d4bae3418ba48f83000c43487c0a4ff15bc93f519983424662974c119026d4aae26192aaa41315bc37e84f724120bc2973c06f0271444e2b7838122254b9626080f709a54b8e0658ba4a5c31bf4382851725bf04a45da527787d249da968c8450fcd20ce96888aa8fbb20cc3ee484f9172213a8e5c56d0e024b7a09dc1a1239504ce09d84eb02654b7e34186af0efa491c44a52dd9032209a96dc4af08f14b6609b92d78fca20aa942c4c3250949be261926ea5ab130c74352d390620e82968c6af1133226c44c44dd87a21372960c36d073d4a1637a84e0a4db20c41cf523d8952450a40bc89b102d44ce335877296b715bc9424b5986c204645a8c39b239a48c243ac56f019649b41ce42fd85fa2d6c3cb887485fb21d40c882fc95370dec506c56d22650bbe29682ee85fb0bf45ac8b510e0215b443a818f153628341b7811925ae22e45aac827073d2d2e9648722925315b491e487592524b045aa82fd16b21494494870115360634506811916961fd62b4838301964b5c0c488b90fea21ac43a857d1182150c3bc492996aa2d44494834325a221ce4398875105e0e82968c2fd16b24ad629285818ad2160291fc43b0ac12d3e3a592d0969b041c010492996aa24a45a78b4d16a1461e43a8873221d2d3654d836125a524a691f8b4d1252461c5a8529788661582494c75b125148fe17e8b5916aa2d442b48b5b0e0248fc5a7874b06c6) (q (ReplayFast.packedGroup 6 0xf9c98344f98ba647ba04dd08717a62f4404d84f88ee319ac25780b5236d026e4988933143201fc03c915100d2158c28d814902a62aec3d18bd70ffa2f342be886b10da21dc8c6884f229a1f7497b809b09522f3c21a80cd08fe038427a80a9030606040b183531785026e04d81810dd6133c8648f03266a1dc4863409b81520304070809b012a46e23fecabb0cd612bc97685630a3615f44368877229a1f7407080a927fe11e227ccbd1143224c449987fd0c3e13e407b88b5179a286429e85630a362aec2be886b10da213c8a692f7260a134245ac66b095e22d227cca190a7a158c28d893112662aec27c8bcd095e4bb4217842b0a160fa41f583cd179e4c542be9297278f2154438538989ea11fa990d32109a522d6082842b116a0f348ab80b524711ff65e885630a362aec3fe8bcd0afa21b48a684f901ee134c37587a317ad13e628d85630afa21ac42792f710da21248c68a190a7a13e42548bcf086a033423f84f5030605740b18bc306a60604054914907821b3421644f98a36158c2be886b109e4bdc4368a190a7a10a427c83c127074f1c5eb51b9819a46e23feca1915762f44498866b095e1ff430d84f9085622d40828179079a455a3fecabb25da2f5c257866b143214f42b1851b0afa21ac436884f229a501c50c853d126224cc289851107ca141428583e907d62f3c23f843308e20f343fe9315252d13e62b1851b0ad213e42be52f787d24bdc9c45305878210b227cc86d229a286429e861b270610bc18183e5176a048c27c52fb87824c12979ca1902522ed455d92e586e6058c9a152b78ac6146c2be886b231a491c3c992af17b1421e5e98bd517a2158c28d8a190afa2aec43b88710fba226495b8bd725ca2f3497984bb25f601a4041841708460bf414e85f9210e039c22786b0a5f70fa45e98bd70a36158c2be886f10d221b450c853d278e0f0421685f10dd61c9a979cbd125ca2f4c5eb851b0ac615f443b87dd10da4534424886b109e4bec97192f2a5f72f345e88a190a7a158c28d938528124e24a0352e597a62f5428d85630afa21dc3ee886d229a21ac427918d25da4b9497992faa5cb12845e7940517b215d43a7930709ea060c0c4815d0a92058c1ad8481178619ec1a9879125ca141c2b052fb97a62f545eb851b0ac615f4438889910de21a4436914d10d6213c8c687b3143214f497d8bcf07d210ec21784970be2498297dc74f0aea4bb450c853d126224cc94b85f125f6501e21493ff87824f1297dc3e525f6218a94bc42b085e0f3c1f2850507da454494b847ea56f2f4c5ea851b0ac615f4438889910ee1f74436914d10d6491c427918d14322aec29e94070f262f6495b84bb255e2ed4094870f06064cac2ab93ff22aa020c14e8e18a7ff03dc0bd84d325e31b943a187730c9a4fea957d2af25e14ade28d85630afa21ac8c6884f10ee1f74a038bcd10da212450c93ff0106054c95b53ffa70a4ffca04ca190a7a030c06680df179e0fa424c842908660f04888540797aa4bb43c98bd9280a2f3c25092f327fd501634094038906120427a94018a92060a9ffcbd5143214f43c98bd927fe10bc310873f256d4ffe1f283e9179e1a0424153fd87d212ea9fdc5f10d614e0e9c19154a7f30dcc88f53f78c7219e29fac05904154fce1e086e524d54c1e9838482a7e3156c3b953ef819a226a9f6cb4b09a54fae07b93e2a7d30dec98d53e780860f7a9d0c7e527414f9604a80c0a72712a49c953838a76144c28a842d27061d0a9f1c52b0dca138c1e0939da73a10029f0c55b08ed4f7e2598194a7bb071438c85eea7b700f404353d9823214b421a80cd03061fc43f988690fca215409b847f01ee13cc9549270a7af161c0ca536d82c64db29eac055010d4ef638093bca7a704649e8c0cd10c54f3e42a87f2a79b4c542b053cb88da0302972c46108be1dcc0c086e525c948ce293810124654f262478790a78f45349e2c6eb099d4f0e341877aa78304dc9dfc4f70e454ef63408776a77717c42164a19832a1ea450c53b7909e491c9db53b9887a11c29dbc47d276b151c3bb4a1997aa065450c8abaa5df152c2b652eb812e030250cc7a517ae1e5c5ec87011432046497792e325d54ece8c6924722274abc88952ed8186033497652eba5d606229d8c6eb02020bba9d7c5ab08821a3424b46558c6216bc301865510f321e444053ad8e021dda9d5c3370ac14ea60658383031244c42b653a7a71a20ec98153a58782109a420c841099d4e8e04f9198a7431fc44298862a73f4e3441d933aa73b13d409c539b8c9a1ab29ccc74b272f1c042b653178dca4c5a9cad159092a111a9c9c3e909314e463a787b2a71f02d4010538987ca0fa49c453838dca4e0a9c6c11d02714e2e1f3847ea7134dac5e75387807a0f7294ac5f725294e1614c8e98a7070f042675381887a15828c0c12d23014dfe8c6886b0af9453e8a784cea6fb21ac8c68182a6f749242be537987861344228884b10bd4dde268914d10da15f2991c56707864c8c26847c78f8e22729bac15d02d22f0c55d837303094dce2e783dea6e34b24267536f8876125a9b6c74b06e628329b5c43508fd4da62a4847ea6cf16d488253658afa453c2695363a2b21a72432c7c110c94bae90688c125d61df29b0c5c507bd47560e191d4a6b34d6438f534d90d24d349ab83c10dca) (ReplayFast.packedGroup 6 0x525481282431db9525611b82391dd9524e7de8ec9047a3ea2a48c237047641da097c0ed025d523e2ce86faa91b41ec77c823d20614cc60029330a9170114a44c5d12385521ea43948907060de4570548995960dec5ff5487a90a0dd41c08acca39717dc8e5548586fa0dc41bf8b02a907001c00b8112a9031bac6bf547f8dd6329a543c525150d51f6336826aa8f7046489c931aa8f3011c8f754778a8615f2543c51f0a5a2a1a20fc56709a5103620f840d0a2d51d62f085df0a2d51ce2b184d2a8e32a2c2938d7ca8df174437d543fa87e15f2a36c5cd04ce470aa35c11d223d51a608e8136a8cf1d5419e54658dd6159c9f6546387861342a30c7010e0a32b2a2fc72328bb47c42be545b8e021c1465954598a5a21a43f2872509ee04daa2bc6df220d515636e9106a8a7096409d54518eaa0d02a27c5450a862832a26c28f04e5512e11385aaa89304741775291a52222f2a23c3e9095210baa22c3670246510e896839aa71f05a49c7544187a604447605421a842109aa1fc8b710d5506692c9418a87b19ac238543ba48e4e6230dc53b0c36109aa1cc3830d06505c98d53798a3a4de241ec83d000550de341877ca86b1a0c3575433813e0082a18c07b004150be2c78834a85b4f3c241542b8e960de42b65429813208baa13d3b310d55096252849aa847441c1588181002e00240605421807a47baa0fc07301c9507643b87dd01c9506e1c19408a833158c2be4a1b8136064450d5417a2621df2a0ac3fd0d61504e3d3809aa823032c072540f8be21abaa06c3c321b54f0e1bc93c2a8170df4a04c0cb031107862fc806f03c1501e2b0833f27ff1924052822ea7d30ddc0c34a1b81361e6450d8a1d17de2fe456181190f4e2fdc9d8c70127612f6640f881d241a2ea645e91129437026c3cc8bd901362ea450d8a20a497058c1bd874b2495286e50d87a7265a287a916c04123852ea604d8ba9221e21bc434922d17e61e9c5f893e18e021c8a5d4c09b0f4e4f845f98ac117e21c0408c87f517514f8604d910f0f4e21bc3f286eb26662b1a9e2c60f0c3216aa9b6c00726d94e3e3ad833ca71301bc98288ad0fd204e29b6c0b5236546763da919ca6ab0334a008480a5c3033407052c9819a060a94bc16327d12f665ec8a1b0a4e2fba5ecc5210a3628725ebc83d10012f4e34b86950b552f3e2e583de979b0fd428b4bcb82464db25e1c6850d592ed626792c90e3d28661e084768137026c0c78a18974b4e240c14abba31a061a499c43f08ed24c63fb88ae89c349a42be409b9432026c29a84c317a6043494284df24e22aec5eb85cf0dca14945e682fd09c21604435886f231a21a4421929725c22f2c1e08a19013604345da8535126224cc0ad806900fa01dc20083df22a20f941f38bcf0ae612949aa8ba502c62f0a270c09b143204342704bcd97a6026c50c810d250a2f5c292853524e21b9426f83c109c22f2c2fe8bcc89c32f4c04d928517ae149450c8535176a13843ca8bd8a70721a439153758eb61e429aacbd30a462ed450c809b0a6a130c498893309be0f0420083e507ce145c5e784a50876125c2b085e522c14b86287851325c14cd69f38180a5c34b8439153078a2210ba5daca19013604345da529794320bfc94b872297ab0fa424b4bb59432026c5ea853517a64a1426f927117ae0f043728525176a2f2c2fb8bcda5da4d525dacbd317aa026c9428bd70a4a286429a92710dca4b545e685650afa21bc434930505fa020c3918705176a0bfc0949154a60b17e439352f7a4e2137c37283c126b14bce2a38456a5db21a44219358a5c749a42bf52df80ee049c84352b780860f72957c55d08e94a0602185cf07c146e6066818697a30f9c9a548638ac6146c1e193768bf70f842e58474813717ec04d8bcb17a62f4428d911710d621bc43b918d109e21a43ee87a317ae46e41e083c3179a19ac89e8bcf07ce1bac55d80cd10c611fc27b84330e3e11dc1fe9336a3ef4f843b951b997a22f4c28d85630bf6445c436914d0f464f145eb513d894a44f28dbc3870f212e9627a83e703062f3c061928096a747dc32b48b585521b8a3fec4ff0a26056a2fdcbd301362f2c5ea8bd10a36158c2be886d229a21ac923884f231a28644988933157617ec07b814d02f2052c0b784d109a60f041e186e50dd62f345eb91b70f262f6495788b5176a2f3c387857308761d0c23b860d0ec62d4a2fdcabb0ffa28645e98bd101362f2c5ea80690bf60bf403e80770a36158c2be88770fba21ac8c6893112664b8c07080a923660d4c5e181631749185e30b85aa8bf7146c2b1857d10e2226443b87dd10de210c2fd47fd97a6026c5e58bd10a36158c2be886d0ffa2f3425f83c3270a01cc17e93831432421c95b92de8ffb2f4c04d8bcb17aa2f4428d85630afa21c444c886f10d221ac427918d143246dc8dc908717ae17dc976815b09f613f427f87b30e9e1ff425e843b0ac205740b48bc325c62e965d28186a4c3030c930849e8ffb4b8c3fe8bcf0876498424b52ed94320bfc93292978e0a2ed28dcca19126224cc08a8129024e04949798bb517864dd41a9818101764e3a8dbcbd301362f2c5ea8bd10a36158c2be8871113221dc3ee886f10860bf403985fb8bf6101420180e50d5e0f0c1f283e7018619ec5e68bcf0876127a843c53f060e056a45ad2e30ffb)))) (q (q (ReplayFast.packedGroup 6 0x15ccad555bb8d36127a7aac681019a3d52adcc6850d02255aa7fd4ff13bd3ed61dd83bd0a7a10b2773cfb51dcd56de1bd95b58ada56ce27b81848af301bc2bc55b1834a3b341228ed286630cc42b055af847641a2ad6c575098a0ef4a0cc717283156ae1df84c52b5305a43aa8560a3730dec8dc55a7894a50f61dd83bf287956962a08480a9e714d4a795007909621c27e1c3bb077e19ac23b4e9b9cf63a6c7e181d7200d186e1dd83bd0c35568e0fc9584ab4314cc26f559f8a7e13141de870f283304a428b509fa83206127eed09f1fba0adc85c51e38952478aaced3372365566e26d83e08c2f183430b46418bba19042d5527f8a86152c93f5599aaf23644acbce1f1bbe08dc6ff5545800a003c0604e2f9c3e377c1228e2ea213010c2e59108a9fb383411b8e4a9b931a040668dc8a90f15cc2b894fca90b01a407354538aea521caa29453290a0ddc63c5595819a3132ac9c27f1cbd368e6d882431b45514e2ba9545290a521c5794dfb81a21a1c6e44def9b220cfa6ecc22f0681367e0d181a10681364604c945290f7066443d4d8f8d9e36446ec8def03b6363a6c8cdfb1b2207646cf4dfb83ae07746fd559180b20212abfc5530aa215d4abf833cab1f0e7c8d1877cab1b44b41cf558b834208c42d28020ab13159492554f9808253e2ac3c099045556162e39583808206c2ac0c873222d55fe16d8390aafb178c0e6557b87220cf2abccda91bbe090c70f41b9a43206e2abbc163263555d62f1880d8d822032715c4230111365e6ef8d9703ba38aaab9c57512e6269c1bd8906aa6754cc589557186f631a2ab7c6350441559eaa8956707060de457a55678aea2c4c1bb8cc8a63f046498f5551aaa2559aab6c383199137de6fb8d9703ae377a627c57315b60334627556b819a3092ab4c36f07023002ab3c5752ace307c1b78accaacf15d41b0836315bd55162ba948715be551460755658bc6073aab1cddf1c5607646fb4e159c2a2acc1be8b749c2b0e0c1bf8a9e9b6b558c6da82871c29558e13e827b1b912f2e3838bca9c6315d4196838e9b7338c46dc8e22aac30dbc1b4836315c1557e0e780150b5555760e482f2aab7158c925437587020dd457a55598aea3044567837b185d555e1c782f0aaab0144aa0553386e633226dcc287050636e4a998df6aaa715d41c755518aea0db41b5835f1605553e02881bea76f1c049db554d8ae60362aa5c5730aea1a7aaa4c5d70c05014e02982852a81551e13c9540aa8b0dcc60f554396be2db41bd8a9caa83176c0de54878aea521aa9cc5730aea1914a9c553f8d761a7aa9ec09f0d4154ee92c8188aa7317a435155378c06219c40455358d4a1a7aa99c5732a63027ca97c05f01b954b61bb81632a453a4e0ee8e92827f04fc097552b80524412a94c7ab2a19549e31f82510161549620b91c09ef354947bc82c31f91549615c82b71eb5548e0669353030d5486343877aaa3f1a14240509b9f0e3f5c15e909aa4af14cc92b46918d220fbc24b551d8876129433383d508e1546e2918580a39316bc8e453b78a460f9c3438581276e21aa9e1c74b2785546627384f50afa49640c25517817e0602a8ac5290bee4bb29e3c6812a2a1ddc27484f30afa4f1c23e5515917e230442a926908fa139c2be55139dda3ef41239076aa2308b4119809904e5543e01e85c5083a0f7aa86c63f0b9a095c33c550b8bf217dc5c652bb8e024aeaa79c10d09bd40367ec8ea703ae40327d0c5251f421602a6ac89910e13e86a6a88709d030fdc3114e7b9cf607740ec8e809cf73e8473d4fb59f6a3f9411c8f089f6b08f411b8ed09dcf410c77282431f653b367738fb51dc208ec7664fb5848253ca773cf0b1fce08e48224ed39da608f41218fb49da73b9c11b8ed29f573f3418b8faaaa130904871550781b2019aa82c6b31019540e04e80d2aa03063450d54ff93c617dc4d654fd88da12eaa7dd0271f7e08dc83754f98b9a06c2a7bc0e729eb1f7443b54198a365062a79c2471f5d53c602081aca8bb51743924fa183b63e82a77c1f703590c7e0b193f906e60c7aa76c5cd0fd553ae8508f7905923f22a74c5cd035d0c7e40d92c5063d539e24094e58a8215f2a71c61f288d53862b2857ca9bf149c0388581251a4e3241ec83d078d5376022804909bd536e2cf85a50d3953662c9869ca9af048c38285250702513ca13d4270af94c5e43487e5262d5126292935b24c94b56298926f25aa1b9407b9448a9ab226435654d38a62511a968c3ed0851101629685f700e204e49688404a9a314b409b53178a5a4c5c99d54cf8a8e11f2a66c3c108094c5e98b8136a8931c14a2454cb8c3e10ba95dc72325761ddaa64c4bd298a12eaa63c4430041531629892d4a98718f422354c18a6210baa5fc0f5004152f62cd8622a8db00fc02184dea85f0104a36443788ae116c21b942f078d52ee3018867100152e63a5943ea96f156c23854b58b461beaa59c57d10de21a43f292a0a6cb158c9b254b185760b3aa57cbd7078952b633b8476a957091c7ba54a9891e12eaa53c4350901529637282eea9374fe4a4d92e4a94701c409954a1856e3df2a4fcd6d0d0a316a5a5cb4b099d4fe609193f8a93b05942238560a937483440f542da85a062a89cc12322724d0aa4cc7590f21525e1159492a2ef09a48bb8272a92b19b41395493a926) (q (ReplayFast.packedGroup 6 0x14b45c784490afa21ac437924710d21f946f78aff0f322d1c38094a2a2731e645a34def8a5a247c48e835702d21d543cc8b470e0237bc5778385067e0cf415382a9265a1c8c59c86e5288213743b9863f0cf208941da91d69bdf1d540b48357023a4ceca6886e501ee1dcc0c083ab1bdd2e76a008b9d0f3259225ced40102320d5c224913902d21d543cc96471b1232dc886886f10d21f9499d95d5271a1b942f880690ee60eac1da83b7067e4b9ca9482131739591e89c875502d204641ab87012c8e32bc5ec8381059e0a7cb26c3ab0679591e380910d29ae21ac9238c910706302aa00d4012c9a04643cc96470f321594886886b231a491cb288701116232441c18c1aaca333ccabb837718c9593e10b8322a8032e3cb26875502d20d5c1c2833d05520a9c19f8799280236249138d7b0986510426e83b513be068462e83831c7a158432480a523ad500608c852d02d21e641ab910d10d621b4437918d10921f94b27922725d2360c07b8ec103020f040548c6501965004888564fa21a21bc3f288690a5a1d540b48357070a0cfc224870125d21c8c3728773076a54a4449564d951e15943cc8a970e0214942be886b231a491c51983830ada592e2a5939f8196061a5c7cb8f140e2cfc58d939f29be2bba9cfcb8f0f322d1c3808a070a5a2cfc2b2857d10d6491c224886f10d21f949cf8aff294750ac56d539f8f322d1c380852d16360d5c38e838502d21d5419f87230e4a1b94316877305f254a444994a2a27344e46758caf17961e646c451398aca4434435918d22721e6467992e5196d44e645894d718e9324693f856c971f2e3c3cc8c909a8b441c91085950b4619e43b94c91ac9214b408c8c911a8a516c6c48caf17b20e0489c82cf058201c49cf4c91823214b42b2910b10de1f9409c80711a9a535c6485649951e2a5ca6b8a40ac8f36249a38ceaac8b0deca5c5569a51a442aa59c6e50ee52e3e3cc8b8f29660464ab48d4d268e3342ab4d4b3023214b403881390fc21f948c6886f2a36362494b8ceaa9672a3c54b8a530aca22c25c7c449097e1e641ab95691a8a29b46a685270aca04643808579296659145c755f5952e57d4544564585f242d2ab4c5290eaa05a41ab8385067a0a7c22484bf0f3255a408c80710272023c3f2808b10de0be4a8d90bd18ba0e0c6c455698a522a3c54b85652a361c04435918d2ad228cab21c6eb258555a61c180cb287e152c0c3556182322a6a33fc36706c231e2146d5612ad22c0a144c0cb06d658e41cf84eb09ee048c0908827105620b48c6881510d21f6c0c3872524ce038c07281610bf217cc05780ad00ea1f2c8f291bb2a9e0a34144867f04451f1e342963f0f8e1ab2913d5d709ee489ab20c7010d06563e1b6958eac7f1a14a53563d800a001c069563b8a6e129c91b563981960dac9668188ac6f161c85e517386de22dc27591728fdb058c1b087ed2c5558d621a80cd030658ce9e7847ea5f34be439252dd873e4b741675631868a2d62950c1190e020dbc9509623a31a491cb11562f86960e82b16c36722e24cea920c36f16b6152c4945139823a04dc89c87e10a96491c920562b82c60d8496752f38a864bca950c82725420e6a913c567244d58a638c83ef22d5589e084811100414a8629688a30fc24a8245bc70106de0e7c96788270a9622dab12d3c5286314dc25383e9084e10bc01e9430ac470dbcb10d3970a964c6ab0fc3632c3b4c64ae7561b8b0e41cab0cc58720c9585e8c69247030e152c9cb56158a5a1c92b09c44f21094c7e296931eac23161c85a55cd82c60d841a395cc976b14a42b383c30dd62ed2b07cfc5292240ba856c7050e023222853c54d112940ce819904b215a0c6486a5033a14e411418a9032a14f0c7418b90a6ac1b08c42c991c2a93b005c264949cac17194435652038a3e480ab04d4f30a6a4dcc5ab560787e212d2b02c1fd082a012ab01cfc7212e08ec81856019df2133476255ffa112090481455fd824a03d2afdc12700cd57e60b38443014d57de5c68b9b2beb1c045a555f38346067c17955f18a0e131caf7c2b305e557b6838907b099a3db2867cf8d219e133486c55eb87da019aab4c3612ad157a621784292bcf17148f755e580aa00dc04455e38a3e4a7aaf0c4c10ace1f0a420c84107fd1c8639084e90e4d577e38095dd8d02576e3be929d294d4dc62b3851f26e15766375851f106717e44199304a6e317dc1e19203a6e21c9a47fc70524064fe247dc8fb11fe00825a5c5290ace0f0c3758b4aa96b164ca5a55d78a5a0404a3254638ace518aab4c35d06c62bcaaafc19f2abd363e6c78df6863f0a8418f52e78a5a4b9a9cfc52d273d49962919264a74f14b49d353238a3a4c8a9abc52326ad559e1b5887486eb0da41ba5559870655a2a38d5672ab149de3839276950f2a1ca38540b8246502aaeac52d26054e36296938cab8315d4ae0559b8b9e566aa82c5dd2a0904fe02b813ea9df00eca7755d3813e08aa444c5751111069e0cb81a6a6ef146c2b19376aba314bc26f44dd8a621372ae7c74b06c64e5aa67c681299e1deaae6d1d9030d531e24e849b07e2531aae5c57b10e2226435852178986485aae4c4c32b8f15849cac0a12729571602d840b07e9570e21a938aab8313141de853f0e16145a9e3c74b278d4c761dd83bf263956fe297926aab7b) (ReplayFast.packedGroup 6 0x188ab64c3bf088648e2addc59f077a16941df95ba8677063419d56c78b32168431256c58a3e4fb2b61c0952ce95aceb599681ad0232cab5cc2bd215d5ad609482f4aceb015406953f585ea0bb438982b28677064419d4bb58bee2ed227cc04909f14c36380874b06f64c3219dc3b50675444e02291f294ff1944358433b876e0e54b33833b08921e6454986a51462032c341906520d652a4797433ba2261e649fa816906760e54b33835714fd2f665ec8381059d29fe08c96752d660eac53f56b18e46228c8c6924725de4c6a53fd45b0eaa0cf414f95d714fd59d66598c6106fa452a9fad11306760e143cc96750e025ae4aeb8c54a2271e6419d9112a52301bc98f517f884618aa889d6750e0204649138a9b19c929fe6bf8c55194e4a4493b42b582ca0ad219dc19106761b941ab96b514fe44fa6a2c043030129feb5a8169072a599c1ab86a506761b942618449266a03dc08881090f321d541da83b707560cfc19e81a12a1a5b048bf8d45044a589c8898a932d6629fa889d45b0a5a046409b87e10f92463492388af2d621c9488985f10bf24fd45b8517fad821d54088917f055218fc33982252cfd5b061dd95ab09fa49aa8bfc63f0cf208bc2e5917f24d55a3e07782b2a66b138c8cf968f26695afe38c871322414fd69fa807b04250cee0c8833a839b04649d441cb8396073403185eaad7b14bc93893732ba15aee0e7806305e15ade20b91b507bd0cee1da833aac07488419e433b876e0e54b33833b2d6a1e643aa8169069a042408880f70986580cb5b833d244241b2b5bd45b06b60bbc53fca311c36032c83285611e5e122453f56038f321d540b4834d072a599c1c2833d067e068cb0182252d6e2a4c51896b98706418ab5bc52d02320bbc37e870113ce00849c491d51735580eb5b870105de580c50e56b797f2580eb01876b20d95ad63cc83b5076e5ad2b57c0a504655aae1f69216abbf46942b04a7f9526577c53f5423856e3f7a22dc53124d50cee3cc833b069a05a40c083952cce112422d87550ee61be437883b507560edc19e833f01325944a1190632d5e510406082272cfe5acc54996ab17355ace1c1838118115ac6630940b19655abe35296b2a84705a40c0809903461a9438e942301720954113967f24420044b5780871d82105c83256af84264f14104567f83460a9c8eb5651877656ac27e84dea847508cb438041006e5104b28445b869a05a40c086a508925a3cb57967f0cf1115622a854108b55a96a4d8cb286770ed43cc833aac0719441db906886770e54b33844906ae580cb52876b0df25ac435283ab076e1d8419d88071d825ace25f90648677130c135827302e20ceab58c357072a599c0d796b10ca25acab01d603051e5ad61d5966f20c50ceeb3795111c7a0ceab59cf89216e0b0c7ed5603ad6611241ab83952cce1a9438e96b10ca20edcb0181810abe05943b991af1f1242dc15c909cac07580c02091c30df2174c2715603898638bcb018043006e510410484e2ac070304b4380970ec2580ab59c3952cce1dacb52d19f2d4959fe05c967ead632f1450e967d17f15abe31e8753098605c42b084fd0ed649c2b56d0610572414a104c2130412178c893567f8ed65a3cb3f53a780de17e49d35361882a4d82b55c52d02324e22b54c1690eb60cfab53d38f2ca6068c01056a58d4a112425f90c8ad47011408956518412594410956a187da01ec21642ef82320bbab4fc0cd08fd5a7602a8084ad3742ec1618fdead330bb417a812b05655a5e1279686ad2b173cb49c04323dd4b2608c92c885d30ba41738516ad2313f42b0568f8b92172c271568d8a3e14a469f568b87da10baa71c53129c55a262e691c2ad0f02640605685844a0cfab41c5d123e559beb37837b07063062b37d66f19dd528e8cf94a2ad030df46304ba98fe22ea2b3fd19f07be138ab3ec7012ac159ee66785fd16f159e62b983e9242d59de0658c60aceb489c6bf56738bfa159c1e19202ace310cc21a8889194159be1bb8c60acdb1c142928722acd721242295669a81628da9fad3f504254bb6292856525d9599e3d580daaccb4604995566387062892b30c379287d4fd69fa80869bdf295c6f78377146d5026abb9408a7330dec9cc5409a81206226f7ca571bde28dab2fc0cb01c550260658c1ea7830464a0452ed8dd6453a5c7c5250afa21bc43487e52781036e5c78d23161e597cb3080db25da1b94b318b8f1a46597c587966101b61bac976c5250aca33fc2be886f025211248a78d1d25da53ca06dd65f171e348c5879661025214942b2853d01b6130c5ab86e50afa21ac437918d109e21a439186fd09ee13cc99593d11a29036e5c78d1d0dd6597c5c78d23161e14942b2857d10d621b44378877231a453443487dd083e133c07b83c10e461c8427b85f10a7a11249fe806900fe01e4b328cc502c6036c0c15665933a267c1a9959ca7fb10b49fe842aacc74ab468e5661990a14942b2857d10d64634a058c2aa5db14d40869609078246d4976815b0bfa0bfc5c3565f971e0652b2ec3831855596e2e59478acb31c14391514f8786453c2be56578936127c1f484beacab03dc97456538aea1d6c8bd833eaca307148935649897e125ab23c4332221528e8e084e2971f06345c754018dca4ab26f7c163273d2e763829288971f2e7459f8565140e))) (q (ReplayFast.packedGroup 6 0x297406687010f52298c3f395dc91a70bbc22488d314be13042b38a3914b22ed452383530eaa50842f886eb05de147c380871f11461f9cb88542187d2129c29b9421084e173cb848772976b1c042b7816306f61d2c44d9397018622ec8a084330f8528e617788d314be1ea453187011769234e17787a914c615c438e84c30a5e5cc452c944109ba5c6cb998a4702d21d542b08443088228e4b8887d5112a5cbca2088d111a617c42fc963b142601a4a18807b0212567251cc8d111a60d6c1c0833d2c4a28e2b99c52f09861c0446888d32936226c9a38a39018604548a0932b0e265852b98c2ef0f52298c2fb870124ce22ac44c972fa86a289ab95c353227d590e2b39642ae231c0492396172e221df2966c16306c24b340c3571f819a5772980c26b04d21934980571d8a8a150c0c39131272d4fee8e093fb07bd5c661b780cb073e585c4135633ac660622b86c343024649029acc4cf10be453442288a526b15c1e2fc8720ae0b45c439155d7abae1c8273cc36f1cf15bce3ad96532d630cfcb35c649088d57a68b08560abaf0f042f891e2a7b3048cb1c531f90d24efa73cc36b146d225e06680e28fcf0e0c51342ef8f2e0bba3f1c2d70a2d1016297927085df1124aeb8897080a39e4af4875506a60464b1c82ef0dca1dcc98f864d023258e429b81690ae2130c8cf95bf0ac203dc1e0843329a21f843f187e7231a212444c84510d5a151433d818327b2030c8a28c5285df1124aeb8897080a39e408c963905de4c7ab16c53707d2129c21442ef912e046422495d7080a39e4b169639181e575c0b487550ae2130c2b084050a5a225c08c84491cf257a49c4963906a6367cad58b6d2cd603dc08494d105de1f843e484f3231a213c45793d10e42314c2f8972aacd715c4261856108661374a2085370302467cae880a9012e1bc41e091812c2a314c06693d901c658a62a29623acd61f5ab0ac4412c5216aa73cc75506a605a408c870106de5ac4b1196f30dca228c3f087732c2a39e4a6885870be201a407b842b22120602894c3bd2251101644b9705023222dcb1c931f023222dcb1c840518795c1644b8119116e57a644b81192c721ea463253fb8b9609aa98fd22718b5225e3cb8896909b1f744264897ae3e5c1c98f85372e3a575c0b4811908921d54b9787012e1a5c641f484a72e0a225caf486e50ee61934b8493fb284157a608c852d05de1c8c07b88ad03021fa409c80692bd2010c214572fa44e3482b8fd31f2882130cb8e95d702d215c4224871d0eaa56ac26e8d9f0ac25c7cb79835b067e0cf40528649088e5894aac572d815e026ab12c2a9054e59fcb128310ae3f575cb8e931f2e3e5c1ab93c37d185d5c7e0b484c30ae21d542b084331b3e56ac08c972701ee0424a6887e10fc64634424972d0dca56fc3b983c10c9a11442a2971eae5b0464a6887c9115e1f84427918d0a5a4e241778727171613cc2f893d31a325cae2219430ae4f05a426185710eaa158421981812ba202a41e08c2f0196038c3ea87d7231a21240c1854508a55c36066970cae0f5c1cb8e95d708925c9ab94d40b185d5c9e0b487550f5234acb2e96f2ae47193422a531f8f2e5c8cb93922719f64c7c6905727ae46575cb8e875502d204642249721022203dc2028d030e025c9ab91d5d70eaa5c740b497232e0f1ea4b83572388925c8c380972101ee0444b93c2ef0dca5c96adf8bcf0ee55c8e3d48d2aa63f17dc0388701263d5c860c0852f28da5af2b8fc183019630bab8ec3532baf575cb8e8797023258e445b8c1eae3b58c4aeb570d8d02529c42c88550fee22fc0c1854b2759508625383e90a6e5084b1d57098b96170421357058a5a21a43f28725027217c4034963aabaf5c34aeb87971991575eb8687012bae330408c852f0e021124b84971b2e3a49c40b797052de55c76380852d0dca1c8c45197052c415c6e3b6817b24e15c263a29708ae1b1e5cb865719a44e3442b86c16302321c749a392271a4214bc3d48d2b080a340c9ec8d19094e5c346178377071e42f483e90ef2e2f080c188570d8a5a17c408c963b00d204e43f0918d2e194fce43488430e4e4fcc1ff56b18a5a1c041b796b0ae2b0dbc1b58c1eae2702cc8c05711818619ec8a2570fa31e038ab86c83b2aed4e4e68193931a315c2e3e187eeae134ea4608483b86ee30ba202c40510760f0437295be907714b403885f7027220ec3905707a44e3472b82c383182145ee8bd88b28c47170431155e1886a5782b6ec3612db95be61b796f8ae0715740c0528387224a0c5ec5701ac723022b7fc36b06ce3022b7ec1192c715beeb1c8c60adf30dac63056f78eaa0d4c0b4835b067a0aa44cd899718520e0c693871726ea0d4c3aa8169067e19142ba84c32ca61584459844717a65bd637c86730ee55bce38081190a5a588445187e10e4604dc37280f72de34cd43b95621a31a491cb1056ef8df219943b956ed8e0a14b4413882b103221a43f282cf26760b0409b56eba936320ab74c5f70d5d5b9e068963eadcb0cec0ca56e38d425abcb70c1670ac15b7eb6f8cc306de33bab6fc36106f6349ab6ec36718e55b6e2af8180adaf5b5cb6cc36b06c23062b6bccc306ee30a2b6ac0412d055b4e8c096aa9ef33de47e99099057a3e0ab68c1d307de17a424f56cf8bd60742b66c5970b3e1892b65c5970b3e) (q (ReplayFast.packedGroup 6 0x13dcb1c4ca7873e5c1441584f709e628e6434963915761c842fc8b84914b147c41983870fce1d6c0b487170a7a56b409484590676112445295f323360a9c51c8b9714d6475407b810b02f605e491c9465067e5a9c27b82251b5658e40578baa94734dd43ad81690aea075451c8e1926560d4c647d6f30ac128e635e829a914b159c28f8833070e1c5c9ba867b0fce116417f8b9714720f04267920310b621848a685f9231a213c41888a5073e578c1b584f726aa2e125cbc833062611643f381310f2a2e5c1448b689473147c33d883308b228e41b595d9170a0334a53885110b245343ee841f01c62ea607b80a914bd2e1662e8693189928e622c851f0fce0e7cb82882b09ee21a4b1c93050e4217c451c86bb18b928e60a9842a90672e145d48cef08b21f9c51c8833175235245c28cef06765b7c6bf856707861bac0b18529099e216c8c69677030d2ea65c284590fce2ea437292ad25052ea619d8b852dbe450422c4b85970a1f9c5d486e5255a52025d4c833170a352422c87e708922ea4b218d7e975314a42b383c3099e4534452872309ee5bea5c2d17308b205a441987e717521b949568b84975311641b787010fce112453e83431a8a5a3439188a3114a21a4923914d175215b46538c8f0a864b0a6a2d4f32c1204346a251738fce4fe422c97191066112437595f722e64c9cafa8c54a2e717f48b955f7ac8634fa9fcc45926b30dbc8a05327889257dcb218b94a5071bacb0f8ce4a39313dcb8251418e0222dc6e5c4eb2e092d5e67288ff8a3e5c12419c7e70a7a116441986e516ae23fa5c2c6eb1afe329c09188b693331c6499348ff8dd623fc6bf483388b226644194abb819a10d4b19499989d658e445b8c60932b131c389851691ff5c6462a483388b223fc39188af106220ca47fc4f70e025bea423c2552d0d20ceb7c839e88b31f9c19d844911fe1164275851f1a36043452f80a91852032c07187d5231a502c0c496f71905116619d935911fe0d4c22c879501b61f9c29e96250eaa11244198c830e0a2aec39148338a7a58940b4899b132e1c5c1c3833d26ea0cfc15382a90cf619144198b8514d6020c17f93c50216475461493fd24725a9c065915f013e372a22cc33b0fce4d6429e962511fe1d544ca89990892349c380914127f2346c261944129e604341e08a5f01525bdcb7587230e4213ac94196170312211c3fb88c30ada1df42a185470e8e452422c8d13239215ccb8fc23525d55bae224833b11fe45049fc8d1b2dee349c45192832c2d4fe619d8d270e02578cb9288a2a507032c61451418676349c38088ff0eaa0d4c0b4928319052aeeb8f88a291ff0cec66193f911fe346cb7587e7021a4d6429e857506765894094871714d645045c2885310d21e5439085f901b523fe19d87e726b214f4b128cc30a3e2aec47f8c829577147c19d93f90fce4d6429e96251986058cb978a6b01ee5b5c614841f01962aec42d572f8fce159c28f833b26b214f4b128b850f2a036c98285f91156480c3ed88990d62113cb2f8c28a7f30cec3f393590a7a58946618d272dbe4fe2b12c6e50dd62d5c68d53f98e964e5c45e88690e021c8c2758a9aa6b30cec67e87e708924fe4b12964326b1589619d93f919fa58949accd1b0ace0f0c37593590bee1e5469156258676330c67e87e7089214d45ab86e52c4a2e14afa96eaa7f30cec67e85290fce112469393f92c86346c2b383c30dd6133c42d972598525c8606583832c2d590e29a810d2c1251b452f53f98676349c67e85290fce112466196df0e964c349cb85fd117622f45c2914d103a4fe464195f52c86346a8a0c4c3242e4cac1f291411a255c7e8c6940b18515c468da815aadcb0d3c0c056258a5201cc2fe96730e4e346ca66c8ab29e62114a6656158e2e0e1c9ba55f58a6a0434b0491b52861577645188af103220c416782b9073556762e583da96971c145a553598a524d62a18c12905fe056aa10c5ed067d4a0e091928294fb0dbc3809241073613ac9c1882a94d704a404182ff22a9297e0b48353030128e629a8b570dca4aa23f3c33b0fce5b92469c0cb28611fb62fb87ec8fcf234c3f382ef0f2e567452f87a914721c041b78a6b2e3e0e7c53e882b10d2578a535c70115022a2406695e32c2e228a52fd59d0892297c3d48a6b2bba0d4c3aa94210be245cc5468a970a3e159c3758727240622ac1e087db113258b43588069089e039aaeeca57149e1c041b797111146578a535ca7114d61c048b8c36f22e2578a52fc7a914be57d2acec163068a4aa4ab386eb145d234e3cb88d2a863033451652a982c60d841a293ef09d62d6a469c2ef0fce234c954870106de5c64a18971f145950c6b8c87a914654aa617787e711a64aa43d49430a5530d840b18345224a587c5ad8827150a13d44279141886a5a7a469c79705de1f9c46991410f521124954943106de5c445aa543185de1f9c51cca39152d4aa65388a490e020dbc0b483530eaa0e7c45b9721105613ac088886925525c928a0c36102c614bc2618345224a526cb0f8b5b104e291447488eb14e204548c684dd2656061c38980c32c2a4502469c7e705de234a9f7c36102c60d148928b5b263e20aa5dac70127dd234e3d4879711a6297e2fb91730bee1fb451cc289146d234e54b971914651f9e17787e70f2e299a3f3c2ef11a6) (ReplayFast.packedGroup 6 0x2172bb9d40b182157a62b2857d10d646344279772aa3b5474af4485d8b56458442e5773886a03345d25771879653140bc8472aedf1fcc8c6885510d6539a9f4c0cb27d1526e63e949b19795db6a4d8cc8ae07133c26983c101ee5c0c239576ba85e297a97dd2fb1d81591629287010efa59143418a24aed30a9c07a5767a546347280fcebb1fe6075c80f55cb8bee572a962d2c511755d963759370aec71424093929aaec31a1c615575f87de145abaecc7d173a341abadc5fd0e495d663729658aeaf4a8c64057559a3a5a9c5c153038bf24c0a962d2c506455d4e2e591eeaea3036c685574f82d2367aba6cd2b2cfa3312ba5c3672e1d46de38b91b6ae9311dcba3c0472b355d160e18066ae870d1c1ce5741905e49a4a8d573f8e465506451954111595a96b528ceeaad351ec97485452ad120964128808ae7b137c9b99270ae770f9ca8d934b90d6213c9a55739836e2e42b9bd5c50a2d5cd6270882eae635cc44375733808a06b2b98c86919415cbe8918772ae4b3354a4d8c94ae1f0dac1b78c0eadff1494b7f5701a49a445a993c53d021e4c9ab7fc827105e550692392692a815bee0d1819f05ed5bde1a58bdea8bf0d9ca2f53ef89ee578a33fc36f0cfd32369f786e50dd64ab464656eba9aa1abab6ec6f1116947262fc91c8adaf589c8cf544590ee20c43f3481f8a4a0d9ca2291410576207ab69c0c3228d5a9e2fc86aeacf7068c0d08338acef0114b41567387ce10025bfc5fd16fd216642c87f7030559c60618498acbb110424b5633acba34aa648c70107063242b12c5f70bfa2e1aafdcb832e0e3472afbd2b90a2d57763828ca6aae33bac1209022a277046489d8182859b01841665541a8ee4e5a2fdc5fb08e54ade23592b6a99b0d9c09192cea9030a7c190547fa31e0392a32d70f030d2296452839aa8bf0dac5ff545987aa138a9fcc0f728b14fce0b191b8a7db0dac62d53bf812e111a9aac05f01a54c9e1e991b528da5374025531f90d6372c50652d38bfa1c82966c3cb29e54a0e2828560a4071efcaa051c9954a1c828b9c1690ac138eea2096d32c4d207e3828123059e207c934920d1c754506b2c88a3115a46349348e3ba232372e2a2857c9b5719bc05f8474994f1494a2f4ca18dd61c825cbd2d3115d2aee27593be914b22945ad4a398aea1c5c09493750916145a452c82b10c313ac98f483386d60e7a3f6c5f70a5221a49f984f324cd1f9e1b091248e4f058c1b09522836f1f9c0c781b688b30e04ab842d1a73232ea0dbc7e705a21b9495681b70e4e34fc419845910c233943f687951af522261a1956690c30c4c39387e705a21b94956883308b204c43ca8e3a8e4f1bac168433b81964b32168c1b708b21f9c22482d10e0a0d9c19d872710c214a439188a3115e2aec8c6883126860e6c0ae83431a8921869548cce8e4f1c9c29497048e4f1124afb433b86ce2222168c2d11b961162168c2d10fce06dc22c84490e4e28e416881b708b20cec9548ccf07860a24b6b926d10c11c9e0db84590fce07549548ccf2cf614a4b3980730e4e533467242d190660e1c3f38717036e116422482d1114a28e651c95f52d1a36ac62a4a39971a2da42948daa914b20cc0db8459114a20cc38b87e7070e0b4417f8b96914b0e1c2248795097e42f41b58c3726e23172168c83326ea06dc22c87e7089228e41b582d12c86329a168d673186d0a2628f8567099d06de45284590fce06dc1688289024658e4a4d8c1885a306dc452845905a2048cb1c92a918312aee9548ce49113048c382851f0ace4fb4aee872285a34aa463941b7914a11643f381b70dca4ab416881232c721bac62a42d18fce0a2637292ad28fd06de419875b02d20a2445287e70aea116465096ff1112372c091963916d2315404184c3288204342b081232c72252c4a4839f2e0a209c273918d10322aec0c482d1059e313406181b7053e0fa422195fb2bfa00826e5c8892dfe372cb804ca1914a116428f96ff2e0a222627b87052e010a26452845905125b741cf8827231a2224065940b259a31ca444cc0925ca3062144c459114a1f9c29e883302620c4c8a080cb06d658e4144839f09d613d427b8123195e209c4159671109e21a423f8725194217c43498889088612a4a239675228545063f391410dca4ab462a86eb228311640ea88a50fce0cec38e830b22825bfc6048c55073e1c140919441021a467c413968310320b3c1a9829f1ef1450622c851f2dfe30245abc7052e09229645284590fce2d5c37292ad0dd633940b18c5516f30d14ab34b57914a11643f38b5722824aa45bc8ce5021a29aa8a0c459255211645ab88a510661c5c3f3853d2b5a04a42ba833b12fa339426194f3242e4cac1e883e507d6337c3ab80cd086a11fc42c8831073e0d6c8a0879096af229441984590fce0cec5ab4dab86d635fe8e4963896af159c28f92a916ae2de453580f71b5630625abd2a909961c5c8a0874f0f220d6c60c8d7f16ad4506b6b8a38914b20cc38b87e7025214f42ba844902d21d6c1c388a5098604348cf932b0ac21db4b7948a590661f9c1898459026222943ca86eb1c7735ec1448c54914b20cc1c3871726ea05a43f3853d2b5a11644528ca7172a29ac17f91d5021604140bd8c552d4e0dac71d4ca794720dac62a4a39873e329c41584eb09ce28e26d5d3ed1aff))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c53e4a2d86de5bfc292815d0aba548c23a84a5224a31ba4b0c701113615dc07c8195102a14940bc817d12c24ab43728a2d11461c8a516d2472e42573c5ff49618f2a19fc29289612f061b9438f858092c31e5433f96ff0cd614944b0911710d61c7c92386e5272e1d143b9496198e25d0c5dd48158aee03e40ca889b0cd614943aa83530f2a1dcc372881512c2297c07b810d26ca32b24b0c0bf1782257eb178891919220ba38fc86b0e3e0324b0b48158e0219ac3aa83530ee61b94516471f8e021a94435886d10de463492397212c2e453443493970efa030c06680c50e3e152c2a187490cf6175c34481851122047c40a8c9f12be258426784d300661ee244dc0f91136535c52287952ed9291633585250eaa0d4c3b98a378dca4d6cb2c4a2fa22e21ac8c69728913703e444d87952159226e07c8a2f18d2226c3ca8c889137226c0658c00945f03e433583530eaa1dcc3728795215a28b62928a23a6b61c8a4b6d759255925ae261921b29e525569f48c0092a3502c61348c9a4d2160242bc61f084d205621d94248feb130c2b9843b094a1a44a8e47f18ae648fa37fc0cd109e46342a585471749199e1eb84de81f31eac07c465b8ae610ec2528691227a199c32d885c81f30634292879901f21bfc54b8a3301960e0cb90886b2e3a15f237fc1190aee0e5407c96670a4a1bfc38087f50fe2311417c93f918711fc638081190a4a1fd49198c568dff04642bb839501f2599c3cc85251aca48cc6c182f91a9a49bca6284370dca03dc6bb8b8f0a8a1fc221bc43b09425dc217cc07126bd03e6292858110d603e40c682f929ae5c8451185250b0221ac8c6884f05f21c0cb90870101f2063421b8169069a0e1437f84c30eaa367c19e82a9054e232451685730ac2110c2208815076a10e240ad44914511c0e06694048dff10dc1c2834d02d20be438080f90a4a160443588150eaa0cfc10a828b031a4a24517443785f21e6407c818d0a4a1604435924727325914512854324b50be63cc80f90a4a1604435918d031a29141ab879901f2063447585250b0221c444c88770fba21ac427918d05f205a41c28755067e0cf4154843709861bfc53885f7146e5ddcb2f86b1150a02a4326857314be1dcc8bd81110df20ed411282272cfd1bfe261835702d20e143aa833d05520cfc0c688e911d6137451b97772cbe2a14054857314be45ec1128227225e38ea21bc18d0a4a160443b87dd151a4a8c07b8a5f0152597c51b42f98a4a1604435918d01f21e640c68dee8517032c1c18683051503e608c87990a4a0be44a8910f10de21a442187e510ae4ba407b80f9086e1c04a6b87f50e461b948cf8c02886f443c43787e50a4a4ba407b811910d2210c42b88770fba10dc0b4834d030202a4b2f86ff0e06325499d87550dca5bc2381c531262e303a37fc8690986531464a931726761d5427e86e508ce1dca21bd10f10de1f9429292e901ee046409c806d00d621a4421885710da2124435918d09965c94298919f298a4c5c3728c9d18f225ac4b687230e4215940b187030dfe17d40c180c501be2194327843692a30be43cc8525076a443c435886f231a21a43f2923325d25dfca3080f7069a1c8c37288930eaa297ca17877285f304643cc85250aee324417c8169069a443c435886f10ee4634427886910861f943ee885725d203dc0c080a92cbe25444aa87010e461b9416482c7233e528c25f8fe492ab0d341c28c3d02d2060426194410a62467c76086e507761c8c37e84f30eaa4f4c6cf833f18a60264b324951869a05a407b8181298a545c05d8c3d0e021c8c37282c9058e138c1ea846b23863f9242bc071252a4fac09a443989ba51048eb42f9823214942bb910f10de21a43f282f90e024d1c3fa843925d25e1c3914439a69a4fe460942f98232443c43787e525ce21dc3ee886910da21244359409231a14942bb94a5269a04e4974806900d601b407b80f92f0e1c8c39086fd0e061bfc2f885f52f120be442b978b06ae598c8ea84dd2882467c76086f107760f04b4c91b3038a02a42d5965f222218bc4aa895108722192bc3c0f70dca0b24163919f294612fc1ab8fe4a94b443c43787e510d64634292934d25d203dcbc353f9a98a49bc07b94a4a69b14942fb858110de4fe49a64c918f3214946488169069a0e14887886f10ee21a43f287dd0eaa0ed419f92332f221c0439186e52f1e1dcca86889325d15e4697480f714be02a4b2f8c5aaf1f0ed43aa834d02d21b943b983b72f1d59a631f8d91045e520c52f4c918f32443c4359247231a48cc6484a45acd22912bc7ce1920ca386c92f578d876e084abc5cc4927d2336abc4cb7b27d22db2bc3d4c52cc733549f48c3ca8130d6ca0456458a4a16044359247231a37bcb22924b2cc550268c6811928115e162308560af0719dc9899516af0315740b88476aeff5dfca6b92e519d15dfe638929719595026b10940899235dfc64893e919d15dfe60b929718b55df633b9517143303dc0bc8a1926ed5dee2888066a71703349c55779819a500a94ac07125294e6e21d84a12caa11d433d939aaeef032c34294028ceb02fc33a82730ba611da9f4c16327d1595621d84a117a91fc606681190a4a57a40c18d650fe24634a7287e510d60f9c88b8d4d1b065954a6254e58fe6463442a886b29ca11fabbac5730d22) (q (ReplayFast.packedGroup 6 0x53cc1eb83d5017e470c05f809b29e611bc0be8171021a14d49568b8b0ec225aa5c5c50d1c5e04a417f943103da0e3c17a4b7796ee4e645c54b8182520bfcaab40e18a9a1c7c5ff812910e2226407c816906a61d546cf80e10aea1c5c3ca8387236e56ac9c7833f0cf619141548c6f14be03dc086814b2ece0bd42fb86a90bd23a843268c8c81c303e438e85770f661d541a9854d07ee2ffc436914d10d6213c07c85250cd61dcc37280e114be03dc086810b2b3651cc23b913d1a2210cc9c540e18eaa0d4c33587730dca05a46cf854d07ee2ffc43b87dd10de21a438f80f90e3a02a40bc80b5017e02ec645809b0ee231e4010916f227a35dc39085fd170231fc06683fd01c135de09486ff00ee070c27f950698f3165c2d486fa8ee305a464580bb017e02d41a987550cd6367c29a96512dde25ac01091c31c5e0a5437fc077286115365ff88770fba21bc434886d229a21ac8c6871f01f231e43b88d7724c21e545dd854d0ce31bac5db454da31a149496d95fb28e603dc292918d25b657ec54283c10ac6130463a81630ade19c43b78477086610ec2a686ff25cf34549828b808ce314940c0855d02ce57ec54283c108ee19c432f86770462026c14e81af29254b6e53580f728e62ede5db8cc0a4c335dc3a7871f0e2e15d43b880f910d646345ff812910de21a438e817902e205f405f879501362eec29e8a6b053a48fc372877308de11b423385050992131c2138429056655d40a982f2a47f15d42928c7506923874bc290729aef1dc407c871f10d6463492388770fba2ffc63c886f10d221b48a6852505a238ec2b186eb09a62a141e08d7701ee29ac91f866b25b535de29280f910d6491c38f918d10ee1f745ff8c790ee238ec436914d0dd62a141e082d10a7a21bc434817902fa29ac6bb855b225e48fe63a93991a564c145c54c7598ea3312897c66b095e11c271dcd212732330263fc86f10d221b48a68525150a31fa6bbc71d0aee35dc3d94def898e1bea6bbd247109e14942b7866b095e1dcc372872118fe17c42608563150a0f0489e8471084e10cc1f28c6b9aca058c9cc8c6b0a993596b4f8cbe85a30b4468147718e3e2ffc094816906a61d546cf87710aea1c5c3ca8387236e56ac9c7833f055219146378a5f02960bd4648c5e91d42448c646c5ab08761dcc2e7847698df1d548db838718dd1dc607c886b17fe21bc434871d0aee323452f8149021604140a687710f6531eeabc917a8ee305a41a987551b3e19ac3b986e518f61dc42579129085e17c43904c8d82d20d4c07c871f10d6463443b87dd17fe31e4437886910da453438e857702f202d405d87b319161d546cf85250cd61dcc3728c7b0a7a12bc894872118fe17c49d28a8499170a9cafe4c7fa7c2348263dcd032e42308263cd4f3079631e45ddcbbb197531e6a7983cb021a05a452f8755015225ac2b9889719f131d69828b7698df05a40be80bf284131ae37f8d1897ff03e490e495f82f6257a5dec84310d214d497b4bbba7d230825dcd3e918552ede9f48c26944701e48aa481580f2008238fc815103e1c7a4b6c6770ee51c7e29285810aee03e40ca871f102a1494435886f231a21a44b6810d170625424b6c70528921494437886912da4c0c435918d25ca288c5c1c6eb2cb1288e3828cc1170633ecb2c83530eaa297c04187250dca17c43b9846f08da10aa38fc8150e0a1c7c07c92891a3a14942bb8195255a1b945114bb38ac64d224afc47908ea136c9f8489b82d25b9240ac89b102a15dc07c81950a4a257c07b810d02de160443b8831145a20cc6034a2d8cee0d64bbe88a70ab652ca4afc89b017e19dc1ac88150aee03e40ca871f0a4a545cbc18a5f2f021b941e0858110da21bc8a6895f145a2a149548c7092bf4aa463a489b902a15dc07c81950e3e14944af889b02d2160443b88310fce58bc5d9495f902a15dc07c819501ee0434292858110ee20c4951962f1775226e292858110ee20c444d852512be160443b87dd10de060405480e3018603345de85250b0221dc418886f10d258bc5dd8bb9228e1bac9ab8bb6977b53cc95694c5145a0f0437287552a2a25ac2b98c8a92bf14944af8bbc974b22441d04a2da9e64ab4a6283c10dca54546468c6a91370d0c1d048158a4a03e438f8c850b0221b48a68577032a21bc5d28bff1902158c37584cf078221c444c886b248e25644ad881518d2058c9cc8c890e9e226c516978091371494642858110d621b44378bff190213042b1881518d2058c6379247273232243a78575113606043b7847698df15bc219843b0f861bfc63f4bffa9e64ab4a6283c10dca545463d489b8a4a160443b87dd12b2256c05480b5017625ac44d48158a4a160443b87dd12b2256c0b4875514be02a405a80bb01c6033463f8573087625ac2b08815099200825d2c0f7021a5d5a542c563099d29f61b0945e948b10ec941849e945b1934338865f0d5a572c95c867b18f61e44b2a835b2a4631fa44dc0e3102a03340108c7f099248fa40acc851902445c43b88710fba226407180c3019a31fc21d83f1228e49842fb8c7a8e3f226c40f871f113615dc07c8195102a28b43ca89610dd632b2516d2ad0dca1e544b0d2a918f11c7e44d836f0aee03e40ca88150cd614944b08a2d148a29f488b86eb0e3d29f6b0f8c70948b4ab408686e50302) (ReplayFast.packedGroup 6 0x1c042199392a7170264059809701360a54acb52f38a4a15942be886f10d242b4391513d8a4a4e2c6878701255a1b94391913d114518461a9875517fe038407c85252c864e7c2b2857d10d621b4923884922de1c043089397194e1b943b9864d0cda5cb4979461181f203845ff9643273e45bc38085250aca15f4437886906a61d5438e83830e461b943b9959d0c2145be8b78d028c2330843088c26a73f590c9c5cd07222e44f4435531fa4fe046429287012c424c7a9c1cc132dd2306a60ac36b06c230522f2c5e50e354d6e29e95ac92ab15942be886b231a2552981cd07222e21ac8c68d7698d314942be886b231a4c0ca6b924b18d14d2665e8d0f2ab6341a308c5650aee453c1e186e50ee61ecc36486c72109181e3088606a60733249728c88a5ef597c61048478082211a970c36b03114b6e16082cea5a70ddc63445ed8eb605a42ba833f22f617b42839374a4c314942b2857d10ee20c491fc36f073d48262b2937f27d1467607180e5004a46728edc4c30a6a4cac6a2516fa5da348289ecd0f2e42308a84dc75b0aea05a426194f32136226a4aad13d25ca255289ed77318d125464a88c80a13715841e080a92c8d4256611940b18f935de61193e91979181e30385aa9acb0d9c1cf4c919902535c6904c8d9a1e535c63e4c7f808600dc21585f10e492fb6093815a974704645ad43f9a88a1602070c5250b020384a22852507f2160238fc76b25590fe61fc874f0e3e15dc07c819502520384292886d10ee45344188795174603dc0bc810d02f6052c0b7814d2b5a31ac5f686770ee61b94a398833182d31ae38b95f30e9e0e1c8db833d067e0aa417a864519212e8e38f80e107f221dc418879510de21a4435918d0aee03e40ca81290a4a2ef41d0834318d606040ae816518f2306c5d197830dca46bc391970724120bfc5af4c7986d64e7a635c0bf17db20cc5d14bbd98de297a5d1d62f17452ee633b8270919313148ed469187e64f721fcc0f90e3a15dc1fc87b289a733cc37592a326ae5c1c07b8bb887f31c7c0708bff0d220fe45f6866b1192445c43b88310fce03845ff869107f219ac38f8bed1192445c43b87dd106221b48a685630a4a1bacb1784d3150a2f2407b83c106b22ef2464c52519d223240b183610fce0d140b28105104e22e4afe88210a8652025f6c3530cd61d543b986e517da49542928d7f18b52fb638e83530cd61d543b986e502d214941ad836b067a0aa437d85cf227a316c2b1911710da21dc8a688310fba134c07b8a5f2a2e02a444b962f17d92ef6bc0913d0302338c05488969193276c4eb8ce902c60d84a918d6d0876129423a80b5017e02ec0108bf307e259c4ae643f981f21c742bb83f90f651bfe46488c087f303841b796ff0d220fe437f86eb224a5c6460b454d829208421fcc0e10cd60dbc38085250eaa0d4c3b986e507f20d4c33587550ee61b942a64bb999aa29ac5bd469181f21c742bb86910f6525ae4b58a5e8ee302a4a4246918a4a160438f80e117fe267433594f307764ab42e786e5259a130c07c886b10de21dc8c6884f10622e2c5dc8771177a15cc21d84a50d2211d40b893cd0fce26225ded2a919c51dc608681690eaa297c05f877112d615cc5f64bb990d20f9c55d93d0971721bc4348abb2c7230f24ced2ad0dca1bfe292870106de5cfa2a6c7010a4a48021fcc57d0a8615b41ead383117908269198ce881c314942c080f910d621b4437918d229a2ffc2a680e107aa08241fc87950d5219c41fb85250aee1dbc5c083c1150a545468e46a98a6a5c6a1fdc5e70d390fe610483d501c215345ff886b231a21bc38f80f90a4a1e541fc867101f221bc2a683d50f2a21a41fd96250e410fee29280f90e3e21bc5ff854d07aa08243ca83f901c20fdc438889910da4534435918d0aee0bfc5db8563150a51ccb8183c101ee12f40c0843b02ce5e0432686770ed2026c14c94932d12001403e80d30ffa127c33d83fb177233121fdc5f70d510fe629a94f3021a0f5c5de95ad030217dcb12816702ca26741fd420987aa1d3c2ba80e10a9a0fdc5ff886f10d21c7c07c817902e205f405a80bf017625ac04d82090dca1dcca17846d08ce1f4c6f583f59c9208dc705420981361e543a7871d04120a7491f42098f2a1d3c38b857502520bfcaf9829907f21dcc63c86130ac210ec23094890412426c0aa80770dba145c37d859107e9184e27d84c907f71bfc01043f988da1dac86443d581c21534436914d10d6491c07c85250e3a15dc1ea8e3b0dd62a14a3983fb0c260fe43d94b8188ee11e421d84bc87f3491c71d86eb0782158c260884f0ade19ac89e847708f210cc3b686cd0da642541fc8c6a8c2703dc1e0871d03025e0433587b287f72ffc38f80f910d6491c070854d10de21a41ea8e3b0dd64b4c5bb852510da4534a398a8510ee1f74427871d0aee05c40be80bf0f66026c05483c10cd644f41fd87730ab611c436686d3212a0ff483d834925c232fa1fdc66b0ec20f0489e809b01ee0fdc292871d18fe2e048d786dd2342004426486fb0b22184c1fa8b8b09fa05542b0843308c20fea5c5c1291716145a1fdc14107f60ff46b2834921c131fe37e872287ab03e4435924701c231fc2a68bff10de21a438f92ad0a6a53cc08683d70dca0eec9698b770dfe0f54b8d91b298ff26949cc897087ab))) (q (ReplayFast.packedGroup 6 0xef406984988fcf213c8c680cd0ce306240c384f526d10fe608c818887cb15cc21d84a525064dba070c52501c206143a783e517fe0fe438b8795102a19c42b2857d10ee21c441888990fce0e841a1881f10660e7c1ad87910cf64e0cb538fa116be193417f8a6b0ee61b5c8cd481f9066306a338cc150ce1205629280e107ca2ffc0c283f90f2a0b443a791b70cf6207c2b2857d10ee20c41a98387271e0aa415381290e2e20cc29285650afa21dc418962f10e22264437886910da45340b483530e9e0cfc322867b271e367c2ba95ab0e3a15dc40a96a707423e84b7486af0c9a17c43b9918b0df616442e7869d12624a8c07b82c314be02642f680b9049e00847dd8ddd07e2055c28b493196ce30d4041853d27f920562bb8c57175a4bb437592a30512089461c872101ee0f0429e85f114be4ff405c8814903f14942c08877106221bc4348833188a310437592a32bb24d5c07b8b6514d630c2338c525073e209c415882f225a46344349269157615f488b86e50a8a4ab40c380cb18810fe629287950ce20fe42b2857d10ee20c43f3945f073d0fe640f852507f231b2338c81f0a4a19c42b2857d10ee20c441985250aca15f4438889910ee20c40b483530e9e367c2ba95ab0aee302cb17839f17420d6c9c7833f044e24c49ba867b1f425ba435796a70c9a300c2f88b5d0ee614f404193fd24421b742e78bd3293924c629285650afa21b442486fd0e224a24883909b180d19c660288911065134e2928bb287cb061407080f90a4a15dc5ff84d312620f944a885650afa21ac436886f231a45344348bb70ce24bb420f8bbb01ee29ac3ca975118ea4c149f48b6092a34c0c1f2c1290e2e15d429284c3255a14d408686e50a2e0f944a885650afa21ac437918d109e21a44aa8a6b26562aec3ca93d125cd255629a85770f2a2eec3f6975092a34d4c6bb493181f203840c28bff09a614944aa949a89a71d3c2ba85250aee05a41a995ab1b3e134c4988795070e1c5c8db9751067e19ec4a885650afa21bc43b887110d21f7444c8961133a1bac951930501ee297c53580a92cbe2d824cecc272c16597c04d80a92eaa089452f82ff23aa48e24b0c5250aca15f4438889910ee1f744b092ed25462ea497b4961add233ea4a8cd07222e4a8c43b80f70fba297c054965f184524c6292975d0aca15f4435886d10de21dc8c6914d10d21f744a886eb1706107c60080f714be02a4b2f44d382d21d3c2ba85250986590c956810d05a215843728433126215942be900709a524c663e909512625962269d2fb14bd0b462ba81690e9e130c2b083531b3e56ac1c38717236e0cfcb2996f32dba2f4cb7a88b2830b038429282d1030a26745ff8b7716fe15942be887710622e2c3f385250aca15f4437886910da4534435884f231a14f4674881f25121bac542896109ee13cc39083c109a64f442f891e319c52e2e29285650afa21bc434886b109e463429e84c3255a1b948a087231576258437e84f3246204a499593d119c52dfe66d92a90dca1bac9568d5a96ef14945bb85650afa21dc4188b7f0fce33549768ce896ff14945bb85650afa21bc434886b231a4ab437291410e422aec4b092312bea2e2c2fe8b7a96ef14941fc8cda933b0b441b78611adfe0e7a0c2c0f90e3a15dc3d9852501c20b445ff861116fe06145bb85650afa21dc418886f10d221b48a6886b109e463429e8c4925121bac27b84f305121c841e085f123c658e49e88c52830b05a41a98525255a53cc08686e50782297c8a080a9133a15942be886b10da21bc8c6884910d21c8c55d86fd030a04a48ed91492c72314a0c2d1112e1e15240c2499d8a4a4ab43729141193a04a42c092ad0dca1494437887710d21f7439188970dfa476c6a9461197fe2dfc1a9875505a20384292870106de5bfc634899d0c2215942be886b248e585c3be80c30cf648f41cd87230dca1dcc3369289069603345f34c698a4a55025bfc2d101c203e438e857717fe1ecc1a981691a8a14945bf85650afa21bc43b88691062498462486eb25da2e2a624c3530eaa58bc5f9866d0ee6316c3728abb2c712dfe1a981691a8a18445bbcd5b251213dc332d6391891184638092892e3231021eac0a92e450b4607080f90a4a15dc5ff861105a214f41ea93490aca15f4634886b10da21bc8c6884f248e45344348e3b0dd6107c14480f7078229ac5bb87210bf217c43918abb2ea213cc38091e30cc90f56168853d0a4a130c95686e507aa15942be8c6910d621bc094918d109e21a43918abb0dfa13cc380932b0ccb4f4468c43d58a4a32f4687870107aa4e62168c2d1269245bc2b2924b19764bb466042d18a4a4ab437286650aca15f4634886b10de57d4923886916ee1c842fe82d08ccb149465e8c8d1a1e33dcafa8b7f2619184607c871d0aee1ecc5ff80e101f21494308853d227a15942be886b10da21bc8c6884f229a21a49798c910cca13dc27987011a424f443758d192bae0a22332c3530eaa1c8c39286e50be21dcc33686650d8e31fc0a49479085531fe29e83530eaa297c5358c7f221250bc06084270a0a4e2a648d0ad25123242979c525227a15942be886f10d221b4424853d07ee05a41a987551b3e130c95694f3021a510437283bb0782297c05492f3191629acb4187210be24e2c0108079288e036439184532292) (q (ReplayFast.packedGroup 6 0x1d546cf80bb031a03843c985e90e2e0e1c8db919d067a19ec43582a9109e44b468b843b0fe21a5c2618bbd2246286468f45e9990e38ec8ce456d912e19ec1a98755017606340b487030252207c3d1923d0e1e0c0c34f85e90fe20d6c4ec856d222e546c2bf8c5b1b06350c2a280cb0942061c71387f30532226405f939a8adb225c2b680bb0e060d4c3aa881f0f461c3c1818169025217a41ad925293b3301c4358d1093ab02fc33b8474903f02ec0c6856d06a605a42bb8c7f0ae656ac32d87b28e0715b40b4875506a602ec0c680e1250648f464f465b88761d546cf865a8adb225c33d83530eaa02ec0c6816901c22754094881f0f4648f4381870f060610ec3f885e906b628bc4ec8d21185e445c065856c945f1f544358895222e546c68e8c2719f6597c054939a93b3491c472877b0efa276461345e9867e0bd42f48ba6903f05a43aa83531b3e15dc69689a3233610ec3d9865b8cd6129440f865b0ee6173cbba49d5912e19ec05d818d01c2275491e8c45148a34845178c88948b291443591171aee32042a2854312ab048c4aa4a45a48e30c43bd877d13b3152c27b909e93ab1d540b48d2d190e466c9d987f110d6130c88b8d1e912f0d4c3aa80bb031a05a48ed91330a7e1e8c91e8ca502521c3c18188970ae610ecb2a8a45018649fc1ad89d5222e546c2bf858118ea350a4eac0bb02520d4c0b4844910d621b443b8871231a491c8a688310fba22640c4818709d6048408f85450a96058427889d52efa27641ce80e52dee01a40ad80f714321344326941493b331f45fd49d593aa276489e839c912f48f444b9117195a31a46b68d118afe31d42c04cad86de4fb244bc8771062225c656839e91cb4634b2588e4995b0dbc1b58c52912f21c444c88770fba21ac181870f247a0d4c3aa87a30a7e1f9c1b7836b18b6146c63288970152297c07b92f126c9329691e83530eaa05a464fcd11194a445c6568c691ada327c3838123289e15fa656c36706de32b2652c8771062475c1cf836706de32928ebc86b2e961f9a899d1db0eaa02ec0c681690aee475c63fc0bb01c231fc88b951b22660dbc947528da59a34ea899cd85259a353a63fc0bb031a0d4c3aa80e10aee21dc63f8831251a03dc0868d6b114e1b9489987b2a51b3124b178bea98ff21ac3f3836f18fd4a0e1a9875502d24a349418d119a221fc2941d28310d6445ca8d928f98d234ec9668d6a98d3033463485810a8a15042738187279e5a7a941c7e725054a361b3836f19714a0e6bc93b31945476e1a98755017606340b480e123b61e8c91e87030ae610ec3f89655148a142428380c31a220c0c93f835b0ada445ca8d8cfa8adb02ec0c6835302d221ac8c69247030e06242a584f70ada3484bbe82991c3149fe19f82f524c3027c9aa4d1196ce55ea381d23d0f461c0c43591170afe34746908d110a8a1504340858110b313ac42c4703a31a491c3818d191a2a30941c1964b24b51c0e427918d0fce58cc3819777185d48f60869284a3b71d540b485771a5a466c8ebc3e50f65466e8cd919da22e546c68f92cd1a01466e68b886b0fce0e0c616516f8a8a15fa8a0c36b019636ea89ec34b233921660668859090144b606695a5215944463ad857526ea0d6c52280c32a7615fa856c0cd18d215fc1ad886b0f224634427867b2805426e8c6940b18a1425634983e4a00f0d9c1b58c0c9c7721ac8c6940b185935de6188c049aa74ecc6024c9187ce5392646c66f08ed31fe1b58c6698fb0d2c1ce4c7b86860e7263ac4eb09d2513a636c1870312152c2784c698afe1f9c4354c4982d20d3ca8b4c0f86ce0dac6074c45aab25c9c6444c319a424ecc64040bb817615dc3cc819498370e540ca4c1590d6301e8c692470ef61df42a595b297530dbc413882f225a491c934947709e12a2e1808742817715dc05d8194945b09bc8fa826891cb491c8c6838309e2506a05dc0bb0f4e0d340b480e11532301c07b88e51516146c2b19365284e1b945218755145a0e143b99669067d23960708c0711ca239c54c834d02d204440848755182a0e1419e833f183619dc11282270ee60ed45d44c1b8eaa05e41a68a1f17421d541a68169070a0cfc26183b718f5305695f8a42980f0d340b48181015230545458c07222d3056a628a6f0a461604603c8770fba597c51a4c0590d615fa5f3d40b24b215fa5ddc0ef2d452ede2bb8bb38f4e065209bc5c70fd502ee09b80ba826b4a3409a41378a4e046407b935d026d2ea637886f923ae48825d0d48b29da1dca05dc0bb023205a40708577032a0d340c08ba10f4e149c6c2858102024a3a5d0c0a9298a4a142938d4f00e253dc2c040bb96ee05a40708577032a0d340c080a901761e9c29381190b0221ac4378877231a213c3f287dd026e04046c082f91a821c0c07196d31ad502ee2bb819502d20d34a8b818101762e845d48bb3076a0edc8304bb385862eb61da83b71f752ea6293935d25d12e86a44945923852e2e1df83bb08ed2dfe154967e96ef15dc3d5819496cf132426382b096cb1dec3be854b09ee13cca164b618efa13cca67499d81a24b823f0c7e10fca4634437899c96bf0e0c341927f0ef62304934920d133b442c2a2931a92c3149c08c83810e0e509c93f8545141925563838a0c92a34b8c46049318706548240fc75f0d1a0f9240ac0150036) (ReplayFast.packedGroup 6 0x2ec29a1cab50f4a2ebc0c892a1013545ee0b4833322f51eee31386250e1e1eea655cfbd29224092449ccab11265a6a7e4c2c51f914c3615d909aa1333f4c15f9098a61307e48de53058042481cb4253038d1a2f520abc157028a145a97bc14f25ed4866014954f243244127acc1f51eb14bee12d94eea5ef00e4100969c82a305440e552f382520bc2270c4e909c14bc6927857ca5df0d8c1cd52e7980e209a970d3810b554a3603281ce872f0d941cb91cd25194afe2638bd282ef0c1c0bb4b51868a2d42947c52526f6573a914c827175222e492391d989d24bba854d1a32451328e651881f10d53fa6293889107353f4609e8fd09fc7052c7e8c0ed02250c7e1a4831e9f2b0d6414c4f8fa3b24d0a7c0d1b52e7902de05b80bd00413dee2e283e09ec708d433c415185c205427aec5c52d253d6612d81ae911f18d411141d1911e074403185169da73d647698f7b058a0adc7c04f599eb23d747f482c11f953d7615c82c71fa13d667ac8f5d05763d8a7bdced31ef60afc7ca4ed385920b0c15e90a89d9b003c00380849d8f3b347698249047e3b1a0dec1bd006200d47c741bd9eba00cc7f1415982b210940454001837a0004110528d81a2048c0c4527d8a5649f2941c86b248e4f0a93fc36f0bd22d525ecc70717b114e629c91f5a7fa12fa8edc3eb0859475e2e793e68a7314ec29c84bea373110424f51b784d61dcc89f875304654676292945ca337201c8f985c7085945be057913da22a44cea7a80e2a25b47d413781aca2471b741574dab887612946d551118b6621ec1e28837100942ee10081530109227604f82328fbf22743ef4c8f8eb615d464750ad89d613d420150a18c8e08c284dd0a1284642ea7c1d2b52492573a7adc84f248e120271dc49709360fc40694dcb807606ca5e6cf5b05823f7a44ec89d1dee090ca89489d848a091c77647df9f8a3b2412495128a8317ac5e644e78c8e08b2081c7df020511f644a889d109e49a42bf85810a82139c23e4d7986da50da6bbc365073d35b69bf940a9ad71c5c3c844818906120427993b499171a1cac74859991621ac8b788589a2306240c384f509ee15242a58485253a1dfa648c86b19211ee61dc8805106e1ee405583c499f70024003832904a608c42d182b299bb0ff41e24cd3865a1a82656c2572d1125464a8927699573e0c7c582c51eb53296439857e98ff0d4c63f40b18c7e02c263fc755280d31d61a9833e98db0bb42ce87132d752ef60b18361030d28be1b78c6c886f03841eb8bbd086e31d40c680bb2a36445c63f8ca5103e48f43d18a2e994b340c9668d2098ff32ec9668cc098eb06348ce4bbd98ea1e4c5de4c6982521c3c6344bbd90d6463463f93e9177a063440f8c2e98ff31d43c980bb177a06346648c7f10d5327e33b8c8186b21dca63acbbd031a21ac8c680bb01c2331c9f48c2c98d30c0caf94c5186c2314a1ebcc510f2631d40c68c5101760f5c6348c81222e327c651923d1ad9328e0b1874b2612160264fccdd259a546c6654c81817631d40c683d718d221ac43b88311902449440f8d18990321dc41880bb18ea06341eb8c69073e32fa636d247231a31b2634cc6906f60d8468c4c69997e0dbc671467f99921a0466243d798ea063462880bb1902445c33f8c6906f60d841b98d2107ae322233fcc81222e31d40c68c51017619fc63483d719d20dbc660467f831a02ec33f8c68992306240c384eb1b95320663a818d10d646343f38c8127d24fcc1b08c2e990302ec63a818d10d632043f34c8b909e4634bbc4c81ae2a332463fc5e918210f5e181870f06b604a417a82f10a7e130ca7992ad259a04341eb86ef0566056c0088089038a2914b9b467f8cfe11646644c7598a210dc2bb879f032931be3f9976f10aa139c24148598afe16042a0885898a32ef40708c7f18a2445c6374c5198ea0384435918d27d2314263fcc5318ea2ef40c680e106c20ddc6164c75977a063405d80e1198e33840668c750fce21ac88b8ce7259a334c2bd88970a8a061a63ac36b183931be6b5951b251931ae1b78c538fce31164358c68977b15dc5de4c318aee04c45dec1950f3210da146c67f05192ede2ae939496ef146ca39416b82d6322a542c51b150922d638988b496cb1494b464a878a3a518a522d55128e1286632496ae93b314b49c448e586f6058c06691b92a32539244bc523019a3242388c43d0c9517a61c188e4886f2edc21b456d819a314a21bc577086e1c444359117150e160221bc0bb01c22ddc388886b2a3617a421b88970ada1fdc461910f15322a0c54a896b86f603343408b64912f443c52a45e9a21e29ba2b6c56d0bd11c468c680e10e224fa4633881f82c6491c8c6874b2b6d1c4607080bb231a295467a8119283630722f4cd79252e2a0a2b6c0cd02c646e40c18119153102ee2b685752b560d4c3ca80bb02d21e4c2f48129177a31bc0a58c6a8bd317a42b685752b5605a43aa83531b3e02ec07087110fe21324263881f0d2e448c3b9878b2c05207e0b4875501c202ec2b685e90e221fc4283843b0aea1c0c1a9881f0ac6445cbbe911110ee048c418962f177d1c462ba87030eaa1c4440f8563222e42b4435909b1945207e65593d918b11c462ba81690eaa0d4c28387110f120cfc19e917b220e3122381c75502d204344b545e98ada15d4ad5835302d2)))) (q (q (ReplayFast.packedGroup 6 0x51924e4c9c11392237c4e2816306c2272c4b48123068a2d6a4e5c6a50a7e23642d284c5077a167c9bf959f0606279c34c86811c8127164e0891b1392063c46349c191b20eec4e092571226445c43592470f46247c4e289c386c6270a4e0c36111b2272c4ed89c12b820454918918d1889276e1b08ca293830d844e0834524a1272e4e488c706c2328c3c988ea93730eeca794845908a59ca278c3bb24ae0f5c84f89b889db0d8c27884ed0f8527264e483630e9658c446c83bb24ae244c3d2891b222e21ac923952111ed2726b1889c58f26249a4e1c74b0d021dea4e0c3bb24ae276a4c7c3bb24ae273a4b1d631123525161dd83bf08e1243e2b881691191236646c857112c523664e089cb128a2364aa0898f1386149c1dd890f06de4a84ab489c9020255424e0c57512c7258c487894511b25504b18898e896312c4a1e497982d20e324b1d5ab12f125164a2818f138525164a289c901c2243a4a2c90f0a7e0eeca7989c1222e21ac8c68963139655044c78a0d0f462714341894492c755044c784c5077a15d49bf874f1192243c4b1815d2231554692b89c0aa831e9c4e495512af655044e1557b8ae256aaaa8c9792af627043cc89cb077655443d389c90e025584487557baaf625e27efd4eb1f160af47ef557b8f32272c48787ad2ab6270a6e5c1ff1b955546a7988d8aa8303e4487553b8aae154428b51a98c6216ec32991a92a553b2e7658edf04763c1a679c36119e554de12d91e6aa471c3c38b87b2910f092c14c45b18b620ff44434b8383f65a0a5b1c51f1705283ea918a0f00e22d8aa91c06f00e628a28bdd17b06815476b1c8a16a4cf1e4c56451ad86d22d845aa50adaa3a1e5c2bb8a171592063c0c88a212dfa026a455d1ad236a02123f4c0710bee499c45588ad108a1fa485652eb8ac211849754cafa26232baa8ec577142e5474a9196410f5249fc5625523aa3a1e942bb8a1724fe2b1aa8ec191013554661b691caa4870db43084a0d941a490aa8ac35f2249544e08e85270b023fa45a9c86b10de20643f282cf057251a23a4c36927662d523a3c6ad0e8e1d245a94b61a48e213c3408b60aa0f0dbca7bc6810902033468854f586d2500c1cf53a1823203341b78481031148ee91d877aa52714ac949527d819a0f9c08c93a124f9539ea6e9488a9cb2b1456385f7157915068f68540908314741e183e71081535e21184bea99f11d4a52c0951c7532465ea80a12ce9225e06688970fce324240dd4a5103552ce15982f09adb15946b64cdd80563372a52d14d16ed526e8008f3104ee4092a48c039022544ee037816322755206293806f019e03943ea87db109e21c4a7352c785424b1aa3dc09d1c760362a39c46b26c151c628b82e32d9d518e2eb860310fe479413c887aa437010c90d92eaa8c3066c049804f0f69511e11a9446a8bf14d4935545d83b617641fe802b0b72444443d86512a6d51660208883846a06b22ffc8830bfd221e0198886a89f08d48ae544980a217640ed81bea88f171c916542d846a00ec0d65427846a53ba0a3c057028e0212a12c2030e720c42a11c5710aea1ecaa10c5c5283f010c1ef919f23dd5066100814f0621505601e8bce8fd717343f594a2a8130fdc04354078cf21d4c04b54058dc20aca332cb2b0f5203846b04185965619940c2818f1ac142b6856927ca8070474b76466594f604643325317823a4c5a92dc3472c9d28361b78c0689df58241ee44ed89de13b450644818fee230c3f98855019a1a042404851995e44c492d44f191761fbc3a584f1246119c642887ef0ce12f5e2df83c717ae069a5e8cbd1150d4fc62f487d528214fae086853502b54f8e1f38482a7570d6414a52efa9ea507a947c563251d4b5eba0839ea31f1c046bc4bd190b6213c5e85133866a4eaa65bd2d7026532d69f180f7026532be0658ca98706061a64cd4750c4d3216899857e981731e48c7965e95df1be493847e18fc22bba5d4d701068a4bba520c10128f51f8664c8caf0fc232dc3c993ea8fc3326460587750f66302c6428c99195e1f84520923d1952146c1b78ba9073d1f866058c8506de326465785270fc24ba407b8101250a32a264ccc0b190a063c5208aef0f2e32dc3d292a11969302e6058799196d302e577818d148206446578c311932443443585e918154fb629d932aa7d7038465a477f86f21a1c3a5877ea3ef19dc8fb4b7b96f60ddc1bc8ab296f72a841c18b7a85db068c0cf82ec99bb16cc66e40018bb618dc13c8000a32346447fa825d1e354646132825f1da107068f291bb232216340e04fa7a7d63e9c0ed901ea7d706940ee901ea09b3d3473ace7507fa3d2a747d04d07fa3a3a9e9c3fd1fe14b9e34192e710654f4607081b6a79f0f2c23853b596ce441c3708560a74b57044d3539f86be5d0a9cdd3110af94e5637596c4a727469431f87d104614e2e3c28560a713048cb154451898e0aca1ffc4510d4e0ffa9c1c907036e26329c0cd0b161e06dc6944a7d94fa4d24570835f15954d261ae83651599420e2ba8783012e4d242b0507fa0fe420c3539080a6ff15d4a0c537b824e460a9b7c09d01a94da61208fa8a6cb3044567837318010fee28b915907f54d760948388a6a70494bb15349a2b2121c22353438e02578a5d5c6d30531285e5d59343031e285a948c5f925214d0e5d593430f2e) (q (ReplayFast.packedGroup 6 0xd7447d408d896210040c5808d0a7a56b44a0408d8316236449784b10a4a062c2c0886b231a023425885250316160443b88312a2a23da42bc4b10802062c26283bd10ae232c496853d26fe250629285811f0621dc418839f06c2249a496c8d90316232c496892f98a2231a496c18b2c62232c0c584b11f061e5449348cb8802232c25981949197215c2588401031613141de853d031e4dfcb0f89e690af12c4200818b10ae232c0c789692712246a465c4b307760efc897866490af12c40c5800d003e006c00a852510ae24b4465858110d6463404688fa925b0d7438285250b0221ac437918d103221a43f292e52cb2231c08e92db28d1215e258818b10ae236c477c82f11c749a495a48db86ba0e7a42bc3bb29e6003400f801b002a25942b1857f10ee20c41cf836111f512ce1dd800d077a005429b88570966263246bc0692775210629e937e89e30eec1df895d295a24ba258c27f0316210446c84f10961210613f8841031e239a420c18b04fe1ea446c89e90f2e27bc9d089228e4f1d2c1b18681247513c61dd94f3096b239c241d631124510060c5827f090612d420089e31366148c4dc88e70b0221ac8c6808d1245100625a89b90316100424184b509e22102332c91b036e26ea278c5250b0209fc278886b10de4634434866511aa1c9c27b92648e4f48c44634665811a4d3448544f1935e27a44ef85291372238c2c0886b231a023448f44b589061004278818b0cca12d44d789df13a24bb44de44b58906100427884b50316199413f96cb11b21c9c3428941077617dc87b89430786251a393c27f096a5b2c39385f729b64402393c9ad135626a488b886b109e23644a096e7121513c60c584830cca13c44e780e1122513c60c584830cca13c4420856303161004241866511b221045b283bb077e12f4238864d0e4e572c48f4841890609fc20096cb29fe1ecc2ba874f1236232446c801526de12f40668f4c8ccb09fc46c84b193c6274c88b886b231a12c21ffd11710de210c43688490ac6148c1f3843507860ffcb9d44b192462ef4068894e89071e5c200818b04fe2364241891f13d227acae788c1241a4fca241c797031609fc46c84b1136627bc49183e713861a0445f8855019a120a258c79703162364258890b124e573c34088bf11325ba2258c18b0b4a10042cf87970d3209fcb6588d90cca12c42fb88d90036005406a818f1eaa23aa332c9b72b9e23049069297031e2352258c08d0fe61f6c03892148803062c20086650f2a12c413f8841031e15dc429c8d711ce06dc463484184fe2364420885324fa2432429c3e711b6587c493484187ce26fc46d89228ccb100413f89b30aee242c0db84b11351100613f8401136613c64d680e11215100620084f111b2062c13f852329c221ac42795c30cca033c4a746658a46538443592472b9e213cae180cf0f2a255a278c401031609fc27889bf1f061e5433244f18802148c0c5895b09e2160443b8831273e5d0c41fc36111ed13c646c8523125a54b447744038da61b244a244018802100a23fc35f24b5100e4dd818b1296246c0b184f11815100613f89e311b2112425b840308020ff44cf83bb0036005406b8f4a8803236413f89e3089212dc20183bb001a006c00a8401010e252c06b80cf1ce910061f3847f0a520eec429884308020f0ca7989ce88ff10d41f3847e880710d429483e71082100c41f884f08ff11fc4cfc0cf129521061dd807111be53cc4e785670dd621024c7c53509bd2636042842892df14b489d479f8e961c04343877689eb0384483418b92de062c3cb896f133e236427a8685127d13d646c899b10b2241a0c5c99f11b209fc4d189a70d021d2c9d688bf10aa2304906879f09ea241c0b1837b019a062a3cfc79f090525be13f89a311b21e544d38bb5120d256e1dd83bf017e323242bc3bb077a14dc259885691b7058c08c963484ff1e4c13f479f819e24fa278c0a91f8513b628d914e84ff13b43d2879f09e2263c13f87a511be148448d816306f62902278c4ed0f3e236413f83bb24ae13c446d851b0ac6239446344f18a4e0eec92b88d909da256c489816306f60464af484f092b7149c2b188e50f4e241a3cfc7a7134d19c67ef94eb057e2f322d4d5b11d8d139684d8fc9213109fe0c6827e860b05d42b0427f84fe1e9427688d9120e266c1b98c5284ff14fc3d284ed0626236426283bd04fe266c4ad812926fe567c9d29573120e1d2c2728437131909fe29f87a5062623642d284c5077a006c2cf80150ce20c142d4937f2b3e1ec406a82330d461e7c25e827e8f3f020c3108fb484ff39a46e18e0d2b7209fc62745a986b62364006801f003600544e48968860b23643d28313060a25a4006801f003600543cf4305860a16a400f81290e1e52ca338c7b112dd13962b284350ad6058c06686712bd213943e1496f8a7e1e9446c84c5077a25bc4ef896926fe272c4f3891b06b653da4b7c31311b2003400f801b002a27144e5879f91f6314c1bd879f12dd272e18285a50b52167c2cb81290e1e557c17a49c5860a23642d4801f0b3e00541ad89c5001a007c00d80151393314c47d49c582521c3c0e795ee93830eec92b891289db1e944e289c111b22724276879313cd13b64c7874b086a058c2b5856709d927264e089c502c60d8446c89bb1392277c0668fc30152) (ReplayFast.packedGroup 6 0x88a4e4c805139243924e7c3f7179d27268e789c91d0a3a3431b821e93931fec8e7952b0b1640dc111821f01223b6210fc279043d252e1d3829b040642d404f80d300ba01341d38299049e58f412889c50536080c10281d5046a036424489c90942252c23b49c9a6c2161c4e48194939744dc1c449c98262063c25f83f7139200a403a87cd0ff6069c20190dc93933abc7598e71089e1a624e2c3a7053607e41018fd2938715cc71d85dd0ac24564902494f8c6e09e44a749578e1e1c2c1c8494faaaa4744110494ba6c23dec25193eb03290cc6199833092871ecc399877291ef1c4c90548b1ac023bc241fc36f25cd03764e2894f1386252c043883f102a12944a185650ae60efc1de801b002a23dc069849f0d26255c45880dc938b1e8c41f49c38f5220fe4cf8797107d267e00a801b01a6267a49dc3fd1d7920fe00d801501a620fc3cc899e907f20fc4df893a907f20fc4a789c1927e1e4c4cf493f80360054069483f929624fc95a887710620d1449f883f073926feade8086937b0ff41e349bb812a123ca9748798b5e175c2db88790c0526e61b79228936f29f49b249b3805644424d7c0e1142d0be629582f88d3300d434c49ad8a5a51a24d5c09f2ce926a601a8bd6934f0d9c9a444ed8aca13b248fc4c9123d243600d890c840f11049814159840e056240ac3bf102923663ae88d8933f56ec043498d8aaa2eda4c1c03b170525a612e95a292cb099ca7c40a5814a59aa4aed31d010d10e617684388a5314a494a495b8c8a5b8a309c4c50c25196ead3865a928f0e1c51c4945840e58124a0c5292eb524be0918bd88f8f033c3e3492d82da594a48fc5092be1243e2b39378921b00649b64815902a021a472c3592f05236638996dc88b30dbc22c48cba53a4f8a45ad2ef0af522465ad839d09d6224244bd4cd073e1514971882e90b31d7445a47b183fa5a0a34cc5bf295e069a259c043221211bca608bce880716ec88243ff9fb2076c7d141939ffe3eec0ec9066831716eca9540f98b2a3a1a046ce9b0325021e0468755121e03e4046818b010e1ec400685972b560d4c0db89bb12b6100c3358937238638ba07cc0f9011a021c38e94232b5503e62d2859f011a1e6434c818b010e236400d80150f5a56ac07c89e713be03546e4408d8316023446c84b310b2262c3d683ff12fd21663cc84b3811a25cc0c588d9096625fc629836b127512ce4b9818f119e49f44ba84b31306541c3cb898a8f63021c070818a83271f7c17e418b810e062c48d81930f621e544938701077653cc94489128f63062c043808d1206064c463891b0f2a249c38092b510de21a488d86e52d8248cc4894193811a240c46c818b123e021c38e87b10326249c3d986812b560ed472047b18b4a0234481859f03261a620c5c08d2af6240a043c0870f4a062a06ed5ab1275021e043808d12fe03740c989e681bb1dd4043891b011a25fc46c85a50036167c00a95ab129603743518dfa8f3f02bc78d461b8a4e35dc92694e089e33d6c60244018aca13a4279934b0af90ffe200893a810f021c0c587a311b215dc1dd83bd097613c4066890d123e27043c983ff222e249c48588710d0214ec2138899281d13c62bb84bb002a006c06a88d9011a16942cf8dc309e21e4c34c8f510d0256ac4c544f1ab56260a23ec53b085910060688687070631bc68840878316186c04380bb0c36064c46c89270802247c34088d90aee247c23e83bb077e53cc35786ad122617c43269117128a11dc43b84bd01521f74a428fb48803100448584f111ee1a1c9f1884f10d6445c4e044f1819a13c2043c0870c3602ec463408783161e7c0068015010e186c0c985770176065448580710f62249c46c85a50b3e1a6425e891f0d023afa3cfc61b0326149c46c84010176249c48f85810d0221ac2788f5a8c3702341eb8902880312bc30d427f81a232a20c5c18b0ae209fa0c5c18b124509fe04695ab130d062e46c808d130e278c42c818b032705a42ba875b1191062e4f78687129d023613f8401124609fc200808d13d223640c589ef06f653da046c40104fe236404688cb0326239c3cf89e3112e1e544f748978a4e0eec1df837b252e463443594e1137e44bc44b89b283270eec0c989e30f3227bca7989d30ac6146c47248cb880209fc49144b18e0214943a5966088031e7c2588401011a038446f885782324d1c3cc89e68f3f06440464401811a1e7c2008857124d10063ca840090af0eeca7989130322246c2b1851f0e961c04a1f837911ed1e7e2008795011a236449388c70a5a064448d858110d6491c3cf88f6880302340c8840089e3033c47b44018962100446344b1831a0232200c8d91236247c0c589270e961a049d691871181062e3cc808d811a12c4200818b11b213c442b80cd177a1fdc46195cf119606549ad89e69197063c46548eb8b0e10a2465c0cd177a1fdc46195cf2c621e5c47548578802232c29b885704fe0eec1de8587084e10a4b6688d7840e0814b0c48cb811a246a278c08d0962062c46c88cb019a2ef48c6882702c60d840db974328ca359405484f09197003400f801b002a23ec0c58401096202341ae839f105621a43f283bb077a246c29b818f118e575446b938c811b12c40c588d90a4a02342c0886b10ee20c449688cb073d24b61b087e69197003400f801b002a))) (q (q (ReplayFast.packedGroup 6 0x130c2b04bb78a3a4b0a5dad3f10bd201cc3ea886b01c6546c0578b9905222fda4d5c3a7053209c493089aa970733f468080e1160928e65ea9237088659d24f5c53d010648da4d5c3a705360a640de82711356083a309c09502f205c4309856093d317241384327ac7a0cbc19382f30b164d524efc5730a0a124c2b049d18ae60ba44e2c555092d23260a491b2830b06146b34757ac7a056c2c596748c470e7c8d1877a8a275bf461d41bd8d9e06f2272c1791125100e27290992135087e311844301a506f61d3829906b206f20dfc3a71f2906f61d3829b03f2080c14c843101b2100c0bc8513037a0e241c788c904e2087c2aa844301a61e5c3c9805d032a05340df421f8b82272c1c7838902de15cc3ab819513d2141410f475782de053409e891f2b5a57cc2b094750ead23260b78573013e08cc50c8647123e15820dec40302de06f41d3829b04060a6421880d90ae627141c889df0342027c199832d044e034c464805d05e6274447b49df874e2714289840302de05e414d81f9053258f406c857304e217044ef89eb0e7a141424b8677097e18843d949eb82de063c94c83a713d315cc39e49df874e0e440b7963d01b215cc2aa83bf0ab6110c22084932e9e0d048c088f701de0ba40a6819522d6044a4e2c40302de05e41d3829b03f20a6406c8573070e1d6c464974f138a09c41a085c11392155422184410926034c95c879700ba277c28b49c982de15cc9da49c58a26100c0bc83a705360a64b1e80d904a2027c06980611392183c4f484c30aaa3dec4e2849693d3017406c8573074e51d431189df829a06524e4c09f01a6017403083a70532089c19682510eb65d3c06c8573080605bc464851302f206f414d89c90aaa188c0ca814d2bee27460fc82030b86139698684e48c47017403085850c4527262b9875b1192125c42e85c50c32271623b86c58b0e12fa289c40302de05e40de83a7053607e4101829901b215cc96584950bba205428985830f1e1a542b0974f10ba17042e18271013e334c27282b71bc5160e34d8ba70d89144e965881501b21254201816f02f20e9c14d81f904060a642b98389071e272ca9e85130f1e09c4af985610b824afa201c3a70536080c10280d90b0613ec28485050aaa056c0ca89c508060e3a4e2c5830ab20e9c14c818109f60a6c10182050a12056c0ca82650f4a131c261913f0f1b170c37d4583874e1e344e285830f6527161d3829b040a065496f908701a627149ae4583874e1e340ca829b040608142c1915526ba017406989c5812a297a2c1c3a70532160c0b4875b138a0d041278a5e938b160c3ad83a7053231240b4878d01b215ccae383a70532312425f8195070e0a6c10182050ffa036424b84431136034c1328011244244fa4e1c9c91ab1252e6218d09164a4f6464b4583929658f41d3829b04061e340ca820526ba4fac7bd80d906b6030c2c589c30aba05c4a3d8583170212fa4e1c2992a2e060425f80a904ca38ec2ad87730dca270c4e28cd7164a058ca3249c5938a2c8c4e4c563190927160708c4719b2271468649c3a27a270c62f8b411a4a33b44e2c1631815270e9e88b19166e4dc459f494b874e0a6406c85730bba54f43c79135017e05c4ae3478d8b0a58f42c580d300ba018400a8013074e0a6c0fc829901b215cc28b9475139605a444d824f0c460e4417491630b863b4a311c5730f12145a2c5c00f0032006c04a91b288071e2c10fc587092d06fe38b857326fe4caca3a80610c46034c04a809f04e106f620181bd01b2087c0df94a50b1506fe20183a7037e0c4c1c781bd01b215cc3c78561074e06fc189838f037a087c3c5947a8a27144c3c58496843f100c0df8313037a0e9c14c80d90ae64b2c246858b012a02fc0b880d300ba087a201c3a7037e0c4c1c4829b040610c448f41bf92960e9c14d820503aa0a6411a8431037e100c6fc8e0513a23662201c1bf0cf6100c2c5473d8ac216363aa874f071d162e4a583a7053607e414c8271037a03642b985830b131d8c2b04583874e0a6406c85732a0651ec0b4805d07120e3c38b840d0b0e19dc25f4403837e19ec0de83a7053203642b9809501a638ec030805d017e05c42b08755043f0e241c787170f1a10342c184be837f06fc10f83a707120b2c1c7894b138a0a6c10281d5053208d4218878b208e3ad480d8f0d0122162c402954f0b121634a9591f90445087e1d38299129606fc14d81f904e203642b98203037a05a410f8e510ac20cbc7ee421f8c721ada0dfc3a7053602540de820301b205c485c92cb1c72270a0dec94b138a0e9c14d81f9040608140ea8299046a10c406c85730aaa156c2ae84890886124c24a80d3000a013402e89c90c9a09c40bc81bd062642e431881bf1d0a3a3410f8279240620420dfc5bb2a561fe48f291bb2016000481b41bd8c9a0e9c14d81f9040608140ea8299046a0e241c782cb0e2e145c2c2873d032a4fac8aa87731ef6449c0de85d508061fe48f281bf202927261d3829b040608140ea8299046a27241898389071e0b2c38b85170b0a06549f5814d22aa3dec0c0826520323acc87590dd0bb616fc90c49c9846a2724132904520323acc87589d18c6e09e410f91d12aa9272611a89c921ca274474295471d1927464e88ed91dc209e4aaa49d1a08602444a790148b171fec8e7952b0b16) (ReplayFast.packedGroup 6 0xf8e1f182c50bf63812309c4c90b77053ca48458b87fa26ca1f1ce170ed616ec1f18e051c22091c2c545fd898e130c2e187390df516ee70b8dfd1c060ecc39b8e110b76131c26186fb0b86173c8568e0f0bfa382401a8e0f1bfa380c1d9809b0a0a13ec17e9105040207ac3fc87ff1b2610b46fa91e5243e1f3c1fe85d910f6014490c8cdd17ba186c03a45fd9c0607540ee831102a6364a2fdc4c709920afc7008353056516361fb83fd1c124adc705458b82fa369228cc1490225125606f8db3037637f21f2c3e31be208fc6ed43e3848a08dc708433389f65a42193c8250d110c9619283271dba08fc77643278492090481243259dee40bc11e907685bb55c483441bfa97644120dec1851a1d06ee06c83a7037e06ec21d84a12caa1af416e41bb81b206fc1f481bd2c7a15cc1d381bb032a129cb1d8585084e28e402a96c321765a740fb84950d7a1e2ca818299071e226c1a789ab2cb6130c39e41bb81b206fc1f481bd2c7a15cc1d3818f0a7a06ec24486d3175645b41f28083085a087c90b953b23de5d4c2e78c80843f255c8ad41bb8a7a27ac0dd8a38837f0e9c2c6821f037e15dc2d683a701b215cc0ca833312ae14fc1f183e52c7a146428285590b160e3c1c883250d7a06ec14c834f064e367c3094327874e0ccc4ab81bd043e06fc2bb81950a7e03641f1857307ca1464282858b07220c0c3a185ad064a1af43b5838f05320d3c33d86e5064e58f4277960906b6226c07b81491356229c0d285fb182a4454a8d8d308bf723246a145ad8da612fa2c5c78b0f36592228cc5170ac20184a8143e58a1204a49ae839102d24e2a1f1c5730aaa0f8a193c3a7043e06fc2bb8195066614fc4ab963d09de58240de80d90ae60d6c061838f072205a41818c6902521d0c37283e50a322c8c58b8ad7167a162c2b2916f222a2b0445a8871155622641488327097e2ce44ef86830d5a145c2278e628a33445c453887701ee20c463d875687cb2c1c58584ed16090cceb1e821f074e06fc2bb81952c1203641ad80c306660e3c3d981690da61b2435e875506a60c943b984430dca0f94070851901520304148858b222e21bc43b886910620e7c3908b830bfa2a8a2c5d13d16451466070835302d2060407b88a71616124e56b924316790f962bb83e50152060407b88a71ab2361459d8d41176a31621f2d13d13850cce3ca87850f161e241d3821f037e15dc0ca81bd01b215cc14c829b097e0d6462283250aaa1574221849302ae59d4069820f00ba097428b814d03010c9624b947b13bd087eb1e80d90ae60e9c21d821f064a065419987890f0a0f9414c80bf193e19dc23a8477091a173cba383e11892130c29a935d0a2d0f963c2878b08761b4ca3d909486670e3c3d9816906a6196a192c0d908760e9c25182dd0d921af4a6742dd93aa0a6210fc0d9087606f41d38957043e128c2c2879d0f5e0e3c1c882990536312405f830108e65d1c3a1421f874e087c3c9838e843f0e9c0ca853f12ae06f410f830318d21d0c3aa8169074e065406c843b2c7a15cc5e682dd259606ec30985fa85bb0e9c0b480d908760f9414c80bf0cee5d24624421f82d20e9c0ca853f12ae036421d81bd07221e143cd829905360d3c62480bf060e27243a183412e8e549c5c041bf81b215cc1d381bf07220e243c4878b0f0a05a44ef821f032a0b74199879b0a7e12fc24b855508860c92199ccb11682317c9ec8d2485bb0e9c0df8391071205a410f858b0e3a252c5ec93d115da2d2c59b421f81b21e144ef878b0b0e125c2aa821e837f06fc28c963d031e4f542c28169037a46c41d380d9066616b414c829b069e1d544ef86fd11360b740898bcf110f1dacadf46fdac7a0254b4b935517ae0d0216ec3a705320d3c8d8963d01b215cc44d89ab02260b7416f84c30a2d16b63d48518866706fc28c818f0b0a46c4b1e83a701b21ea40b485730532221c1a7825d0eaa226c4ef83410226130c174432f8b22164c34d4327869e24fc06c8333065e54ec19382f307de05e40f189e922c11466b1e83a7032a13bcb0481bf02d20e1c16581bd01b20d6c061875506a6277c62786d30d921af43d1913f188a125c37284432cea1bf452f9697018209741a0823505220aa44e886fb0a3216b45ca8d611abe342438097048dfb125c2218555074e06540948169070e0b2c2b9835b029a145c4e886fd0e260d0437d88b3049616b411a8291172a35846af8d33164a2e44b0b88a312812e565ec8c6f07862e546be85fd203d31be75c90f721f640747f880730bae48625eccbd91a8d313e06c81bf02d21d544ef8353074e0654094963d09de0e1c0de85730536548c25f87b305fe14fc3a187570a2e1dac0bc8149135606946278c519cc6399c2278dac989f12fc69988c99cfe1e8673183fd1cc906fe49f81bd236258f41d380d9071e272c3c587850b1606fc0ca81290f2a0a6414d84bf06b20bfc62295f305e646bc3b9825f04ca083c02a88c88b171e14b1e80d90ae60e9c2619609032a5af40b7821f179906fe1d3838f0f0a1e2c4e581bd236258f406c87a10b0a161c0c781bf05320a6c62293d5189e083c12e81130b1606042ae8e3a989f46c4b1e857305ba044c2c580d31c76018497e41bf874e0e3c3d081be988b017c9aa95030142277c24b4c05812a4d525ecd3d116312f5e169820e979b)) (q (ReplayFast.packedGroup 6 0x145c2f5928c9c23515c28b4e0fa1520e62706c35f25e1382e579836d15950f9e1f393228947128c9974e0984d637241374e0584d65b54137469d8b3a1a72701c3671f1d3806067951e8d3b168c34e4dff86d631726fec52d06ca0474382839f10725c1441587e5058251a2657c383195d35a6220864a982f445443585e9182d312e6ff8dfd1ad21a0c6254dffa93e360a6fec6870d02315a6fdd6570975232e2ad855d06791dfe3bf8687019e232a657ccaf286d355e2928d569537207c435858109d613a454d4df986be0e726acd24f0afd27461a889d09aab127c043488f8f7a2044447470b8e161e42683c46b04e531061b48527073637e493d4c07a506443a591c3830d06301a539cc411a0e29cc6aa8b2301c21e9c6ac4df98a865cd26abd2530b0129ce53981911a0d31065918c411aae29cc0708d549ab719b4b954d578f463562620cd57188237e441f8d5a9bf329cc6aa80e10f2635626fac1632acd29ce53987971ab529ce59187a51ab24a840c78a729be74c649224df183b23a0a6edc0a50661373eac387de9b9301040d94dc3833a068c7694db384823aa26d6c2c120a536a6293939a916b15942704239916a40fc76582391fb53696acc82fc9b3f14d40a78f809b33475ca794d93a0563f0411b90729b0b1b6438d4d658592417a698cdcd1bc20b046f94bb5976a3d9267dcf6d057a4152669c23705863d92655d02d1dea08f483a4ca9a0e23bc411e902899470ef41df8497010d32366558c8d1f8a08fc7d44c8d99560914b074c85a0c23bac124906899031d542734231813208c25dbc567176d31ee003968298df0e0c5494c15982a59bc56c8379168515ae2b595e098b339b476a81db1de9313eb568f6a988b387c6d4823d1bfd3056b378afc947328e47dd4bdb8a6a1aca5ecc74b042e0de4962942a97af14942be46b3a2ba1aca5dacec504823dd25cac22d0456164c8e34b7b96f633ec8e146b3a9ce49aa131c6390d66098a464c8c9172a091c9b44b959d9208ec76e4b8197023efa5c8c751267e4282314d4750c512e06840823b204d2dee2c9859516db4cfc1184b4b8ba248b253ec2af055a168c00b8230947356bc811490f886a243a511d5dd0fc127ae0b4833e86ef47c495a418786ee061a4f4d41d221d277e92492769387058c4e149d58b3a47824e8c75512d927263fb88c324ed270e3a588508517085414541878196058c0c39259256926de5bd95428b7b38542de8b5c9367049c51149ab858e59624b3c5432575252e3ca838e928321ac88a492da21a04649be48c99f8a40bc11c8ef690730d9496e402f8b7200bc41c865686fb08bc9ff822d02da1582195c32b2bbd0dc653e89b711920dc41be8af491934b4c57148b9917223247d882411d9d2326123823b1dc522e67898fed0472412a45acecb0482091c7d648a3845a24b4117482582c60d8445c839a8fff56fc99484048f9f14ac42187e5273900be2dc802f07891956353865481af027c06b47578eae1e161b6836f15a11d5e61e836b163d1cf62da81dd22091ce637686e28dfb14cc28b469991265a3c201468998d2259a32dc1c505e91506094854105ed184e30984028c370fac0ab461382963b4a300c1010dd63e2a2fec009011117ee3a18dcb1125175602281b288a3132422844e18e960d8c1cd892909c220ba2decb6d07022a722ddc1530115082e20b93868327082c0c982fc8a33130c264803b0a3116360bc815a87c707f40d941a59bfa06946ed85bb034a376c1f1825b0ab2155c26384c91c06163415982b105a60cfa2c6c1a51bb60f8c12d8e051c0206946ed82b90576373cb3b8e1687c706946ed83e323ce06942dd8dda87c706946ed8e1707c616342ddc1f51c0516360d297331bb50f8e0d28ddb0ab2380c0fa83e31c1e171cac28f5903010f8e6e781a51bb6380c0fa91ab1c1213341f18d930a0a13ec2f883fd085a0ec42c694f11b4916362618bdb0aaa02a40578d3108e611dc365829c87c7380c0d28ddb29de06946ed83e30ab2097412d818087c700ec26184c9029e044a0d2c4c30992380c0d283e30b76373a1f1c03107c6383c2da81a51c06054c6fe82010762022c1fb858d1bea07642ec85bd1002219c90986028b1b069470181530402022c1d883e30a0a13ecac8803d084e4f7c14d4495807a5d4a1f1ce0307c6373c2fe82c91c2d0f8e0d284c30c26380a1d6c3f7011506967058dfd1c060ec40d28dfd0da20f2470141a59bfa186c6c9802907c6380c0d28e0f0b6a07742de880110ce196c1fb858d1c16369406f85fb092a36cc7088271075a1a6430085d50bb21a246fa46018aae141c300871d0da61ecc9e484bc8d331a9435384bd091e384a32dce0f1b2600a40ee85bd1002219c2da8dfd0c360f8c70185570a0e382c32d8e130bae180c30286a50d4e1c7470883b304ca1ecc6d284950f211a260f591ea8cb7383c6c9802903ba16f43ff87cf1bfa186c701865b1b66013c03a81310762065232dcdfd0d7e383c6c9802903ba16f440088670ffe1f3c3fc91e50b6a186c1f18e03034a141427d848f295212f432d842d08d209c41d6829b03d637d402885d9268a01d430282cb02621c74186465b87c608d4224846b0d32382230dc5871c1517ee26183f707fa3824234959c8b7b0f8c11a8e03220a16f42da8e170bfa383a2c6c4c30b19) (ReplayFast.packedGroup 6 0x21a49a18d1c8c033a2c69644598f52293c1ab84590ede1d943d2835306b242b42b885770b0e063c0be81730f3e180414c91cca4332c1c90c8d0ca39b389caef88c88c030c448ae81fd08f210ac3008e6e99c3164ca5e460199c233da22cc35308b20d5c1c7445986ae293c2c2818f02f61db43d283532e3611646968d210c02299a22cd63708b247349148601162148de1ba9533191143ee1bd90faa4530dec08c93b1198d1166585837b19810dd622c8374a39b291c1bd89faa2e32f64513437586ea2b8a882c0711d49267641991cd13393f2618193249d0f0d7c56f4ce180e24e12527c18f149d2a363839240949f293c5468359215a1ea43d28353220a0d0c3d2879706a648a43b7858702fa0d0c743839d104e1e7c6708fc922e148a65a48b5919e933867438b6119c145c666c8b59165133865998e8319c144168828b44951b293c3d2879715320d4c52a83431d0628223cfc6510f3d293e3cb8b97149e2e5c1a98a8d0a5a2e5c1a9876d0686161c0bd83a110561f948b88b59167a1bac0808f9ea2e32c0c9998ce8951b2a3452b86eb2552282a527c353149d2e5e297971a949f0d0c5278b4f0a5a1c049508b970dd62bea527c7012c3e27e48b88a4e9dbb0f4476e52198e0206dcab08cbca1f70de45674e8b962606dc6874e6fa1f627ea6d9ce6f1b663a2a733c5e9104e399a90acf5101be3c72796cee501be3cb2170c0b322a205e4a5f414785c2051a906c46d097d2636015898ca41709648f8520582ca1582901c0f1055945ce8b99392a3ff438475883fd21b51b8e98a86e3224147e601d91f2a2ff18fc8bf51f181324ac2820c267012a4f2a3ddd041200101960f485c700ca55f22f1cfbd1d2a077483a40658bc6559403287ba8bb75a0c02496770bb5479e11a822ea3c31454bbd51dba086542478451d184ea43528c1c3f7097d43560dd90d4a2c3015c8c150b980765a0a820d0b91f791eee03187baa017458406c4fd3a0163a8c0eb8fd29ffb174c02491f30522470a7a0c31322453cae002915a84f709ec7a04f25a1c23f940ee8eb084f709ec79282751e5509ee140827b1ff93d067a0901104ee41028e3d1c721c51bf626186fca39f438c7f282471e11471e821823b1fc946ee0b89159234542e60eb8e949f473e8c776414382aa050c28b4ddb814a376c85c422d846a08b2852d0a51fca0af47c851b1921a312411951a3a77e461a4c7d18105e51d06020804908ed0dce09183728bb751bc4c78310800346ec00041d18bc61d040e8408980b200dc04443df87ee0f7a193c5db064e55528c3c1710ac145fe3b4875506f94586247932e82b305648b043b184060ec414d516f8c8a093ca145161884638ac8bf808b0e624dea361c09911650b8e36194d6828f0b8c28b4089828e0224207842128e138ae01b8e2aa2b716440e751558d4e55228a7c1f7100d44f60e087f9034d44ee11a96889c83172c9f341d18e620742607ce41181e382a89bc521266544d662181b718bd44be11a80c0971b01bc5c65127806e5a7288dc23505394076323889c9ae735cc341901c9ae735cc3428c60942729640398a12a2334464065956aa2332c240678ace97335ce45cc51119ac206dc6c5510d992e06dc6584b8d80e22e32882d63119e12d6e0b18b5aa1f7296c0db8a64883f0404290841ea1ef18fc85dca1921731f4411950a99116158284fc35f15b533ce854909f19e634aa84dd09b1a1e0d8466d50a9961e2d1c1b18afea13f0dbc1bd8cc4a1370dbc1bd8cbca133058cb855095943247fa4b5c1b71b0d22ee53a8a05036e2a422b5c74b0ad622ec4b5505f846a44fc3b990a11919412e11a8298a03b1a046264fed9c36384a7efc38304fe1a1ca0b4fc98ede128a7e2c3b5075642ca4aac38112a93f0e2f48c2a8adb032c2b64fb58d02529a5bec07100de2df27d8cfb10d061a046124fb1aec2345233fc67f197d3eb621d93ce994745846514edd89523b74b3c4fa98d0e033caed465b8e32196a738d6f91ce22d0a7d3c1ab04e52e1606580cd17093e8e74a80df1e613e565e782729f1f130cb5596070a2d15360a5854c9f17198489093c523b5322e5988c8b15b53e0e1b28a24972f2e5c3914f818f521e5c5a34f7b8b0e43ba4aec52f077625743b5926a9947512c19f48798d4e21e25c8c1d7243126f665194c6866f0cdc5c8498d8b6626f239ec0290e791ce63848738921b003c48646678a6a199a349c04328e5081e25482068d1f153c4c6468b8d1e1a2c34980870b551ee601287b886e70dcc9634f5b8166501a63fc16918fd3d660ed9462948314845204f558a1e4d4a177c13105dd3c360348fa69dc704049ca46558bae1952770ca5706c2282a76ec5110e264eba590cad3019e2c8276cc10702d51a3634682271ad13b3e2b987192ebd35561de83bf1aa93b2e3f8936296b70d845ad489786ce225a705ce0b06d20d9456f4667821e199a455c4c311553b2644591589d8f493c88a4eafa2c24b82494c929073613dc27492d89d5301bc65b92c09d1b089c11285ab00421c64aae4e8786c60dbc5804e8386de4a1a73ac36d06c62b32738c36d06de2b62720c36d1c8139a61b683691811399e1b6839c9ccb1a1c79b4e63890e1a7a728cbcb19d539061ca83692ab22b2a71dc70f25e538e62f391649c2f46e425c4e158d3e03643438f489c27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1459f8a0512ce2e3421c8b36850b0ed43d5818d050a31741c192bc850b1c041428a15039a2da2142c701076a1e649488a3118de4af20f8ca93168631846c48b9b2222046406589d912de1b944e88cee83c30eac0f880e10f320ed43d581e1050a2b6c57f83b724c90a162928581050a21ac4db943b154107c60c680e106fe0d541da83950eaa0e140b489bf250631b43d5833d067e0a9c11381e10f1a281c54c8adb155e48cc0f88b390e8e2cc23c6c7010a4a160443888990f1a27c454e9233286a2aac21c862c83c306340708799251a44e456f81e1173d1bfe29a880729ba5a0ca2f45f5a9ba51b4139437f83220dfc3fb8af106fe1fdc0c689f715da1e64579870111f223f411a8acb0f561f848878c070d0621ac4388ae11f42491c44c864d0bea5cac2b286e5194d0dfe0c887990fee1bfc3d5837f168a2d045a48add0a4e25821bfc7990f561fdc0c6835513560dfc40e8fc493571fdc37f87050f560e54a6f89ab15322c6c96a9289167126ae3fb87990dfe1eac4d594df0a5a16044b0886f15a221a43f2933b135a1b9407b8101233e2b5a4d5c355227214b41da93a70b022acc437828f10d21f9483089ab135925864ef85808dff1e643fb818d1412281429287ab0dfe493a461d11515a51fde46187f712c206343cc87ab0fc206446048cb322ba28fca2d81cc91871fdc4b0818d1186064465848c383221e6451f945b0232290a3fbc7f712c206340c8879902462a4462f8d8b0e0e4ea43d5854b2872361a3fbc9610f3232bc3d581911ffe3944a0587f7118649dcb524caf8e0a048c0c88a4382d206dc3d58a431ac235746218caf2751290e3aa83551892327ca2a964c92c306340708961148630c464d911510d64634606811928361e6465c49618f3203841ca8437146a149c4b08d6c9fff31845e58c1892ab150c4aa42858e021e320f0d10f10e22264437880b2d4e481414281e09f5b12847d649c3938633b2728ce511b1127264e4940a839b0734657c54b195d0a06a3f83f883bf2b7403781df01ca0a048314f2f81725c4a51ac18d251a28d44a08a7884fb09f4143828320463cbc9308ffe971b1c74315808b171a542c7534529968e14a458f5249a4922bea7dac0db1ab903fe0668fb481f703fc07d87bca2bb4574676466f817e19bca8b4d6d9ada359a337c66f255d45768ae8b40a4cb0de48315095a12a08ca84cc56f213255da931c40324c6224a912c07b2d153e9e08380f49c473e9c9324e21a44a4a4a0efc06f254e418416181de9933193435843819c463884709437f99320dfc1c08ad899335a045a1441188223262888d11116854ac62b28ca68af315e45cf529d8aca158c5395299820236a254cc0db164d15e654c85791acd45768ae8d8aa52b33b494a8afca52f149c037935ea52b06dc66b43738e961c1c1b94c7b9c0a08cc63d95108f1b14942fc930b0b0103e607c878c9f2b126424d83ef174d31be6378a0492cf2d0c59f8ad912ce2d02683c0471f292e5e5cb8a9892cf1a0c4b34b9988d2341a556cb9915592e7e55980e1173d28b6516889aa51b282c0708a98a50f02fca8b8a2d945a01141344579823215942bc49418bd22502430c86110dd4a0e00d800f000e005c885527b9fc20af48514d6d9ada319a40ed45b140a2bb456c8b43167e04741bf9277117a21a440e94b1267531b61548c6ca4cb59ec1378273044a089c0d485ab2302196a885d67b260904d62938119026a442a92ec60b0e8511c62388d9108e517f636b91af0bfa056a92dcc1d0bd233d2927d24f141517f600885fca4b35bac2be525193f227d450593c3140d3cde06c8b350d3e1a1406783b71e6d493e50389f724ee27d2924c9f924662c02920c5f1060648ba278c0cf09e148ee37280f70bf6056a208c72d082148de353908ea4530ed4bc6520580de27a23a3c4c30fe113c634384f08beb50d434185f50be61d1c9d64f95a3823e520f8c687290102260f8808883a307cc0e84df386d237ca105d6b70415455614e96109d1b1324902475f8b5e4552096c12d2e891a363af868c87b31be41ec4e3b860638ea720c46f1c811ce63a887389c1f06847464cfb86c6383a669ccd319f53d6e05a8f5a9d931144764402f889e00ba90cc29d2c3547f633b944ca39b1abc35685f10c9a084c3b882728f9f1f3c43743d987b2138a771c36f1dc526e61b789b8a2e30b3c16094d0a2d747f4191515d979632c287dcb1301c234b27dfc36321f53b8e1ce89b9904e26e48c692470a8a150cada447f8a8a150c23f4e8b86d64bc2552c17d1191293e1ae839a909b1b949568ce48a5301c443488430fca32d429445218a4249723d6c591291d1156057865101c6213422a477f86de2a949a1428d851a48da22cc7010efd0a763cb87a5053a293c3d6834306a60d6404d8459031e29945338a470e02058c8b84459949e1eb414e818f13f50a7652787ad06b2026c1a987970f4a1dbc14e87a90aee116430092190b0e05f43cf429d8f520a7222ccd292e9a2c3a14eca4f0f5a0d6404d83530ede11642c3817d08ea11e48d2915d11920a74100823886471d2c1914e75848e3efa662c36f1ce9015e02b805b22d5259e29687011dc61bac4b3456b82c615aa5cbca0b036e29ea22cc797149e0d5c3d48459161e293c1ab87a908b234ac3d283531a5233149cc88bd172e) (q (ReplayFast.packedGroup 6 0x14d41bf83d903e212e46fb9563029e107426f44b9821e2f6c17d830305fe0dfc6d283d883e32f6c25c82fd2af239040f844b99bee558c6cf866b0c550f662ba85711c5e0bf43d981531b1d0dfe17f810f17b61c642d0859f011a04a429a84c328ea145c1f9871f06fe1f7c17e8e9b029e46ca1bfd2ad0ec2023426185350252266438c851707e64ab42d0859f012e3664010810709be1194746410f8e3216842cf859d0b2204a429a84c3021e0dfc89f92ab28be1dcc083968f0aa254ec4cc85eb07e64ca417980b705fe444c139437f821e000c2ce808d0dea0dfc1ec82ff0bb612e416a827305fe381404c8535098604a4767859b18f63b6426644b984e60bfc70280990aa614d426181291d9e12e47d384cd8b42167c01080d90a16054c03344b98006166cabf8c7a87b30dfc2ba810f00061c642cf859d0b22023409483d905e20bcc0e2838f1c0a3b6470743d986fe1544087859f0b36164404683d9038a0b9463d928316fd0f661bf86f50006043ca1187190b42167c2ce859b025214d417a83d90c12181c704832d0bf90f6638c812905ea0dfc001810f011a38c47028211010601dc145437f811a130c29a812913321c641aac51707e60a2e2d0859f021a58248a8951682a3422c91b908c821f043c133876b0515043e33b866d00061c6404681290a6a130c08782590ed6517c0a893fa821f19dc134810f051719dc33680030e3204a429a84c32556517c68381519332508c0a0c30324b9043e0468767021e154c0868180821f14d426181291d9e029438c85a10b3e266428b85612e7a0fcc0518b4c811b14d408792ab06fe02340a0876b0be905060a08129098614d41aa87191d9e166c005800d04fa51b4a6e810f07b20bec17f92ab0de20dfc0468151000e199c26684c3053619b41388761046615846ed828a8283002c08792ab0de20034046853506fe44842fa812904fa0bfc17d829b098614d49938009021e4aac046800b07b21bc400685ab29ba0dfca36912104e2089c8d786450c5e12e42d6812904fa0bfc1aa8235250a18a48da86a502823aec87f8ff3235244020a0c1410af23d847f282b91f9d15e62da873d10021f1432990b1056e438a25cc08d06fe043c95586f1264e199c006800b0a6a12e489085790be912e62618535025251b4a6e837f011a4c9c3338ecf09721b4ca4a45ad898614d4094827d29ba043c1ec82fb05fe0d540a89285264e18a48da86671d3614a42bcc5870b5914a6786901f23d239fa266c3150b56448432482708873307493f8b00811b0dfc08783d9250a4c9c26181290a6a09f417f83550c524aac37882fb29ba51b48da8667031e35148c2843905fa13343ca808c899b0bec3d982ff05f6133414a85291cee0ae474845298a523dcc15c905a8a5307747ab82b91f7113362f186d31e4910e6087837f0a6a51b452f812904fa0bfc17d94dd000e0a54a4b4297960e0384686408d8ed6130ca918e13052e02321bfc10f0eda4aaa1aac10f25561db42a993270cce351218ac59b1d9e111a176c23d1eca1334814428f847a409a145c33505ed09f629a827c850b373c646427d821e5c420f8c76b28bd077e0b6822528a104e6065959482373a7c15b8e7c822f155c2a894752629000e3d381910006045c62f8003022e2d040c6837f0f32362c08d89c30f56361a08dc7991b162a4408c941b0fe6205c1aa8755070a05a43d5833f0516361a08bc3b70756063400181171412149c491837f0f322d2456e8355076a1eac5a28581180e1a0c437887710e22c0440587e50fba22643aa81692506077c19e833f1562089c14291cc822f0eac1bf87990006045c293818d06aa0ed41ca87ab05da267c08d81f1086e07842c08a9b10d6496c3aa816925060cf419f82a9044e0a1408c85270b0221ac4378b230fca149c17c8139187601a49e2922883e30bb42938c67019610dc2c089e91ace21ac0348071241224b492d8d4f02ba1d54941833d067e0aa411393c5050a084a08dcc310af2046c0f0cc631282358a08dc1190a4e16044358b23252e2daa08bc395086e28d2001c00303c20a3c3cc83b5022e30548a5411780060784147818d06fe1e641aa83b5072a1d541c281690f560cf41548117222222ec7da811b15b2259c3418b371c3641ac8328e631799046e38093d1039a310a08bc9bf017e19dc71140038f560eac0c680e103c20a3c3cc8355076a07c413e800315b6499457f40038e0214942c0886b10de491c43487e524a248cc3f493e10e4a1b9437486e70be60c5456688f511e22b5c568874b233e49bc3bb80f702f22b4c33e94d102663bac43e8117023601b40558002862b1b94603868324922bdc830906b233e0aec4ea968f20a509f63cc81e1051e07c41aa83b501c22b7c89c8f37160615cc830906304fa0c5418b906b20a6408c4ea88851d9208ca0f8c37f0f32267c0c680e103c20a3c1aa83b5072a1d540b49283067a0cfc15382a9044e07c41428439153202fc8fe44398e0214942c0887710e21f7444c852913ea48cc56b87e908722b42294c68323990a160d581a916fd07c61da837f0f32063407083550eaa4a0c0b4833d054e0aa419f8227251a48cc8878b3d10de10e429441e1875607843cc83b503e2305495e41f186fe1e640c681e1076a1eac0f8899f06aa1d540b4928318da0cf419f82a7044e) (ReplayFast.packedGroup 6 0x6c1198371204e400c13b8f32867f021cad3899e84e309c42d4809a839307245668c1f06de30420e4c1c906d655b20e4cb0306da2bd20c9c3611d0d026e04d83d906ee0d540c981c906c2499a0e4c09b032612e419f923d0392146c2b1834325e1064e1aa930f01360d541a1837f158e058cab3819286ff0d54892882f24d217ca1aac09b06ee0d4c5e483550f262f1a1aac33f01c22ae2172c35d149e0a84413882f104249a4172857c85fb53cc08684c30aea0d5204dc09b099a16b42ed96150cf615041bf833f0f2a13dc4f985f3158a04a443888990d5e1ab4b5394e50c9a0bf4041972b14d60bfc9f586e501ee229c0e444f789ee026e2d684cd0bb60e1cb549615274615042ba8ac70f32026c5d7914118fd176e2fe8541067e176c5df85ad01762f8c88a886b231a17d22fec4f70bb70dfc4f985db156d17d6a0581928be74ad419f45ad8a82133419f85ad15722b1c3cc809b068a23bc6fc8ab48bb70cfc2a08ac70a4a1c1494481c9146e4ab22d6c541099a16b45e3879901360cfc6ab836b032516b6266833f02c61e6404d81f186c207c225cc54106fe0cfc25c89f28af31d6c0b4857522f64e3a1aac1690eb60d522a0c793099b0dfc1bb833f14422b242668877106203840c68bfd01360e841bb837f1442133491e81c9067e150445380f710ee1f741a28bc914be02a4b2f8bb08a830cfc29f84cd10e2226443b883106ee1b941d0834517925cac32687a317f6225c3589241178113de070833e899b0ddc19f9117222a546c0e48be5259a2f7a1bfc33f0aee0dfc265c13103290dfe3cc837f06ee2b221bfc79906ee0cfc07087a717f90dde19f84cb09ee27cc29384cd158e0dfc372837686ff0dfc0e484cb067e13dc4f984cd158e150455e85310d661c042bb8195233e49bc07b8abf0aca46746d485f100d201bc91482fc8a83149c038951b10de21a442187e5196a4f8227bc4cb06fe072495686e5067e1334563852506ef0ddc9f044cb86fe0724261833f0aee038426684cb0136065463594f3021a2fac2b984f713b62f1a27bc1690eaa486c52f44cb867e03842668775072a10dc26544cd86fe072419f8577247a2eca265cbe31282064a25cc0e1143d10763aa86f524ae1dcc0bf8bce87b30d5c04d43d58e024a7a1bfc3d5067e146c2b1857d10ee20c41bf809b25822ad21eac37f01360dbc92a833e8727297c1ea913e8703146c2b1857d10de1f9489b437f89960e54a80433fa15a0cfa1aad21b03010cfe19f809b06aa2f14561834506aa2f1419f809b02c6559c50b433f86aa2f140c68a1d15861e645fc967d067e2fda1aac355143a063450b8ac306fe2fdc04d879324fe2fe21bfcac301360dfc1b58a1686ff026c1bf8bf90aea2b0c0db8be106aa287438181c90a3e1bacb8284f72a390dfe50b8ac324fe026a1aac13106fe0d543cc8bf886ab0d5419f8ac286ab04c41aa837f9836026a1aacbf70e0204c40b48935126e0e5450d8ac3036e04645f093f917ba49f43f48be90fea2fd219fc33f28250d467ea82c5217d0cfe3d18bf5107e285a17dc31307250b962a2854306410b7e49882dba2623442145c0710f9e546a126d4412252485a0e4c1c9215a2fba0e4cac103922fcc12682611435093612681c917e609864dc923e849b063404d41f1868a22420e4c0e10f262fc20c9c9af175d053e05f8bb882830b7c16c8338821f0684a254107811a04a429a84c30b3e168438c8107021e26642b885750aa2154c0a081931db206340a782ff052a0d440e2822500421ecc0e481f0838b0cfc1699450829f06340878107029e2f6c14a81c50106183c107414f83260234083810f098614d409489990aa23b640c6824d0aa60fac38c859f0b3a16440a782e503e2552c2f7860f0535093638c859f0252196c17a81c9052a0d448854193831a1674083810f098614d4094899907d6064c2cf859b0b42181c95685750eda1b4c2138ffd09b60e3c5228e471bd20b0c6ea41938282130c29a8129021e508c4cc4141821e1c6429a86f50281043e2ce808d03260934130810f05660044145410f84c209340c9818d021e1bfc08387190b42167c04681290a6a130c3aa8ed905b60b94196829b0cda07c41388517012e474a16dc7550e32167c88581c907e6145c0f8829a84c3041c0c6810f052909360c6810f2756041a0c9c18d021e041c29a84c302523b3c38c85a10b3e02340c9854105ee153c2a981c901b23e9c14a802105b6098412680a685b7043c083818d02521c640c982f7052a0724046828a832706340878107052a0634087810703260d444a5829a8327023409484c30a6a1c64083819305b60634087829b06aa07c628586bd0d9e17ba0c9c18d021e041c38c859f0b3a164404681290a6a130c17985eb0aa6554c14a8fa7029f0d447079450821f041c09482ff0cb60e9c046810f029e01dc1ac828a829f0bfc09493ea821f041c14c860905fe1c6409481c50cb614d4046810d2e7a043c28586bd0bdd043e14c87950e060e3a083c6a90e3216742cd808d025214d4261810f17b6053c0f882f505e6386c4cc94750a2e064c1f98107065a2db2083c5a10b3e14d42619493191a3904a2f84df0ece041c94d41f18e3207147f6414f8e3204a429a84c305f60bfc0a785eb05b60b542a88553067a29141c0414f85fe0c0c17d810f17b6))) (q (ReplayFast.packedGroup 6 0x643d181b101c22612149c0190f460a4a18ec7a300310a4e172836104d60bcc14989ec85e71e5400c42e581c209aa0f8d401122100660f8801904d606b4172836106c62492172c577224a20bc934911705e60c7417283390e6e1eca172c1a1033a0b9218ec345033a068c6e1861301ee0c743a58e8312522312179c34502f61ecc94289d71d062442172c1790ed609c20f8c01904d606c44c48261120100660f8834f077a006448e963125525004470401984d606b490e81f1069e0ef41a2819f03464ab437292a900321c5c09482f32df60bfc1ad91c911d9006613581f1077a1b9495483450a4a0074005801900260b9447d43bd84d60ef40f8434f83e20d3c13583bd83620eee0708900869f07c4135834f0ac60384488434f84d60d1441285251c1a23ca0f8c79304d606c44c2892102c606c40f88984863b2494b1888e883630d4c0d8426b87760c741a7826b0e9e09dc4be891702c6559c4a443bb8f2e09aa1d9c75b2e9d0ce60ce81a31ef10c760d6826b0f2e265a13dc1ad120909ae0d6833904d60c7414e81b104f50ea6365827084f70a741c7893d120a06840ce8019033e068c00980d3019609ec79082b71e710de69428990867309ac18e833906f20a740d889012c3a1e94490437986720c74135829d06f206c4b1892a1130a06740d1839f01ba03dc76987371ef10de61358339031e0de446683a5868a3a0a1bcc29d03610ce60d6831d04d60a740d081a3124a0ce44c4816928a10ce64d2834502c62e8c0c788e8863b09ac14e81ad0342068c1ad8339063a26944c4836112490c760d081a304d60a741ad8339035a0c744b8837912790c760d081a3053a0d6c19c836d06c624e2135c1ad132e2794135836d129109ae0d6899713ca0c741a79279035a265c4f2826b069f0d0c1a281b112f909ae18e8399104e491c135431d8e8a1d2c4be827786a65d3a135d39713c21a2446e892901ee040494289cc845f09ac646809a835b0d5c0d683a90006026c0d0819d191a06740d183a504ed06c63aa974e835b1eac3cc81a103460ce4001809b035a06c41178237033a2eb2117c9811312169c0d0819d0b42068c34d89390d063edc15b9034836306840d1833913021e644c485a70b421a6c49c81b10d06411a0d8c1a103460ce44c089890b4e067c2d0869b12721a0c86b8275203506b6001809b034206740d18349035a06c41178fcb047640cc1d982778ed6100a117c1b10006026c1a4831d076642ca0d8c00301360d240d083b3206d06b6001809b069206840ce81a3292606b47d7817919a506b60d0819d035a0c74a7d41ad834641520c3c9d10135037641587e5104e491c8c6931b23b24ba2060c59129b1021e00681a12865007ea7481ad008209ba00dc6d723ba5a3a00ac34f01350036006801f003600544df808700060d5cac580c10f32021e06e808709ea061a06ec08701ba0eeca7989bf030e06c446f897f1236215c4cd41b1810e061c06e895d03224e0a043c9bf030e037404381b112fe25744bb81b7120506c60d8808712c6061cb18961f0f2e249a0d8c08701ba0eeca7988df12ba0ef2043c9bf030e037404383bb077e06c4372822f04ee116c4ba8ec101ee2e3c2b289771f5a12841ec847288b7061c1bfc345067f21cc95a4277830e546c43082f8845f03741dd94f3137e061c46792a9118d06c606e83bb29e626fc22d81b1119e2354a8d9445118d06c606e83bb09c603dc22d81b109ee58c448541b1aa3601c4988418781ba09dc1dd818713c606444d189bf29e612d44c3418781ba09dc1dd89bf29e6261c47381870906268a0c3c277030e1e644f7418784ee03741dd94f311ce149c4df89871246207c9a840dd810e061c06e84ab1029037606e899e830f06c44df80dd04ee061c49189071226240c493928f1235061e4df80dd04ee08bc4f789e7030e262a117c1b1137e08bc4c989732ab6266a117c9bf045e12e404d826112fe0d1c741429393720e7a117c541253a06c44df924b12e625ec1aa8a0d10d619ec2668a2e836326fc06e800d003e006c00a800306ae562c060c33f000600342d2801b0b2e03040d8837f0cf106c6001800d0b2e09bc1178293036103763a780870ae613141df856102ba26fc3cb87990b3e037425c854081bb16a406e85ad10d646349f48c7912e516b613b92b5222e274a2d4c9071226240c88b88771062545406e459f8f321e5c3a780870ae613141df85610f2a05744df809b0b520a642cf45a9933625fc48d83472ace03722cfc7990136005400f89bf00360034ac5874f010e15cc26283bf0ac20eec2cf89071226240c1a38173230e05bcaf6876b04dd167e3cc809b002a007c4df801b001a562c3a7859f010e15cc26283bf0ac226fc13b83bb02e6461c0b780e104de274c4c3876b068e57b22cfc277134625cc0c3c18701b9150613b866513c50ef613b885286ff021c1df83bd06fd09de13b87a7032a1ebc4e044f7937e25d2266c0c31aa912e633b80bf17150f660438573077e13143b1918686ff205449f849f0d6a1afc001809b001a165c8e188c885270a4c4cf4277831a26fc04385732b3e0efc2d283bd0036167c00a80d3102a0e2424f87930d361afc13b432586b2026a117c5a5003608bc138426f864a09bc04d43779f723f1c1608f5686ab4a742bf42778b3e00540e980dd0b4a) (q (ReplayFast.packedGroup 6 0x26a139c273013509b6136809a870b19cc04d41ab8356026a1acc669013509a6134809a867b08d44594225844a026a18fc96d01350bd633b809a8323064414c42cf8b92118a14ccb3f059e357414c87a712d50b3e14c800301360b3c67583490f322cfc6c481630f4e361c3808bd918b90b3e14c82cf074e0a6459f82cf18ba032c17a87991b121d540b4835713ba0c7ca288b670fe235bc34f80d91cc90c7e3aa816906ae000c04d934127fe0c7c2cd85a30c7e18bc1d187a7189e52d45d08e2f17990c7e00193ff26821d540b483570136194c22d890d013e2e847988da31b6e45cc3ef42cf85321e6417a875502d20d5c19e8b670fe20b3a17ac29906ae1d541c289eb0f32362459f816918ba0e0c06582cf0fe214242838dbb24c20ed417a42cf967e31740658d89070638546b74299967e0c7c6c482990f26361a14cc2990fc21d9c69142998532026c0db8d5d0cee02fc16786e50af20c7c6c48d2309962a3c9548ceb070e585444d900b170a052c79e42cf863e36243a7829901360d644b68793059d1d9e9ec8c5c8af337fc6914347925e0a7c1c89466863f2cfc691927f18b90b3e6c381b71ab90a66691834b167e0c7c1a98235059e348c62e836b0532399c83783871b110c7e59f8d2319d60d1c0b1956718b90b3e3b38d8718ba1f841678ceb042e0c7c59f42cf967e1f84691834b06a61d9c6c3823518ba0d941cc882b10d22d8c6bd84c3104e206438281230eee0b3c6c4829f0af11dde59f87e102462a3469147679a460d2c62e87931b12348c7338b3e8ebb1e4c3d384d30eba1ba238fc0bb0e3d1d7691e82611b0634ac632874586d6495238fcc57128229ca0a7c14f01351ba63d287a709a6348c91e87931a3a34ac88b8fc310d51ad67778e752101134e269818d161d134e35a8793168a1ba42698b388dd3063c59f8575255a043437286e915fe1c0c59382d10aca288a374c34515b60d7c6fc8ec7105e2c9c93494c52a362c6a269c18f167e445c43b883109a62bfca8a8ada89a71ad40c78b3f06a6445c43b883110da45343c98b4515b635dc3f083872c2a5aa426980f714be0e8407b816906960b0c04d8c4904aa093c6ee90831f811ad635a8b468dc717cc3a146b58d6a21dc365c83125822b6a35ac775072a063c59f87b3222e48f459c4689834a387411b8ddc8cfb417c04c822e8cf310ac257939125d519b6775823d20451996736823d1d110a4e14990928ca71d540018dd885db5234af682ed116119268349023047e4182149c23f205900068f2800083e30a4c0f846418b160bd2006c00d1e5d045e0068116821f003408740b7801a02da317c00d2e5d18a6006910a8c4f003476e42e1801a0b8230bc00d0dc51826006898e8c0f003465145fd801a3e2a2fac00d1d5d17ce006928a8bb7003447b45ad801a5b5a2d5c00d1ea916a600686068b4f003442e45a5801a1fd22d0c00d16fd167e00696be8b2f0034b13458b801a46022a0c00d0c81145600686168a0700349e644f7801a481a27ac00d2789138e0068bd289c3003498a44cd801a48e2262c00d242112e600692b8896b00348d944ab801a4542241c00d22c511fe006912088c700342d54021801a008218ed1cf063a09141248ed088b7000ca1443d98f160cba1dfc23f2051091e1238fc6877b2cdc0db8d7c8777000c142809a86a30d44859412f825e5cac931412f8806224c93183bb01de044c883875d0a1e05a4284850324d6118c1de812f0f2e06521dec5a30b2a000c3d58678877704f4449413f87ee189a097c893027e0064931840301de441c3ae850324d6011c1de913f0b46143c28483bb021a05a4ad4812f08c6003c5e78447077e1ecc36094d2877f58ec1319144877b0034287850900ba481c8bc80208777224c20191070a0614543a1926324d6011c89f875d0b46143c284810d02d256a40978463001e4d845e7844704c6450a1c6cfbf10762c4a1bccde31c860afc71943738a7e1d0a1a7cdad1ed50ce66da8e072b2636f2190c45121510c767fa82431e350c167c4909d05824332179d4ab1d89091e77c8247212d0b966ef8304854337ac6f685608527091c84b82bf20b907c677c82bf1dd106b680490890b16424a00cc1ad003207c4482426b8cda026a0f8c019035a06c44b882f303e226841358293132248f4172429392e2256418e832112b2048c4b88293054206840ce81a30f2626941c687071f560b1440d82ce864325644b882a1034206740d1832105860e247d5432192e2256418ec79306e62692179c1ad00320bcc0d8897085e700640d6890504d600640d681f1134231a4172c8d10526058c93a8a4101ee0de2149c37b0f2626920f8c1ad00320b94482401980320c7413581b10776261200cc31d03e209ac0988019035a06840ce800b033e004c1a2829305e60c8419c834f013651f41488311010a3f4c495434fac5e09ac0f882f30642149c413882f104249a42be847f12a50ce61ac809b02f658bc4179269222a546c0c294c513690c8613581f1063a0d140ce819f2c3e1d2c1b184e112520e6c2a288271042491c19183210ef6253410b82bd04f2026c1ac8fa4852707c4b18831d04d600644888ba924661e544f641f180321e8c149892100321e54135852505260ce446289250e02573c45e88692bc607c49f0433983622402149c29304d6) (ReplayFast.packedGroup 6 0x8a0c2c18518cd22f605c81a904e5061656f81b7030911e617a8478916f025402f8020835b02bc0d648a58cc21582448c1fb285922266638cc301c22bd243ac70f06e5085e10b8402909b391415f8de49047396472d85168eff0c1c1b9439587fa3a921bdc38906e20dea06ec1c9071a3efc1af80dd15bd0dde1bb83951ed20afc7bb4395857a35921bdc39506f51aa61f884aa877b419c0ee8fba873b11441bc43979bda375c1648e6a872b0e547f782c11f990e5616496b886f73df47af82bf1f310d0e19488bc867f40f486582411e09085e0bd867081bb085c1a180dd0647058c1b08890842f0c9414e837b05320e741ca833f01ba058c1b083431462085c191879315250dee1ce8325067e0e5406e829d068628c43cd837b15250e561928397053a0e5419f80dd06861e4c659837b18110e561de80dd06260e541c78793067d0ef619f87a301ba0cfc1b08395064a0c0c8259062873b58c406e433f81ba0cfc0b18361053a0d0c5ac88751462229437286eb255a3152191c32310464f0a19fc29d18be03740b1888881bb0d4c06e8793067d03761ce80e101ba30743a286a919cd0cfe1ce83431dc60cfc1ce80dd068633d491e8ce90a36158c7458c1e867f0e741a1833e873b037414e83430efe33bc1ce83bd19d90e763d18397053a31cc06e83030a7e1c3c1ca877f2dbe33bc192817306860a64a83839d19be20b43b2876d11321d0c2f88a7f11ea335c22887f08eff0a743bf879319d91dfe14e80dd064a58bc41588690eda3064956963927de33921dec77f109a4d620aec3bd14e503761a9829d11fa2944b6c829d064a58bc41587e5226e339408c8343174605744808cef116e037497a8cec920304642ba874f0f262f3494a843b19be267460c48fd8686240c47e839d1372295c3c989009207240c3c9836b01c23072481c36f06863b842938119070233a497f80f701c24a1467a490181c2295247ec3430a4e0464a214397872e0c923a3c17d11710e5e1cb83670686380c2a28d58872f23f4091829d06860e5c1a98b5b19dd0e5e3a7879306a605cc0918367053a0d0c5ad8c7d19da3064413882b036e0e5c40c886919ae24043a38cde92030a74382911f2bc6339247ec7072e1923eea27847686f70dec0b1821722d64fa247cc0f500411e9e3aa875d86a627aa301c5af0bb2076c301471f9e6a037c77946fda102402413a902e8a071ac4a6a858089bb166c21e8502868f17cc37e41e18bde118a0c8c3c102ff48ac5424135940e04d454b87970f260a645ff8a94826b1dd426e8a0703c20d1c0c8817f02690d1e3ba835302d20d1c3f041e194a6281c40f886b03c2064488b870d8f4a0a6226ec7a70322281a09ac7a5026a0a620c8ca9503c21bac0c89359152911ce05f82f50945064654a8a6301c206420f0c775031a2a240bfc17f0eea06440c68a63140e49fc519417f8eea063450384c30eea063400c817f14a6492c40f837b0aca21ac6298a772a362a045368573094210ec1f4853109ba53147d683cb228e11cc2148f5b00aa165a0bfc4c30eea06340b4875514660e0c4a08c5314ee1fc45404135831a04d454b8a89222e21ac2f48a32826b04d4b7e838118ad04d60bf81351a56360c91987a71b1905fe0808d1d01c21e9c6c041358e3e04642b193b1114e04d4372807100de05fc3d380bb03c105fe6948cff02fe2e1a0c6c18d031e1d72384c7090e1a138423f87728ebb1ecc3ae829881b7342c06d8d2891ef110426248f5871e38ea33cc7010a4a5cfa11ac2350cf108c611a82308d8708d436148f3846a320217ec23516f5007e11a801e83bf08d417e409b83be026a142c235050923c6b7a809a801b003404d410f821e026a337c66f013523be8bb809a91db28b404d40b7816e026a474d2870135239e5cc809a91cb4a0c04d46298c52026a001c0030135238611a93e485c30b8404d46178c2e026a46fc2352a89237611a917e91ab08d48f848d1846a560a467d1b101351a36346809a8c0f181c04d45fd8bfa026a466cd5b013504ee11a813a866f08d419b4137846a04da463c2351695231611a8b9486fb08d41be46b3846a1aca45ec23514f90cae11a832a914708d445148bb846a4e4a459c2352b0d160e2c1809a916308d4b99489b846a46f2058c23501611fae11a87ea910b08d49fb487da322026a430d301013521768fb809a90af08d49844853846a48b2421c235175520ee11a90a089cf08d427348259b56026a410d1b70135207611a93fe903708d45d04817846a52222f6c2350bd9205664f809a9017312404d47f79136026a3fac8e5013519d633a809a8fd308d4a764769846a1da23e7c2352d0d167e2cf809a8f5f08d4b0647ab846a56123c6d51701351dde11a91988ecf08d4a744677846a574a339c235291519a611a91aa8cc7221404d4661846a469232ec2352329194e11a91a0836b08d40da4579846a464a23fc47f0135141e331809a88b7198404d426784ce026a12fc25f013506a60d4809a874f08d48e1425b84b6026a12ac2550135097612e809a84cb099404d425984b2026a05ec0bd013502fe05f809a817302e404d425784ae026a129c2530135092e125809a84a3094404d424f849e026a113c227013508a6114809a816702cc04d41af846a06ba14ac235052908ae11a822a8747197404d42918522)))) (q (q (ReplayFast.packedGroup 6 0xb92083c6f90de2041c23142f78b160bda37bc39128aa4712377c0190dde1bdc1a383f308c520261ad8d6b06e11ee613490f704e506160e4838d06be3efc0c247698ed23fbc15d8fcc8ed30b1415b90ae8dcf44fc00d4669833a0684117465dad62158231acf151e221a9c7894605927a3bca16fc38305bd16ce02088e08b630d241a588888b1f46bc16987a68ac7041c37d433fa3be119c8d1432b8da61b2418e4297852e3422182c97903010a963698fe485475cac3398a5e84eb039c3ed8871222908f62b1929884330c8419540b7a1f6349a012c239067e0b7401280b71b664bec10c8edf047e3bf210cc241049240da05bc02505ba08e405b821904823fec0f181af0b2247ac06f8f2884333b5c0f181af1e56220a05bc025016e00ac1dc85af047206642ec805128ba06d4a2482cb047a3b7c11f863504ea086477e8eff0cba0a8c77d423d804a0b74120903b04370edc42140b785ba08e410d8241049240e405b903684370b7411c8f011dbe02dc11f892e836b20244338805106e0ff466e86510c05009616e8239207e3c1c0cd823d012242dc97d80b71b66430c1fe8025077216cc18290cd2a6e19cc0f18f89201e01440da88050f7220dc07e898c836b01442ec819b289221ec165821b036a4274151c2a3054a2192182c23d216e02dc86185b30dca163c45881af11063e241828591000a16c4491883505964794a2481cf201d163e1fe83b9033607540f1900f0bb219a430286eb0dce263441a91e50b1e086c43d4669910220dc0578cdc857b0af43348dd105863782334c2b9056e3732121cda71c3a090c6ee448590aa1212329c0bf08ed0af671b8de7057a374a325d63b1922450a2fec055004116a62ac91610955081e09482072c1114663878303025214fc2b1851b222e21b48a68a8524761342283c52506ca246a12dc3b900662634a308834816f513c12d406780ce02dca278324816f141c05b80670986174c26387330df502de2838067098613e40ce8555099213ec2d4851905ea11d405b92252da914660338049098613e40ce86730a3116a628384c300ce13e425684af0942105c23586e50092174c26384c90df61e4c2d480f70226063434f80d90c9617f46d7464b9ae6229c62545fd9b42037c6e345a980ce513c26184f90ab21e3228cc6690ab2132427d8181121a11ac91280208a0f019ca2784c309f2155c18f44e59b4e38741248e2c83d307a43d543a781660082033c4e500ce14644488e18814f029c010406789f6141421685c70852141c27280670a320e9c44d89451c31146603385590a0e0c940c04507833a155c26384c30a0a13ec0228519085a466c2e38621074e1bec0bd85fd0ee5139626184c909ca0114089814909ca011428284fb085a07e48cd44e58a0a13ec272842d08521b4427ac85703f2000c14d44e580ce156497d818080cf141427d806712d20974a13842c80cf139403385070005019ea178041033a155c2aa84c70a0a13ec2d4842d0852466c2e384f503d2214c12a864b259602cc03345a989ca141427d8dcb084e141c0ce8041099202cc010807927ad141e423817d0b5113960ce84c909f61394283804128b2214c2e396a11261141e272819d0aaa131c28284fb08ee44ec3b3803b085a197c27a41a5834a369c11e8e1c89cb06742ac8555017e11dc19282570a0e097c3c680450ab21e3426384c30992141427d88e9022613d488e434d876e194c00184e5069a1da2272c6532a520ed4272893f000523f6b6d8a5f0302156445d465386ae139400183b7120e23f433996db076a0eac4f58653189d23f600183b709ca0d5c47e84e5076e0d5c00189070fd613e41768a73015e0ed4775434f869e41b249fceeb20c2090c7dd493da0e6090c7e04935800e04ea201c89301de100a272c3b5285e1dac1ab84e4875f0ebc3b589349273477c7b189378ec6119a49ac3b706ae241c1da84e4875f0edc1d7822e926302d4010413982722b640678b2e925f42dc1208efc872b0e5486048fb903a248447d492d8b26214a495d161010914267f9824521fd019e28485050992019a11bd1c7046e08fc1228fb2846f414411b8ff4924f3c6c11e90508adb15b459a80cf15bd249640e83310fa10ea61d489068fa3207427387d10455248e44181af0012483a490c13b000e32b21ddc7690775007e00f8906923704741cf8b57104e20ac40c87e522e1245e1b4839f104e20bc923926928ee4912489c6f725591df605287a68e270294a61822e8c4f1c1441c45a98d1250bc3be4207840e130c29896791d9e1c4c31385a923c5244665b839e89bb164c26e46e380321b8a18ac555062907163aa81c4921744b448348b7aa2208ba0a7c325029d0ce66dc83388d1b006427043a3833e22da17ec29d0ee5094e1d1868c81370bf41294015802a026a464c041208109b6464826c920f524c134490583461b7423149038956158242fc01922ad212eaa58eca9043417c41042e181720b8230bc3850c2d181eb3d8606908b217c422885f1096216c42783c30ace452406f95c285bf034434382de8fbf0d8c3a58101068a24a2139c7df04e524062f48c3a8efb069470e823f1c590b6e1c1868705b61df247ec26f0fd2524a469d15311a627d2033c067004123d65be8a1287cb377470e82451c5908ee1f281a51c9a08ec6f3471f8e3e) (q (ReplayFast.packedGroup 6 0x76c39e87f923ca070443d91d11e8905660c78134805307d40144089802e000487586bd002e00c614d8201216d00b61db876f002e000487581590d15000600b90e3002e41dc00b8001100a07d485b4029852a0972000c0171fce00a43b7800103aa00b47598055006220141394031802e07547268e4f1c56439c0ec8088805b005c0ee81d7078d000600b90770ede086c00b876f0002439c36883b1216d000600b80311d663f9c39e87f923ca005c000827100623acc0149261203221ec14190d48003005c0188eb30ede00a47f3821b005a093c3fc90450002301480c4031802e42dc1db82012426005c7f3802925ee3e4c01883b704721dbc2dd83f70846439c2da85d7037d135e1db86cf05350f1e83b90e7086240620acc1eb216d00b600b873d034e439c34990dc8053005c83b8017005a3d147f38e4d1c9e00a475983c7049e411426b88110f7e438c36985bf02b2022680c8089216d16fe00b81d503da1db20acc0171c9a393c02981d9216e056487343c7876e005c0148eb30472074600b90b6805301a4014407383a20c2a014c0171e8a00b47f38eb30052013c0cb90e302f23e4c426824f208a024c26b88111026469c3db873d21ce1a4c86e83b90b7e069c3e0807301fa0f1a426c017076e210c87147af862646ba016c0171e8a3c2c3b787af002e09cc01686d1040a20e61db829a805b005c139802d101f0754402402d802e3c2c3d7801704e600b40f68805876e45b2016c0171fce439c785802d04e6406402988050ff6086c9b345bb840216ea3e8c3b705291ebe06f8eb28ee70fdcba3476f802e438a3b6c05320311d962e189048e8f03a43de44a389464abc8b24659802e41ea31fc11d1071181600b86048c773f0415b9058869b006423142a18542197c1a6845b0c7e19640b8948723be1d1c00b863a8e8f141431c88c900ce385a31dd04b0d110a8622d859310a60a821fac01711c24292150c171002e18f431f863b05420fd4a7e91de87eb005c1fa46fd802e446c6c946b5802e3cc2345c6bf053519f604c80410f5e19c6463972a89cf005ca028ed28433005c27382190da65cac4598236850b005c14244e7802e09c4b9584e70cc119b6b95822a8cc3005c3b945fd8ab205a43e84219802e08622fac017045e026445845a38a6a51b42d5455f8d2a35a21deceb9089e3af204dc3bd01350ffe80683ff1be239f21ffc1dd07fd10061fb9328873b10046534095806e02542fe41fb83f647e21bdc0a311150de6330944f0e8211dc04c87ae86ef1a2c2718ea0863f16742ca84e1063d0d5e280930686a706ec7a84343802e224a19bd1db124e092411f8ee486534f4c73f432582a20632179ceb721da0ff487742e58de21be423142dd8b262342159c23f1ec90a7683d9097047e40c2147d15b11a10906120942f03a5090600181d30fd2005c147824103010a3e0e980030fd20edc00b83b5030244ec002803b0cda540c7d14247a0de0a3c77741d3875e000c19b800303a618fc1db80171b2255e4121837c8483157c2a98559066a22ea10cc67d04e5074e1db8017045e09cc04c88b1000506d601d913a835b14cc545417d84661a84a4c417b901e074a0b9cf1b1e321a9c78e4017802e0c9204dcea71d2639f2012c30310e9005e3b7876d0136005c0b9835302f605f455282190af20094165944f11220b4c43281ad048e0904aff8ff9205a3a240ed81b4848f3b5462c8ef51de239b40dac051036a4d120d6d44f0359086644d8bb5048e090410c4247a0620b0481041ad9dee3a7437e81ac82e705ec16e817284333ba477c82c11d8905ce00b876f0eca1db40b9832906ed05ce330817d02e624c4123856105e61144698401786ae1db400b8353053a08643ca88c5073a1d1a10cc353053a23140b9876506a60a74330833302f6005c1ab876d01360e743388219068648bca11429d8ede05f404d8017004908b63d1904a802f0d5c1bc81f50ede0a741a9817d002e17d4172401786a60d5c0bd837903ea1db414e822b045a005c2d182b306f617d617f819486f30d5c14a42e587120dc445c42dd86a62312136cadd0dd62b5a11cc201052908661948661043107c66a9854512a904de29292012a3503762618dee81370c940be809b01ba220c42b876d026e0d3a06ec76f01b905d60b485f481bb1db40ba80dd013619c416e837682eb0d5c13686cf03e208e206ec09b01ba0b74172873306f221340ba876506a62292172c2dd0d9e05d41ab94230eda1d941a9839d11490b76367835703e3080c88d40dd81361db40f8876506a61984172409b86ae0d4c06e83250aea11443e88325013603743ca904a81370c9416e888301350b763b7892e813705f419280dd06a61ad43b7809b05b91ad62ba84510ede1f4451c40dd853a1ad436787b30e7e0c941a9845101ba1d1e48d87d081bb1ad4192885706a61dbc1c780dd0e8d1ad61a986b50ede0e3c06e893d064a220c5c0493d8d6a1dbc1928a390b8e214c16e46b5864a1dbc04d838f01ba22cc35a4931848e377c179c2c905e524be0be826c9117222c119492389721e4248dc38f01ba38f2426c84d1c6923a61db873f2e2d23864708f7f05863f3a470c2b9056e3d82458ce2f07ca0cf241dc0990cc220ec8c3489ba12e3dd4160905c910707f444d486585aa0794491444582ce11145e642e59bba) (ReplayFast.packedGroup 6 0x353c58e8c6b083a1694480886a8b4b05a44d89117222a35042d28d34832b000c0ca800313b6351c4ec8ccf19fa2c643178575036e34cc3818d3f16ca30dc0018cfd13b6351c1b586eb1afd276e0018cfd0f2618bc58c49d9986e000c58c816316f233f24ebc55b0cc1274e07b818093a30b147e043a781720e9a317c62f186d273600184ca8c5f49fc6a4460d8006412a20ec003083a34e40c78a69162a33e4b7e8c32883b2c54317841d000633e43068ccb2c6229a4aad961f1a6e48f469d460d8c1a34f43c9862f81c234ea306c0bb1a5e2504619441d8f2634f20d6c755250a495c02386f50e1e23640d6841d0c1a18ba370c037007609ca36dc6e10db625f215ac169056908c61398231045d120e48284829387000c0ca49c1a17e0b1c7c248f9895623e24dfc169090506463728190902f26fc40b879316e9205e0018b6f137e1e8c3f0881716e22d74311c36d0d060e7c311882f0a864b8a4dfc81716e22dcc0708a9e902f205c3d28b72902f000c54f8b6f031e2844950879716e90c26001830881fb04a409282b081f703f44594075845e09bc02080010a0e024c0cd85bb009e030c03a81791166262c07d881109ca5a0c0f2881712fe55ba4dbc3370da609ba4dac7a3296926be09391ec91f70dac1b78c6701c25be2120c24111f61dac137413d827a06024d6c019001e001ca4184b4876f15740c0438980060e221dad0c1218e113c781434f837612620e9c4351c01000e00181d3076a0edc1a744259b22053a1d5c42512550d3e4bb821702f209063b5827280070eac120834f00061e9c496c099125a479a4d5c5150be61dfa18fc14d0a9a04f42f542498976092200bc017063d268e00b91fe9163005c4584351802e0d421d4c0170751192600b8648853b005c14e41a5802e0692182c0170609267e00b8caa8cd3005c33442bd802e0af23dcc0170f71100e00b84028487005c12143e5802e0f92195c01706550cde00b83368a33005c28c499b802e32a2373c0170dcd197600b865c854b005c15248fd802e23f24cbc01718891bde00b86f69327005c8e248bd802e22f211dc01704751c4e00b8712846f005c11b401f802e007a40dc01710351e3600b878c8d13005c34442ed802e0bb2123c017048d1c2600b870890bb005c42e43b3802e0eca00dc0170035107600b841c863b005c18e412f802e04ba1c9c0170725077e00b81de91e3005c47841c5802e07120a0c01702811a6600b86989323005cb54466f802e19ba477c01711dd23b600b88ec8c5f005c31748e7802e239a472c01711c918a600b86288bc7005c2f1498f802e3e8a4c5c0172bd9262600b8c8e919f005c4674987802e4c4a303c0170c0d232e00b88ca930b005c86748a3802e228a485c0171215160e00b85828c27005c309426f802e09ba2fdc0170bf5250e00b89429303005c6c9497f802e526a430c01710c125f600b8ed29043005c4104273802e09ca2f6c0170bd925ee00b96da8ceb005c33a4979802e59ea4bbc0171ef125d600b8d4492e7005c99a4971802e55e24b7c0172b2d25b600b940c92d7005c7ee4967802e38ba4b1c0171dcd22de00b88b692c3005ca464907802e241a4aec017271d243600b890c896b005c25a4483802e120a4acc0171f49255600b901692a7005c729494d802e434a4a5c01721b1252600b9010928b005c838493f802e404a49ec01721b524c600b8f42925f005c86f4927802e41e248dc0171d69238600b90e891a3005c80d48c9802e379a45dc0171fc109c600b8270845f005c11748b9802e374a459c0171ed9229600b8e1c9137005c70f4893802e392a445c0171c91220e00b90d090f7005c8514875802e3e420c0c017030109a600b826890af005c82a484d802e391a3ddc0171d591ede00b90e08f33005c83a476f802e40023b6c0171f791b4600b90728d7f005c78446b9802e3f92345c0171d6119ce00b8e848bfb005c85a45bf802e3bb22ddc0171d290d0600b83408ac7005c8214507802e40921ddc0171d450ebe00b90b2869f005c00183b7069e0eec1d7434f876a0edc001850704830ed41db80030ac609043f4876b069d158e00b8c848a0f005ca17817910a6231c2c98231053a0acc16384e48567005c1598f6c89cb005c83044679d3a08fc74442b385663dd2211cc7701c22b82124d08d002e41cc1248ef2878f0f1c2a985fc85bb0b7411843c9802e13921e3c0170cc219cc0c043b19d1e413a14dcd73053108e621f96e0845b1c14283414f802e053c11687630472565c4838689076108e6116866b047108b600b814f045a08da11cc3af047108b614d858704590a6e00b866b0da608ba116c017075e0a6c0a787b3078e11b4116822e878f005c1d7829b0f66053c116890685371e6400b814f053608bc48386890aea1d3c1d8c17108cd0a6e3ca8239a096053a0edc01703b649ec7c641db83b63d7c15c8fcc83b70b0ca5041d98b2216742b1406387e6145c03185ee83a33f5c00b82c3216906fe00b97810f19022600b90148063005c872402d802e1eea014c4cd2bf9000600b9077076e005c00090eb00523d1496590e28053005c0148f0b01be438c7598017000243ac35f80308053074400b800121d600a435c83c88053005c0448eb300523f9c00090eb22de4114016901921ce06fc825801700021af487541bf802e))) (q (ReplayFast.packedGroup 6 0xc68b49f7800634524f9c0031a3127c60018c2493df000c52e49ed800632fa4f5c003161127a60018d1293cf000c69049e5800633024f1c0031a3527860018d1e93bf000c55149dd80062e224edc00314b527660018a649363000c53049a58006299a4cdc003198d25d60018cbc92c7000c523490f8006330a188c00306211ece00187b29213000c4d2438f80060e3a480c0031821236e0018c229087000c613483f800630a23f8c00318551f7e0018c008f3b000c513478580062c423bdc00316191d5e0018b0e8e8b000c571470380062c2a354c00315e919ae0018ace8ccb000c589465b800627ea187c003061d0e4600183908c7f000c696462d8006321a308c0031a5117b60018d248b4b000c6174581800634aa2bec0031a4d151e0018cc88a27000c64144e980060d0463a82a90721132e010805f1379119633283fd13350c36001830c852b02c4483423b847605c400186c90476210c957423b8cd6513c11d8271103a11d4001823b108609ca11dd44f0476155c2a886c3029d08ee001846f08ca11ac02183330996141426484c309ba0f9411d81a10132086414a8021250201eca6544dd8986019c8df44cb88de119423587f10ac2000ca2780d911260d2c88c8dc5048a36c2242c7a301b910760b28169235d0ea61d4896287cf243c5e886a707cd100e001829504950d7e215815885bf1ca439785f30ba6100a13fc08302b1034616f854b01a20b7c13f8fdf0a8e1fcc2798484850f53140ac422d97aa05620efc6c7134506561098149068505ae0018c2c82b306543ca815902d62c6a0acc16b02b2077c6688785045a063cb188134845b05ac0ef81950c2208b20efc795032b13a40ac8cd50f0a0d14274835f0f0a056466a8df5187905660ac816b0f0a107458d96fd187105660b5815902d606540ef841d16360384116c7931a95077e0b584e9083a35320b5c00302d6132c0ef416b82d61e140ef828709ba1e74116835b15a22c74a018d76845b0a1c3ce816b0f0a077c11684dd12ba0a7c5688b1d0e0a18fa0efc1df045a05a40b584dd0f0a2b444fe8365031e06542be878d021a144a2bec4dd0f0a05ac1168ad106ca063c0ca816912ea144e92a8b16845b144c26e8af683bf1e14116834b050e063c0ca84dd0a262bdc0ef8b170a362e943c2422d845a1e4c143422d89ba0a1c4fe8797032a137458e878502d608b45684543a4a6443a289c78502d60d7426e82870a2606546ab87931639144e3c284dd02d60d74143818f0f3a27f458e940311b505ae0b58ae509bb1e1426e85130a8606540c793d91451150e28988970f09144e0b58c0302d60a1c26e8a3b031e06543c2836b0f26355c64944dd8f0a05ac26e8195221e21ac8c6889718060dac9e044dd8f0a05ac26e96fd0a260e7ca018c028a271e14b7e816b06ce300a26ec2870f3a144c3c242878f0a13a41438195031e29c41af96fd18790d7e2748b1e850f13a43c2816b192a225c58f416b89d205ac3c2828706be06544e68a71247a350c3ab925486bf1e94143c16b0f0a13a46a78b1f187a1d5cb7e8d57050d0c063aa899305520c0432d84c50af90a1e0ca818f14e105ae001879709961e5c26e85a50f2605ac58e80cb187505ae3c987170f0a065429286111212150c2c0887710e220c444c8ad1050e0bfc316835b06be475457b8a5f02d617b41d3462d8f0a355c0ca42878f0a1a9431686af050e0e7a2d2c703032913760ca87030f0a065426e8793163a150c95a88770fba038c05485a489bb065407085750f2626c43a28d41098614d408692ad020e0234b9e937f09ba1aa41eb47458f0a06543a28c3a8e0727f4070879314dd169652f837f15ed150e07b810d25462c5a20ec7850f5210721c5c003071513a6274854315a115f623f972a8a871e142d282610f4a0652274c7df0f0a150c27481590e06107409a45438fbe1e142748543032a098420e8b1a8a871e143d496fd163513a63c2836d0d0627643bd8d790a8613a44ed88770afa065441f890093b749b43c249d98f0a0db498c49298c9a19823efc5a50fbe48f43ef8929031e06544ec8a9b199927662d287750f4606343c2818f032a556c5068683182524a63ef818f032a2bdc4ec8b17222e24a44358b1b248e4f0c56849d9a47a1692494c7a30b491f7e4ec8af713fa1e141b1874b0b4a0d143ef892925ea2c5a4ecc9db13ba334452489df13b206524efc7a50b4927761d2878493b71e143d48261032927665af8c128b4b1e144ec85a50f52276c58d92a102b1276e3c289d90b4a063c48087852c824a8451449d98f0a2c7493f8c3a82b31ea40ac49018f0a1ea458d8ad12c821e9458e434f8a0a155472b834f1c4d1e16001878512021e4c5c14901800624045828785032a02ec0018d030f0a2c140ca8cf712823082480c003160a1e140ca8cbb1202340c9258565086e33da480c0031842000c65d8b050f0a06549f4918d10d61e4c95a8d008f0b000c582818f14b21ea467f87a51a021e5c6818701039a3082381c1950f0a1c0c91e8b17186a250405d8a728e0710743814785832a1e1492a461181c206522d2c71d0b4a0654b0f861106da304a2d2c0030eea16943d9470380061dd43d9462f86da495220ec5a50f2a1e8c20e45a58e3a1e542d2841d032a1d5c30845a5883a06540708b1e85b7034416d441d832a) (q (ReplayFast.packedGroup 6 0x1d40ea828e80eb02c42dd8507063a251401583b90582226c452829503d20a0c3cc807504b61394075886510ad03ee2dd894500560ee43cc87cb0f9a1ed441b80fb13190c76a2782c0852b0c741608295289e1e643b780010b760b0436880b1128a0a0ca2e815912fe16cc25080d8852b0a54160431d8d8602c2160c5f501610a56a2380b0842b25ec33041af86e20e2412340b18da2085414a845f114a263c2c382410162241c4cb89610b9a0bb43b1925f138605bc45982c110ae06bc2bc82ff09c90bb6ad48a5d12e10a5610a898f04de027c120866c842b263c10a826f0cee0a8c1394215931e0a5445285cd063a265c10a8f630ed6477c2df80af0fd605bc27c82ed14e50c7636886c72a190b8e2578158854b11b4a4387632e3d086648d89268063062c01886c70da608640bc8171054a1e342308967050a0f943aa9186854b00c4369821903161b1c1178099116200c436986bb0d8e08640c586a50b761e6400082a511a246a44ac42a5845e0264000876d0e7a20043e288670c0620841fb83fd0b6e475c49742198062161c0c580310da6086423584af02b20a0e2dd880d0f3108660c580310d8e000435d86d30d4a211c10c83f70b761dbc3cc8507124e16bc7ac421982b2470425b867311c211ec31885bb064e09e4283418b80621b4c4c785bb0f32486406c89c309521294b1e8a6680a7201c13940318da21af436487a904320fdc345805300021f44352808900621edc2d7875f1eb222042b187fb0806062c152421980a61f440ac82190cde17f434580890062052c0388a0f11ea285414192d684331af44d191c100a61b2400080310fa21a94171868a80a7268c148823b00a6470410c80430d920c7210cd1c1179e4dcc10c430fa9c60362029c9a3052208ec02984f9061e4424b4a8218861f13e41d4831d126a5d4a029c3f729c614c491286c900021af402940d7924a228a029c6a50d16022401887b70ebe16bc43f8f5923ca158c02980d712610b8e8d482a482873a5c77780df1e65022e1c489cb0c11019e04581791172019c3998953114a25a416488c880cf130c315806711920b2407c8952811705e40458dc90e7e1ccc1a1408b805a022c2e181df031e0c448aa408b944618acb638179011602fc05c802d0c4a177c0a182e32842579c20c800d0756063c18791548757270c3b085a285c7178451182e303be1d841d585df0b5610321d5c97308510b8e2c288ea83bf1ecc0aac74f0cc1050e2ef85e102860eaa045c02d0fa21eac44d86c3045d00b60b8817901161b042e081df005a055449c85c10d8224fc4b280bf016609643b587a514ca507ca82862b2c5a10448a24155927e2292016c08b0d82077c2e0817902e224fc4b2815508da483434982e307ee00b420745ab8b56270a207c8a50eda251449c89a90ed6262a0efc93f1135022e49f889b011605c449f81df081e229449b440f927e482c2834155927e1b42045c1df011616140aa89c2811724fc04582158d8e1b42045c1df042a022c0c7893f241a1b4210ac1df127e05c410a846d0d8e161c2079487114a00dc8ef86c50ed61d8c00c971f070a1c2425c87b2842b05e410a83e92e12109c19fc46f059f1daca0f4215927e259410a82cf130202fa167c2cf127e2594449821502e21bf4059888b14c90b3e49f889b03be00dc0bc817112ca178c21391e30a2214141f5833f1256477c36d815300320b3c1a145e383be05e40b8846f0bc61252362c1431255077e0ef893f14d2077c368817902e211b436385870d8a4ff2534c58512e714f44e146c5a212178e3b5897283bf056472081df134611b436244118d8200dc208969c805b259401685e32aea1cfc2724a6782b213bc406495585423d8a406c3fd12891046af2853d2a9a00dc2e08411101a5b1c3b1813d28e91046af2853d2a9a104400c8125012924fe3e8826483bf1b040ef491b8d4e1e62470c91b125e0ff447046738ce624fc1fe8954877f25141df9088934710ac4d1815894cb08bc389858894c70e443d3437d8eaa0df2530c3fd02b1090e121890694bb1d5440d976a848725c412188dc94b7445c436884910c603dc1c94a59919a1eca1c9c4ed07861b941c9413d824e12ac2d5813c943f14fc50f851694a7372c2ea815a94a302fc17a8272949f58ec0ac4a4980f60562523c0f714d60562522c17904e5290e05f826e94830fa40ac417d8cee05f4114889c947f4fb40ac45378a6e056251dc11d16a5168611382250b4118d631a80df1e910a6e14d937718950e561ca90c4811f39fc34582b7011d000e00195528dfb000c37e4073800601ca404c00310110c160018304830b000c0c246f780061bda14bc003052d16c600185b0816f000c05b4a3980064e02444c003111123d600188f4846b000c11a40db8006036a1c6c0030719072600181c8946f000c87d437580060dd2146c003051918060018600946b000c7374a33800633ca518c003213519fe001867e945f000c7d8437180060dc2516c0032aad272e00189ca843f000c10f41bd800606f24abc00312ad250e00189429453000ca914a2780065092511c003284528860019418943f000c9ae42ef80060bba50ec0032ab1286e00191888617000c18549a18006268250bc0031911284e0018d0e9423000c6824a0d80062c1a503c0031a1927f60018d0893f7) (ReplayFast.packedGroup 6 0x9c40bb86610aa25cac4c384c31d9a42520bbc02d007a457c37893730302461420b83f4825f425413840fb8022139a076c2d90fc5027601590f11ef621e48794015a82a102c01e8495005a543c3b580150139028e4268de9058a398200ac0190056028c2cf85310986025c455921704020b5c2c5801501661d8c3dc40a38a6249c400c84c300560e1422d830d061201ec1008763012e0d1c0768021074e028a04ec53124e2130c04e809701af085c0978e10814745f4134409d803200ac2cf83850a62116c05184c304d6025c4559161242e162c4e185770f2e12ac059809d0ec636748be890703da1a7c2f7861708fe0b9c274818506a1028e37a86e2813b12d42cb80a10ec6240a04bc571138500b68a785d32a4a07ec832402b805a025c015823481331e944e1402b805602640168097116224b4015c097005a08bc0158891012e00b43244097805606d401682431b2200ac04b81b5029d025e0158037225e00b404b81b5005700b4015809d0146035c2c3838c81af0274015802d045e02641f280a30ae20cf2051c09d0056086c01680d7084a36444aa85cb0b82028a06bc0d7005600b41f2822f12ce44ac015802d045e259c1f2837d01af00ac01680d70ea61d8c11840d7813a00ac10d802d050a1f4c06b814f0b82255206bc09d0056086c01687d312de053c344971f0086028e4c0920d12e647d204ec02b005a090c139402b805a08dc04e80d7014615cc11b87630056206c47e402b813a028c21d8573005608dc01681a505da091a051c02b013a08dc0ce821b005a028c2c382410f6612f407d85cd0cbe17cc4e181770ecd03ee01680d784de0a8c1bc40a38056027411b802d014615642a980d7255d028e11b809d0146206c0c040a38ec647ea015c74f046e00b404e82410cc200ac3f4818080571e5c015879302d216c204ec237043600b405185cd2a1a3d8c4428997034a18f48ef822b0f261e5c07d81af0e3e2f5404e89c301aa14f4a2792d0835f028c11b802d043654344cb81a50b9a3d8c8ef822b0f2e221431e8dfb097612343c980fb02d2270c42081ae8457028c11b802d043654344cb81a50b9a3d8c8ef80d782d2091a051c237005a09bc051809f0455028e11b821b005a1c7c2c380a30b8e174c2e8853903bd028e11b802d04361c7c2c3826f01ae157405187771bf5035e11b802d0e3e086c2c384bf04920fa42b983c904de228406b8237005a1c7c10d8587097e06743d9823b289e14e211bc92d285e231c016829d00560b1c0bc82b281f708fc07d421b846e0ca401685f5065208dc1958671005a00ac23387a90f460e8c2e385d30526096c2e8829d0056056410d834906960b1c487899b254627921d1c853046d0cae11b83290cf908de1948236845700b4139822b04dd0ca6194802d0d8e0cac1c6cd9113010cae01683290d8e1812194c6c10d8e513c0168031885605640188e98847f00ac0ac91c12a1a119211dc9430f66182c2704237805a08d6139826f0546231210dc5310d65025e4b786890ec6025a07dc5cd2a1a3d8c670899e805b03ec016860d0d9226da10cc4692ea504ee06f832681f723cc07d8921005a04ea07dc02d01f604ee195860c81631ccc05840fb878e00b610d80fb005a183411d881d08e100b607d809902762354015912f108e010c10d802d046904ee07d8099027503ee3e8821b01f60e8c11b8329047e07dc1c68159238208621d1c6c90c1903ee3e8821b029e07e40fb80fb285e05640a7823f289e086610c802a866f11ac8f7423fa09e43fc11f87b686530cdc4b4823684570a8c11540fb81f60ca21c6c969289e10aa194c7d103ee07e421543279e2e39cc78c842b14c10c762538158857f1da44a588bb057e21ea179ca290c810b262958e2109a10b064048192854b2ab455380e11725095e4908256848f23740c9838f048d0a8629e8158852b1e1445489d8851f212443042838bc2177424e425b87fa0efa122c16906810866747823f043108d621581590a1208641228328843324ec87c41e9885641340ac41c985e60d7a0c9c193071a07220c9ccc50326072201fc47d02b100c684283fd211500b6367860c805700fc01586d3005600b436789a2805b00b401587d1007e0cac0ea81e303f200c203ac68b00ea24c2016c02b005a03ee11d860c81d703ac30784e081d716148cb84e0805b513c02187cf005a08dc10d802a816b4abc4af818081631cdc107402d805a00fa03ac0df0d7d00fe306802a805b1b24015c0b1005600fc23785cb12aa3904884853109860064360802d0d8e1d8c3b584b3244a142c04b85ac808310b40ac403f807e268c01585c1008200ac058889b114a05c449c40418d8200aa01fc02b00821b1c058802b0eda11b41508f630b92196403a912f007e0b244594075805602c4452800705490106015942f016100ae05886d10582226c45280410056211c41d84612b51010605882c11136229414a81e9063a0a0c0ac894500021e642d785bb00821b442d983a3137611242568165124e086466e82350bae487c38e85fe8057141c0cd85bb063a251401583b901620b0444d88a5052a07a414181590f32010436886690d6a013c0498075089212b466e88350f6a03a40b880b5046a44a423e40758a0e1ad404985bb009e066c18e80b10582226c452829503d2237c0bc82b301f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbd2135c02b04d50ace015838485470fdc25e429d87ee0f6a14cc3f707c10a4e1fb83dc82b310bc0ac4285884e0562134c42902b1096e1e98158849b12840ac424989520562123c41502b1090e20b815884830f2c0ac423f879e056211dc40902b108de2038158846b187c0ac408181020562118c60f02b108ae1e8815884370f340ac420b8c3205620fdc60b02b1079630a815883a3104c0ac41ad8842056203cc07902b101fe03f8158834b14c40ac418d87da056209ac3eb02b104be29d8158803f007c476409d80561c2200ac09d025e00540c68135034a21ac0d685770b021e9430887010fe228e4015847305b627da0d2c581026a04648c681a4813b063c04e41ada21e0a620d2d41b0fe106360d681a5031a04d400a96fd18c906b600a81a5031a04d408c836f254206b43d282990a4e56320d6d27f18c506963cb809d138506162bb89c2802b06b400a8aff0eae027409a8345213e061200ac015034a2d1200ac793002906b63cb8014834b06943f0801515b61dd43ab8f811bfa027409a41a5802a00ac0b4874f0aea24743c99615070e1e5c2698b450f4e23949598299026a0aa49198b3909860b44478884b030e202c1bb85e709b2044407682f2802b00540d68757168e00ac0d28adb0dca0db41cf8187105e1e945939269222a0a620d6c18d026a1d5c57f8a33068a1e940c241a583a21f840c68135034a2ce491a870c834b2b6c0c68135168e24743ab9285035a06920e8c18d026a1d5c5a383690e0e1d5c3d29513053100563ab818d026a2d1c0158b450a5a1c04b0f8aff0eaa074414c81e507aa1c8c3928b390dca17c447895bf2e56061c3ff80152c76322a0f2c757168e1b2c45741d18eae2d145a3924315b5069655780f71d5106167f4829882ef26441228387220d05b60a484b482ab23ec705412b82565da20a0c62102b1034634380d081b700ac17a8154817712b40ac409d81761ba404e861081770504015829909a6036c05d82f5017e03841eb8cf1265e12841b0834502b25d041cd41418f26063206dc29901b6134c04e8d6318c644549268832813b0a6407084d2812f00ac27081848107020c3d281768107012404b84f90ba60f8c4038083238214c426e819d005a0c3404e88d9034a05040e2855302da13dc2c596aa834b0674015810f044a0fac8cb93dd0b161aecaa58998813b02740bb418588fe198204ec09d0ae2025c27c80490ba6201c0fa83e3238214c426e819d005a161c8cb92250e3e138425a81a50b2d027601684f923820124041809707c6201c0ea81d10056099c3cb963b0f5215c42bb830d0a620fdc26e819d001a02cc126851702ca101c71c838f030a02720e8c58706ad06d62bb81bd172e2c0c1778cf4834b02844814097812e069483241af8b0e1eca0d2c58702ef020c4e140fb8b0e270a04bc4f9238214c42e9819d0056097c04b87a30dea1e4c3d2870904761d0a04bc0490ba647cc015825f010613e48e080490ba60674016829101f6457c330874f012e1eca07dc02b052207e412e819d01f604be3cb89c281f714c43d984b50b0e4892041c4f9238201240ce802b0dfe020c07d825d03ea26cc25a40fb805a012426e84f92382020c07d94a30a620674015812f02b626cc2878125004205dc1d3826e82ef1d848be412f805a012426e84f92382174c041812f02ee062e2a9818082ef00b40ce80490ba6137427c91c10dfe020ca5180fb0f620794097817704de1bc42989431250a062c32285e50349062e016819d0092174c26e84f923821bfc04194a301f61ec40f2812f02ee14c4a189285035e101c0ab8d850b3609bc378928503aa00ac3b0917d0b0e1ecca71818b088e2f343fb8305056a0a347b782b920ad06be36a832482ef05140bb41a58c360b920bbc7970e9e1e542ba853128624a1401584b50fee4894af58f8f29521e24404907f01b6134c14c87e102462d440708cf0825f051437f81e529461ec407d853128624a140ce802b04aa04bc0c78171034a15d43ca874f2b9206bc17281770abe532491241af87d61c542f741a5831e0c3c3d9412f805609540a286ff03ca528c3d880fb0de214c4a18819d2bd604bc3468177833a0b9401582550de24a140c782e1055e1e9c1ad83910f2a157c3c594c902a2134c14c8c5301c235d2097c53100560fac07a82e114c60aba07dc76b294503d62ba87150a2d03ae2e984dd033a00ac1358ffd0cc2154418f84e0812f19842c380ea8107043427c403d94462f32016c02d007a13e48e080830dfd00f60168149005a054c016803d09de105c03dc1d11f0d015e7f982c5220500b600a803d00ae47bc2e78987005a1984b9585570aa201eca418179025d01ee00a803d00ae47bc2e783dd0816106c01686610aa2155cb95859512fa0abc076869880af0054016950f007a05dc07d915f0b9e4dcc26a820b081601ec99c89c300221bd437884c3005615c402b8171012e46bc910871905d2181a04bc31112ed01ee37a802b0166130c00c807b004212ac04b89c30ec2240c0d280f50b160c344bb41a58ec21e5c1fb86f50de2130c0788517034a5da46c285e50b36192ca4e41a58ec2075437884c300320abc38c82e905ca190c160809c81f7005401686612e5606948cf80fb27b506960bc8177802a00b413981770cc25cac3a881a504021a620d2c015005a) (q (ReplayFast.packedGroup 6 0xac00c874108ee00f42b09683046e091c121918b0a1a1cdc0e181e30496552c38881e083871b7415c802b003209bc108866313861e3426681c328a9106615c855509ba11da0bac175083a10420bac411005605d43b9878c807b1bd401e41758b0e0ae401581750ca6105e21d82a282eb104401586d302ea155433a848482eb1aec36986cd0f46104436e82b90056006405f81bf0ca60cf449986d728aa153c8c585d12cee165c3488174882b135426c81be8037006c3c6441185721042209c12f05c61eca208c6e70609103ea6e946d04e110363fe804087ef01fc1fb440b94825972204c24f04ba053a203c53714820e52201c03928110fde03c802087db1a9441c43eb82821dfa17cc12705f10fa610284d6824b049c09243e5979a110417243e1a5be421c092c125074d0ec61af81c9062e0ec21edc13502b10f5618988ee80c31144008806100ba0ab407693f487a71e9c001431786b60c5c1e8c99100050f3e0c6916102b10efe12283bb8632000a1ced61500050ca6a9e849682a3054436a801483071c3c166812c823b07ec1dd405b875a2904b4e8085093215548b0400380061e9402d811d030506d601580be8007273400141838f2e0efa02dc05b077e060c2a3899b00061aa40c9931e80b7060c4cd86a90f5200542bb8547000606dc4ba832913da19fc240927d2ef2016c42a854b117e4ef20c1c183087204741df818300061ea400a964125422b320c8c285005a05620c1c003023a0efc5818119026206d41948ce3133a307a08ec0030aee273203ec4e3092d016e00181192592060c4f680c3148245a202cc0710639000e1ce8003031e0efa01bc24124ad000e1ce811d00060f4c0c84003873a04740c8870f060600dc02c805b2d6a247c0014037873a04740c8801900fa052401b84ab015201a4015878d079e09d457c82610f26336a03ec14900fa06443878303003214fc2fd90b912ee46bc00484b482db052409b407d84fe546c43b87dd003201a407380a900ef01f403b816c85e304340c04191803206441ea802b255a0434a798535236a1bc40168153017e1e3425a918500ee1bfc4bb419180d2445c43b87dd03222c04a088c1c8323006488b88770fba01a4952819125da01e403f9337096904761ce82f107a215dc1e7811d08450f461e783e1222e21dc41883d101ee4a8c1f28b0087a30f841e886eb16020f8488b887710620f941e743d187c20644224911710ee20c41e784ed054250c41ed80e107c9064601583d107d20ae41828191037d0fa666c80e115f10f4607b83d1254633621e8c02b017e0f421f0c3cf07aa4ab4086853515de0234372943123e60f841ed80e119b2445443b883107cb20cc60e43db96022a841ed8af887c300ac05f80b507bb201419e43dba22a4ac4437870110d22c0cb8383c887ab339c0708afa85e30e741ea82f107a604a4181836927d603dc3878303025200643c983d7182e33a21ebc7a3002a445443888990a7e218c45386e506e617c40f2811712521ac21e9c577079e047491e879307a50bc62bb911510e222641e7811d15c20f3c094830306d21c3c9f580f70f462bec453801524aa1b941ad837305e217c464c86e687ab0e742bb83cf023a0f54570812906060da49f5817901ee2bec1e88af887ab0e743c983cf247a0f54094830306d21c3c1eb8a3124aa29ca1ebc2b9003628b21eac577247a0f3c08e83d3851a495463843cf8aee1aa444483cf12ea1e4c21b43cf8aee222435487930a8e2504480439d873a00541e787a314a90f3e4b183cf077e0e7400a879507a6295a1e7c39d07471ea400a439d9386258c3cb8a57073a292c1948a4d2a0e27e21cec39d0f4a29521cec577036e27e21b4c53f1f910be60c68516826f15640c0411d86d2047409b836706d20efc17c925519cd0be61b38d57077d04de1df8b01173a2bea08ec369023a0efc95694f30dca0be458085250e0a596409b88ad048249a488a8af886d3047491e83bf05960be457d87930a360a341d142f9912e0efa104c7a30029047608e83bf073a00541048a570f2629547c18d5684130efc3118a24823b0efc3ca87a307aa047417c836919ea0f3c10443d58f461e541df8a5714aa0f4e9218a2487a3229c9bb86e507820c3a1e7c1a5077e1e8c3ca8cf5262e21bc88743cd817e0f7a1e5c79b00290f263ca8014877f0efc3c9890f19da2bf494a8c19106658e4415886907910e36415882d0fca1f6c099838d01cd0f261df8abb0dca036a1e3c24914820a121dfcafd19de59bc1df85e918310efe5aa890e877704d414243ab88ae114c2dc83b910790ea6520849c8747245c1cf970116790e764d38542873704bc520815886d30da43838527188237cc51d9476872b0564af38268871b02a44e9438594821262001c003143d0df619685a086f70e541af43798aca0e721bbc51d10890d5e2a985a886a300ac52c42df8c761b42014c1650051007600e82de8237046c1dd419f833e132a0f9c019135501ce0f98072816b0ae405a43498be207a21a3c75308890cde0218336867b00ac52843358eb2157a195c33506f50b7616e8254802f00ac00b4329805611ca192c02b08f10c7e01588cc861f00ac42e4309857211d2182c02b0fe90bd6015859e85e700ac23f41878056061a176c02b10290b9e01588f085b700ac22d42b98056) (ReplayFast.packedGroup 6 0x24143b980f7087e1554511932f002a006428b818d0476571426680490f2e128c06a815101160c4418681eb05ee0d6c0b9808101be15b44698ebf122228ba045c2b9003600ac05f832508ea275c957878d0ee6155401e80b50b9e1bec36c8a23008e3f4428b823b0f5a01243cb84a3087e4cbc0c680d52b8a0054031817281033d447a686a71e9d018e75280df1e7d012601582b9003602fc957878d003211d421f89d7064a1dcc2aa803d016a173c37d86d91446011c7e88517031a018a01ec01b057200ac00c80bf08ea0c9495780b50aaa153c21e89d70f1a131439a8729008e1dcc09a8fd10a2d00de7ed8001056e427200dc0fb007a006c2e88081009201dc01b809c80ef0a8429a8298806f006401580bf00360204403807708ba0f0401e85d1006e092c0b3890d013e0bc40a5877305c608dc123808b0a99027600c802b017e006c040880700ee063c0248419007a174401b824b05720274405818b12f612d4a18813d25be056c0fe80b1048202ec2528015017b0e241b886a120fd02ee1518795051a0e2c06c814281630a6437d86d905f1027600c802b017e006c040880700ee11741e0803d0ba200dc12584db0ee609341718237048e052c2a6816f2a62022a040c02b017e006c20c803d0ba200dc12582b90032194c0df89330a9e10ecb3b858701f653cc0a68149099a052c04086d90e521bea040c9af05f2084436682a2803700ac05f803700360ae400c833d0102194c0df89330da6161c21d82a30a9e155450c88cb1386087c0a682f90999020601e80810ee602ec4e18081029600f40408773049a0cf4015880501b2090c2e784db048e08dc148845d0782083c0b7808b806e093475080bb01ee005401580bf007a006c15c80190ec2022c3c98739053602c4266822505820e3c04e40b1838e04b4087838b051a027631a8eaa81170374511917d2b524252040c02b067a201414880bf007a00dc00d8019101624344bd88cf0b0e1a8416089c300ee020425a813d25be52d49f582ff0712076a040c45d000a199c11f80d3296a0a8c05883692da100f601b803d07ba061c16e8807061d00f62c382b905da1d4c2a88557030e261c4eb80db006e00ac05f83050ca60f04023803b007a1ecc25286d30d9a09cc0758003212a22740079409131e0d1404089e90afa20fc22c85ec81030a2c4ec89a513de4edc3ce403d807a4ab44e1403d8032005c17687530a2a1e8c01d83050572275c0158653008e02fc2a88557130e036c0c38037053216445d382a3212a227424f89ad0a221dfa01dc3050572275c0158653008e0bb406d801905c6104c12082370436077c7e8809d2a7500de15c802b029e00dc01d803d13ae1d0404081ab0532194a040c2b9029e00f44eb802b011500f60a782b9005600f4b3b8807037d00f62c3814f0ba200ec01b802b03520a6405f82b9005609bc148841708ed00ee15c802b0076105401d85330a5e0ae401580db0f661b4c521403b829e0ae4015803b01b60bb4935875308d6174c403826f052207d40fc86e3035d00ee15c840f01f6053cb4182b90056006405f826f00ee1d840fa813d27d500de171803b034a0904935814f050e59dc15c8037098600ac00c8761144602fc11c859704de063452481f9008100ee17180bb007604bc01e80db0f6500f601d81d1025e0a8405d84130032053c2e887ad09c20ae401581bf266202f201dc01b00761d54122403b81760b8c0a7803b008a02042e88761007a15d43c986fb01ba1b647e88517031a02f60a785d10f2603742ba80190472018e26689c2807b00ec05d824d05c602043b082b900321ecc031803b029e02ec12682e3010259dc3b087b30e520ae44a1802b026a00f2040c14f057200ac00c801701b60bb44eb87b30102022e403865281031d4c022802b003206ac28a8097013a1b8c09a8fe32a7500ee18282e3029e0ae4015803b017a06a441c826e8077006401d94b5029e174417180bb0f6612e406e86fb14461d84126801b2d0602040fa81e30d3a1e4411c808a81030ae40158a4280771d84171824d057200643c9803b00c7131434f871080771ccc0a7813500c6012401d804080c704d439987290f2609340a782b900565a0c01eca4303c654fc2f7401b82ea0b8c12684110dba161c15c802b003613ec27e8501082604bc0d281d10df6462c0a78663007a11dc2ae909501820cb49ba403d882205d400d812f034a462c0a784fd09f61d841959784803700ac05f801b0056104436e803d029e198c0ba82e3057209cc23b843d01e603c499e806324420bac41c8081041e08c43b240f38572006c23b843d0aba153c2aa803d0b0e053c208817505c60934015801901e6144409a84c50f6628642ae854f0aaa0cb41fd937481e7145c51494550f19018e00c80f10b16488200dc03d029e10443b081750dba00ac120823f0b9e117437d873700362d9c1be8450803700ac36e814f0e76154c00d837d044e5154467401b857200ac00d403d82ea104415c8019036a1064031874108ee00f4b418241046e090c2a980f3231646bc910818309ed018e0da8419082217440ba82e3049a1b742c380190a9e117421e843f08c604d407a87930e521ccc34f8517008217bc03180fd0076079c04240f58f66462c07a94dd09be162ca2a403d883210442e8876102ea0b8c36e85870572))) (q (ReplayFast.packedGroup 6 0x89e1898370844b0c4c516421f8d4a160a10dc6a5043d0866189845084270c4ca9e421190b2000a107c6a5128508363528a2883fb09dc00141f9ae56000a0f3c2d10005078e3fb800283c3169c00141dd92f2000a0edc9470005074652f8002839f0c4c4ad41cb92ba000a0e3c6a522cd070e3aa8002837f0aac00141b58eb6000a0d5c6cf0029068630e8014832b1a9434d418b8d8200520c3cc750005060e1a0800282d305a4001417b865a000a0bac2a90005059618982ae82af0a9c00141558d4a1eca0a8c313071d04fea3a813e828f089c00141458a6e09a20a1c5f30bbe1892096c225000503f68b0940881db130c0b380a10b11024e09e814e8123253c04980911d8503ae79380df1db50336261805d0dde0b34a3a84b90bb6361205fc52f0a6a270a058c5cb0b8a0542052c0ed267a145c395830c814746ec13880a512b5027e2c38008813705a44c4403b9642032c0668c3e803b2d9c15e400980760074058824104b6130c004809b046e090c0e88083078200644e192ad017a051439b8aad054a0c2c88a809f10da21dc12488490fba028c0548174814715948a480a3155102f608693eb024a03aa04fc4bb0ae628a428b403b816200741208083001207441218237048e026c11589c3255a0434a18803b05e21fdc0b2838906e248840ed403b8076006409293ea807704342618307003200ec1278291299215cc0ab87b3066a12e201dc019024a0434a18830701664ab4261822f041a00ec00a84bb017a15cc11381570bd61b6425c871a807708bc183817100320494059810d255a130c12480d90e2600ec17087810de21d840e38391179a043ca2981da80774ab437284c322460cb489987952a720ce401d809f2d66055450e8a36813f143472f8e5d10f2208a01dc66b15ba2b6456f81550cf1007605882470486020c01d83370b2216544e1801d013e061c1488213041a0bfc0bd401d803a00ec05f80a90356002404d80b107822ab494e835510da21dc42487dd054a45240518aa90492077a051c0e12cbe2daa00ec1ab007603f405980090106007441c8820803b270c01d83370b32049405880fd048e06ac01285950b26026c11b81d10106061c3cd8b67056216f41c880a3003a145a07ec9c3035602c41238083013e0c1c1488194813f00ec19b8599035600240588243138605e41f081de807700240588237010609c404f80fd049a47bc0a38005000e034c24f8645007503f600481ab01fa154433040fd813e060c25d845d001206ac04181b504e2261c2b086470075027e041800904e61b4c058821b0b26020c0048271097615cc04f897b026e1fdc85d409f81060024139883904e202c4123824301fa027c069805f1386052c10740fd8b2a020c0048273107209c40d081ab016208dc1218143044a270c08284cd01fa04b415841438162086c25d8083001209cc41c81ab031500ee041800904e200eca3c91ef000e050a01dc0b1035600ea0dac5570cc106ae0d580830012173c19b8271030602c411b86450452005c25d91ef244646e20d5c0830012173c19b82710356173c1198007035f005c8f741ab94be06a600b915e81fb002404186612e561d3c07e418b849a08dc1388a19093e1a8400391ef065e077c3c383eb1385061e00480830306173c4be86d31489060e0048083066e05d6369827282e7035c1a140098012172c2348179059d002600489c308d203740c081670ed64aac069800504310376086965a8013270c2e580b102ea0924234823703061d8c3b581730ae6090c0e88083255a0864b2d81470016002452f849f0f7220e406e94310f660ab401b84e2830718e48dc417588d209ac25d41478aba51e419b8180813702c41238243010607540ba880f010602c412182471b2e026c0ea823703a2051c7148ddd03ba36520bac8051d35051e0a381ca82e7130ca3c813682871fdc11940b18162050c0b98175030604f42e7831e8307020c13987f70b9610020bac1730162020c0ba813d0b260d6445b417582e602c404186c704e505ce36980b0829f0bc44e141438162020c36988e68163161c058413d80860f3208dc043017e0a4a07ec193071e0afa07dc5cf01eb005c1ef40f384620f6a053c4ab014d02962ba80a502d20cc44c440f18022042425a40eb97da12d206ec5f307d5036e1c3800281771b4c00a4083802e020a05ad5a9000502c600b9182813b460c0a087b2811740ac3689059137e0eea029c03906ad012600b8354807b286419440378e7249cc3d940298762268a00dc59d00220fcc07682b0802f006c0da803d0f46005c15c830913ae02d43d6401780360ae400c8029002e061c17680970ea647eca5b85d3009222da014c03d003600ac01481b5064a1dcc3374029807a00ac01482350d9e02fc0294029807a1e8c3ca86a500360ae4015844901160a44024832506124cbc7fe8241047e086c2aa854f087a10fc482834d0d461b64337802910be044c15083ce8053006400880290622073c042803712d60ffc08d865523523f62045c03d0f2a006c15c802b02a2022c41286a2811700f400d82b9136a09049dc405380360ae40298324809300ac204403d803600ac05f82b9255e1e3423a89d7064a1dcc01e82a10a6e270a01ec2b9003600ac05f847513ae00f405a83250b9e1bec36c92af0f1a011c7e887ad087a) (q (ReplayFast.packedGroup 6 0x8cc00a42298452005210fc21f0029086e10d8014837b005c0de43ffaa0e0052107c20f00290836106801487f746b400a43f3802e596a1f5d4f700290f865b0801487bf472c00a43ddaa3200521edd64100290f664288014879b254400a41e7802e079a1e5d34d00290f26bb28014878f005cba943bb8fda00521d9c7c700290ec6b738014874b5c1c00a43a3ac7e00521ccd2f900290e4e9e38014871f005cae3438b9f4200521c4d43500290e1e00b947886fb4f0c00a4375802e1a3a1b8d3570029071e0e3801486db54d400a43598bf200521abc68300290d56340801486a3005c64e434b8c9e00521a1c65100290d0600b8446867b005c5954339802e284a19bc01714e90cd600b8d5e8663005c6b0432f802e2b9a196c01714e50cae00b8a0c8653005c5944325802e2c92190c01714f10c7e00b8a3c8627005c64d430f802e281a184c017192d0c1e00b89fc860b1aac00a43018d5a005217fc5f700290b5600b8aa68557005c4ed429f802e29ea144c01713fd094e342801484131abc00a415582aa0052103c6b1002906ae00b8a2a8343005c6214195802e236a02cc015002e02644e6819516521e5c0de8c472a0e4fc402c8d50832b27340ca8015002e062c3cb96411655065600b92a10341026609889c3002e02640ca81a18f2e06f20cac015002e02644e681951652541c6a881a127e217a403888950a6e2904a1a85f10321068600b8c47032b0054b2092a10317005c569415d802e311a04cc1310131034600b8005059a01542618394817b065400a40bb834a137a012c0d30709005600b830101a200940ae8209079200545948b49222a21dc418839f06da2b7200ac017074608240ae80d1017a0d141e482ab0dca149400a924327c222b493488c2802b005c29283a30412057406880bd068a0d2c00a83c905561b940e1816900322cac2b29115194e21bc43b870510d220c4579818b0e4207141cf85f1028e0d6c083828d05aa462c0a98529017639ea00ac0d1017a0d14104815d07460f240d082ab03561b9488a886b10da21bc427914d10d2094c29292b10e424f8427985f1167a005459a856d26d502f6104815d01a202f40d0820684a72d2459d862f15b9081e1e481ab10e644520d5c017165229cc99681bc834300ac10340bd802e06840a9820902ba03441e480bd03562ca445a8b488357005c0d08153017a0f240ae80d1169e2cac0c98ec6834308240ae80d1079206842498b3a83435604068418bacb24f8457982ff156502f601583a329e6002495686f1021a14d41048aef079200640b481e3012651b405e818b03b2043c0e2418b87220c2c079823882bb005c10480d1079205744dc83a304120f2447d839e82bb06f488a8877106220cc0708c66804b005c18080d10746057437292ad04a60a2401283c905560e948884025825214fc0128303034206ac0c58a53148a0d0a144c6e5255a094c00b83a307920824155911117960c12129c3a3166e1bac1048b4082bb0c04068820902ba005c1d183c9222239a41298b4115da2b641c8961f02d20a2c14f8b5709d6189a129c28904a50c1600b83a322190a2600b83a3079249fc8884253802e0e8c89a415d802e03440ae83a30792444493f935918bd05761d1815d07922d0a0aec01701a20e8c5a08b2500321dd4380802b05120d141558e7115b23ea45978253020e23fc0ae4289802e0e8c0158b410e021dd40688b2500320a241558e7115b23ea41cc8b2f1056094c434810726860572144c0d107462d3c5a040d18746034410482ec81a30c14068820902d5081e1d194f3021a0024041807a81a30c1414480d1040e44544a0886b231a502c31683cb142d081e00b8209140d034600b83050512006409483070612281c1e58303142609f4068820714210c2600b8289060a0c1ca7983c10a6a00641d18565222a2504435886d231a21249f48169029e02a4a369149040e27ec1e589f2860f0f241838941041218fa183c01714e6281c88b83cb10d617a4509430581c20a2600b83a3141a19ac182856510de21a41e482090cca1e14258852505561b949f04015851213b400a4305802e445450643018746270a164c0d102d504061e1810105910bde9f08784830f155c2ac8186802b0f04150801485e3005c4e742ed85a21dea175c9eb01c227ea171ce7913ea0db450542dd825a57e2168c01713fa06dc2f640b78f0a17b400b82972b1202da0a1c537050904fe352813e81371a940a140038136000a04ec6a501390b3e35284f4806f1a9401b42c18d4a460a01ec31300790afe35284ba80c30c4c03042bd8efa000a0bbc17700050ae63528e80802b0f1c00a40678d4a019a157c3930005064e1898192855b296c00142ab86a2000a0bec31302f9077e35281de8553120c00142a78602000a152c31306410a8e18982c085370c4c3dc42998cba000a060c6a501810a4637b8002851b264c0014207840e0052095c12b00050a2e9a78002850f1d740014253802a094c00142778d4a0f62137c3b3000506c60d88002838b0714001426b86261a62087c10f000503e635280f8803f007c001425b8d4a3e52126c8e5000509263148002848f0c4c1ba42458626480a032c6a500c9090e189901c84830c4c87b423f862628c211cc607000508de3528a2e846b1a9440142338d4a0cba114c6a513a9) (ReplayFast.packedGroup 6 0x226401d838906021c0c2f8834b055a0a845208155014a1464034802f04e901be004815d00de1e744d8911510d617a432d415d831e15dc03787a5082505660d887df108605ac453812f0dca07e4108922f03f60bca099c29d047a172c2e7821482030afc1b6908e814b056404f804080df273400487a5014a0734037813281e73b440d38f1680df00243d293d101e62774037819481e700243d293d1050204040798537027e29040ae808303fe09a20aec0090f4a1dd405293d1134200ac08080f3050204fc118820b09c2057452085370ae2061413480b9070e07441db83f5092e0a9405e415d80d20652079c00927a203ca080c0090f4a02940e6856702ba4f4408c828102020c720aec0090f4a02940e68133a44e1e12079c23b02d502962c38009026601c40378069003214bc3d2857103ee4f444ee80f3014a05e40b7815d045606a42708661012e2f3432682db046e293c2f88239112a081a11cc81f2766084431642378eea0a5c4fd40a5801204cc034852f00e201bc3d281f727a227740798019098600ac2b88131014907de099807100de01a43d280190a5e130c01585710262277c07981f7014b137c57784050106138437882e500f60fd48c28a1b014a456411c8a41054608dc87941f7826601a4297807100de277c07987a50f0a1c043ba80190ae205e40b7815d045606a42708661179a193416d81f70be204fc4f58297a2ea0d041aa80a1242907de296839882bb0424088826902ba06341a3802082671e9429781f7011e00b4099926a83ef1e94015809f03ee04ceae886e501ee0a5c3c281330a5a1f2445782f6852f00249e88195832a05aa140c785059227ea0e6c00913c20bbc381419581960e0c140400980120b2c3d2830f052e0aac195879706721c040e681948597270c14bc009031e0b2c196923d052d0b2e004818f06560b2c19c80090f260a5a165c009060e445c43585e903290a7e1508394852b17c41c44289852a05aa11fc153007d015e02b87b6847b011c149423b80e24fc20fbd26b2b7e0b040d2414394820c740a140bb8582027c05d41f5863a08b201fc2c1007d07760fb83ec837b0dd405a41ab8f42366a0d0c2c52121062e0c7834502a2064c0c5820103ea080c0f587bb117625344a485b50bb22e4416587a50619062e1a283ae830b0c74203413f8a6e0c7409f417f87da41920aec1a505ca49aa01fc2bf013e290401f413f94820642060ca41057d026633d83008093002488a8877106201241cf80818596303a024c00900920d6c1ae836706ca2b7438292b10dca01660ee874f00560f4c33081470c9a0acc491867b071501260049253222900260048059009202646ab808081330d9c1b2818a8103225c194404980120b2c02480590f26303c04c89c280b30124004832527b20682024c797009200243d281bd031e0a24a7a832880931e5c00487a50e9206f2004c059001201240408337051203043cb829e818303043a5816307b206aa060c36f038606ac1ab85e927e21f5444a80692cbe0e2418080a90be219340e882fd0f4a161c0d4832107be0d7a040c18f064a0204198927f034102060c7832501020cec0d04081831e1e4c19a832503ce068419686eb06d6147c6bf40498612063c18f400980b2002418f832f01020d441b78049013348f404c4081865e1e4c024c0e1062500262bb81850012070c040803b065a012428d88770fba028c18180170dca229c07b81d10ee20da2051c57702a902060b4801900561e4c1ce80db03ce0a2c33d832d084a01240ba81570a3621dc438841d0fba22642f883010c9a07e437286fb114e05fc06085cf01ee074405483a701ce0fc403483fd05420102004c0090aee00ec196925506c608fc19e403ba47a055200bc5770cc20554326853f245e17c421340098e9e002495686610092193443b88711062226409f830080131d3c2ba80190aee00ac372876b0146130c08394f305ce023426a937f068e03d4004808314820634069823b0076005c04040a38f261d3c19684250092130428d88a702fe21b443b887110621f7444c80a3027f19ec151839e814700cc0158301083a16e405183c519ba0bfc072832901960572051c569243e223432b874d0c661f0c0b1837f0651026692a832c80b3026402c80a305820afc015809f24ae0cb409f83812dfa068209fd257065a04bc520823d05aa05040208069027d08f6037813f847a0c92051c7a500b1005609f80148137026c00a4017802e028a001c017000500ee00b803a81bb005c06e409d802a005c04e442f802e3d72167c2cf002900de01b80148583005c1608014857f005400b82be83a7074c00a4293802e0a4a14ec0170539020604080148323005c0c842bd802e0af215cc2b900290e5600b8394805b005c0164407802e101a216c0172bcd019e033801483bf077c00a442b978600521f3c3e700290a6600b82988183030400a4297802e0a5a214c9c90029109e281801484ef09dc00a4315802e0c520e6c1cd0029109600b929c81f303e400a40ff81fe0052211c0172221096e12d80148843005c5cb441da4b2005220dc455002910663938014882f1e7c00a4415802e1802209c0171469104600b91ba80cb019400a43ed87da0052207cd73002908fe00b823e881315ac00a4237846e0052200d18f002908d611a80148467)))) (q (q (ReplayFast.packedGroup 6 0x1400983f100aa0f1c17881a5014a0b3416d809b028208c406682f5069a4ab436f830d042d0186003816701422f341e3405f8ae6001402f83c705e206940304077810609cc0dd8feb11060b1416190f503523e5a01ec009001a032c1e0841b01060dac03b816327d2302c3f980a9113202c41ea81bb0e9e0264138803d0a2205f204cc8830c9a09442e59049063242ac0d182db0132248a058c00d019602c403b412f801a032c058c345126101de065808300ee24c479182c505863d4c0d48f1e80ef0024006857306d6032c1a783c1083606d40b4812f0ac2110c22080d30f2e09bc0da89c300ee06ec1e889230e1609442e781de80ef001483e80b1043601dc166412f836a05a42b9878b025d04d60da8169073a036c097c38f1e8d01be13b83d10465016656c8253165d014e05b82c100dd00be0ea83ec801b0164004800d031e014c017857d0cca4454435918d27d21692006c00d1385047626483a702d9044600486bf089e24f2083c7370cc103b61608141007d030688a8008801b1e94006405380a600343c9800d005e1e942be405380a601663c9800c80a700240888577005e030400681072b42279c88b886d109203b4097890900b200ac326856502d20acc16d81d10152115c15f80b7086615cc0f081fb00a60292088c107001a03b409780c1005e242402c802b023a0acc16d82f303a213142f984c70e72099c05c80b3037e008403d83970e7e0f3a083c0c100b2041c88481d0820f4a1400640ed81820164015816901da0bc405c818081db00242b2857b10da2124060800d005e568415789e6818305a401780590c9a00ac07b85a5001215dc017911510e2226443b87dd10da4534332800d07665044b2f820713e601a405485f1007e053c1cd8a8713cd01f60049613211901660048169001a00bc0fc87930dca1bd439987350e6e279c88b84ed10da45345bb8a85083e03dc1e089a503021034054805380d209d2006c009001a4f44004800d00b20b440b580ed00a6148c904405380a600bc31f819500b2003416880ed026a04a40608717134215cc52082a10a2e26540c88555043201f42e185c70c2503b600480c1005e18fc02c874f00560034168856500a626840ca81e701b60e744f081cb07a2093434a8697222e05d40ab810f10da0bcc8a681df0dca1d942e78bb70a4203b41af40c1801200bc31f80590e9e00ac00682d10aca014c4d08195013e03040b481e701b60e744f081cb049a1a5434b84870916445c0ba8157066621b4179914d03be1b943b28bb70a420104076c3f713b1030600480590056027c0b5800d05a204d4a7989e10a364822029c0090c5a003402c82d10aca014a02cc02f0f2e18fa029cbe702d500363c28009039a06542b9802f05da09ec332856517ae1d3c015886b10de206443480590182196c91987030986041c38b80ed0dca0dc43908a41034a17c428b8191014a003405d8053029d03b6261802b0ae6198412083cb098615cc52081a524e2145c088858b001a03b4afc41078e8a089ca3540c1839a00ac017866504f60bb40ca81650e8a030438192ad021a53cc04686f10df2041c05d80fb09c6102a060c009039a0bb40b287450792030452392a280b3073417689c300b21d140b2c0090aca2f5c437886902c9016600481cd005e199401582ed138606540f380db073a1c0c0e5805903b21a5415680c10eca290403741f18f1e10420cac195039b15dc017879708290656176800905d64454435884f03a619ac9e8816a82cb2d8cb3694010e0504d60048565051103063bd878513be445c1ac9730816f0b04060406f854209fc052402f805601bc01780b7048e1dd417d818f02aa48f40e68135013e0594397872d0e5200fc0a489c11309059609a877500de063c0aa80b703e200bc0b281e5006d059609a806f0eea063c0aa802b016e07c4017823f06e600fc376814904fe42e40b28976806f00640c7873303f6025c01b84c7048a056209ac06f0eea063c0aa81f1026a290401780b7048e0bec15081910e7e42f209ac00900de1dd40c78155247a07342b3819503ed02de004806f03e202dc91e81cd0ace06540fb8a4102690656004806f031e00bc20481950ef507de037818f005e27a492589ea826b1dd4017806f03e202dc09a83030e1e04a400c82a1031e54ec0ae81f70a2e056471f41f78e1e04a418184c9098e025c3d78224826b1c3c09480190542063c09a81fb0056064401f8159029201e410c82e1026d02de004806f031e00bc3ba80b683e30024037818f005e1dd40f880b7816e0bb438085250aca064ca5c41f180de07c4094830303ee53cc13e891301e907de004806f0eea063c160802b005e073409983c303ee064c87641f78eea054401741f180121dd4037818f058200ac01782fb048e48f40e683c321da04ce08d8132839b063c01789e315361c0a0cac0090aca10d41c9415d85661bcc3304159858228fc15f40ff852a0292017c00900de06c40ae802b0eea00bc41f866b222a07c49e8886b0fbe05ac427812900761c3c18180ff108627c41568a3f02b2132407b8369026e02cc1fb402f801201bc0ae802b005e0bb43bd923d27e210a41c185e907d6278c034851310b622544f48369071203dc2f88a87007e0e6a017c00900de0d5c0ae802b0eea159488a83cd128213c4438874513d6) (q (ReplayFast.packedGroup 6 0x268a01ed09113a21b42017c5051389008e08880008017002c017803d02f2020c011804580fa3bca011c009001600bc01e8179082e020c12580230112010a011c179004500f6006802f001600f4015808304ba07441b08043004706ec16781dd013604ec0114043801243b4878844f1e1d00f600486d1211a3dc41a1808300fa3bcc05c82c720ca42441f18983006100be0068009001615bc015825f04ce095c04186d11c4a4214779902b077202ac056844d0896066c0178f71076e07441b08163063600f43e19099018603243f7838524620f0c08f8102807b00342b78163177a0c6cb85402f801a002c015825f007a05bc01780430e9e070c1b0815120f9010e00480450056097c1338ef30156095c8158e270b9a06742b9856108860dd48478637044220443df803301de00840cf91f3200a075402a9555011d00ce81586d1077e4162017c02b04be020c36882670e3e05244e1876b212256fc15d8bbb20b1002e01780330056010c132800b008e03741f982f1138602fc52081910f2e00643b1804d04c6015a005c02f0086172c019802b04ca25ec1db804d09360e1424c863901ea0a7427f83ef00160b94938404d806600ac0218251005e15cc0dd806101124124441828701a60c6402f90aa808700cc015802f009a09c40bc80890086156c03b81bb0121010e026808904e205e40548033005600bc0218065018606eca328163050d01961d480650939010e2b9804d04e202241a7918702e205e40178491015e07f40c18287008602fc93882e90b9e1b7427183908087010c03781ae815f0134044827102f202443c581508123220c7f582c31f2d01de1c2849900cb04f408d84ff0b9e49c2026c04d00ca090c0e140658ab6126c3c1825a809b013401781a90cc1015e02389bd075203c411e404d801a00cc015824f005e15cc09b897b076e06040b481cf06c201dc24d4033805e1b447e0803300563f0471386d10ae6013412c80570352068202bc97b05360742026c5cb120e05e419f402f805e01347e086d10ed60682026c02f1f821b44019c27302f20b0c7b8402f801a0024015802f069e0d6c1b08187049e0944628402f80560134019826507da00bc0f68064805f00ac026803304a202241f681d5005e0994326857300ae0fb410083e900f6052401c89c3028650244439330811300341ad836107a501960f781eb00c7018c1934057811e00242b78f2d01d6024402b8f4b1b7e3b0c1a480b1089a112c18281630636429a02bc0df03821fe407940358752126c1d68149076d00be015804d00660944132893d0d7224c403a8563006a0224017913c806b07b41f64033801200ac01e8033127a1ae44988001018a0d2c088824f0ac6088440891a7005e069a019c00d00663fc47a5834500120b0c8608f9b02f2070c08380351e2d00ce004803d00a2019406480c500663fd416190c71f3a05e40e181071e3600d651080df077900ce004802b089e00cc12783ed076a08041018326806700ac0b483b904e205e403d83f50066065c01a82c505863e7c7b386dd0ef207144088747056100ce1fa807b0772015c7d98f611022066c01982c70f7a3fdc074858f244101960048f231e9e113c761817905863c7a028c3450019013600680090376030c2b7804d06c2058c5de90ed1caa220ca3287ef089a112c22787c321e20c6c1289048809b00340dd803d009a24f435c888306ce01944d1868b086202240eb80510372069a032c0c300d2015405780e50fba227c032807b0292270c201814280cb17c410280670222081a02bcff100ae3b4443e824f0ef23eca02bc0090156113c10e8ff504a23eca026c03d0ae601340328fd71fe202bc73f8057058e3d840a589c311d2293c1fe8ff2815f4bdc0a98201224e0742032c04d03760b1402b805501a6070c12640578012015c1f6820300f643240bc876b0769015e004800d011e4f441b7816906be0dec02b87370386319c803838f0739015e87e83fd00ad01360dd8feb058a0b0c85e90f51f2e4bdc0a58a27039100f6006857306d60d3c01e812f015e013403283ed037642f4101820103910196006836b20fa019409080a9120e05ec16f4121801a00240158ef31816597c12c85450a920a3c3eb4065801a0dac83e8273045e05e40bd83f4809b00341b5806500560132032c1bb059e07740e4404d801a02bc84283b900ca3bcc60580b302f2099c602825502c2057c0698f71211a4014815804d0066066444740658012003484283b9015e032c1b580ab015a01f412b902b033601943f98c790312057c09087c11026088c31b81bd211d0196004807d04ae40ac842844f0fb622640728069006217c4032830504f24012057c00d0012032c1b5816327d2302c3f980a9015e1f6c44c80e500d204d401883d5210a01f42f8806504ae113c182900504f240aa09ac0090376072487685f1089e081a097c00d007a0dac1a780cb0ae6026c09780b19e8e02c47918931026a0b1415b82c31ea63ceca2a8f1e81633c8c058893081373cd416781dd03d100f600680cb06d6020c01e809b12623d1c79180b187220adc79f82d31e75026e00683c1016202a41b5809b0ec601da058c00d0012302cb2f85450a92588a04dc00d0012032c1e0841b06d60d3c2b9809900ee02a48c38c0b2cbe10ccb144099810615cc2e5806101a6) (ReplayFast.packedGroup 6 0x2b741618765074a3f040298a9c802f2b5c28d802103861b9413680570f260c0c00b40218046014402e401f81a6007c01080e3006a00ac0608871113206c40e18169009a016c03780db073a079c0e583d10083093433d815702ea082418085f10c9a07e43d686fb038e173c005848b090e0b0419983f7008101be051805b8056013409481b10a7e48f418187930e1e011c0f180f7017a02ac62d404d809a015e02b879300f9015e06088771062004a026c04901c23032023c02b0152049405f80690b1900d602880cc8043007c06088771062015a00fc0d301c6008400582c1008e007c010879318be0314150800b0f26011c01a8cb1073a076c06d848f00b500d609180348043007c02380210f26317a010c01f0aea008402393e90fe621543c9804d1ae1008601080cb057e03646e080458162020c04d401f808a007c1b6840f00de032c15f810101b20d4c7a3406f803e31840378c4c803f011c005801f18be318406e83ed01223024094870f060638640ac401f818a00ac07284230a7e002c2b980450386057406580b7058203741f68057104e20b48c687db28160624a08965f1966045403480a9132a029400f81fb021d0396015800b016e0b042f493f10542225403480fe81c7034c4e140dd80560b0413f80ec81a71e5c3d28577031e034c2c3800a81a7011c210806f1505034618e800a801b062c006404980920032040c08100190336191800c81930b8c00640c586760032004c3ab0011030e0e98008817f09d400440bd87ae0022057c377001102b6156800881570984006409987ce002204ac3790011024e628800881231d24006408da4aa0032045c41f0011022620c800c810b3ea4004407d981e003203dccfb001901de200800c80df0ffc006406587f60032031c3dd001901861ed800c80bf37e4006405d994a003202dd1410019015e419800c80ab0bbc004404d87620022023c1b700110116b7c800c80730e8c0044035ac720032019c96d001100c6967800c805f0f0c004402988ae0022012c5670011008e2b2800880430dac006401587420032009c39f0019002e0058015138604fc3cb801307520e1414184410179004e0058015138604fc2f880130152030c07187dd113e0824103867b0c9a08b44eb80190b86002c00a89c30be2004c05480c301c61f7444f82090cf608b4220802b016602e429b85732d86061406680d28027002c00983b703020e140b380d30016004c1db8385002a270c0fa8137005614dc5208573004601740688a4f028a51d43c38083043d004e0058015138614dc52085730042001400780130046293c0a283950352020c2e284c30f4a00942c589951d9e025a012c30d02e5008e00280151386002c29b8a410ae6292402a805b006a064400583850e5a015a010c00b002a270c29b8a41027e0084134803911ae0212010c0151386002c3cb813f02de15cc01180470b8a042400c8021088607d45e682290a8100560058a4105420054134814900162904150801504d20a1403f8079004a006425a40259b9605e40a9807a802b002c1508a41002a00942178190804b005400582a114820644011c00b0b8a10b41c38005000e0edc01240158016130c086802b010600541db897b03c608b41c28213013209c200ac00b04564ab426182a1148215cc0c88019024a05c4a3a811707c9002e01481790012002c02f80150f26010c01480610046052c1da40238ed6002400682b3031e010c0118061005600f4128802f068a24f435f83c3089a329459b402f8e9e05dc1e9859d0292052c0dd82b900c5008e00480610e9e00ac018802304ae097c368908520560f0c18b802e804700343a7802b003219840118045296a17443d68345049605a4154403180560974133825503be462c019402980be00640218061002a1d3c3c9802b005200c433085d10f5a462c026825d04aa022a026c00d03a20d140114031801a00ac12f82670da20d140e84029801a017c0218061002a1d3c3c9802b031e002c03d83f5005200c42ce86dd0572198401e826503a2054c026403187ea1e4c01586fb230a077c01e8265030100a6006800900f60fd402180610056063c2ca82b3230a077c0c085c302a600c4127802906b600bc96b83c916810186015811b01060a7411e818107ea16548c240438056063c08692ad29e61be4378808301f6024c1fa808d056900be00692d7166d0056006801900be00ac030923d026600540178193068a220a017c00d00560f4c0178c0f20fa09441278042805f00ac1e9814702520c0c153817e802b0024015805f031e48f4099853f072205444ab81290386005410781f9005e1414264855518a206ac04a8498805f15cc76788f7016900560e1815d00be0c0c094853f0ae60b6c3b5837304221adc0f9802f002901860c7815480bf002c2b989c30f2e017c0308019001a0024038802b011e0eb4016806502d20e341cf835b07a601bc100824f04a20ed2037c169051605d40e1802b049a389c83280b50b0a0b6416b831501fa0bcc3704065801a0d140c5921880c3002400687a514120f24501852f07761e5c41582e3073d017e00687a50aee0c3402f9105141227d43cb83dd0841017e004800d0f4a0c342fe9065075a00b410290c1218a0f0c17f8b3b2ba256fc1a287970ec20a4202bc2832a0a08d44eb404d868a))) (q (q (ReplayFast.packedGroup 5 0xca188369038a0fb407c82591041000e015818d05420294002812702b60f8c00e802b0ae6063415080a505f202d4039848923c10006015802d0032005c0c7802f000e00040b481e3017204941d388f9099204ac0df8aed00060b04150802702b5000e01583a70992002c59780d500ca2d0c2ba800303e204e402c8f50804f00ac00c82bf016e15cc0528517016a51d4398844108c6082c1854001805e063c00b8019005a014400082c100650006015800712322454005808f0da221d459780d5004e01d449883a7049e099402780c7019e03a42b180010f82204cab7403380560a840c7802d002e0144017809f016e02ec0528b370be200cc05c804b0b8e0054415886919422d041b4872d006d00ce0158019096a0494170806702b6080ca188f411315001e0158007016612d2017c02b031e005c00c802d01ee0414085810d099a0e9c59b814d005e00cc01f805100ea02dc0528ad90be200ea01fc02b074e070c124812d05ba0d6c05382bf0aaa153c09c8044806700ac0c78017003203dc0868b37005e13340a6810b095604141d3802d0142021c01982bf016e15cc0528ad90be200ec0e180b50492131c0dd8177013a242a01dc017031e014402f88271056491c434837d19422d0c3c98b408067002c1ca8b2f0a0a142c05a856100a21d3c0448b42805f0b0404c800b165d00b601d8017031e00b4a798b3700f20b040178032807700ac00b818f005a53cc59b8019023a054c01d8b2f057e008413f817e807700ec094818f0ae6002c05b82c1035a083428b403b8056005c0c7802d29e62cdc034801915da00ec2b9800b058201e403f84ab023a00fc05a856100a21d3c03d8b42807f063c00b80192d9212d405480e70fb21f6c434882d16c6004c5a08793010100ee016818f002e53cc59b8b2f057e008413f815302fd00ce016815321810086012851d005e026401980af058e133a00bc02b004615fc435884f002e030c0c78021007648f408680bb0092002c574403b80560084011857f10d6213c00b80c310de21a40c7803b0f2601245758af115d21bac65083a5001617c4029881680770084011857f10ee20c403e8012804300ac011857f10d6213c00b80c3004206c44388899031e04a401a803b014614fc181870f008e078c07b8149017a2cb459e800b071217c401f403b805600d40b481c30362008c2bf88711132063c3c980db03960f44020839c806b063c01d40178042063c01a80170077079c01d403580ae01245654017805600840c78ad7015a0a840e181b1004615fc4378869011a0d6c1e9828d028e005c45380f703c6011c12c8255049e07e4083805d0f5a) (ReplayFast.packedGroup 4 0xf2002c0050056001c00681c3051a1e9418880ef07a6051c0d8876b117a044c12484c30a5e006c17240118056001c006800f03860f4c0e8828d04b2093c0fc85870dba002c71382bd0e75003e00380038006014490c4003800e1e5c0018006801b15c4003c9c3000b04c4000c01f0002001c504800514020034502802317ae21c444c89f50856094c32681df0dca0252006c797003e00040038a0914161c040028a0113ea03240424005803e00040068a0b0f2e0012006c01f0002001c50489f500c601dc06888c111c62812003c7a5000b00044e14003805600341f64001803e00ac00b818f005a000400280110006001c150818d014a17c4007809f057e53cc2b98b3700a200545a080dd0e661cb439f81b304d6131c17c4015994222bc4188014801f0a841ca8269255a043404187af07e9000e0018007831e0b040058001000a005c5978043166e0a4c010400380020044002802d05420634001829f04d24ab40868035010648841fa4003805600040c6802d054202942f88127000a006400b818f013e0afca798573166e000c07b8007168203740fd873303ca003c2ea873f01ae131c04b400f8ae6070c00c818f132a1e4c179820e800f009428f86eb2641000e015809f29e6063c15f818d054202940b48127001e00140f1815b07c6)) (q (ReplayFast.packedGroup 3 0x4002800f02d2000c1ad8013104e0e3403880d1001200343d2800a801b001c000800f00060d6c009800902d20e3403880d1104e213c002800d166a2b7c2b68038801b0d6c03083e115a9002e59983e1169100263cb8006800b001c000800f02d2000c1ad811900aa004c0188005104e20a41c685450a92057c0b0864d231a1f9c424914d00e201ac03681f907f203443d286e501be271c0458008800b000408c80130062209c414838d0a8a15248c6884907f2037c0144003800e000c0158007001a00440e18169049a0f4c0028251049e161c0fc800b0352024c14c4005800e0044b0c800707a600140fc82570b0e) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41356 : (runProg 6 (evenMask 217) (s41356,get4 s41356 0) p41356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h28 h40 h64 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s41356 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z7503 u24 24),(R u1 Z8 1)⟩,⟨Z1032,(R Z4930 u79 79),Z1032,Z1032⟩,⟨(R Z1859 u40 40),(R Z5522 u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2650,Z6406,Z2650,Z2650⟩⟩,⟨⟨Z183,Z3794,(R Z7663 u24 24),Z183⟩,⟨Z1165,Z5038,Z1165,Z1165⟩,⟨(R Z2020 u40 40),Z5666,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2795,(R Z6794 u24 24),Z2795,Z2795⟩⟩,⟨⟨(R u26 Z475 26),(R Z4210 u79 79),(R Z7834 u40 40),(R u26 Z475 26)⟩,⟨Z1448,(R Z5265 u79 79),Z1448,Z1448⟩,⟨(R u107 Z2229 107),Z5758,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R Z6994 u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4538,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1591,Z5375,Z1591,Z1591⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5857,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3238 128),Z7246,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7567 u24 24),(R u65 Z34 65)⟩,⟨Z1065,Z4965,Z1065,Z1065⟩,⟨Z1881,(R Z5542 u87 87),Z1881,Z1881⟩,⟨Z2674,(R Z6462 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R Z7695 u28 28),(R u65 Z233 65)⟩,⟨(R u26 Z1255 26),(R Z5197 u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2076,Z5688,Z2076,Z2076⟩,⟨(R Z2838 u87 87),(R Z6833 u40 40),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4242 u79 79),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1489,(R Z5285 u79 79),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z5778,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7074,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4578,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R Z5419 u87 87),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),Z6018,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3298 128),(R Z7399 u24 24),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,Z7597,(R u65 Z67 65)⟩,⟨Z1105,Z4998,Z1105,Z1105⟩,⟨(R u109 Z1930 109),(R Z5560 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R Z6560 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R (R Z7748 u28 28) u40 40),(R Z296 u72 72)⟩,⟨(R u26 Z1317 26),(R Z5216 u79 79),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5711,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2877 128),(R Z6872 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z594,(R Z4388 u87 87),Z594,Z594⟩,⟨Z1517,(R Z5304 u79 79),Z1517,Z1517⟩,⟨(R u45 Z2299 45),Z5804,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3098,Z7137,Z3098,Z3098⟩⟩,⟨⟨Z962,Z4652,Z962,Z962⟩,⟨Z1731,Z5453,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z6146 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,(R (R Z7428 u24 24) u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R (R Z7643 u24 24) u28 28),(R u65 Z127 65)⟩,⟨Z1135,Z5016,Z1135,Z1135⟩,⟨Z1973,(R Z5580 u87 87),Z1973,Z1973⟩,⟨(R u126 Z2769 126),Z6624,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4106,(R Z7782 u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1394,(R Z5247 u79 79),Z1394,Z1394⟩,⟨(R Z2204 u110 110),Z5735,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2937 113),Z6962,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4487,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,(R Z5330 u87 87),Z1575,Z1575⟩,⟨(R (R u109 Z2328 109) u110 110),Z5831,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u128 (R u126 Z3185 126) 128),(R Z7196 u40 40),(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4698,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1781,Z5483,Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6306,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3432,Z7453,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7508 u24 24),(R u65 Z21 65)⟩,⟨Z1036,(R Z4934 u79 79),Z1036,Z1036⟩,⟨Z1866,(R Z5527 u87 87),Z1866,Z1866⟩,⟨Z2661,Z6422,Z2661,Z2661⟩⟩,⟨⟨(R Z190 u72 72),Z3811,(R Z7669 u24 24),(R Z190 u72 72)⟩,⟨(R Z1169 u24 24),Z5043,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2026,Z5671,Z2026,Z2026⟩,⟨Z2810,(R Z6806 u24 24),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z492 78),(R Z4218 u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1460 u90 90),(R Z5270 u79 79),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2234 107),Z5763,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),(R Z7003 u40 40),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4550,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5379,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2490 49),Z5865,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3244 128),(R Z7253 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7571 u24 24),(R u1 Z38 1)⟩,⟨Z1078,(R Z4970 u87 87),Z1078,Z1078⟩,⟨Z1885,(R Z5546 u87 87),Z1885,Z1885⟩,⟨Z2678,(R Z6474 u24 24),Z2678,Z2678⟩⟩,⟨⟨Z247,Z3861,Z7703,Z247⟩,⟨Z1293,(R Z5201 u79 79),Z1293,Z1293⟩,⟨Z2081,Z5694,Z2081,Z2081⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6844 u28 28),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4254,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1497,(R Z5289 u79 79),Z1497,Z1497⟩,⟨(R u43 Z2250 43),Z5783,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 Z3079 128),(R Z7097 u28 28),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z921,Z4592,Z921,Z921⟩,⟨(R u128 Z1660 128),(R Z5425 u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2518 113),(R Z6056 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7411 u24 24),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R Z7606 u40 40),(R u65 Z71 65)⟩,⟨Z1115,Z5003,Z1115,Z1115⟩,⟨Z1943,(R Z5565 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6578 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4068 u87 87),(R (R Z7757 u28 28) u40 40),(R u8 Z305 8)⟩,⟨(R u26 Z1327 26),(R Z5221 u79 79),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5716,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2881 128),(R Z6934 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4402 u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u26 Z1524 26),(R Z5311 u79 79),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2310 45),Z5810,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3119 45),Z7149,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z982,Z4664,Z982,Z982⟩,⟨Z1756,Z5463,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6160,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,(R Z7434 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R Z7648 u24 24) u28 28),Z141⟩,⟨Z1142,Z5022,Z1142,Z1142⟩,⟨Z1981,Z5653,Z1981,Z1981⟩,⟨Z2773,(R Z6664 u40 40),Z2773,Z2773⟩⟩,⟨⟨Z406,Z4118,Z7788,Z406⟩,⟨Z1399,(R Z5251 u79 79),Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z5742,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2961 26),(R Z6971 u24 24),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4496,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1579,(R Z5335 u87 87),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5839,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3193 126),(R Z7227 u24 24),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z1019,Z4712,Z1019,Z1019⟩,⟨(R u107 Z1815 107),Z5489,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),Z6320,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3437,Z7459,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,Z7531,(R u65 Z25 65)⟩,⟨Z1040,Z4940,Z1040,Z1040⟩,⟨Z1873,(R Z5532 u87 87),Z1873,Z1873⟩,⟨Z2666,Z6434,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3820,(R (R Z7676 u24 24) u40 40),(R u1 Z200 1)⟩,⟨Z1240,Z5048,Z1240,Z1240⟩,⟨Z2034,Z5676,Z2034,Z2034⟩,⟨Z2819,(R Z6818 u24 24),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z503 78),(R Z4230 u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1465 u90 90),(R Z5274 u79 79),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2238 107),Z5768,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z7011,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4566,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5392,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2506 113),Z5976,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R Z7259 u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7576 u24 24),(R u1 Z43 1)⟩,⟨Z1093,(R Z4974 u87 87),Z1093,Z1093⟩,⟨Z1889,(R Z5551 u87 87),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R Z6484 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3866,(R Z7719 u40 40),(R Z272 u14 14)⟩,⟨(R Z1304 u90 90),(R Z5205 u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2089,Z5699,Z2089,Z2089⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6850 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z565,Z4330,Z565,Z565⟩,⟨Z1506,(R Z5294 u79 79),Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z5790,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3087,(R Z7109 u24 24),Z3087,Z3087⟩⟩,⟨⟨Z932,Z4610,Z932,Z932⟩,⟨(R u80 Z1668 80),(R Z5430 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3308 128),Z7415,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R Z7619 u40 40),(R u1 Z91 1)⟩,⟨Z1125,Z5007,Z1125,Z1125⟩,⟨(R Z1964 u40 40),(R Z5569 u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2750,Z6590,Z2750,Z2750⟩⟩,⟨⟨Z320,Z4082,(R Z7770 u40 40),Z320⟩,⟨(R Z1385 u28 28),(R (R Z5226 u79 79) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2177,Z5721,Z2177,Z2177⟩,⟨Z2885,(R Z6940 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z607,(R Z4417 u87 87),Z607,Z607⟩,⟨(R u126 Z1554 126),Z5317,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 Z2320 109),Z5820,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7160 u40 40),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z986,Z4680,Z986,Z986⟩,⟨Z1771,Z5467,Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6190,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3761,(R Z7653 u24 24),(R u8 Z159 8)⟩,⟨Z1146,Z5028,Z1146,Z1146⟩,⟨(R Z1990 u110 110),Z5657,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2777 126),Z6722,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4197 u79 79) u87 87),(R Z7804 u40 40),(R u65 Z446 65)⟩,⟨Z1409,(R Z5255 u79 79),Z1409,Z1409⟩,⟨(R u43 Z2221 43),Z5747,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2978 126),(R Z6975 u24 24),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4514,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1583,Z5358,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5844,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3202 126),(R (R Z7232 u24 24) u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z1023,(R Z4921 u79 79),Z1023,Z1023⟩,⟨(R u107 Z1828 107),Z5496,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z6334,Z2628,Z2628⟩,⟨Z3463,(R Z7468 u40 40),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z7535,(R u65 Z29 65)⟩,⟨Z1045,Z4956,Z1045,Z1045⟩,⟨Z1877,(R Z5537 u87 87),Z1877,Z1877⟩,⟨Z2670,(R (R Z6454 u24 24) u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7688 u28 28),(R u65 Z226 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5055,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2044,Z5683,Z2044,Z2044⟩,⟨Z2834,(R (R Z6823 u24 24) u40 40),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z519 43),(R Z4235 u79 79),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1471,(R Z5280 u79 79),Z1471,Z1471⟩,⟨Z2242,Z5773,Z2242,Z2242⟩,⟨(R u107 Z3045 107),(R Z7022 u40 40),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4571,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),Z5409,(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),Z5994,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7270,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7590 u28 28),(R u65 Z63 65)⟩,⟨Z1101,Z4992,Z1101,Z1101⟩,⟨(R u45 Z1899 45),(R Z5555 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R Z6534 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3881,(R Z7738 u28 28),(R u78 Z290 78)⟩,⟨(R u26 Z1313 26),(R Z5211 u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2098 u72 72),Z5706,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2873,(R Z6863 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4378 u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1513,(R Z5299 u79 79),Z1513,Z1513⟩,⟨(R u107 Z2274 107),Z5797,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3093,Z7120,Z3093,Z3093⟩⟩,⟨⟨Z957,Z4628,Z957,Z957⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5447,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6124 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3319,(R Z7423 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R (R Z7637 u24 24) u40 40),(R u65 Z117 65)⟩,⟨Z1131,Z5012,Z1131,Z1131⟩,⟨Z1968,(R Z5574 u87 87),Z1968,Z1968⟩,⟨(R u126 Z2762 126),Z6610,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4096,Z7774,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1390,(R (R Z5230 u79 79) u87 87),Z1390,Z1390⟩,⟨Z2197,Z5729,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6950,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4474,Z611,Z611⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5324,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u109 Z2324 109),Z5825,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3145 109),Z7191,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z993,Z4691,Z993,Z993⟩,⟨Z1777,Z5472,Z1777,Z1777⟩,⟨(R u49 Z2579 49),Z6296,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3394,(R Z7448 u28 28),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z176,Z3765,(R Z7657 u24 24),Z176⟩,⟨Z1161,Z5033,Z1161,Z1161⟩,⟨(R Z1995 u110 110),Z5662,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2783,(R Z6758 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u26 Z462 26),(R Z4205 u79 79),(R Z7819 u40 40),(R u26 Z462 26)⟩,⟨Z1444,(R Z5260 u79 79),Z1444,Z1444⟩,⟨(R u43 Z2225 43),Z5754,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2989 126),(R Z6980 u24 24),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4528,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1587,Z5368,Z1587,Z1587⟩,⟨(R (R Z2456 u40 40) u64 64),Z5851,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7238 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1028,(R Z4926 u79 79),Z1028,Z1028⟩,⟨Z1840,Z5502,Z1840,Z1840⟩,⟨Z2646,Z6366,Z2646,Z2646⟩,⟨Z3488,(R Z7489 u24 24),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7504 u24 24),(R u1 Z18 1)⟩,⟨Z1033,(R Z4931 u79 79),Z1033,Z1033⟩,⟨(R Z1862 u40 40),(R Z5523 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2651,(R Z6410 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z187,Z3799,(R Z7664 u24 24),Z187⟩,⟨Z1166,Z5039,Z1166,Z1166⟩,⟨(R Z2021 u40 40),Z5667,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2796,(R Z6796 u28 28),Z2796,Z2796⟩⟩,⟨⟨(R Z481 u14 14),(R Z4212 u79 79),(R Z7835 u40 40),(R Z481 u14 14)⟩,⟨Z1449,(R Z5267 u79 79),Z1449,Z1449⟩,⟨(R u107 Z2230 107),Z5760,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3007 43),(R (R Z6995 u28 28) u40 40),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4540,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1592,Z5376,Z1592,Z1592⟩,⟨(R u80 Z2479 80),Z5859,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3239 128),(R Z7248 u28 28),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7568 u24 24) u28 28),Z35⟩,⟨Z1067,(R Z4967 u87 87),Z1067,Z1067⟩,⟨Z1882,(R Z5543 u87 87),Z1882,Z1882⟩,⟨Z2675,(R Z6464 u24 24),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z237 65),Z3858,Z7697,(R u65 Z237 65)⟩,⟨(R u26 Z1257 26),(R Z5198 u79 79),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2077,Z5690,Z2077,Z2077⟩,⟨(R Z2839 u87 87),(R Z6839 u28 28),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4244 u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1490,(R Z5286 u79 79),Z1490,Z1490⟩,⟨(R u43 Z2247 43),Z5779,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7076 u40 40),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4580,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1657 80),(R Z5420 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2515 113),Z6032,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7401 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R Z7599 u40 40),(R u65 Z68 65)⟩,⟨Z1112,Z4999,Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R Z5561 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R Z6562 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3886,(R Z7750 u28 28),Z300⟩,⟨(R u26 Z1324 26),(R Z5217 u79 79),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5712,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,(R Z6895 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z596 80),(R Z4392 u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1519,(R Z5306 u79 79),Z1519,Z1519⟩,⟨(R u45 Z2300 45),Z5806,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3102,(R Z7139 u40 40),Z3102,Z3102⟩⟩,⟨⟨Z970,Z4656,Z970,Z970⟩,⟨Z1742,Z5454,Z1742,Z1742⟩,⟨(R u113 Z2550 113),(R Z6148 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,(R Z7429 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R (R Z7644 u24 24) u28 28),(R u65 Z128 65)⟩,⟨Z1136,Z5017,Z1136,Z1136⟩,⟨Z1975,(R Z5581 u87 87),Z1975,Z1975⟩,⟨Z2770,(R Z6630 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4108,(R Z7783 u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1395,(R Z5248 u79 79),Z1395,Z1395⟩,⟨(R Z2206 u110 110),Z5737,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2942,Z6963,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),Z4488,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,(R Z5331 u87 87),Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z5832,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7200,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨Z1016,Z4700,Z1016,Z1016⟩,⟨Z1782,Z5485,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z6310 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3433,Z7454,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z7522 u28 28),(R u65 Z22 65)⟩,⟨Z1037,(R Z4936 u79 79),Z1037,Z1037⟩,⟨Z1867,(R Z5528 u87 87),Z1867,Z1867⟩,⟨Z2662,(R Z6426 u40 40),Z2662,Z2662⟩⟩,⟨⟨(R Z192 u72 72),Z3813,(R (R Z7673 u24 24) u40 40),(R Z192 u72 72)⟩,⟨(R Z1172 u24 24),Z5044,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2028,Z5673,Z2028,Z2028⟩,⟨Z2815,(R Z6808 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z496 78),(R Z4220 u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1461 u90 90),(R Z5271 u79 79),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2235 107),Z5764,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),Z7005,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z750,Z4552,Z750,Z750⟩,⟨(R Z1620 u87 87),Z5381,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2491 49),Z5867,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3246 128),(R Z7255 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7572 u24 24) u40 40),(R u1 Z39 1)⟩,⟨(R Z1089 u87 87),(R Z4971 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1886,(R Z5547 u87 87),Z1886,Z1886⟩,⟨Z2679,(R Z6476 u24 24),Z2679,Z2679⟩⟩,⟨⟨(R u8 Z251 8),Z3862,(R Z7706 u40 40),(R u8 Z251 8)⟩,⟨Z1299,(R Z5202 u79 79),Z1299,Z1299⟩,⟨Z2083,Z5695,Z2083,Z2083⟩,⟨(R (R Z2863 u24 24) u40 40),(R Z6845 u28 28),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R u107 Z554 107),Z4310,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1500,(R Z5291 u79 79),Z1500,Z1500⟩,⟨(R u43 Z2251 43),Z5785,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3082,Z7098,Z3082,Z3082⟩⟩,⟨⟨Z922,Z4600,Z922,Z922⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5426 u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2521 113),(R Z6062 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7412,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3675,Z7608,Z87⟩,⟨Z1122,Z5004,Z1122,Z1122⟩,⟨Z1950,(R Z5566 u87 87),Z1950,Z1950⟩,⟨Z2731,(R Z6580 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z308 8),Z4076,(R Z7759 u28 28),(R u8 Z308 8)⟩,⟨Z1360,(R (R Z5223 u79 79) u87 87),Z1360,Z1360⟩,⟨Z2155,Z5718,Z2155,Z2155⟩,⟨Z2882,(R Z6936 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u80 Z603 80),(R Z4404 u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u26 Z1530 26),(R Z5313 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2311 45),Z5811,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3121 45),(R Z7152 u40 40),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z983 u87 87),Z4672,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1768,Z5464,Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z6162,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,Z7435,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3758,(R (R Z7649 u24 24) u28 28),(R u8 Z146 8)⟩,⟨Z1143,Z5023,Z1143,Z1143⟩,⟨Z1982,Z5654,Z1982,Z1982⟩,⟨(R u126 Z2774 126),(R Z6668 u40 40),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,Z7791,(R u1 Z414 1)⟩,⟨Z1400,(R Z5252 u79 79),Z1400,Z1400⟩,⟨(R u43 Z2214 43),Z5743,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2962 26),(R (R Z6972 u24 24) u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 Z663 109),Z4509,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1580,(R Z5337 u87 87),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5840,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R u126 Z3195 126) 128),(R (R Z7228 u24 24) u28 28),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z1020,Z4720,Z1020,Z1020⟩,⟨(R u107 Z1818 107),Z5491,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z6326 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3439,(R Z7462 u40 40),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,Z7532,(R u65 Z26 65)⟩,⟨Z1041,Z4942,Z1041,Z1041⟩,⟨Z1874,(R Z5533 u87 87),Z1874,Z1874⟩,⟨Z2667,Z6438,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R Z7678 u24 24),(R u1 Z206 1)⟩,⟨Z1245,Z5050,Z1245,Z1245⟩,⟨Z2035,Z5677,Z2035,Z2035⟩,⟨Z2821,(R (R Z6819 u24 24) u28 28),Z2821,Z2821⟩⟩,⟨⟨(R Z509 u90 90),(R Z4232 u79 79),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1466,(R Z5276 u79 79),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z5769,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z7012,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z822 80),Z4568,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1624 u79 79) u87 87),Z5394,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2507 113),Z5978,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7261,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7584,(R u1 Z44 1)⟩,⟨(R Z1094 u87 87),(R Z4975 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1890,(R Z5552 u87 87),Z1890,Z1890⟩,⟨(R u49 Z2687 49),(R Z6494 u28 28),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3868,(R Z7733 u28 28),(R u78 Z281 78)⟩,⟨(R Z1305 u90 90),(R Z5207 u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2092,Z5701,Z2092,Z2092⟩,⟨Z2867,Z6852,Z2867,Z2867⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4332,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1507,(R Z5295 u79 79),Z1507,Z1507⟩,⟨(R u107 Z2271 107),Z5791,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 Z3089 128),(R Z7110 u24 24),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4612,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u128 Z1669 128),Z5443,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2525 49),Z6118,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3315 128),(R Z7417 u40 40),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R (R Z7633 u24 24) u28 28),(R u1 Z100 1)⟩,⟨Z1126,Z5008,Z1126,Z1126⟩,⟨(R Z1965 u40 40),(R Z5571 u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2756 u62 62),Z6594,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4084,Z7771,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1387,(R (R Z5227 u79 79) u87 87),Z1387,Z1387⟩,⟨Z2178,Z5722,Z2178,Z2178⟩,⟨(R u128 Z2886 128),Z6942,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4418 u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5321,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u109 Z2321 109),Z5822,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7161 u40 40),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z988 u87 87),Z4684,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,Z5468,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z6198,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R Z7444 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3762,(R (R Z7654 u24 24) u40 40),(R u8 Z160 8)⟩,⟨Z1147,Z5030,Z1147,Z1147⟩,⟨(R Z1991 u110 110),Z5658,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 Z2778 126),(R Z6725 u40 40),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4198 u79 79) u87 87),(R Z7805 u40 40),(R u65 Z449 65)⟩,⟨Z1410,(R Z5257 u79 79),Z1410,Z1410⟩,⟨(R u43 Z2222 43),Z5749,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2983 126),(R (R Z6976 u24 24) u40 40),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4516,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1584,Z5360,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5846,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 (R Z3209 u110 110) 126),(R Z7233 u24 24),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z1024,(R Z4922 u79 79),Z1024,Z1024⟩,⟨(R u107 Z1830 107),Z5498,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2633,Z6342,Z2633,Z2633⟩,⟨Z3464,(R Z7474 u40 40),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,Z7536,(R u65 Z30 65)⟩,⟨Z1046,Z4960,Z1046,Z1046⟩,⟨Z1878,(R Z5538 u87 87),Z1878,Z1878⟩,⟨Z2671,(R (R Z6456 u24 24) u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R (R Z7691 u28 28) u40 40),(R u65 Z227 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5193 u79 79),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2046,Z5684,Z2046,Z2046⟩,⟨(R Z2835 u87 87),(R Z6824 u24 24),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4236 u79 79),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1475,(R Z5281 u79 79),Z1475,Z1475⟩,⟨(R u43 Z2243 43),Z5774,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3047,(R Z7023 u40 40),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4572,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5411,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6006 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3295 128),(R Z7272 u40 40),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R (R Z7591 u28 28) u40 40),(R u65 Z64 65)⟩,⟨Z1102,Z4993,Z1102,Z1102⟩,⟨(R u109 Z1918 109),(R Z5556 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R Z6538 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3882,(R Z7739 u28 28),(R u78 Z291 78)⟩,⟨(R u26 Z1314 26),(R Z5212 u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2099 u72 72),Z5708,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u128 Z2874 128),(R Z6869 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4380 u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1514,(R Z5300 u79 79),Z1514,Z1514⟩,⟨(R u107 Z2276 107),Z5799,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3094,(R Z7122 u40 40),Z3094,Z3094⟩⟩,⟨⟨Z958,Z4632,Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5448,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6138,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3320,(R (R Z7424 u24 24) u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R Z7638 u24 24),(R u65 Z118 65)⟩,⟨Z1132,Z5013,Z1132,Z1132⟩,⟨(R Z1969 u40 40),(R Z5576 u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2763,Z6612,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4100,(R Z7776 u40 40),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1391,(R (R Z5231 u79 79) u87 87),Z1391,Z1391⟩,⟨Z2201,Z5731,Z2201,Z2201⟩,⟨(R u113 Z2924 113),(R Z6953 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z615,Z4476,Z615,Z615⟩,⟨Z1572,Z5326,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5827,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3147 109),(R Z7192 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z999,Z4692,Z999,Z999⟩,⟨Z1778,Z5475,Z1778,Z1778⟩,⟨(R u49 Z2588 49),Z6298,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3395,(R Z7449 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z177,Z3773,(R Z7658 u24 24),Z177⟩,⟨Z1162,Z5035,Z1162,Z1162⟩,⟨Z1996,Z5663,Z1996,Z1996⟩,⟨Z2787,(R Z6781 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z463,(R Z4206 u79 79),(R Z7820 u40 40),Z463⟩,⟨Z1445,(R Z5262 u79 79),Z1445,Z1445⟩,⟨(R u107 Z2226 107),Z5755,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u90 90),(R Z6982 u28 28),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4532,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1588,Z5372,Z1588,Z1588⟩,⟨(R (R Z2457 u16 16) u40 40),Z5853,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3235 u64 64),Z7239,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1029,(R Z4927 u79 79),Z1029,Z1029⟩,⟨Z1841,Z5505,Z1841,Z1841⟩,⟨Z2647,Z6384,Z2647,Z2647⟩,⟨Z3489,(R Z7491 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R (R Z7506 u24 24) u40 40),(R u65 Z19 65)⟩,⟨Z1034,(R Z4932 u79 79),Z1034,Z1034⟩,⟨(R Z1863 u40 40),(R Z5524 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2652,Z6414,Z2652,Z2652⟩⟩,⟨⟨(R Z188 u72 72),Z3800,(R (R Z7667 u24 24) u40 40),(R Z188 u72 72)⟩,⟨Z1167,Z5041,Z1167,Z1167⟩,⟨Z2022,Z5668,Z2022,Z2022⟩,⟨Z2797,Z6797,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z486 78),(R Z4214 u79 79),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1458,(R Z5268 u79 79),Z1458,Z1458⟩,⟨(R u107 Z2232 107),Z5761,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),(R Z6996 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4542,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1599,Z5377,Z1599,Z1599⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5861,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3241 128),(R Z7249 u28 28),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7569 u24 24),(R u1 Z36 1)⟩,⟨Z1076,(R Z4968 u87 87),Z1076,Z1076⟩,⟨Z1883,(R Z5544 u87 87),Z1883,Z1883⟩,⟨Z2676,(R (R Z6469 u24 24) u40 40),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R Z7699 u40 40),(R u65 Z239 65)⟩,⟨(R u26 Z1258 26),(R Z5199 u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2078,Z5692,Z2078,Z2078⟩,⟨Z2840,(R (R Z6842 u28 28) u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),(R Z4250 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1493,(R Z5287 u79 79),Z1493,Z1493⟩,⟨(R u43 Z2248 43),Z5780,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7086,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z883,Z4586,Z883,Z883⟩,⟨(R u128 Z1658 128),(R Z5421 u87 87),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2516 113),Z6050,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7402,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7601,(R u65 Z69 65)⟩,⟨Z1113,Z5001,Z1113,Z1113⟩,⟨(R u109 Z1936 109),(R Z5562 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2720 113),(R Z6564 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4054 u79 79),(R (R Z7754 u28 28) u40 40),(R u8 Z302 8)⟩,⟨(R u26 Z1325 26),(R Z5218 u79 79),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5713,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2879,(R Z6905 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z597 80),(R Z4396 u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u26 Z1520 26),(R Z5307 u79 79),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2301 45),Z5807,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z7141,Z3105,Z3105⟩⟩,⟨⟨Z971,Z4660,Z971,Z971⟩,⟨Z1754,Z5459,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6156,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R Z7430 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R (R (R Z7646 u24 24) u28 28) u40 40),(R u65 Z130 65)⟩,⟨Z1137,Z5018,Z1137,Z1137⟩,⟨Z1976,(R Z5583 u87 87),Z1976,Z1976⟩,⟨(R u126 Z2771 126),(R Z6654 u40 40),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4110,(R Z7784 u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1397,(R Z5249 u79 79),Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z5738,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z6965 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4492,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1577,(R Z5332 u87 87),Z1577,Z1577⟩,⟨(R u45 Z2331 45),Z5834,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u126 Z3188 126) 128),(R Z7215 u24 24),(R u128 (R u126 Z3188 126) 128),(R u128 (R u126 Z3188 126) 128)⟩⟩,⟨⟨Z1017,Z4706,Z1017,Z1017⟩,⟨Z1784,Z5487,Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z6312 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3434,(R Z7455 u40 40),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7526 u28 28),(R u65 Z23 65)⟩,⟨Z1038,Z4937,Z1038,Z1038⟩,⟨Z1869,(R Z5529 u87 87),Z1869,Z1869⟩,⟨Z2663,(R Z6428 u40 40),Z2663,Z2663⟩⟩,⟨⟨(R Z193 u72 72),Z3816,(R (R Z7674 u24 24) u40 40),(R Z193 u72 72)⟩,⟨(R Z1173 u24 24),Z5046,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2029,Z5674,Z2029,Z2029⟩,⟨Z2816,Z6809,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z498 78),(R Z4224 u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1462 u90 90),(R Z5272 u79 79),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2236 107),Z5765,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),Z7006,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4560,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R Z1621 u79 79),Z5385,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u49 Z2495 49),Z5870,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3250,Z7257,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7573 u24 24),(R u1 Z41 1)⟩,⟨(R Z1090 u87 87),(R Z4972 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1887,(R Z5548 u87 87),Z1887,Z1887⟩,⟨Z2680,(R Z6478 u24 24),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z260 8),Z3863,Z7708,(R u8 Z260 8)⟩,⟨(R Z1301 u90 90),(R Z5203 u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2086,Z5697,Z2086,Z2086⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6848,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4316 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,(R Z5292 u79 79),Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z5787,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u128 Z3083 128),(R Z7101 u40 40),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z930 u90 90),Z4604,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1662,(R Z5427 u87 87),Z1662,Z1662⟩,⟨Z2522,(R Z6078 u40 40),Z2522,Z2522⟩,⟨(R u128 (R u126 Z3306 126) 128),(R Z7413 u28 28),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3679,(R Z7612 u40 40),Z88⟩,⟨Z1123,Z5005,Z1123,Z1123⟩,⟨Z1961,(R Z5567 u87 87),Z1961,Z1961⟩,⟨Z2734,Z6586,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),Z4078,(R Z7764 u28 28),(R u8 Z309 8)⟩,⟨Z1371,(R (R Z5224 u79 79) u87 87),Z1371,Z1371⟩,⟨Z2175,Z5719,Z2175,Z2175⟩,⟨(R u128 Z2883 128),Z6937,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4410 u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u78 Z1548 78),Z5315,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2312 45),Z5813,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3125 45),(R Z7158 u40 40),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z984 u87 87),Z4674,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1769,Z5465,Z1769,Z1769⟩,⟨(R u113 Z2555 113),Z6174,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,Z7436,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3759,(R (R Z7650 u24 24) u28 28),(R u8 Z152 8)⟩,⟨Z1144,Z5025,Z1144,Z1144⟩,⟨Z1985,Z5655,Z1985,Z1985⟩,⟨(R u126 Z2775 126),(R Z6719 u24 24),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4190 u79 79),(R Z7797 u40 40),(R u65 Z434 65)⟩,⟨Z1407,(R Z5253 u79 79),Z1407,Z1407⟩,⟨(R u43 Z2217 43),Z5744,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 Z2973 126),(R Z6973 u24 24),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4511,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1581,(R Z5339 u87 87),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5842,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R u126 Z3197 126) 128),(R Z7229 u24 24),(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨Z1021,Z4726,Z1021,Z1021⟩,⟨(R u107 Z1819 107),Z5493,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z6328 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,Z7464,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7533 u40 40),(R u65 Z27 65)⟩,⟨Z1042,Z4947,Z1042,Z1042⟩,⟨Z1875,(R Z5534 u87 87),Z1875,Z1875⟩,⟨Z2668,Z6440,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R Z7680 u24 24),(R u65 Z221 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5051,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2038,Z5679,Z2038,Z2038⟩,⟨Z2827,(R Z6820 u24 24),Z2827,Z2827⟩⟩,⟨⟨Z512,(R Z4233 u79 79),Z512,Z512⟩,⟨Z1467,(R Z5278 u79 79),Z1467,Z1467⟩,⟨(R u107 Z2240 107),Z5770,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),Z7013,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z4569,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1625,Z5403,Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z5982 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7263,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7585,(R u1 Z45 1)⟩,⟨Z1095,(R Z4976 u87 87),Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R Z5553 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R Z6496 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3875,(R (R Z7735 u28 28) u40 40),(R u78 Z282 78)⟩,⟨Z1306,(R (R Z5208 u79 79) u87 87),Z1306,Z1306⟩,⟨Z2096,Z5702,Z2096,Z2096⟩,⟨Z2869,Z6853,Z2869,Z2869⟩⟩,⟨⟨(R Z587 u16 16),Z4350,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,(R Z5297 u79 79),Z1509,Z1509⟩,⟨(R u107 Z2272 107),Z5793,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3090 128),(R (R Z7112 u24 24) u40 40),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z934 u90 90),Z4618,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5444,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2526 49),Z6120,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R Z7634 u24 24),(R u65 Z115 65)⟩,⟨Z1127,Z5009,Z1127,Z1127⟩,⟨(R Z1966 u40 40),(R Z5572 u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2757,(R Z6605 u40 40),Z2757,Z2757⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4088,Z7772,(R (R Z348 u72 72) u79 79)⟩,⟨Z1388,(R (R Z5228 u79 79) u87 87),Z1388,Z1388⟩,⟨Z2195,Z5724,Z2195,Z2195⟩,⟨Z2889,(R Z6947 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z609 80),(R Z4419 u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u126 Z1560 126),Z5322,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2322 109),Z5823,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7164,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z989,Z4689,Z989,Z989⟩,⟨Z1774,Z5469,Z1774,Z1774⟩,⟨Z2575,Z6204,Z2575,Z2575⟩,⟨Z3392,(R Z7445 u28 28),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z165,Z3763,(R Z7655 u24 24),Z165⟩,⟨Z1159,Z5031,Z1159,Z1159⟩,⟨(R Z1993 u110 110),Z5659,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2779,(R Z6742 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z455,(R (R Z4199 u79 79) u87 87),(R Z7806 u40 40),Z455⟩,⟨Z1411,(R Z5258 u79 79),Z1411,Z1411⟩,⟨(R u43 Z2223 43),Z5751,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2984 126),(R Z6977 u24 24),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4520,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1585,Z5362,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5847,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3211,(R Z7234 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (R Z4923 u79 79) u87 87),Z1026,Z1026⟩,⟨Z1833,Z5499,Z1833,Z1833⟩,⟨Z2639,Z6350,Z2639,Z2639⟩,⟨Z3465,(R Z7475 u40 40),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7546 u40 40),(R u65 Z31 65)⟩,⟨Z1063,Z4961,Z1063,Z1063⟩,⟨Z1879,(R Z5539 u87 87),Z1879,Z1879⟩,⟨Z2672,(R Z6458 u24 24),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R Z7693 u28 28),(R u65 Z231 65)⟩,⟨(R Z1253 u72 72),(R (R Z5194 u79 79) u87 87),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2047,Z5686,Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R Z6825 u24 24),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4238 u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,(R Z5282 u79 79),Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z5775,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R Z7024 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4574,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5414,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6008 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3296 128),(R Z7279 u40 40),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7592 u28 28),(R u65 Z65 65)⟩,⟨Z1103,Z4994,Z1103,Z1103⟩,⟨(R u109 Z1924 109),(R Z5558 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R Z6540 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3883,(R (R Z7742 u28 28) u40 40),Z292⟩,⟨(R u26 Z1315 26),(R Z5213 u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2100 u72 72),Z5709,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2875 128),(R Z6870 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4382 u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1515,(R Z5302 u79 79),Z1515,Z1515⟩,⟨(R u107 Z2277 107),Z5801,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3095 128),(R Z7129 u28 28),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z959,Z4636,Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5450,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z6140,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3321,(R Z7425 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R Z7639 u24 24),(R u65 Z125 65)⟩,⟨Z1133,Z5014,Z1133,Z1133⟩,⟨Z1970,(R Z5577 u87 87),Z1970,Z1970⟩,⟨Z2764,Z6616,Z2764,Z2764⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4102,Z7778,(R (R Z352 u79 79) u87 87)⟩,⟨Z1392,(R (R Z5232 u79 79) u87 87),Z1392,Z1392⟩,⟨(R Z2202 u110 110),Z5732,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2928 113),(R Z6959 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨Z1573,(R Z5328 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z5828,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3150 109),Z7193,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1005,Z4694,Z1005,Z1005⟩,⟨Z1779,Z5476,Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z6302 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3399,(R Z7450 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z181,Z3774,(R (R Z7661 u24 24) u40 40),Z181⟩,⟨Z1163,Z5036,Z1163,Z1163⟩,⟨(R Z2017 u40 40),Z5664,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2789,(R Z6783 u28 28),Z2789,Z2789⟩⟩,⟨⟨(R u26 Z469 26),(R Z4207 u79 79),(R Z7821 u40 40),(R u26 Z469 26)⟩,⟨Z1446,(R Z5263 u79 79),Z1446,Z1446⟩,⟨(R u107 Z2227 107),Z5756,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z6992 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4534,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1589,Z5373,Z1589,Z1589⟩,⟨(R (R Z2458 u16 16) u64 64),Z5854,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z7240,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1030,(R Z4928 u79 79),Z1030,Z1030⟩,⟨Z1853,Z5507,Z1853,Z1853⟩,⟨Z2648,(R Z6402 u24 24),Z2648,Z2648⟩,⟨Z3491,Z7492,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7507 u24 24),(R u65 Z20 65)⟩,⟨Z1035,(R Z4933 u79 79),Z1035,Z1035⟩,⟨Z1864,(R Z5526 u87 87),Z1864,Z1864⟩,⟨Z2660,Z6420,Z2660,Z2660⟩⟩,⟨⟨(R Z189 u72 72),Z3810,(R Z7668 u24 24),(R Z189 u72 72)⟩,⟨Z1168,Z5042,Z1168,Z1168⟩,⟨Z2025,Z5669,Z2025,Z2025⟩,⟨Z2807,(R Z6800 u40 40),Z2807,Z2807⟩⟩,⟨⟨Z489,(R Z4216 u79 79),Z489,Z489⟩,⟨Z1459,(R Z5269 u79 79),Z1459,Z1459⟩,⟨(R u107 Z2233 107),Z5762,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),(R Z6997 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4544,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1611,Z5378,Z1611,Z1611⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5863,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3242 128),(R (R Z7251 u28 28) u40 40),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7570 u24 24),(R u1 Z37 1)⟩,⟨Z1077,(R Z4969 u87 87),Z1077,Z1077⟩,⟨Z1884,(R Z5545 u87 87),Z1884,Z1884⟩,⟨Z2677,(R (R Z6470 u24 24) u40 40),Z2677,Z2677⟩⟩,⟨⟨Z244,Z3860,Z7701,Z244⟩,⟨Z1292,(R Z5200 u79 79),Z1292,Z1292⟩,⟨Z2080,Z5693,Z2080,Z2080⟩,⟨Z2841,(R Z6843 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R Z4252 u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1496,(R Z5288 u79 79),Z1496,Z1496⟩,⟨(R u43 Z2249 43),Z5782,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7089 u40 40),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z906,Z4588,Z906,Z906⟩,⟨(R u80 Z1659 80),(R Z5423 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2517 113),(R Z6054 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 (R u126 Z3303 126) 128),(R Z7405 u40 40),(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7602,(R u65 Z70 65)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1939,(R Z5563 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z6572,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4056 u79 79),(R (R Z7755 u28 28) u40 40),(R u8 Z304 8)⟩,⟨(R u26 Z1326 26),(R Z5219 u79 79),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5714,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2880 128),Z6933,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z599,(R Z4400 u87 87),Z599,Z599⟩,⟨Z1521,(R Z5309 u79 79),Z1521,Z1521⟩,⟨(R u45 Z2309 45),Z5808,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3117 45),(R Z7146 u40 40),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z972,Z4661,Z972,Z972⟩,⟨Z1755,Z5461,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6158,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,(R Z7432 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R (R Z7647 u24 24) u28 28),Z139⟩,⟨Z1140,Z5020,Z1140,Z1140⟩,⟨Z1979,(R Z5585 u87 87),Z1979,Z1979⟩,⟨Z2772,(R Z6658 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4112,Z7787,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1398,(R Z5250 u79 79),Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z5740,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2950 26),Z6967,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4494,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,(R Z5334 u87 87),Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z5836,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3189 126),(R Z7221 u40 40),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1018,Z4708,Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z5488,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z6314,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3436,Z7457,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R Z7527 u28 28),(R u65 Z24 65)⟩,⟨Z1039,(R Z4938 u87 87),Z1039,Z1039⟩,⟨Z1870,(R Z5531 u87 87),Z1870,Z1870⟩,⟨Z2664,Z6430,Z2664,Z2664⟩⟩,⟨⟨Z194,Z3817,(R (R Z7675 u24 24) u40 40),Z194⟩,⟨Z1238,Z5047,Z1238,Z1238⟩,⟨Z2032,Z5675,Z2032,Z2032⟩,⟨Z2818,(R Z6812 u40 40),Z2818,Z2818⟩⟩,⟨⟨Z500,(R Z4228 u79 79),Z500,Z500⟩,⟨Z1464,(R Z5273 u79 79),Z1464,Z1464⟩,⟨(R u107 Z2237 107),Z5767,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3035 107),(R Z7010 u40 40),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4564,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1622 u79 79) u87 87),Z5386,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u49 Z2505 49),Z5972,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,Z7258,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7574 u24 24),(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),(R Z4973 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1888,(R Z5550 u87 87),Z1888,Z1888⟩,⟨Z2681,(R Z6480 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z263 8),Z3864,Z7710,(R u8 Z263 8)⟩,⟨(R Z1302 u90 90),(R Z5204 u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2087,Z5698,Z2087,Z2087⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6849,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4324,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1505,(R Z5293 u79 79),Z1505,Z1505⟩,⟨(R u107 Z2269 107),Z5789,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3085 128),(R (R Z7108 u24 24) u28 28),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z931 u90 90),Z4608,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5428 u87 87),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u49 Z2523 49),Z6090,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3307 128),Z7414,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R Z7618 u40 40),(R u1 Z89 1)⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨Z1962,(R Z5568 u87 87),Z1962,Z1962⟩,⟨Z2737,Z6588,Z2737,Z2737⟩⟩,⟨⟨(R u8 Z310 8),Z4080,Z7769,(R u8 Z310 8)⟩,⟨(R Z1383 u28 28),(R (R Z5225 u79 79) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2176,Z5720,Z2176,Z2176⟩,⟨(R u128 Z2884 128),Z6938,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z605,(R Z4412 u87 87),Z605,Z605⟩,⟨(R u78 Z1553 78),Z5316,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2319 109),Z5815,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7159 u40 40),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z985 u87 87),Z4676,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1770,Z5466,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6182,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,(R Z7438 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3760,(R Z7652 u24 24),(R u8 Z158 8)⟩,⟨Z1145,Z5026,Z1145,Z1145⟩,⟨Z1988,Z5656,Z1988,Z1988⟩,⟨Z2776,(R Z6721 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R Z4196 u79 79),(R Z7803 u40 40),(R u65 Z440 65)⟩,⟨Z1408,(R Z5254 u79 79),Z1408,Z1408⟩,⟨(R u43 Z2218 43),Z5746,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2975,(R Z6974 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4512,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1582,Z5353,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5843,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R u126 Z3199 126) 128),(R Z7230 u24 24),(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨Z1022,Z4728,Z1022,Z1022⟩,⟨(R u107 Z1827 107),Z5494,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z6332,Z2626,Z2626⟩,⟨Z3462,Z7466,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z7534,(R u65 Z28 65)⟩,⟨Z1044,(R Z4952 u87 87),Z1044,Z1044⟩,⟨Z1876,(R Z5536 u87 87),Z1876,Z1876⟩,⟨Z2669,Z6442,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R Z7683 u24 24),(R u65 Z225 65)⟩,⟨(R Z1249 u87 87),Z5053,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2043,Z5682,Z2043,Z2043⟩,⟨Z2830,(R Z6821 u24 24),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z516 43),(R Z4234 u79 79),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1468,(R Z5279 u79 79),Z1468,Z1468⟩,⟨(R u107 Z2241 107),Z5771,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),(R Z7016 u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4570,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),Z5408,(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2509 113),(R Z5984 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7266 u40 40),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7588 u28 28),(R u65 Z62 65)⟩,⟨Z1100,(R Z4978 u87 87),Z1100,Z1100⟩,⟨(R u45 Z1898 45),(R Z5554 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),Z6498,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z283,Z3880,(R Z7737 u28 28),Z283⟩,⟨(R u26 Z1312 26),(R Z5210 u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2097 u72 72),Z5704,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2871 128),(R Z6857 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4352,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1510,(R Z5298 u79 79),Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z5796,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3091 128),(R Z7115 u24 24),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5445,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2527 49),(R Z6122 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3318,Z7420,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R Z7635 u24 24),(R u65 Z116 65)⟩,⟨Z1128,Z5011,Z1128,Z1128⟩,⟨(R Z1967 u40 40),(R Z5573 u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R Z2759 u62 62),(R Z6606 u40 40),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4092,Z7773,(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,(R (R Z5229 u79 79) u87 87),Z1389,Z1389⟩,⟨Z2196,Z5727,Z2196,Z2196⟩,⟨Z2893,(R Z6949 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z610 80),(R Z4420 u87 87),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5323,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u109 Z2323 109),Z5824,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3143 109),(R Z7190 u24 24),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z992,Z4690,Z992,Z992⟩,⟨Z1775,Z5470,Z1775,Z1775⟩,⟨(R u49 Z2576 49),(R Z6212 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3393,(R (R Z7447 u28 28) u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z175,Z3764,(R Z7656 u24 24),Z175⟩,⟨Z1160,Z5032,Z1160,Z1160⟩,⟨(R Z1994 u110 110),Z5660,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u126 Z2780 126),(R Z6752 u24 24),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z459,(R (R Z4200 u79 79) u87 87),(R Z7818 u40 40),Z459⟩,⟨Z1412,(R Z5259 u79 79),Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z5753,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2986,(R Z6978 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z705 78),Z4524,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1586,Z5363,Z1586,Z1586⟩,⟨Z2435,Z5849,Z2435,Z2435⟩,⟨(R Z3232 u64 64),(R Z7236 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1027,(R Z4925 u79 79),Z1027,Z1027⟩,⟨Z1837,Z5500,Z1837,Z1837⟩,⟨Z2645,(R Z6356 u24 24),Z2645,Z2645⟩,⟨Z3467,(R Z7477 u40 40),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7552 u40 40),(R u65 Z32 65)⟩,⟨Z1064,Z4963,Z1064,Z1064⟩,⟨Z1880,(R Z5541 u87 87),Z1880,Z1880⟩,⟨Z2673,(R Z6460 u24 24),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7694 u28 28),(R u65 Z232 65)⟩,⟨Z1254,(R Z5196 u79 79),Z1254,Z1254⟩,⟨Z2048,Z5687,Z2048,Z2048⟩,⟨(R Z2837 u87 87),(R Z6829 u28 28),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4240 u79 79),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1487,(R Z5284 u79 79),Z1487,Z1487⟩,⟨(R u43 Z2245 43),Z5776,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3073 u64 64),(R Z7047 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4576,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),Z5416,(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z6012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3297 128),(R Z7281 u40 40),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R Z7593 u28 28),(R u65 Z66 65)⟩,⟨Z1104,Z4997,Z1104,Z1104⟩,⟨(R u109 Z1925 109),(R Z5559 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R (R Z6548 u28 28) u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3884,(R Z7746 u28 28),(R u78 Z293 78)⟩,⟨(R u26 Z1316 26),(R Z5214 u79 79),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2101 u72 72),Z5710,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2876,(R Z6871 u40 40),Z2876,Z2876⟩⟩,⟨⟨Z593,(R Z4384 u87 87),Z593,Z593⟩,⟨Z1516,(R Z5303 u79 79),Z1516,Z1516⟩,⟨(R u107 Z2278 107),Z5802,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u128 Z3096 128),(R (R Z7131 u28 28) u40 40),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z960,Z4640,Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5451,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6145 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3322,(R Z7426 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R Z7641 u24 24),(R u65 Z126 65)⟩,⟨Z1134,Z5015,Z1134,Z1134⟩,⟨Z1972,(R Z5578 u87 87),Z1972,Z1972⟩,⟨(R u126 Z2768 126),Z6620,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u8 Z354 8),Z4104,Z7779,(R u8 Z354 8)⟩,⟨Z1393,(R (R Z5234 u79 79) u87 87),Z1393,Z1393⟩,⟨(R Z2203 u110 110),Z5733,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2934 113),(R Z6961 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4485,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1574,(R Z5329 u87 87),Z1574,Z1574⟩,⟨(R u109 Z2327 109),Z5829,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3151 109),Z7194,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4696,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1780,Z5480,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z6304 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R Z7451 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z182,Z3793,(R Z7662 u24 24),Z182⟩,⟨Z1164,Z5037,Z1164,Z1164⟩,⟨(R Z2018 u40 40),Z5665,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2791,(R Z6787 u40 40),Z2791,Z2791⟩⟩,⟨⟨Z474,(R Z4208 u79 79),(R Z7833 u40 40),Z474⟩,⟨Z1447,(R Z5264 u79 79),Z1447,Z1447⟩,⟨(R u107 Z2228 107),Z5757,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),(R Z6993 u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z714 78),Z4536,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1590,Z5374,Z1590,Z1590⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5856,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3237,(R Z7242 u40 40),Z3237,Z3237⟩⟩,⟨⟨Z1031,(R Z4929 u79 79),Z1031,Z1031⟩,⟨(R Z1858 u40 40),(R Z5521 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2649,(R Z6404 u24 24),Z2649,Z2649⟩,⟨Z3495,(R (R Z7502 u24 24) u28 28),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41356 ok41356)
