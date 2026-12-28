import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28077 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218023) (lf 3589) (lf 3589)) (node (lf 8174891678910600) (lf 14588952221720) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17071673) (lf 15972892200996) (lf 17071673) (lf 17071673)) (node (lf 64872167) (lf 8599302482993188) (lf 64872167) (lf 64872167))) (node (node (lf 13764332424324) (lf 14594742986782) (lf 13764332424324) (lf 13764332424324)) (node (lf 23802498703) (lf 21237897246) (lf 23802498703) (lf 23802498703)) (node (lf 8177645701663940) (lf 34393335356) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33873457) (lf 14316489177130) (lf 33873457) (lf 33873457))) (node (node (lf 78361) (lf 28498241576) (lf 78361) (lf 78361)) (node (lf 15717386773) (lf 12530330135598) (lf 15717386773) (lf 15717386773)) (node (lf 109141) (lf 8598061774306312) (lf 109141) (lf 109141)) (node (lf 26268052020286) (lf 16379155085362) (lf 26268052020286) (lf 26268052020286))) (node (node (lf 85543) (lf 54063182) (lf 85543) (lf 85543)) (node (lf 8202774059) (lf 7895892329801782) (lf 8202774059) (lf 8202774059)) (node (lf 128723) (lf 8600949602963476) (lf 128723) (lf 128723)) (node (lf 219447) (lf 8317006360119358) (lf 219447) (lf 219447)))) (node (node (node (lf 99987) (lf 210303) (lf 99987) (lf 99987)) (node (lf 16105367754378) (lf 11566109970462) (lf 16105367754378) (lf 16105367754378)) (node (lf 34410429616) (lf 14524550246442) (lf 34410429616) (lf 34410429616)) (node (lf 16042568028328) (lf 6486041387098150) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 73231) (lf 15419383005238) (lf 73231) (lf 73231)) (node (lf 8386960790473870) (lf 6768203829113896) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14651005509) (lf 5851894024521736) (lf 14651005509) (lf 14651005509)) (node (lf 65923827) (lf 8601227433662506) (lf 65923827) (lf 65923827))) (node (node (lf 14868143221896) (lf 25815449646) (lf 14868143221896) (lf 14868143221896)) (node (lf 33200369331) (lf 13218583964724) (lf 33200369331) (lf 33200369331)) (node (lf 45591) (lf 8175437794537486) (lf 45591) (lf 45591)) (node (lf 203659) (lf 9023990731434034) (lf 203659) (lf 203659))) (node (node (lf 15829952975015) (lf 6766964731039768) (lf 15829952975015) (lf 15829952975015)) (node (lf 8809174868251802) (lf 14181208202298) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 12393708111573072) (lf 8174478674646052) (lf 12393708111573072) (lf 12393708111573072)) (node (lf 200005) (lf 8389851421921360) (lf 200005) (lf 200005)))) (node (node (node (lf 51718789) (lf 34356) (lf 51718789) (lf 51718789)) (node (lf 62216875) (lf 12528165349406) (lf 62216875) (lf 62216875)) (node (lf 15694935983236) (lf 15349185540144) (lf 15694935983236) (lf 15694935983236)) (node (lf 62772907) (lf 16377544472614) (lf 62772907) (lf 62772907))) (node (node (lf 14179607584390) (lf 39872536) (lf 14179607584390) (lf 14179607584390)) (node (lf 25816292524) (lf 7893279647489068) (lf 25816292524) (lf 25816292524)) (node (lf 28105870991) (lf 6696456399899656) (lf 28105870991) (lf 28105870991)) (node (lf 32946899156) (lf 8597654826151984) (lf 32946899156) (lf 32946899156))) (node (node (lf 16530959) (lf 25012237366) (lf 16530959) (lf 16530959)) (node (lf 8739122741) (lf 14182002491444) (lf 8739122741) (lf 8739122741)) (node (lf 126663) (lf 8596276678510612) (lf 126663) (lf 126663)) (node (lf 218393) (lf 9021517635559480) (lf 218393) (lf 218393))) (node (node (lf 6587435529) (lf 11977609993240) (lf 6587435529) (lf 6587435529)) (node (lf 8740691487) (lf 7895895551027278) (lf 8740691487) (lf 8740691487)) (node (lf 120515) (lf 6697284791723044) (lf 120515) (lf 120515)) (lf 217429))) (node (node (node (lf 6977933276680327) (lf 58769443) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14911036943) (lf 6768202486936606) (lf 14911036943) (lf 14911036943)) (node (lf 14112034373) (lf 14525357653042) (lf 14112034373) (lf 14112034373)) (node (lf 56879) (lf 12117460672554) (lf 56879) (lf 56879))) (node (node (lf 55913093) (lf 25811255326) (lf 55913093) (lf 55913093)) (node (lf 15718443571) (lf 14591636576300) (lf 15718443571) (lf 15718443571)) (node (lf 13040392777) (lf 6697281033626632) (lf 13040392777) (lf 13040392777)) (node (lf 128635) (lf 8601228238968880) (lf 128635) (lf 128635))) (node (node (lf 20003) (lf 50370624) (lf 20003) (lf 20003)) (node (lf 16255308313) (lf 28485658676) (lf 16255308313) (lf 16255308313)) (node (lf 56994505) (lf 7330601346556948) (lf 56994505) (lf 56994505)) (node (lf 202023) (lf 16245742149692) (lf 202023) (lf 202023))) (node (node (lf 31319216807) (lf 7471614250740760) (lf 31319216807) (lf 31319216807)) (node (lf 25954186911) (lf 15352397864974) (lf 25954186911) (lf 25954186911)) (node (lf 64346853) (lf 15964957603876) (lf 64346853) (lf 64346853)) (lf 220075)))) (node (node (node (node (lf 9735) (lf 207221) (lf 9735) (lf 9735)) (node (lf 5370334616419582986) (lf 14176644799512) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17331157561) (lf 14522670142502) (lf 17331157561) (lf 17331157561)) (node (lf 119401) (lf 8600951750447140) (lf 119401) (lf 119401))) (node (node (lf 71179) (lf 15419379335208) (lf 71179) (lf 71179)) (node (lf 32124526223) (lf 6556272961281064) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701663880) (lf 16246166313022) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28627505) (lf 17615036643370) (lf 28627505) (lf 28627505))) (node (node (lf 14955017) (lf 45115436) (lf 14955017) (lf 14955017)) (node (lf 8470687283) (lf 7471892081439790) (lf 8470687283) (lf 8470687283)) (node (lf 6128138514200037396) (lf 5780426573490190) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66169) (lf 8175854943239218) (lf 66169) (lf 66169))) (node (node (lf 5299825134215644166) (lf 6062590089247768) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 7932237339) (lf 13219123986490) (lf 7932237339) (lf 7932237339)) (node (lf 128667) (lf 6485353923890212) (lf 128667) (lf 128667)) (node (lf 212283) (lf 8319480261300286) (lf 212283) (lf 212283)))) (node (node (node (lf 18092549) (lf 217471) (lf 18092549) (lf 18092549)) (node (lf 14642600491) (lf 11840976345118) (lf 14642600491) (lf 14642600491)) (node (lf 38467) (lf 15349989276714) (lf 38467) (lf 38467)) (node (lf 29153899) (lf 6486178826052646) (lf 29153899) (lf 29153899))) (node (node (lf 4866635143709463558) (lf 26894725192) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8737021481) (lf 7050091124785192) (lf 8737021481) (lf 8737021481)) (node (lf 11688645606021706) (lf 6485212726839304) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 125557) (lf 6486180168229936) (lf 125557) (lf 125557))) (node (node (lf 81563) (lf 28499814446) (lf 81563) (lf 81563)) (node (lf 24878337687) (lf 14592978742324) (lf 24878337687) (lf 24878337687)) (node (lf 12041175985327126) (lf 17611278546958) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 218023) (lf 16379960391736) (lf 218023) (lf 218023))) (node (node (lf 86569) (lf 7470652178059288) (lf 86569) (lf 86569)) (node (lf 8740170285) (lf 13769696645184) (lf 8740170285) (lf 8740170285)) (node (lf 17622443339984) (lf 9018903611069476) (lf 17622443339984) (lf 17622443339984)) (node (lf 206151) (lf 8601369972890704) (lf 206151) (lf 206151)))) (node (node (node (lf 10228231) (lf 48793146) (lf 10228231) (lf 10228231)) (node (lf 62216869) (lf 21226350622) (lf 62216869) (lf 62216869)) (node (lf 20746823) (lf 15349990849584) (lf 20746823) (lf 20746823)) (node (lf 121453) (lf 8175853332626470) (lf 121453) (lf 121453))) (node (node (lf 39660179) (lf 26883428376) (lf 39660179) (lf 39660179)) (node (lf 7933291059) (lf 15416273430572) (lf 7933291059) (lf 7933291059)) (node (lf 32132404879) (lf 6204150064894984) (lf 32132404879) (lf 32132404879)) (node (lf 60983) (lf 16241447172144) (lf 60983) (lf 60983))) (node (node (lf 15277104901262) (lf 27696602166) (lf 15277104901262) (lf 15277104901262)) (node (lf 8739122729) (lf 14183076237364) (lf 8739122729) (lf 8739122729)) (node (lf 111193) (lf 6274520420209684) (lf 111193) (lf 111193)) (node (lf 218399) (lf 8601229312710712) (lf 218399) (lf 218399))) (node (node (lf 14103628297) (lf 12527360043032) (lf 14103628297) (lf 14103628297)) (node (lf 8471211551) (lf 15346490689544) (lf 8471211551) (lf 8471211551)) (node (lf 30724709) (lf 8597240898675748) (lf 30724709) (lf 30724709)) (lf 217431))) (node (node (node (lf 9291426234108932) (lf 99960) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 8468059663) (lf 7471889933956126) (lf 8468059663) (lf 8468059663)) (node (lf 14112033289) (lf 15349992946744) (lf 14112033289) (lf 14112033289)) (node (lf 32138698415) (lf 8385998030921770) (lf 32138698415) (lf 32138698415))) (node (node (lf 14430743) (lf 28495620126) (lf 14430743) (lf 14430743)) (node (lf 7126927893) (lf 14591646017580) (lf 7126927893) (lf 7126927893)) (node (lf 30253883081) (lf 8175436989231112) (lf 30253883081) (lf 30253883081)) (node (lf 128699) (lf 6908805221740594) (lf 128699) (lf 128699))) (node (node (lf 7125357093) (lf 50393152) (lf 7125357093) (lf 7125357093)) (node (lf 25952612009) (lf 7471893155181622) (lf 25952612009) (lf 25952612009)) (node (lf 56988313) (lf 7331013663420436) (lf 56988313) (lf 56988313)) (node (lf 216361) (lf 16248963387452) (lf 216361) (lf 216361))) (node (node (lf 24876765861) (lf 12802243720216) (lf 24876765861) (lf 24876765861)) (node (lf 25684700847) (lf 14522669618212) (lf 25684700847) (lf 25684700847)) (node (lf 64342693) (lf 17614231336996) (lf 64342693) (lf 64342693)) (lf 199017)))) (node (node (node (node (lf 71301) (lf 214393) (lf 71301) (lf 71301)) (node (lf 25144679083) (lf 6133646834028574) (lf 25144679083) (lf 25144679083)) (node (lf 5769115597764849712) (lf 29974100006) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 31773225) (lf 9023439096567844) (lf 31773225) (lf 31773225))) (node (node (lf 87691) (lf 26220194868) (lf 87691) (lf 87691)) (node (lf 32128196267) (lf 13216704915496) (lf 32128196267) (lf 32128196267)) (node (lf 28088907) (lf 17620560576592) (lf 28088907) (lf 28088907)) (node (lf 27566641) (lf 7331841249937450) (lf 27566641) (lf 27566641))) (node (node (lf 24870465161) (lf 26888671276) (lf 24870465161) (lf 24870465161)) (node (lf 5586648824694721558) (lf 13217524908078) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32940337813) (lf 8314800894396430) (lf 32940337813) (lf 32940337813)) (node (lf 66113) (lf 8387373494208562) (lf 66113) (lf 66113))) (node (node (lf 23532490375) (lf 6555171302161432) (lf 23532490375) (lf 23532490375)) (node (lf 25684694683) (lf 7261749530628154) (lf 25684694683) (lf 25684694683)) (node (lf 24422989) (lf 8314941286140964) (lf 24422989) (lf 24422989)) (node (lf 207165) (lf 8601230118017086) (lf 207165) (lf 207165)))) (node (node (node (lf 70277) (lf 51195928) (lf 70277) (lf 70277)) (node (lf 8200149541) (lf 11840987879454) (lf 8200149541) (lf 8200149541)) (node (lf 100933) (lf 15971283161130) (lf 100933) (lf 100933)) (node (lf 28087851) (lf 8175028698899494) (lf 28087851) (lf 28087851))) (node (node (lf 23529856647) (lf 27680349251) (lf 23529856647) (lf 23529856647)) (node (lf 17064493) (lf 13216719601704) (lf 17064493) (lf 17064493)) (node (lf 11759150178276422) (lf 8314800089090056) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 16271067733) (lf 7330605104653360) (lf 16271067733) (lf 16271067733))) (node (node (lf 41760403) (lf 48788532) (lf 41760403) (lf 41760403)) (node (lf 33201942195) (lf 13768878748724) (lf 33201942195) (lf 33201942195)) (node (lf 126681) (lf 5992633124538388) (lf 126681) (lf 126681)) (node (lf 206089) (lf 8175855748545592) (lf 206089) (lf 206089))) (node (node (lf 14103629349) (lf 7048714587756568) (lf 14103629349) (lf 14103629349)) (node (lf 97855) (lf 15420031539272) (lf 97855) (lf 97855)) (node (lf 118501) (lf 6697147352768548) (lf 118501) (lf 118501)) (lf 216393))) (node (node (node (lf 37556871) (lf 51216448) (lf 37556871) (lf 37556871)) (node (lf 8468586027) (lf 21237884958) (lf 8468586027) (lf 8468586027)) (node (lf 5876288089845695494) (lf 15972895346736) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12814616116631596) (lf 8177090283216934) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 76309) (lf 30104666136) (lf 76309) (lf 76309)) (node (lf 25012299410) (lf 7893829403307052) (lf 25012299410) (lf 25012299410)) (node (lf 8389164252630158) (lf 8174474916549640) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16271069753) (lf 8316592164207664) (lf 16271069753) (lf 16271069753))) (node (node (lf 7824008685366414) (lf 25818595386) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16255315497) (lf 27669338164) (lf 16255315497) (lf 16255315497)) (node (lf 23374361) (lf 6274932737073172) (lf 23374361) (lf 23374361)) (node (lf 198949) (lf 15968447265852) (lf 198949) (lf 198949))) (node (node (lf 14107824649) (lf 20421044248) (lf 14107824649) (lf 14107824649)) (node (lf 16545311) (lf 15349175054344) (lf 16545311) (lf 16545311)) (node (lf 28625445) (lf 7331015810904100) (lf 28625445) (lf 28625445)) (lf 212315))) (node (node (node (lf 9293627408781828) (lf 26212341784) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 14914706983) (lf 13215365890078) (lf 14914706983) (lf 14914706983)) (node (lf 31327621831) (lf 17622164897848) (lf 31327621831) (lf 31327621831)) (node (lf 32138435758) (lf 8315766725174314) (lf 32138435758) (lf 32138435758))) (node (node (lf 40185479) (lf 23397948456) (lf 40185479) (lf 40185479)) (node (lf 8202250773) (lf 13767268132910) (lf 8202250773) (lf 8202250773)) (node (lf 30119664840) (lf 15961199507464) (lf 30119664840) (lf 30119664840)) (node (lf 67496685) (lf 8386548860481586) (lf 67496685) (lf 67496685))) (node (node (lf 5263726380768838660) (lf 30117249096) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25818393768) (lf 13218598649910) (lf 25818393768) (lf 25818393768)) (node (lf 63059) (lf 14313536387092) (lf 63059) (lf 63059)) (node (lf 208171) (lf 16386939738172) (lf 208171) (lf 208171))) (node (node (lf 31321313957) (lf 12802255254552) (lf 31321313957) (lf 31321313957)) (node (lf 13219823971502) (lf 14523743364132) (lf 13219823971502) (lf 13219823971502)) (node (lf 27577927) (lf 8316590553594916) (lf 27577927) (lf 27577927)) (lf 212331)))) (node (node (node (node (lf 75399) (lf 221561) (lf 75399) (lf 75399)) (node (lf 12805221734026) (lf 6766965536346142) (lf 12805221734026) (lf 12805221734026)) (node (lf 34544644785) (lf 16385209588774) (lf 34544644785) (lf 34544644785)) (node (lf 31333388969) (lf 11704606938150) (lf 31333388969) (lf 31333388969))) (node (node (lf 53302923) (lf 51157044) (lf 53302923) (lf 53302923)) (node (lf 32128196239) (lf 15415736559656) (lf 32128196239) (lf 32128196239)) (node (lf 16108059722890) (lf 16386966215788) (lf 16108059722890) (lf 16108059722890)) (node (lf 12956659814015024) (lf 8319477576945706) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 12664958429320) (lf 45150252) (lf 12664958429320) (lf 12664958429320)) (node (lf 5588619561984085014) (lf 23385380910) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 16796599297172) (lf 11701385712654) (lf 16796599297172) (lf 16796599297172)) (node (lf 17345856065) (lf 9023166097707058) (lf 17345856065) (lf 17345856065))) (node (node (lf 24607805063) (lf 7892177451498520) (lf 24607805063) (lf 24607805063)) (node (lf 17205419664554) (lf 14593515624506) (lf 17205419664554) (lf 17205419664554)) (node (lf 115297) (lf 6485628801799204) (lf 115297) (lf 115297)) (node (lf 215361) (lf 8600956045414468) (lf 215361) (lf 215361)))) (node (node (node (lf 76421) (lf 45111331) (lf 76421) (lf 76421)) (node (lf 23801976485) (lf 6767377853209630) (lf 23801976485) (lf 23801976485)) (node (lf 30791799493) (lf 16795916888106) (lf 30791799493) (lf 30791799493)) (node (lf 62248651) (lf 8316178505166886) (lf 62248651) (lf 62248651))) (node (node (lf 11978432910470) (lf 21246262296) (lf 11978432910470) (lf 11978432910470)) (node (lf 25950510765) (lf 14178781272104) (lf 25950510765) (lf 25950510765)) (node (lf 28105873095) (lf 6203875186985992) (lf 28105873095) (lf 28105873095)) (node (lf 13096848487663668) (lf 6697698719199280) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 49100427) (lf 54041652) (lf 49100427) (lf 49100427)) (node (lf 8668024526163094) (lf 15418152481844) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 108183) (lf 11289874155540) (lf 108183) (lf 108183)) (node (lf 205077) (lf 9020693001832504) (lf 205077) (lf 205077))) (node (node (lf 7661178377) (lf 6415533324393496) (lf 7661178377) (lf 7661178377)) (node (lf 17071675) (lf 7895894745720904) (lf 17071675) (lf 17071675)) (node (lf 120551) (lf 8597103459721252) (lf 120551) (lf 120551)) (lf 210255))) (node (node (node (lf 43851399) (lf 99916) (lf 43851399) (lf 43851399)) (node (lf 6589009423) (lf 12528171117598) (lf 6589009423) (lf 6589009423)) (node (lf 60661447) (lf 16795918460976) (lf 60661447) (lf 60661447)) (node (lf 122479) (lf 8601226896791590) (lf 122479) (lf 122479))) (node (node (lf 40184467) (lf 23395327006) (lf 40184467) (lf 40184467)) (node (lf 16655125669522) (lf 12804939609132) (lf 16655125669522) (lf 16655125669522)) (node (lf 13040393805) (lf 12112897269768) (lf 13040393805) (lf 13040393805)) (node (lf 6777925770117427256) (lf 9021516561817648) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 25461273) (lf 28502960186) (lf 25461273) (lf 25461273)) (node (lf 16255314473) (lf 14596199980084) (lf 16255314473) (lf 16255314473)) (node (lf 31765065) (lf 6486176410133524) (lf 31765065) (lf 31765065)) (node (lf 207141) (lf 17617720998972) (lf 207141) (lf 207141))) (node (node (lf 22726658697) (lf 6556820569615384) (lf 22726658697) (lf 22726658697)) (node (lf 16539167) (lf 15347297571854) (lf 16539167) (lf 16539167)) (node (lf 62247653) (lf 8597653215539236) (lf 62247653) (lf 62247653)) (lf 213345))) (node (node (node (lf 22722974341) (lf 13425303909406) (lf 22722974341) (lf 22722974341)) (node (lf 25682075307) (lf 7472852006637598) (lf 25682075307) (lf 25682075307)) (node (lf 28104297097) (lf 29985120316) (lf 28104297097) (lf 28104297097)) (node (lf 29153841) (lf 8175441552633898) (lf 29153841) (lf 29153841))) (node (node (lf 41758343) (lf 25813876776) (lf 41758343) (lf 41758343)) (node (lf 15718443541) (lf 6556823522405422) (lf 15718443541) (lf 15718443541)) (node (lf 109267) (lf 7331424369671176) (lf 109267) (lf 109267)) (node (lf 67234028) (lf 13492926052402) (lf 67234028) (lf 67234028))) (node (node (lf 30646816933) (lf 58769484) (lf 30646816933) (lf 30646816933)) (node (lf 25818386584) (lf 15417615620150) (lf 25818386584) (lf 25818386584)) (node (lf 114379) (lf 8175850916707348) (lf 114379) (lf 114379)) (node (lf 212277) (lf 17624163474492) (lf 212277) (lf 212277))) (node (node (lf 31319216777) (lf 13764316401688) (lf 31319216777) (lf 31319216777)) (node (lf 13150432353438) (lf 29973575716) (lf 13150432353438) (lf 13150432353438)) (node (lf 62771943) (lf 9020690317477924) (lf 62771943) (lf 62771943)) (lf 211313))))) (node (node (node (node (node (lf 5637) (lf 219505) (lf 5637) (lf 5637)) (node (lf 8175442375036040) (lf 15413589088280) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 17071665) (lf 16246159497252) (lf 17071665) (lf 17071665)) (node (lf 62770855) (lf 9021514951204900) (lf 62770855) (lf 62770855))) (node (node (lf 13766479907972) (lf 15419376713758) (lf 13766479907972) (lf 13766479907972)) (node (lf 32124526247) (lf 14177450105886) (lf 32124526247) (lf 32124526247)) (node (lf 7614145052117128) (lf 34415116348) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29139505) (lf 15965762910250) (lf 29139505) (lf 29139505))) (node (node (lf 6564361) (lf 30108860456) (lf 6564361) (lf 6564361)) (node (lf 5552519983500118036) (lf 6768204634420270) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 15726848581) (lf 8176261622958088) (lf 15726848581) (lf 15726848581)) (node (lf 26268050971710) (lf 16791473518642) (lf 26268050971710) (lf 26268050971710))) (node (node (lf 7394316839) (lf 30120394836) (lf 7394316839) (lf 7394316839)) (node (lf 8202774043) (lf 14592988194870) (lf 8202774043) (lf 8202774043)) (node (lf 108187) (lf 9023162071175188) (lf 108187) (lf 108187)) (node (lf 220471) (lf 8387375104821310) (lf 220471) (lf 220471)))) (node (node (node (lf 13351210519684) (lf 211867) (lf 13351210519684) (lf 13351210519684)) (node (lf 88621) (lf 11840970053662) (lf 88621) (lf 88621)) (node (lf 34410426544) (lf 28364535850) (lf 34410426544) (lf 34410426544)) (node (lf 16042568028328) (lf 12116923801638) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10611334667) (lf 15419384053818) (lf 10611334667) (lf 10611334667)) (node (lf 90673) (lf 7049678807921704) (lf 90673) (lf 90673)) (node (lf 5984586550283113540) (lf 5992631513925640) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 64349875) (lf 9023439901874218) (lf 64349875) (lf 64349875))) (node (node (lf 14868143220872) (lf 26889195566) (lf 14868143220872) (lf 14868143220872)) (node (lf 25684176551) (lf 13768341875764) (lf 25684176551) (lf 25684176551)) (node (lf 60999) (lf 8316175283941390) (lf 60999) (lf 60999)) (node (lf 206083) (lf 13081412925496) (lf 206083) (lf 206083))) (node (node (lf 15828877659782) (lf 7048439709847576) (lf 15828877659782) (lf 15828877659782)) (node (lf 8740173365) (lf 7895892866672698) (lf 8740173365) (lf 8740173365)) (node (lf 30257295568) (lf 8315216164049956) (lf 30257295568) (lf 30257295568)) (node (lf 202053) (lf 8600957656027216) (lf 202053) (lf 202053)))) (node (node (node (lf 51726981) (lf 99892) (lf 51726981) (lf 51726981)) (node (lf 46488229) (lf 12803044304926) (lf 46488229) (lf 46488229)) (node (lf 8036632260609156) (lf 28366108720) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65918635) (lf 16789862905894) (lf 65918635) (lf 65918635))) (node (node (lf 7259959083209862) (lf 24467500056) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25816292520) (lf 12804923353132) (lf 25816292520) (lf 25816292520)) (node (lf 32132931215) (lf 8174200038640648) (lf 32132931215) (lf 32132931215)) (node (lf 126583) (lf 9019867294363696) (lf 126583) (lf 126583))) (node (node (lf 10066995192540174) (lf 25817546806) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 7664855593) (lf 15418957791284) (lf 7664855593) (lf 7664855593)) (node (lf 102039) (lf 9018489146722324) (lf 102039) (lf 102039)) (node (lf 220441) (lf 8319479455993912) (lf 220441) (lf 220441))) (node (node (lf 14105727525) (lf 7471064494922776) (lf 14105727525) (lf 14105727525)) (node (lf 17071663) (lf 14596209420366) (lf 17071663) (lf 17071663)) (node (lf 124611) (lf 7330603494040612) (lf 124611) (lf 124611)) (lf 221525))) (node (node (node (lf 70153) (lf 58769475) (lf 70153) (lf 70153)) (node (lf 8468059687) (lf 7049677465744414) (lf 8468059687) (lf 8468059687)) (node (lf 9816541705) (lf 16797529598002) (lf 9816541705) (lf 9816541705)) (node (lf 29138479) (lf 6697148158074922) (lf 29138479) (lf 29138479))) (node (node (lf 14588969297028) (lf 26885001246) (lf 14588969297028) (lf 14588969297028)) (node (lf 8201201189) (lf 23116945452) (lf 8201201189) (lf 8201201189)) (node (lf 21273161) (lf 8175024672367624) (lf 21273161) (lf 21273161)) (node (lf 63035) (lf 9023578146135088) (lf 63035) (lf 63035))) (node (node (lf 22051) (lf 27699223616) (lf 22051) (lf 22051)) (node (lf 5622748059043647512) (lf 30096277556) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 56994457) (lf 8597238751192084) (lf 56994457) (lf 56994457)) (node (lf 204071) (lf 16383181627452) (lf 204071) (lf 204071))) (node (node (lf 24874667657) (lf 7893826718952472) (lf 24874667657) (lf 24874667657)) (node (lf 25954184879) (lf 16385203297294) (lf 25954184879) (lf 25954184879)) (node (lf 62245573) (lf 16239836559396) (lf 62245573) (lf 62245573)) (lf 200035)))) (node (node (node (node (lf 9739) (lf 203659) (lf 9739) (lf 9739)) (node (lf 5372024291182269986) (lf 7895888303269912) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17070641) (lf 14523475451942) (lf 17070641) (lf 17070641)) (node (lf 31773287) (lf 9023164218658852) (lf 31773287) (lf 31773287))) (node (node (lf 11279883) (lf 26217572396) (lf 11279883) (lf 11279883)) (node (lf 25681548967) (lf 6767379195386920) (lf 25681548967) (lf 25681548967)) (node (lf 8177645701662856) (lf 16383605267518) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 28615217) (lf 7331428933073962) (lf 28615217) (lf 28615217))) (node (node (lf 5047131659050690568) (lf 24472742956) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7664854567) (lf 7894104549651502) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523092) (lf 5992632319232014) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33878625) (lf 8316592432643122) (lf 33878625) (lf 33878625))) (node (node (lf 5299825683971458054) (lf 6132958833949720) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5660817894048293914) (lf 7261199774810170) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 17209720673434) (lf 11429460593700) (lf 17209720673434) (lf 17209720673434)) (node (lf 199997) (lf 8389849006002238) (lf 199997) (lf 199997)))) (node (node (node (lf 9710085) (lf 219519) (lf 9710085) (lf 9710085)) (node (lf 8199099941) (lf 7259821627168798) (lf 8199099941) (lf 8199099941)) (node (lf 101059) (lf 14526160865322) (lf 101059) (lf 101059)) (node (lf 28628555) (lf 12254362756134) (lf 28628555) (lf 28628555))) (node (node (lf 23529856651) (lf 51179596) (lf 23529856651) (lf 23529856651)) (node (lf 12869161) (lf 13216708067368) (lf 12869161) (lf 12869161)) (node (lf 11688645606021700) (lf 11288263542792) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 16271074901) (lf 12255704933424) (lf 16271074901) (lf 16271074901))) (node (node (lf 79507) (lf 30110433326) (lf 79507) (lf 79507)) (node (lf 33200369319) (lf 15417615608884) (lf 33200369319) (lf 33200369319)) (node (lf 111315) (lf 8175850111400974) (lf 111315) (lf 111315)) (node (lf 220075) (lf 16792278825016) (lf 220075) (lf 220075))) (node (node (lf 6587436581) (lf 7892864646271000) (lf 6587436581) (lf 6587436581)) (node (lf 11122667829094444) (lf 14182013508672) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 52837) (lf 6274934884556836) (lf 52837) (lf 52837)) (node (lf 209223) (lf 9023582441102416) (lf 209223) (lf 209223)))) (node (node (node (lf 10231303) (lf 51213370) (lf 10231303) (lf 10231303)) (node (lf 16241464267940) (lf 14177439082526) (lf 16241464267940) (lf 16241464267940)) (node (lf 27038279) (lf 14526162438192) (lf 27038279) (lf 27038279)) (node (lf 28628557) (lf 8316590822030374) (lf 28628557) (lf 28628557))) (node (node (lf 47000211) (lf 39884824) (lf 47000211) (lf 47000211)) (node (lf 5514450355327091730) (lf 23116933164) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8389164252632262) (lf 6485625043702792) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64874167) (lf 16791205083184) (lf 64874167) (lf 64874167))) (node (node (lf 15281266963606) (lf 28501911606) (lf 15281266963606) (lf 15281266963606)) (node (lf 8739122713) (lf 14595394670644) (lf 8739122713) (lf 8739122713)) (node (lf 25473621) (lf 6485626654315540) (lf 25473621) (lf 25473621)) (node (lf 220447) (lf 9023991536740408) (lf 220447) (lf 220447))) (node (node (lf 7663276553) (lf 12802238998552) (lf 7663276553) (lf 7663276553)) (node (lf 16545335) (lf 14522662278152) (lf 16545335) (lf 16545335)) (node (lf 27576901) (lf 9019453366887460) (lf 27576901) (lf 27576901)) (lf 218455))) (node (node (node (lf 9293627404848132) (lf 13421544225816) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 14914706987) (lf 7894102402167838) (lf 14914706987) (lf 14914706987)) (node (lf 5912387943877872708) (lf 14527775154232) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32139496654) (lf 8597104265027626) (lf 32139496654) (lf 32139496654))) (node (node (lf 14433815) (lf 30106239006) (lf 14433815) (lf 14433815)) (node (lf 15717393957) (lf 15416279744556) (lf 15717393957) (lf 15717393957)) (node (lf 30119664840) (lf 8316174478635016) (lf 30119664840) (lf 30119664840)) (node (lf 67499765) (lf 7331017689952306) (lf 67499765) (lf 67499765))) (node (node (lf 5262036981152760836) (lf 52467784) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25952611993) (lf 7894105623393334) (lf 25952611993) (lf 25952611993)) (node (lf 47699) (lf 8316176089247764) (lf 47699) (lf 47699)) (node (lf 197931) (lf 16386402865212) (lf 197931) (lf 197931))) (node (node (lf 23800924809) (lf 7260782894543896) (lf 23800924809) (lf 23800924809)) (node (lf 25684700831) (lf 15347303339044) (lf 25684700831) (lf 25684700831)) (node (lf 60132005) (lf 6909215659555876) (lf 60132005) (lf 60132005)) (lf 201065)))) (node (node (node (node (lf 75397) (lf 215971) (lf 75397) (lf 75397)) (node (lf 25144153739) (lf 11566092144670) (lf 25144153739) (lf 25144153739)) (node (lf 25954185905) (lf 14525354507302) (lf 25954185905) (lf 25954185905)) (node (lf 27562537) (lf 8601364067310628) (lf 27562537) (lf 27562537))) (node (node (lf 104075) (lf 26221245492) (lf 104075) (lf 104075)) (node (lf 25681546895) (lf 13766462826536) (lf 25681546895) (lf 25681546895)) (node (lf 20223499) (lf 16248990390376) (lf 20223499) (lf 20223499)) (node (lf 33858097) (lf 8317828309491754) (lf 33858097) (lf 33858097))) (node (node (lf 24870464137) (lf 45127724) (lf 24870464137) (lf 24870464137)) (node (lf 5588619561984091174) (lf 7472854154121262) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32939281045) (lf 11426507803662) (lf 32939281045) (lf 32939281045)) (node (lf 33866305) (lf 8599304362041394) (lf 33866305) (lf 33866305))) (node (node (lf 24606232199) (lf 7047752515075096) (lf 24606232199) (lf 24606232199)) (node (lf 33738815147) (lf 7472855764734010) (lf 33738815147) (lf 33738815147)) (node (lf 115423) (lf 8385310030842916) (lf 115423) (lf 115423)) (node (lf 205119) (lf 8601367556971582) (lf 205119) (lf 205119)))) (node (node (node (lf 39129733) (lf 41453086) (lf 39129733) (lf 39129733)) (node (lf 14642600485) (lf 11978409008158) (lf 14642600485) (lf 14642600485)) (node (lf 11428729413) (lf 16246161070122) (lf 11428729413) (lf 11428729413)) (node (lf 6525512327493358634) (lf 8597241167111206) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 27824823943) (lf 15421668114516) (lf 27824823943) (lf 27824823943)) (node (lf 17064489) (lf 13766463885352) (lf 17064489) (lf 17064489)) (node (lf 11759150178276366) (lf 8385168833792008) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 16271067701) (lf 8597242509288496) (lf 16271067701) (lf 16271067701))) (node (node (lf 41760395) (lf 50364468) (lf 41760395) (lf 41760395)) (node (lf 6697699689188502) (lf 24984450100) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111255) (lf 6203739358644244) (lf 111255) (lf 111255)) (node (lf 204047) (lf 8316593237949496) (lf 204047) (lf 204047))) (node (node (lf 7663276583) (lf 11840171038744) (lf 7663276583) (lf 7663276583)) (node (lf 8740697655) (lf 26875041864) (lf 8740697655) (lf 8740697655)) (node (lf 120549) (lf 8174890991509540) (lf 120549) (lf 120549)) (lf 211277))) (node (node (node (lf 39654023) (lf 52465731) (lf 39654023) (lf 39654023)) (node (lf 6589011471) (lf 6556821374921758) (lf 6589011471) (lf 6589011471)) (node (lf 54366919) (lf 16246162642992) (lf 54366919) (lf 54366919)) (node (lf 62248621) (lf 9021515219640358) (lf 62248621) (lf 62248621))) (node (node (lf 11422413333) (lf 39907352) (lf 11422413333) (lf 11422413333)) (node (lf 32529542323) (lf 12530061700140) (lf 32529542323) (lf 32529542323)) (node (lf 8389164117101710) (lf 8315212405953544) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17345860153) (lf 8598067143015472) (lf 17345860153) (lf 17345860153))) (node (node (lf 17055257) (lf 26892341306) (lf 17055257) (lf 17055257)) (node (lf 16255315481) (lf 28476217396) (lf 16255315481) (lf 16255315481)) (node (lf 25473609) (lf 6486038971179028) (lf 25473609) (lf 25473609)) (node (lf 199973) (lf 16243326221372) (lf 199973) (lf 199973))) (node (node (lf 5335924988247821320) (lf 14588952209432) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8470158879) (lf 14521858541582) (lf 8470158879) (lf 8470158879)) (node (lf 30722629) (lf 8175440747327524) (lf 30722629) (lf 30722629)) (lf 218459))) (node (node (node (lf 22722974343) (lf 15419375140888) (lf 22722974343) (lf 22722974343)) (node (lf 14910508559) (lf 7261196016713758) (lf 14910508559) (lf 14910508559)) (node (lf 28104298121) (lf 28369779772) (lf 28104298121) (lf 28104298121)) (node (lf 29153897) (lf 9019454172193834) (lf 29153897) (lf 29153897))) (node (node (lf 48050839) (lf 44066856) (lf 48050839) (lf 48050839)) (node (lf 15719494197) (lf 14179586566190) (lf 15719494197) (lf 15719494197)) (node (lf 58827464) (lf 16236078462984) (lf 58827464) (lf 58827464)) (node (lf 67237108) (lf 8597655094587442) (lf 67237108) (lf 67237108))) (node (node (lf 5263726381305709572) (lf 52490312) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25818393752) (lf 7472855227863094) (lf 25818393752) (lf 25818393752)) (node (lf 63051) (lf 15962810120212) (lf 63051) (lf 63051)) (node (lf 201009) (lf 16799258171452) (lf 201009) (lf 201009))) (node (node (lf 31317117577) (lf 13214560583704) (lf 31317117577) (lf 31317117577)) (node (lf 13219823971486) (lf 15348377084964) (lf 13219823971486) (lf 13219823971486)) (node (lf 27577895) (lf 8386959298296868) (lf 27577895) (lf 27577895)) (lf 216427)))) (node (node (node (node (lf 99975) (lf 199555) (lf 99975) (lf 99975)) (node (lf 16105367754923) (lf 7048440515153950) (lf 16105367754923) (lf 16105367754923)) (node (lf 25953923248) (lf 14523476500522) (lf 25953923248) (lf 25953923248)) (node (lf 31332864681) (lf 6696735304340518) (lf 31332864681) (lf 31332864681))) (node (node (lf 88715) (lf 28505319476) (lf 88715) (lf 88715)) (node (lf 6697148857535630) (lf 22580062248) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 10891859525) (lf 5991532002289672) (lf 10891859525) (lf 10891859525)) (node (lf 12956659812966448) (lf 8600952555753514) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 14863981684872) (lf 45639726) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684176563) (lf 7895891256059950) (lf 25684176563) (lf 25684176563)) (node (lf 16796195850388) (lf 8315213211259918) (lf 16796195850388) (lf 16796195850388)) (node (lf 33866305) (lf 8601228507404338) (lf 33866305) (lf 33866305))) (node (node (lf 31052357287) (lf 10878109891608) (lf 31052357287) (lf 31052357287)) (node (lf 17205419664538) (lf 15418152491066) (lf 17205419664538) (lf 17205419664538)) (node (lf 33866333) (lf 11704338502692) (lf 33866333) (lf 33866333)) (node (lf 220481) (lf 9023168513626180) (lf 220481) (lf 220481)))) (node (node (node (lf 84613) (lf 45123116) (lf 84613) (lf 84613)) (node (lf 46488235) (lf 7259959066123294) (lf 46488235) (lf 46488235)) (node (lf 28641168005) (lf 17620550615082) (lf 28641168005) (lf 28641168005)) (node (lf 62248619) (lf 13078997006374) (lf 62248619) (lf 62248619))) (node (node (lf 14177456166022) (lf 22588444696) (lf 14177456166022) (lf 14177456166022)) (node (lf 25950510761) (lf 14178792283176) (lf 25950510761) (lf 25950510761)) (node (lf 32132931275) (lf 6274243931687944) (lf 32132931275) (lf 32132931275)) (node (lf 13096641922902068) (lf 7331017421516848) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 79509) (lf 55617588) (lf 79509) (lf 79509)) (node (lf 8668436978551958) (lf 24995984436) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 114375) (lf 6696320571557908) (lf 114375) (lf 114375)) (node (lf 206101) (lf 8177092699136056) (lf 206101) (lf 206101))) (node (node (lf 14107824679) (lf 6556270813797400) (lf 14107824679) (lf 14107824679)) (node (lf 8740695599) (lf 15420037840968) (lf 8740695599) (lf 8740695599)) (node (lf 124647) (lf 9019315927932964) (lf 124647) (lf 124647)) (lf 216399))) (node (node (node (lf 52240007) (lf 54041667) (lf 52240007) (lf 52240007)) (node (lf 14911036967) (lf 7471615056047134) (lf 14911036967) (lf 14911036967)) (node (lf 54365831) (lf 14524552343602) (lf 54365831) (lf 54365831)) (node (lf 56939) (lf 9023576803957798) (lf 56939) (lf 56939))) (node (node (lf 55913107) (lf 41445406) (lf 55913107) (lf 55913107)) (node (lf 8202250803) (lf 13767000756268) (lf 8202250803) (lf 8202250803)) (node (lf 21274189) (lf 8174887233413128) (lf 21274189) (lf 21274189)) (node (lf 6777679273082794040) (lf 8319478382252080) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 38679904286) (lf 30113579066) (lf 38679904286) (lf 38679904286)) (node (lf 16255314457) (lf 15420836846644) (lf 16255314457) (lf 16255314457)) (node (lf 23368217) (lf 12251946837012) (lf 23368217) (lf 23368217)) (node (lf 208165) (lf 14319978842172) (lf 208165) (lf 208165))) (node (node (lf 31317118629) (lf 6767926803721240) (lf 31317118629) (lf 31317118629)) (node (lf 5730834862954798110) (lf 15348102881294) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 64344805) (lf 9019865683750948) (lf 64344805) (lf 64344805)) (lf 215393))) (node (node (node (lf 27017941637) (lf 13426109218846) (lf 27017941637) (lf 27017941637)) (node (lf 23802500751) (lf 13765133242398) (lf 23802500751) (lf 23802500751)) (node (lf 31325522569) (lf 31730751548) (lf 31325522569) (lf 31325522569)) (node (lf 33873513) (lf 8316179042037802) (lf 33873513) (lf 33873513))) (node (node (lf 48053911) (lf 26887622696) (lf 48053911) (lf 48053911)) (node (lf 8201194005) (lf 7049404735319086) (lf 8201194005) (lf 8201194005)) (node (lf 108227) (lf 8175849306094600) (lf 108227) (lf 108227)) (node (lf 33873471) (lf 14317562918962) (lf 33873471) (lf 33873471))) (node (node (lf 15691170269828) (lf 61516) (lf 15691170269828) (lf 15691170269828)) (node (lf 95803) (lf 24459122742) (lf 95803) (lf 95803)) (node (lf 128735) (lf 8598063384919060) (lf 128735) (lf 128735)) (node (lf 210231) (lf 17624968783932) (lf 210231) (lf 210231))) (node (node (lf 31321313929) (lf 7472851201331224) (lf 31321313929) (lf 31321313929)) (node (lf 98881) (lf 14525353983012) (lf 98881) (lf 98881)) (node (lf 64869095) (lf 8177090014781476) (lf 64869095) (lf 64869095)) (lf 213361))))) (node (node (node (node (node (lf 9733) (lf 200053) (lf 9733) (lf 9733)) (node (lf 8175442375035016) (lf 20432590872) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8740172337) (lf 16247770109988) (lf 8740172337) (lf 8740172337)) (node (lf 64868007) (lf 8319476771639332) (lf 64868007) (lf 64868007))) (node (node (lf 13766483841670) (lf 26213937182) (lf 13766483841670) (lf 13766483841670)) (node (lf 25682075279) (lf 14589766969374) (lf 25682075279) (lf 25682075279)) (node (lf 8177095005538440) (lf 34418262076) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33872489) (lf 16240641865770) (lf 33872489) (lf 33872489))) (node (node (lf 14955029) (lf 44101672) (lf 14955029) (lf 14955029)) (node (lf 5552520258781464596) (lf 7049679613228078) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 15725791765) (lf 8389841758244872) (lf 15725791765) (lf 15725791765)) (node (lf 26267245665342) (lf 17616110385202) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 5298136284355380230) (lf 55636052) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16524801587) (lf 15417621921846) (lf 16524801587) (lf 16524801587)) (node (lf 128715) (lf 5992772710976548) (lf 128715) (lf 128715)) (node (lf 198969) (lf 8177093504442430) (lf 198969) (lf 198969)))) (node (node (node (lf 5509637) (lf 213375) (lf 5509637) (lf 5509637)) (node (lf 6588487205) (lf 6556134180149278) (lf 6588487205) (lf 6588487205)) (node (lf 35395) (lf 29975148586) (lf 35395) (lf 35395)) (node (lf 31333126312) (lf 8174891259944998) (lf 31333126312) (lf 31333126312))) (node (node (lf 10615537167) (lf 26894702664) (lf 10615537167) (lf 10615537167)) (node (lf 8737021485) (lf 7894103744345128) (lf 8737021485) (lf 8737021485)) (node (lf 11687544482993220) (lf 6203737748031496) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 64874163) (lf 9023577340828714) (lf 64874163) (lf 64874163))) (node (node (lf 79387) (lf 45652014) (lf 79387) (lf 79387)) (node (lf 25684176535) (lf 24447577140) (lf 25684176535) (lf 25684176535)) (node (lf 36375) (lf 13075775780878) (lf 36375) (lf 36375)) (node (lf 207763) (lf 15967641958456) (lf 207763) (lf 207763))) (node (node (lf 15829951401606) (lf 11565293129752) (lf 15829951401606) (lf 15829951401606)) (node (lf 8740173357) (lf 14593525065786) (lf 8740173357) (lf 8740173357)) (node (lf 34418834648) (lf 8385584908751908) (lf 34418834648) (lf 34418834648)) (node (lf 206149) (lf 9023170124238928) (lf 206149) (lf 206149)))) (node (node (node (lf 69127) (lf 47744566) (lf 69127) (lf 69127)) (node (lf 31856089765) (lf 13215362738206) (lf 31856089765) (lf 31856089765)) (node (lf 15696546595972) (lf 29976721456) (lf 15696546595972) (lf 15696546595972)) (node (lf 61707947) (lf 17614499772454) (lf 61707947) (lf 61707947))) (node (node (lf 13380115) (lf 25004373016) (lf 13380115) (lf 13380115)) (node (lf 25816291496) (lf 13766999697452) (lf 25816291496) (lf 25816291496)) (node (lf 32132404935) (lf 8314937528044552) (lf 32132404935) (lf 32132404935)) (node (lf 62071) (lf 13080339183664) (lf 62071) (lf 62071))) (node (node (lf 25677346447) (lf 26891292726) (lf 25677346447) (lf 25677346447)) (node (lf 7664855577) (lf 25801293876) (lf 7664855577) (lf 7664855577)) (node (lf 126615) (lf 6696458010512404) (lf 126615) (lf 126615)) (node (lf 210207) (lf 8600954434801720) (lf 210207) (lf 210207))) (node (node (lf 7661177353) (lf 7893276963134488) (lf 7661177353) (lf 7661177353)) (node (lf 17071647) (lf 15420843147342) (lf 17071647) (lf 17071647)) (node (lf 16661580728514) (lf 8175028430464036) (lf 16661580728514) (lf 16661580728514)) (lf 210263))) (node (node (node (lf 9804452357) (lf 58820192) (lf 9804452357) (lf 9804452357)) (node (lf 6319525391) (lf 12803049026590) (lf 6319525391) (lf 6319525391)) (node (lf 14112034313) (lf 28368205880) (lf 14112034313) (lf 14112034313)) (node (lf 29138479) (lf 8174891796815914) (lf 29138479) (lf 29138479))) (node (node (lf 77335) (lf 41457694) (lf 77335) (lf 77335)) (node (lf 8201201173) (lf 7895478670761004) (lf 8201201173) (lf 8201201173)) (node (lf 25469517) (lf 8597237140579336) (lf 25469517) (lf 25469517)) (node (lf 128755) (lf 12668290232370) (lf 128755) (lf 128755))) (node (node (lf 26147) (lf 28504533056) (lf 26147) (lf 26147)) (node (lf 5624718865320142888) (lf 6768205708162102) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 59093705) (lf 9019451219403796) (lf 59093705) (lf 59093705)) (node (lf 207143) (lf 16795500060732) (lf 207143) (lf 207143))) (node (node (lf 31321313959) (lf 12527377345560) (lf 31321313959) (lf 31321313959)) (node (lf 25954184863) (lf 14522665423892) (lf 25954184863) (lf 25954184863)) (node (lf 62245541) (lf 16377276037156) (lf 62245541) (lf 62245541)) (lf 207203)))) (node (node (node (node (lf 4650039322884967428) (lf 211321) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5372023466279846922) (lf 14588961663000) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 33849917) (lf 15348109172774) (lf 33849917) (lf 33849917)) (node (lf 31773285) (lf 8390120394250276) (lf 31773285) (lf 31773285))) (node (node (lf 73355) (lf 13770112929836) (lf 73355) (lf 73355)) (node (lf 23533014671) (lf 7471066642406440) (lf 23533014671) (lf 23533014671)) (node (lf 104011) (lf 16385215880254) (lf 104011) (lf 104011)) (node (lf 33870417) (lf 8175853869497386) (lf 33870417) (lf 33870417))) (node (node (lf 20574972553) (lf 25009615916) (lf 20574972553) (lf 20574972553)) (node (lf 8470687271) (lf 12805208044590) (lf 8470687271) (lf 8470687271)) (node (lf 6128982939130169364) (lf 6274107298039822) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33878593) (lf 8386961177345074) (lf 33878593) (lf 33878593))) (node (node (lf 5299825684776764422) (lf 10878092065816) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5660817893911712794) (lf 7472306008916026) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 25475669) (lf 6696460157996068) (lf 25475669) (lf 25475669)) (node (lf 203069) (lf 8600955240108094) (lf 203069) (lf 203069)))) (node (node (node (lf 18098693) (lf 221567) (lf 18098693) (lf 18098693)) (node (lf 14641550885) (lf 7470927861274654) (lf 14641550885) (lf 14641550885)) (node (lf 102083) (lf 14527771484202) (lf 102083) (lf 102083)) (node (lf 28628523) (lf 6697285060158502) (lf 28628523) (lf 28628523))) (node (node (lf 27824823947) (lf 15420862808142) (lf 27824823947) (lf 27824823947)) (node (lf 17064495) (lf 7261197358891048) (lf 17064495) (lf 17064495)) (node (lf 106063) (lf 6696318960945160) (lf 106063) (lf 106063)) (node (lf 16271074869) (lf 6697286402335792) (lf 16271074869) (lf 16271074869))) (node (node (lf 79499) (lf 45674542) (lf 79499) (lf 79499)) (node (lf 25683650215) (lf 24459111476) (lf 25683650215) (lf 25683650215)) (node (lf 114393) (lf 9021511998414862) (lf 114393) (lf 114393)) (node (lf 222127) (lf 17616915691576) (lf 222127) (lf 222127))) (node (node (lf 7661178405) (lf 11840164747288) (lf 7661178405) (lf 7661178405)) (node (lf 21723960603692) (lf 15418964099136) (lf 21723960603692) (lf 21723960603692)) (node (lf 54887) (lf 6486041118662692) (lf 54887) (lf 54887)) (node (lf 213321) (lf 9023994757965904) (lf 213321) (lf 213321)))) (node (node (node (lf 18619911) (lf 50364451) (lf 18619911) (lf 18619911)) (node (lf 89647) (lf 14589757515806) (lf 89647) (lf 89647)) (node (lf 19172871) (lf 15350796159024) (lf 19172871) (lf 19172871)) (node (lf 28625485) (lf 8386959566732326) (lf 28625485) (lf 28625485))) (node (node (lf 47001235) (lf 27688737816) (lf 47001235) (lf 47001235)) (node (lf 32664022707) (lf 6556823253969964) (lf 32664022707) (lf 32664022707)) (node (lf 7825252091006094) (lf 11700580406280) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64868023) (lf 17615841949744) (lf 64868023) (lf 64868023))) (node (node (lf 15281266963598) (lf 30112530486) (lf 15281266963598) (lf 15281266963598)) (node (lf 16257413687) (lf 15420031537204) (lf 16257413687) (lf 16257413687)) (node (lf 23374409) (lf 11702191019028) (lf 23374409) (lf 23374409)) (node (lf 205089) (lf 13494536666172) (lf 205089) (lf 205089))) (node (node (lf 14107828777) (lf 13214557431832) (lf 14107828777) (lf 14107828777)) (node (lf 8471207455) (lf 14523467587592) (lf 8471207455) (lf 8471207455)) (node (lf 27576869) (lf 12666411184164) (lf 27576869) (lf 27576869)) (lf 221527))) (node (node (node (lf 4758337233296296964) (lf 26212329496) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14910510607) (lf 12803060560926) (lf 14910510607) (lf 14910510607)) (node (lf 5912387943877872648) (lf 15972897443896) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32139496622) (lf 9019316733239338) (lf 32139496622) (lf 32139496622))) (node (node (lf 40185491) (lf 41480222) (lf 40185491) (lf 40185491)) (node (lf 15717393941) (lf 12530312833070) (lf 15717393941) (lf 15717393941)) (node (lf 54893768) (lf 9019861925654536) (lf 54893768) (lf 54893768)) (node (lf 67499757) (lf 8175442626375730) (lf 67499757) (lf 67499757))) (node (node (lf 5263726381306497570) (lf 27701320776) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 24878338713) (lf 12806281786422) (lf 24878338713) (lf 24878338713)) (node (lf 47691) (lf 8597651068055572) (lf 47691) (lf 47691)) (node (lf 199979) (lf 16798721298492) (lf 199979) (lf 199979))) (node (node (lf 31319216805) (lf 7471889128649752) (lf 31319216805) (lf 31319216805)) (node (lf 25684696735) (lf 14523474927652) (lf 25684696735) (lf 25684696735)) (node (lf 8601235784829092) (lf 7331428127767588) (lf 8601235784829092) (lf 8601235784829092)) (lf 207209)))) (node (node (node (node (lf 99973) (lf 217465) (lf 99973) (lf 99973)) (node (lf 31590275755) (lf 6415121812836382) (lf 31590275755) (lf 31590275755)) (node (lf 34544647865) (lf 15349988228134) (lf 34544647865) (lf 34544647865)) (node (lf 16267907625) (lf 9023988852385828) (lf 16267907625) (lf 16267907625))) (node (node (lf 44899979) (lf 26222821428) (lf 44899979) (lf 44899979)) (node (lf 32128196263) (lf 22568527912) (lf 32128196263) (lf 32128196263)) (node (lf 61710027) (lf 16386429344872) (lf 61710027) (lf 61710027)) (node (lf 12956659814027344) (lf 8599303288299562) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 29173822101) (lf 27693980716) (lf 29173822101) (lf 29173822101)) (node (lf 5588619561984091158) (lf 7895066622332974) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16796599297220) (lf 8314938333350926) (lf 16796599297220) (lf 16796599297220)) (node (lf 33878625) (lf 9021516830253106) (lf 33878625) (lf 33878625))) (node (node (lf 31052354215) (lf 10878098357272) (lf 31052354215) (lf 31052354215)) (node (lf 33737762475) (lf 7895068232945722) (lf 33737762475) (lf 33737762475)) (node (lf 114383) (lf 6204153822991396) (lf 114383) (lf 114383)) (node (lf 209815) (lf 9023580025183294) (lf 209815) (lf 209815)))) (node (node (node (lf 43324037) (lf 51199006) (lf 43324037) (lf 43324037)) (node (lf 14645748269) (lf 6415534129699870) (lf 14645748269) (lf 14645748269)) (node (lf 5840188786643076100) (lf 16383600024618) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62773995) (lf 12666679619622) (lf 62773995) (lf 62773995))) (node (node (lf 27829018247) (lf 28505337940) (lf 27829018247) (lf 27829018247)) (node (lf 10700453750265896) (lf 7472853348814888) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 11759150178274318) (lf 8596275067897864) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 16271059509) (lf 9019454977500208) (lf 16271059509) (lf 16271059509))) (node (node (lf 49102491) (lf 52465716) (lf 49102491) (lf 49102491)) (node (lf 8668436978558118) (lf 14181197182004) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 108231) (lf 6274108103346196) (lf 108231) (lf 108231)) (node (lf 206095) (lf 8598068216757304) (lf 206095) (lf 206095))) (node (node (lf 6587436553) (lf 11840182573080) (lf 6587436553) (lf 6587436553)) (node (lf 8740697647) (lf 7895482428857416) (lf 8740697647) (lf 8740697647)) (node (lf 124645) (lf 8315628480913444) (lf 124645) (lf 124645)) (lf 212301))) (node (node (node (lf 43848327) (lf 52528712) (lf 43848327) (lf 43848327)) (node (lf 14911036971) (lf 6767927609027614) (lf 14911036971) (lf 14911036971)) (node (lf 60658375) (lf 16247773255728) (lf 60658375) (lf 60658375)) (node (lf 62245549) (lf 8319477040074790) (lf 62245549) (lf 62245549))) (node (node (lf 9716666117399556) (lf 22590017566) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 32528492178) (lf 7049679344792620) (lf 32528492178) (lf 32528492178)) (node (lf 107089) (lf 9018899852973064) (lf 107089) (lf 107089)) (node (lf 6777925770117435480) (lf 8177091625394224) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 25443865) (lf 48797754) (lf 25443865) (lf 25443865)) (node (lf 8739121689) (lf 30089975860) (lf 8739121689) (lf 8739121689)) (node (lf 31769177) (lf 12114507882516) (lf 31769177) (lf 31769177)) (node (lf 202021) (lf 16380765699132) (lf 202021) (lf 202021))) (node (node (lf 23800925861) (lf 15413589075992) (lf 23800925861) (lf 23800925861)) (node (lf 16543279) (lf 15346760698894) (lf 16543279) (lf 16543279)) (node (lf 30722597) (lf 8316178236731428) (lf 30722597) (lf 30722597)) (lf 207763))) (node (node (node (lf 27017941639) (lf 26212364312) (lf 27017941639) (lf 27017941639)) (node (lf 14914706959) (lf 7472302250819614) (lf 14914706959) (lf 14914706959)) (node (lf 31325523593) (lf 29980392508) (lf 31325523593) (lf 31325523593)) (node (lf 33873517) (lf 12667216490538) (lf 33873517) (lf 33873517))) (node (node (lf 41758355) (lf 24471694376) (lf 41758355) (lf 41758355)) (node (lf 7664323093) (lf 15416541866030) (lf 7664323093) (lf 7664323093)) (node (lf 43603) (lf 16785836374024) (lf 43603) (lf 43603)) (node (lf 67237100) (lf 9019867562799154) (lf 67237100) (lf 67237100))) (node (node (lf 30781297317) (lf 54041676) (lf 30781297317) (lf 30781297317)) (node (lf 24878076056) (lf 7895067696074806) (lf 24878076056) (lf 24878076056)) (node (lf 63003) (lf 16787446986772) (lf 63003) (lf 63003)) (node (lf 197939) (lf 17623895038012) (lf 197939) (lf 197939))) (node (node (lf 24876765833) (lf 7894513913724952) (lf 24876765833) (lf 24876765833)) (node (lf 13219823967390) (lf 15349182394404) (lf 13219823967390) (lf 13219823967390)) (node (lf 29150759) (lf 8598065532402724) (lf 29150759) (lf 29150759)) (lf 203117)))) (node (node (node (node (lf 75403) (lf 201607) (lf 75403) (lf 75403)) (node (lf 16103756617354) (lf 11566098436126) (lf 16103756617354) (lf 16103756617354)) (node (lf 17618139967664) (lf 15348110221354) (lf 17618139967664) (lf 17618139967664)) (node (lf 31333140680) (lf 8315216432485414) (lf 31333140680) (lf 31333140680))) (node (node (lf 88709) (lf 30115938356) (lf 88709) (lf 88709)) (node (lf 8386960926004390) (lf 6556822717099048) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14649955909) (lf 10188751906824) (lf 14649955909) (lf 14649955909)) (node (lf 30729779) (lf 9023165023965226) (lf 30729779) (lf 30729779))) (node (node (lf 14868143221908) (lf 24473267246) (lf 14868143221908) (lf 14868143221908)) (node (lf 24878343847) (lf 15416548180014) (lf 24878343847) (lf 24878343847)) (node (lf 45639) (lf 12113702576142) (lf 45639) (lf 45639)) (node (lf 67486401) (lf 8601365946358834) (lf 67486401) (lf 67486401))) (node (node (lf 31052353159) (lf 6133646028722200) (lf 31052353159) (lf 31052353159)) (node (lf 17205419660442) (lf 24995993658) (lf 17205419660442) (lf 17205419660442)) (node (lf 33866329) (lf 6696735035905060) (lf 33866329) (lf 33866329)) (node (lf 222127) (lf 9023993147353156) (lf 222127) (lf 222127)))) (node (node (node (lf 100997) (lf 51206188) (lf 100997) (lf 100997)) (node (lf 31856089771) (lf 7893277768440862) (lf 31856089771) (lf 31856089771)) (node (lf 15696547384002) (lf 14523746509872) (lf 15696547384002) (lf 15696547384002)) (node (lf 65920747) (lf 15965226039334) (lf 65920747) (lf 65920747))) (node (node (lf 14179603649670) (lf 23125317656) (lf 14179603649670) (lf 14179603649670)) (node (lf 25950509737) (lf 7895890450753576) (lf 25950509737) (lf 25950509737)) (node (lf 28105873039) (lf 6485350165793800) (lf 28105873039) (lf 28105873039)) (node (lf 64349909) (lf 8175442357940272) (lf 64349909) (lf 64349909))) (node (node (lf 78996) (lf 58769460) (lf 78996) (lf 78996)) (node (lf 8668436843023510) (lf 13769684058164) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126687) (lf 7329639273875476) (lf 126687) (lf 126687)) (node (lf 211225) (lf 8317830188539960) (lf 211225) (lf 211225))) (node (node (lf 14103629321) (lf 6767377047903256) (lf 14103629321) (lf 14103629321)) (node (lf 8740695583) (lf 15420836846668) (lf 8740695583) (lf 8740695583)) (node (lf 118467) (lf 6486178557617188) (lf 118467) (lf 118467)) (lf 211285))) (node (node (node (lf 43855495) (lf 54101582) (lf 43855495) (lf 43855495)) (node (lf 8468585999) (lf 7893827524258846) (lf 8468585999) (lf 8468585999)) (node (lf 60657287) (lf 15349186064434) (lf 60657287) (lf 60657287)) (node (lf 56935) (lf 6274935689863210) (lf 56935) (lf 56935))) (node (node (lf 40184453) (lf 24469072926) (lf 40184453) (lf 40184453)) (node (lf 7664330277) (lf 7895066353897516) (lf 7664330277) (lf 7664330277)) (node (lf 21274185) (lf 8315624722817032) (lf 21274185) (lf 21274185)) (node (lf 6777925770114281528) (lf 8600953361059888) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 38679904280) (lf 48820282) (lf 38679904280) (lf 38679904280)) (node (lf 16257413673) (lf 27680349236) (lf 16257413673) (lf 16257413673)) (node (lf 31765017) (lf 6697282644239380) (lf 31765017) (lf 31765017)) (node (lf 197927) (lf 17618526308412) (lf 197927) (lf 197927))) (node (node (lf 24876765863) (lf 7049401782529048) (lf 24876765863) (lf 24876765863)) (node (lf 25954186935) (lf 14525348215822) (lf 25954186935) (lf 25954186935)) (node (lf 61196997) (lf 13078728570916) (lf 61196997) (lf 61196997)) (lf 217441))) (node (node (node (lf 27022144137) (lf 13770109259806) (lf 27022144137) (lf 27022144137)) (node (lf 32124526251) (lf 14589757528094) (lf 32124526251) (lf 32124526251)) (node (lf 31329723081) (lf 31733897276) (lf 31329723081) (lf 31329723081)) (node (lf 29151825) (lf 9019866489057322) (lf 29151825) (lf 29151825))) (node (node (lf 48049799) (lf 44079144) (lf 48049799) (lf 48049799)) (node (lf 15719492133) (lf 7471617203530798) (lf 15719492133) (lf 15719492133)) (node (lf 124627) (lf 8316586795498504) (lf 124627) (lf 124627)) (node (lf 26268052024430) (lf 15966836652082) (lf 26268052024430) (lf 26268052024430))) (node (node (lf 30645766788) (lf 28508203086) (lf 30645766788) (lf 30645766788)) (node (lf 8471737907) (lf 7473267544726582) (lf 8471737907) (lf 8471737907)) (node (lf 114331) (lf 8176263233570836) (lf 114331) (lf 114331)) (node (lf 213303) (lf 7331843934292030) (lf 213303) (lf 213303))) (node (node (lf 6486041818646664) (lf 7895063669542936) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8740698681) (lf 14527769911332) (lf 8740698681) (lf 8740698681)) (node (lf 61198023) (lf 8317827504185380) (lf 61198023) (lf 61198023)) (lf 215409))))) (node (node (node (node (node (lf 5639) (lf 205173) (lf 5639) (lf 5639)) (node (lf 7931189803) (lf 7473263518194712) (lf 7931189803) (lf 7931189803)) (node (lf 17070649) (lf 16797525927972) (lf 17070649) (lf 17070649)) (node (lf 60657319) (lf 8389845516341284) (lf 60657319) (lf 60657319))) (node (node (lf 13766483841668) (lf 13424769657896) (lf 13766483841668) (lf 13766483841668)) (node (lf 32128197295) (lf 6415535471877160) (lf 32128197295) (lf 32128197295)) (node (lf 8177644761352328) (lf 15971288404030) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28627537) (lf 16790399776810) (lf 28627537) (lf 28627537))) (node (node (lf 7656974857) (lf 23398997036) (lf 7656974857) (lf 7656974857)) (node (lf 93751) (lf 12805196510254) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 9023160460562440) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 131713) (lf 7331430006815794) (lf 131713) (lf 131713))) (node (node (lf 5299825684777029154) (lf 58781792) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471209515) (lf 7050093540704314) (lf 8471209515) (lf 8471209515)) (node (lf 104091) (lf 6203878945082404) (lf 104091) (lf 104091)) (node (lf 205113) (lf 8317830993846334) (lf 205113) (lf 205113)))) (node (node (node (lf 9703941) (lf 215423) (lf 9703941) (lf 9703941)) (node (lf 8200149547) (lf 7048715393062942) (lf 8200149547) (lf 8200149547)) (node (lf 36419) (lf 14525355555882) (lf 36419) (lf 36419)) (node (lf 31332602024) (lf 8315628749348902) (lf 31332602024) (lf 31332602024))) (node (node (lf 9502945590383622) (lf 15420057501768) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 12869165) (lf 12804402738216) (lf 12869165) (lf 12869165)) (node (lf 11688643994620996) (lf 6274106492733448) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 65922739) (lf 9023989657692202) (lf 65922739) (lf 65922739))) (node (node (lf 15482395) (lf 27694505006) (lf 15482395) (lf 15482395)) (node (lf 33201943223) (lf 14180660309044) (lf 33201943223) (lf 33201943223)) (node (lf 60951) (lf 16236883769358) (lf 60951) (lf 60951)) (node (lf 209815) (lf 16242520913976) (lf 209815) (lf 209815))) (node (node (lf 15829952974470) (lf 7259545943953432) (lf 15829952974470) (lf 15829952974470)) (node (lf 8202775085) (lf 15418158792762) (lf 8202775085) (lf 8202775085)) (node (lf 34418834640) (lf 8596691142857764) (lf 34418834640) (lf 34418834640)) (node (lf 209221) (lf 8601232533936208) (lf 209221) (lf 209221)))) (node (node (node (lf 3936775) (lf 51211318) (lf 3936775) (lf 3936775)) (node (lf 62218925) (lf 13765120649246) (lf 62218925) (lf 62218925)) (node (lf 101959) (lf 14525357128752) (lf 101959) (lf 101959)) (node (lf 8812479994762410) (lf 6909215927991334) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4938833749578622995) (lf 25809682456) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 91699) (lf 23105398828) (lf 91699) (lf 91699)) (node (lf 27836386959) (lf 8385306272746504) (lf 27836386959) (lf 27836386959)) (node (lf 31780407) (lf 15966568216624) (lf 31780407) (lf 31780407))) (node (node (lf 25677344399) (lf 47749174) (lf 25677344399) (lf 25677344399)) (node (lf 16255315509) (lf 26863505460) (lf 16255315509) (lf 16255315509)) (node (lf 8670640303869078) (lf 6204151675507732) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 217375) (lf 9023166903013432) (lf 217375) (lf 217375))) (node (node (lf 14107824677) (lf 11977621527576) (lf 14107824677) (lf 14107824677)) (node (lf 8471211567) (lf 15421648453716) (lf 8471211567) (lf 8471211567)) (node (lf 117349) (lf 8386134664569892) (lf 117349) (lf 117349)) (lf 214359))) (node (node (node (lf 9808654857) (lf 61507) (lf 9808654857) (lf 9808654857)) (node (lf 14910510631) (lf 7260783699850270) (lf 14910510631) (lf 14910510631)) (node (lf 10890807817) (lf 14525359225912) (lf 10890807817) (lf 10890807817)) (node (lf 32139746991) (lf 8315629286219818) (lf 32139746991) (lf 32139746991))) (node (node (lf 8139287) (lf 27690310686) (lf 8139287) (lf 8139287)) (node (lf 15719492147) (lf 7895890987624492) (lf 15719492147) (lf 15719492147)) (node (lf 25469513) (lf 12662653087752) (lf 25469513) (lf 25469513)) (node (lf 128747) (lf 6697698987634738) (lf 128747) (lf 128747))) (node (node (lf 84517) (lf 30115151936) (lf 84517) (lf 84517)) (node (lf 5624718865319612440) (lf 7260786921075766) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 59093657) (lf 12664263700500) (lf 59093657) (lf 59093657)) (node (lf 208167) (lf 17620136927292) (lf 208167) (lf 208167))) (node (node (lf 31317118601) (lf 7049676660438040) (lf 31317118601) (lf 31317118601)) (node (lf 25954180767) (lf 15346766466084) (lf 25954180767) (lf 25954180767)) (node (lf 64342725) (lf 16789594470436) (lf 64342725) (lf 64342725)) (lf 209251)))) (node (node (node (node (lf 69253) (lf 213369) (lf 69253) (lf 69253)) (node (lf 5372024290913567754) (lf 15413595389976) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17068593) (lf 15349182918694) (lf 17068593) (lf 17068593)) (node (lf 31773257) (lf 8601226628356132) (lf 31773257) (lf 31773257))) (node (node (lf 79499) (lf 14182429793324) (lf 79499) (lf 79499)) (node (lf 25681548943) (lf 12529507526696) (lf 25681548943) (lf 25681548943)) (node (lf 20748875) (lf 17618526316100) (lf 20748875) (lf 20748875)) (node (lf 33870385) (lf 8316591358901290) (lf 33870385) (lf 33870385))) (node (node (lf 24870465173) (lf 25814925356) (lf 24870465173) (lf 24870465173)) (node (lf 8470160935) (lf 7894516866514990) (lf 8470160935) (lf 8470160935)) (node (lf 29181184661) (lf 11289068849166) (lf 29181184661) (lf 29181184661)) (node (lf 66145) (lf 8598067411450930) (lf 66145) (lf 66145))) (node (node (lf 24607806119) (lf 6414433812757528) (lf 24607806119) (lf 24607806119)) (node (lf 25684698795) (lf 7894518477127738) (lf 25684698795) (lf 25684698795)) (node (lf 25475661) (lf 8174203796737060) (lf 25475661) (lf 25475661)) (node (lf 205117) (lf 9023167708319806) (lf 205117) (lf 205117)))) (node (node (node (lf 18106885) (lf 39880216) (lf 18106885) (lf 18106885)) (node (lf 14645746219) (lf 7893140329486366) (lf 14645746219) (lf 14645746219)) (node (lf 104131) (lf 15352405205034) (lf 104131) (lf 104131)) (node (lf 29152811) (lf 7330603762476070) (lf 29152811) (lf 29152811))) (node (node (lf 27829018251) (lf 27680349219) (lf 27829018251) (lf 27829018251)) (node (lf 12868137) (lf 7472303592996904) (lf 12868137) (lf 12868137)) (node (lf 14919441935) (lf 8174062599686152) (lf 14919441935) (lf 14919441935)) (node (lf 15733664309) (lf 6908392636441648) (lf 15733664309) (lf 15733664309))) (node (node (lf 95899) (lf 47737908) (lf 95899) (lf 95899)) (node (lf 25683650199) (lf 13219120837684) (lf 25683650199) (lf 25683650199)) (node (lf 111303) (lf 8600948797657102) (lf 111303) (lf 111303)) (node (lf 198921) (lf 7331430812122168) (lf 198921) (lf 198921))) (node (node (lf 5513169417) (lf 6556133374842904) (lf 5513169417) (lf 5513169417)) (node (lf 21723960600620) (lf 14183076239432) (lf 21723960600620) (lf 21723960600620)) (node (lf 6381115388755739682) (lf 12116655366180) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 214345) (lf 9023585662327912) (lf 214345) (lf 214345)))) (node (node (node (lf 18632199) (lf 50366016) (lf 18632199) (lf 18632199)) (node (lf 6589011495) (lf 15414394382366) (lf 6589011495) (lf 6589011495)) (node (lf 20745735) (lf 15971284734000) (lf 20745735) (lf 20745735)) (node (lf 28613165) (lf 8598065800838182) (lf 28613165) (lf 28613165))) (node (node (lf 47003283) (lf 28494047256) (lf 47003283) (lf 47003283)) (node (lf 32662972051) (lf 7049404466883628) (lf 32662972051) (lf 32662972051)) (node (lf 8389164252632206) (lf 6696731277808648) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 33215335606) (lf 8175854674803760) (lf 33215335606) (lf 33215335606))) (node (node (lf 15281266961550) (lf 47771702) (lf 15281266961550) (lf 15281266961550)) (node (lf 7664849433) (lf 26875039796) (lf 7664849433) (lf 7664849433)) (node (lf 31765077) (lf 7330051590738964) (lf 31765077) (lf 31765077)) (node (lf 206113) (lf 14319173532732) (lf 206113) (lf 206113))) (node (node (lf 14105727497) (lf 13764315342872) (lf 14105727497) (lf 14105727497)) (node (lf 16545327) (lf 15348101308424) (lf 16545327) (lf 16545327)) (node (lf 28625477) (lf 6697697108586532) (lf 28625477) (lf 28625477)) (lf 210267))) (node (node (node (lf 9293627408781830) (lf 13426107645976) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 8468057615) (lf 7050089782607902) (lf 8468057615) (lf 8468057615)) (node (lf 5912387943877871624) (lf 17620554285112) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32139484334) (lf 7330604299346986) (lf 32139484334) (lf 32139484334))) (node (node (lf 41759383) (lf 23129511976) (lf 41759383) (lf 41759383)) (node (lf 8202250789) (lf 12805191788590) (lf 8202250789) (lf 8202250789)) (node (lf 58827470) (lf 13074970474504) (lf 58827470) (lf 58827470)) (node (lf 65923821) (lf 8316180115779634) (lf 65923821) (lf 65923821))) (node (node (lf 5263725831013024772) (lf 28506630216) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25952604825) (lf 7894517940256822) (lf 25952604825) (lf 25952604825)) (node (lf 63069) (lf 13076581087252) (lf 63069) (lf 63069)) (node (lf 203051) (lf 17623358165052) (lf 203051) (lf 203051))) (node (node (lf 24874666633) (lf 7894101596861464) (lf 24874666633) (lf 24874666633)) (node (lf 25683648159) (lf 15348108648484) (lf 25683648159) (lf 25683648159)) (node (lf 118375) (lf 8175853064191012) (lf 118375) (lf 118375)) (lf 209257)))) (node (node (node (node (lf 71303) (lf 219513) (lf 71303) (lf 71303)) (node (lf 25144678027) (lf 6555859302240286) (lf 25144678027) (lf 25144678027)) (node (lf 34544647857) (lf 15352404156454) (lf 34544647857) (lf 34544647857)) (node (lf 6489412817325690920) (lf 6204154091426854) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 53288587) (lf 26894700596) (lf 53288587) (lf 53288587)) (node (lf 32123997839) (lf 14591099693096) (lf 32123997839) (lf 32123997839)) (node (lf 54367883) (lf 16798721298515) (lf 54367883) (lf 54367883)) (node (lf 12956659814027312) (lf 9021515756511274) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 29173822089) (lf 30109909036) (lf 29173822089) (lf 29173822089)) (node (lf 5588619149531696150) (lf 13767280726062) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 14872050501780) (lf 6204150870201358) (lf 14872050501780) (lf 14872050501780)) (node (lf 33878593) (lf 8600953629495346) (lf 33878593) (lf 33878593))) (node (node (lf 31048683143) (lf 7469964983286808) (lf 31048683143) (lf 31048683143)) (node (lf 13081846043802) (lf 13768891338810) (lf 13081846043802) (lf 13081846043802)) (node (lf 114335) (lf 6274522567693348) (lf 114335) (lf 114335)) (node (lf 211265) (lf 9021519246172228) (lf 211265) (lf 211265)))) (node (node (node (lf 51712645) (lf 51204136) (lf 51712645) (lf 51712645)) (node (lf 14645746213) (lf 6556271619103774) (lf 14645746213) (lf 14645746213)) (node (lf 5840189336398889988) (lf 16385210637354) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65919723) (lf 8175441015762982) (lf 65919723) (lf 65919723))) (node (node (lf 27829026447) (lf 30115950688) (lf 27829026447) (lf 27829026447)) (node (lf 23802501801) (lf 7895065817026600) (lf 23802501801) (lf 23802501801)) (node (lf 11759150042745870) (lf 9018487536109576) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 15729994293) (lf 12668021796912) (lf 15729994293) (lf 15729994293))) (node (node (lf 49100435) (lf 38964) (lf 49100435) (lf 49100435)) (node (lf 8668436978558102) (lf 14593515615284) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126675) (lf 6485214337452052) (lf 126675) (lf 126675)) (node (lf 212243) (lf 8176268065409080) (lf 212243) (lf 212243))) (node (node (lf 14105727527) (lf 11977603701784) (lf 14105727527) (lf 14105727527)) (node (lf 8740697631) (lf 14183087250504) (lf 8740697631) (lf 8740697631)) (node (lf 117443) (lf 8385997225615396) (lf 117443) (lf 117443)) (lf 216397))) (node (node (node (lf 52236935) (lf 38979) (lf 52236935) (lf 52236935)) (node (lf 8468586023) (lf 7049402587835422) (lf 8468586023) (lf 8468586023)) (node (lf 52792967) (lf 16385212210224) (lf 52792967) (lf 52792967)) (node (lf 31871060140) (lf 8389845784776742) (lf 31871060140) (lf 31871060140))) (node (node (lf 9716666118187524) (lf 23126890526) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 32529540754) (lf 7894104281216044) (lf 32529540754) (lf 32529540754)) (node (lf 10892384841) (lf 6486037360566280) (lf 10892384841) (lf 10892384841)) (node (lf 6777925770117435448) (lf 8599304093605936) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 25461279) (lf 27697650746) (lf 25461279) (lf 25461279)) (node (lf 16257413685) (lf 31496244) (lf 16257413685) (lf 16257413685)) (node (lf 25473561) (lf 6697145205284884) (lf 25473561) (lf 25473561)) (node (lf 204069) (lf 16793084132412) (lf 204069) (lf 204069))) (node (node (lf 24874667685) (lf 20432578584) (lf 24874667685) (lf 24874667685)) (node (lf 16543263) (lf 14522663851022) (lf 16543263) (lf 16543263)) (node (lf 26511909) (lf 8386546981433380) (lf 26511909) (lf 26511909)) (lf 211297))) (node (node (node (lf 27022135943) (lf 26213902366) (lf 27022135943) (lf 27022135943)) (node (lf 23802500775) (lf 7261745772531742) (lf 23802500775) (lf 23802500775)) (node (lf 31327621829) (lf 28374507580) (lf 31327621829) (lf 31327621829)) (node (lf 29153873) (lf 6697697913892906) (lf 29153873) (lf 29153873))) (node (node (lf 48049811) (lf 25008567336) (lf 48049811) (lf 48049811)) (node (lf 15718443557) (lf 23385368622) (lf 15718443557) (lf 15718443557)) (node (lf 42563) (lf 17610473240584) (lf 42563) (lf 42563)) (node (lf 65661164) (lf 13080607619122) (lf 65661164) (lf 65661164))) (node (node (lf 23129574020) (lf 55617612) (lf 23129574020) (lf 23129574020)) (node (lf 13219017609368) (lf 13768354467894) (lf 13219017609368) (lf 13219017609368)) (node (lf 12182188888462362) (lf 17612083853332) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 202035) (lf 16799526607932) (lf 202035) (lf 202035))) (node (node (lf 31321318057) (lf 13214572118040) (lf 31321318057) (lf 31321318057)) (node (lf 13219822918814) (lf 28362962980) (lf 13219822918814) (lf 13219822918814)) (node (lf 27037223) (lf 7331840444631076) (lf 27037223) (lf 27037223)) (lf 205711)))) (node (node (node (node (lf 99979) (lf 213919) (lf 99979) (lf 99979)) (node (lf 16105367230090) (lf 7259546749259806) (lf 16105367230090) (lf 16105367230090)) (node (lf 34410429624) (lf 14523744937002) (lf 34410429624) (lf 34410429624)) (node (lf 31333140648) (lf 6274935152992294) (lf 31333140648) (lf 31333140648))) (node (node (lf 45159556) (lf 51179572) (lf 45159556) (lf 45159556)) (node (lf 8385998717799566) (lf 7893828866436136) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 12503521861) (lf 8313700577454088) (lf 12503521861) (lf 12503521861)) (node (lf 64875251) (lf 8390121199556650) (lf 64875251) (lf 64875251))) (node (node (lf 7612489329617032) (lf 25010140206) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 24878343831) (lf 12806265531444) (lf 24878343831) (lf 24878343831)) (node (lf 61017) (lf 8315625528123406) (lf 61017) (lf 61017)) (node (lf 67485888) (lf 9023578414570546) (lf 67485888) (lf 67485888))) (node (node (lf 12530342776454) (lf 11565286838296) (lf 12530342776454) (lf 12530342776454)) (node (lf 17205014647962) (lf 7473268081597498) (lf 17205014647962) (lf 17205014647962)) (node (lf 33866321) (lf 7330053738222628) (lf 33866321) (lf 33866321)) (node (lf 198981) (lf 8319482677219408) (lf 198981) (lf 198981)))) (node (node (node (lf 43330181) (lf 45647406) (lf 43330181) (lf 43330181)) (node (lf 45438629) (lf 11978426833950) (lf 45438629) (lf 45438629)) (node (lf 14595424355460) (lf 14524551819312) (lf 14595424355460) (lf 14595424355460)) (node (lf 62772939) (lf 16240104994854) (lf 62772939) (lf 62772939))) (node (node (lf 14179607584394) (lf 23393754136) (lf 14179607584394) (lf 14179607584394)) (node (lf 23802239144) (lf 15415742873640) (lf 23802239144) (lf 23802239144)) (node (lf 32132931271) (lf 11425702497288) (lf 32132931271) (lf 32132931271)) (node (lf 64342741) (lf 8316179847344176) (lf 64342741) (lf 64342741))) (node (node (lf 81439) (lf 61492) (lf 81439) (lf 81439)) (node (lf 94777) (lf 25789759540) (lf 94777) (lf 94777)) (node (lf 114327) (lf 8174064210298900) (lf 114327) (lf 114327)) (node (lf 214297) (lf 8599305167347768) (lf 214297) (lf 214297))) (node (node (lf 7663276581) (lf 7048852026711064) (lf 7663276581) (lf 7663276581)) (node (lf 17071671) (lf 30096277580) (lf 17071671) (lf 17071671)) (node (lf 124651) (lf 12254094320676) (lf 124651) (lf 124651)) (lf 212309))) (node (node (node (lf 52252295) (lf 55674452) (lf 52252295) (lf 52252295)) (node (lf 14914708015) (lf 12528182651934) (lf 14914708015) (lf 14914708015)) (node (lf 102985) (lf 29977245746) (lf 102985) (lf 102985)) (node (lf 56911) (lf 6486041923969066) (lf 56911) (lf 56911))) (node (node (lf 55915157) (lf 25005945886) (lf 55915157) (lf 55915157)) (node (lf 7664330261) (lf 13767012290604) (lf 7664330261) (lf 7664330261)) (node (lf 25469519) (lf 12250336224264) (lf 25469519) (lf 25469519)) (node (lf 6777925769845846072) (lf 8390122004863024) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 18979) (lf 26893914176) (lf 18979) (lf 18979)) (node (lf 16257413657) (lf 15421642156084) (lf 16257413657) (lf 16257413657)) (node (lf 59093717) (lf 6908388878345236) (lf 59093717) (lf 59093717)) (node (lf 200999) (lf 15970863194172) (lf 200999) (lf 200999))) (node (node (lf 23800925833) (lf 12527365811224) (lf 23800925833) (lf 23800925833)) (node (lf 25954186927) (lf 15349981936654) (lf 25954186927) (lf 25954186927)) (node (lf 61196965) (lf 14315683870756) (lf 61196965) (lf 61196965)) (lf 218465))) (node (node (node (lf 11565309168772) (lf 26213914654) (lf 11565309168772) (lf 11565309168772)) (node (lf 25682075303) (lf 15414394394654) (lf 25682075303) (lf 25682075303)) (node (lf 31327621769) (lf 32807643196) (lf 31327621769) (lf 31327621769)) (node (lf 29151793) (lf 13079533877290) (lf 29151793) (lf 29151793))) (node (node (lf 6414433838244998) (lf 27692932136) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15719492117) (lf 7893829671742510) (lf 15719492117) (lf 15719492117)) (node (lf 108179) (lf 8386955540200456) (lf 108179) (lf 108179)) (node (lf 26268052024382) (lf 16241715607602) (lf 26268052024382) (lf 26268052024382))) (node (node (lf 30646815364) (lf 30118821966) (lf 30646815364) (lf 30646815364)) (node (lf 8471737899) (lf 14180671331382) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 9021512803721236) (lf 108235) (lf 108235)) (node (lf 214327) (lf 8176268870715454) (lf 214327) (lf 214327))) (node (node (lf 8175442375036068) (lf 13764327936024) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 17071677) (lf 15352403632164) (lf 17071677) (lf 17071677)) (node (lf 61197991) (lf 8388196248887332) (lf 61197991) (lf 61197991)) (lf 216433))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2199f35006c01a3ea8e4588ac23208d81e61b862272a18235884cdba32fa21240a62232c98ace2d2598f68299660d8998d3dcd0463dc621b362a219887e21634d621b3308d36381a2178568ff1884cd363ffd0023ff620f3088db9882c87228a5f8f2cb9f8d338dc4a0e88ce10c1c30618c620787d8db1880cd52379466b2468b15199c6662a2866987fc1be0798ac608e61472cba14587ec98605f61f77ec901d87cc6ae87bcd6a36c61e7093a1e5805c9f280561eb2b48239879c62a1c58efa3c4d03e3c461e3018813d3bdd0463bd61df2199df1876c592773616b0948b2e0778ace7dd9fa22d2882a85a8279875c11a01161d331a8cad82acdb282a8ef5873cdc6872cdb2871cdfe870e15a4064f8b4118f8a2944f3b2f08cad3cdcf3a3cd61bf068827986ed0523ddd0023dd61b7046813d86cccbe2585f8b363868e7e261af38e8b4986acab2869cc1e36e61a31ee8835867c252859619b2a989ce2d04c432ff8c41865df7201161930558045863cb2e1f09f8d3a5cf3a3a5618b2c48de5861c5fa6e5618318a8eff4098efd39fd02639f617f3748de57fddff64104a3327c8a313efc9f228a410f3f08fbd042c10a007810d85ecbb231061773449e4985cccc2380616f1a2862985ac24204680a285361672cb87ca07d82953c1cf3a3c1616331d8439857cfae856d046410615706f8279854cd921eb8dfd853c1ba06c8045852c8a62444f7f2378f5b3df903e3d661471f581f67e34e933f08e91850cfbe3f0902d7fdd0463cb50372c99ff50b7c05e0b74ebb2b08a2d303ceba40d8e5d302cc0e3028a8d82ccc0e82c419f2df819e16b613f02a83453a0cfc23a0613b3a18ea184dcbfe84ccbb230f612f045814d84acbb232b60fb11ea0f9849cbb630f400b0af859600282e5848c352162611f31d8122120843d817cc068174b572ff8b55846c4f2845cc7610d600f048a00d3c6c12210e4eab3c68ea9844cb6a30f604f31da04d3c2cc8210d4b5702c834d0c3c2be3c28f0e40d8fee3ae8eae0c3830a2d580020b8610f0488431842c66236761071408bfe0f0a0893c7cfee3c7610306585a183fc1161328419838c12a83860fb31d8cad83dc47683cc25e374873983bc12204f60eb35185a9839cd4e16a4f4b3ea8f49838c4f610e60df81e8ea1836cb6a2df8cad835c12a11060d3209850a16160cf11d843d832c8ae01160c72128a0a21b60c30af844a04584123b790163aa82e582fcbb20f2a08d82ec03216a419b18f819a16a60b72b08a8d82cc0be0d25fc70209fc5169cd467d9427335185a509bc27209b804582bc60e16a60ab4119019390cede3909ff1829cdd21cf60a32df8cd980ccbbe80c4f1b4058f19827c07e2f4847e0bf609b3218b153fad0163fa4eeb111a0313a1d0363ba4e5b3968e85404cd7606a8e4a40460972ef82f9824cbca0be608f2ff8c3d222c856222500f3fb900d822c0b20d160872f482f1820c12210f607f065a01181ed0363ae6077111a04581cc0862f582f93b0cbd201d82f9390ce423b04fcf8198c5a3b88e4f2d78e4e3f34e9b3fb8e9981bc07e81acbd20bf60673168415818cc6e31c8b15817cc6a336605b3538ded815c85e2c560532f48d460bf802616a4edb3af903a3b6604b0eaa049813c4ee10d604b121a04701d82ed810c18a165603f097873580ecbd280c60372f4848680cc0760bf602f0f6a02180ac8560218bd6220602721580862f588857f0cc7610f4e770219fc1392ce4a39d60232ef82f13b5d0363b5601f2f282fd806ca6619d60172b08a31804cd4616b600f13c8431802c0862f582f5801c7222c560034058ea97ffc19616b5ffb16885a60098b6a0bf5ff72af8b457fcc2c602584ca0c44e8b4118e89060cbf27e5417f05f802e0605fe77fc89c67f95ff37f989b64b65fef095825e16b5feb2718c1e7cf5fe74ba89ba4b55ae76b99a7e17f9bc16b9c5fa1809ae57f8c0922f983117f7d1a64608d6a467543710183fa2ef8c393d8ca5a295825a04c8b15395d0224098f31313cc4e50d8c2253d4e5340a902e3948e563d88e822368a4a08554434008f61313cc263079441312cc4e2d88c497f6cb2627c8abe2a35fd70db83566575fa30948291626cb2a7e8589762698962a35fd332184397f3dfce3488d167a15fcf75e8d0e75f5fcb31e8cd5245c266011490b2458a5e2425fc72158a262f388897f0cbd60bf4c7b31f8c7a2c55fbf095825a0115fbb2b482417edcfb27ecd03e3df5faf24b89a57eacdd27e9c4221ce5fa322989a17e7cdd237b4ce365c99ae0dd99b5337cc8211047333388b72337424710c843a0978c863228b1508cc24629982311cbc7322c4872d7e6c1ea09882a17e5cbb630e5f933298caa2e25f8f09a82957e2c59218a5f872ae86a636c5f8333e8cee7b45f7f4b4930e7dec2ae4765f7709482955b8df7a7dd96e21a296897ded3ee4f286824eb5f771aa86965965f7304781262c55f6f2d99f6b01f82fd7d9c19616a5f630af82dd) (ReplayFast.packedGroup 6 0x362a40d78fd2964948cc21649e3d904cd8a36c901a856a40e88d93c1903cb1a8ba640b3628db24068ef6856a4068ba8ade37f64075059702900c1d27e263ff8ffa4060aa919e9009195901d1d2472a4032728f298ffd29a4bc9306363a3d98fecb262d38b1624ca3f725e9fa21fc63ef8fb92b98fccb2225163ef3798d521d88d8a4aca3eb2a7a3e78ba8db22b7a1c58f5c6de0978072071803a065a3d620a87be60363e32a7a3df35aa3db2c8a2e98f5c6de01c81c6065825e8f4cdd21cd63cf3078f598f2ca9e2c88d6a363a2e98f1c86628463c315e85767f463bf4f082aa52d614336c98ff8508b41631d1a647682aa4c358bf3529f65603cdd2603441304584a6104580f1cfa16237a57e75f998fe5fc85d662f57e760398c617e97e5603c5ce171980d858c48285863bb1719e418edc7be7e963b30a581ea8ebc07207163ab3c190598e9c7967e263a32c482798e7df868e6e1c288d63935d2a392506639788d8d921e5a1818e4d70688d87960748592364a183860904d899e26688d638f14784958e2c0fa1b681e67ee487721d81c23ae50174058fad8e1cbfe0d34d2f3688d2d8e0ccc2381637f2ec8df18dec8c63e26377371879e37f637316f87158dbc0aa898636b0318909230c8c236d636729789958d8cd5285f61731e7a1718d7cd8a36c635b30c8c362e263572f08d813d3cc6a2e2483b15d88393adcf4e3ad63532f188818d3cd8e1a38db5099c26605682918d2ccc634c6347018a1b58d0ca0e8cde2862554f5f283a1f636a48db3e78f5e3d58dba23681ca19fa3358cfcd923d5904d3a5ce9640c633b1a38db18cdc0c6090633322989958cbc1e6090632b03981e208d632730886b236f63232b989518c7c07a21f631b055816201163177ef82798c4cbd6222630f0779fa18c2ca8a090630707782418c0c6e209062ff078a2718bec8a627762f702a83fd8bccf764148e058bbcb763604f7f2198b223df8a118bae20628562e7074868a08562e301e88818b7c1d23648f524158df98b6c96286e8df98b5c1667e862d34129fb228562cf2b28b458b2c1f67e862c7031890d8b0c25e374a2b98afc0a20404e8f3dd8e8d8aecdea3798b162f08c7232b62033048c3630c8daa88fa2018adc862304890d8accae637e62af10b87398aadf7204f62a7854a1c27e162a301981018a7ce5a416629b018813e00b81018a5cdc63628e1637f499331e899224c4a2b1a98a298a4c8a6266628f01b887d8a2ca8626641ef07e81ed251c86628489468a1cf6e3e04f2b2c68d6a3ca62830c084013d6cb222198f5a2844aef2bb9055886c1ea01161a73d5904e38260ff2f38881830e1f62835fb709782793cacb427ed8a151c2c70a3ca4b5f38aa1a5006c01a2d760673718dfd810c8a22d7600f2ee88817f8cdaa29188d57f5c91e25850473dc896140fc082220503b33087aa38150272ee8879240c8a6240502332c89a1402c06601b8a2d400c0ae2a341ef07b804521cc9f221c4fcf0b18fcd3fbce128864feb129a0c1394cab63944fe717f8fe90b7cbae0b74fe311da00d3f7c2c283f4fcb0da9fd53f1c2ca8104fc30de9fe13eac2c6819430b0b08309165c2ca16543130b083110c6c2c20c6441b0b18419104c2c6104441f0b1841d105c2c6105486b212886921bc84a21b4a1b27a8a190b6c2be0b642e70af82e5285c9ea2854a0f27a8a0d0b8c2be0b842d70af82d52bbcfc22bb4f533f08f513e6d03a3e64fa740e90093d0d03a3d04f1740e8f153a9d03a3a94c674008c653dbd0023db4ed34008ed13d5d0263d54f9f40990213e5d03e3e74f9340f8f91063d03e0634f6b40f8f693bcd03e3bc4f2b4118f9539bcf2a39b4fa33ca8fdd3d3cf2a3d348a33ea88a13a7cfaa3a74e6b3ea8e69398cfaa3984f273fb8f253c3cfee3c34e733fb8e71319cfe63194f9f3f88c652d7cfca2d74f9b3f18b5d2bbcfa62bb4f973e78aed3e4cfa22bb4a533e48a513e3cf9a2944f573e38a513d4cf9629448a33d488a139bcf56228418f39b818d89fcbe60c5c2c20c5419b351819989ec25289dc1de0a55f873639f853aec9f23ae61af2c9a1ad7e8cb2e7e85faf2ca9fad21ec85621e488721588852d3cb262d34b472c98b4528dc9f228d4a2f27c8a2d24cc85e24c487f215887d220c856220499b2ca89992d4cb262d4499f2ca899d265cb2a26549a32ca89a1269cb2a269429f2cb829d0a4cb2e0a442972cb82957e6cb2e7e66273011a14e07682352d2cb262b28b4989bc25207d87de0a8cb2e0a85f772cb9f7589ac26a1f6829b2cb8299899e1c236c626301880fd897cb7630f625b0748631882c9f235fa209895ca8a08e62532ca88a62a34feb17c86026e64f473fa8f453d6cf5a235624f2a18911892ce5620862472738d35890dff6208623f3738dca2e2623b2c48ded3d7d0263d750438718db9405d0464108dfd3bbd0163bb623737187963648dfd88cc6a228acd8e36e4a1327a8a1121cca2a21c8cad88bcb262d24e47)) (q (ReplayFast.packedGroup 6 0x8948a921b780720718032149810206489fe0ad882a095964a229803a04f8d022f08d8234fa2522b28b2a3778b16246a3d63248d521f386d2068898a63194fe50092b64c194fa3469eed340c82620a8dea125a38e2c28522269498b27f8dde2f08d8234fa2522b29631149c6de20a80720718256592819227f8b2a0ad87ce20986d28f581a226285261008c1270a8d023798b16360897a2638d3e2d396662a34d031b7882a01c81c659288260ad898a149840270a851e14c80421b4a3d684087f60d48dca3738d828d68886340a3da3aa926a49b886649d4eab7ce9eba3aa9bf1340db56384930a4ae92f64a792e621985927888d02757564b2cf8dea37c8dca2cecbd2360498b1b782b61f3882620a86d28f581a219f8b3a2d3898a100852a2678b0a3798d5259298c6384a3ee53e8aaa2a7930553ec82a3798d521d8867e53fa409262c8262ce86de20a8b4e01c81c609589fe0108b2a0ad87ce1b4a3d60688c120f29c2a53e8de637a8b16360a11e2228b7614f8c3a2628906599ca9258cd8c619f882a3798d525929632500564b753927958cc82a3798d521d8867e53f97764c1a34e2c895d787d8a1553fc82a3798d5219f8e2a8ff54031d8867e57594fe38a978e363a40e50054ff5dd973653f963250155d775396a953ecb0a88f8cd22674b3b1b78072071825627f80422ca82b6209882a2ce8cd225d852a2c5840270aa23d2cec9aa1b78072071819227f8b2a0ad87ce20a86d28f581a257589a62468b0a3798dea3548c922f08d8234f8a8e2a48b3a53e9e427bb9492592966658c93a1790d66e4e9965258c94995cccdc68a954fb5b09eee5ab4b3b20a8de635489aa19f94fa2cc8b3953ec82a37a8c923798d5226a876219f9e4253e92f67bb930953ecc9287194023848d8e8fa54035cc940253e96333719631871cd8e26a8e1236ca37e4078ade3da8951790c9aa1d8867e5dd89d25e38e127905eef2c889528a18a15790d6ee5c1a3f25bd578f1d8867e4a5929e362a3e55dfcade8ba57775c296d6384a409575c9aa1b78072071825627f80422ca82b61f3882620a87621b4a3d684081a2297888e22c88a625ca22e2c58dc2372a23e70a84021459e423779f922f195d65dd9b563878e125c257779059775575d5d65dd8e1e9078a963648b1a40557775a696be5b193aa5aa8ab68f355d76d58e1e384974e5e395d65dd977e164874e8775e43209882a1d8867e37c84963549d6a7909eee8718aaa38aa37f363a1c9871caaa38a8f2a8ef5eef7bba18752f82aa4f25eef125a1867bb974a2c68a963648e1e4055eef164874e7bb618751882aa4da5eef7829d563479df9790de425d3970a7bb95d5790ce127905eef1d385926df9d561199dfd790cd8a79096d65ba95a2307874e7b75e438719e3b36c9f862a7941575add4e52796c659596324ea5d4f3879c5e2aaa421717d3ae0aa94a170acbb68df5633384a2a52ced8c62aa8b3a0aa8d8a4678d27385a40d2cece2a2aa8f2a4744b370aa91810adc072209882a1b786d28f5a102071803200e804209581922cd8dca37384421fc827e0a48b3a3778b3e58c817a7178d268f682b53a6c44604f42c70b1844a0b742b7209882a1fd82b67539ef675a9e410adc35270a9e3a7669d126f4844a2ea82da3ab8e9a0ad5e3b3aa9b5275ac7024984eab2ea8eaa739c4561189cd970add6a7829ce66e5844e2ea8eab0b68eaa1d74d273499b576d59c2a8619e0970ac5ce1759bd16d5dc2a8ee9ef5349db5678e8d2676585c66dc4d273498d027bb85c670989867005eef7b289867bb5e3b7598d1e3409e2e2fc9e396d5e3f617385fa6d58d1e3409b8a2fc9b8d8fde3f67558d1e77e8bf23409e018fdce124a785924ae5c5f1b786d22cda3d63709c5e78f8e2a1d8867e2aa8d8a37f904e3e78efe36c8d6a7f792964ac81d28e95e3f2aa87623848d8a78f636b8da821578fd27649b8b1a758c9ca4055c5f1b48b3637087624c28b1a2a58e1e4bd929e2728d92405d0162d056332e28caa04f4b3f2f2a4252cecdf23608bd2125813d2cdc6de071825606489fe00e80321b4a3d68e4882620a876284081a219f8de637a8d523248bc28478d822dd8b7e0d3a3fa2c5891a24ca3f678fa3da90aa4322cf8b3a2cd930a2858f823db89525ce96f658c85927379d621279c5d90cd74e507970a5e3977e2a881d21648b222858f7a3bda42f364862990ac6de07186d2068a3d6064a1023849e3d909c4920bf63db384927d78fc9fe20a8dea095a39200e8de62f08d822df8b1624c8d3e8fe8d521d8867e78fa3da59d966e362a3e98f6cdea8e48b163798bc23608d3e354a3d9908e416363a40e907d3a60aa9499905d3920aa94818f6e3921fc82922638a8e2a4a3da905a41e5b0641790592758f6d6be5aa96c6362a3d978fc9fe095a39200e9e3e8fb63932cb87f178fe3fa3798d521d88b1624c87f20a489922638a8e2a49e3e8e4930e907cb1a2858f7a856a41b88d929d78fe40a78fa417) (ReplayFast.packedGroup 6 0x458ce3a2d350331b786d200682b640c927d457c25609e50337ed8e3a86b827a2d38b4a2a48b1209589aa37a8de61688c922f08d5221e90324ff8e5a5025033069915e5ce90325cb515f06985926af92f621992e50adc6d24a782b61b492953e1c25209e42b71b4925e35a8a9e00686de1b48e3a09e8b4e2d28b1226a8dea32482b63e150332c888668cd8ea93e1d3ba4ef8e5b2c888668d042b709e8b123798dea2d281a62f0887a0ad928e4a288663079af9382c71a4a9491b11284661189d09226c4561169d9107fc19207f42b770aa2ee30e401b1b7801a24682b638e884215e80722264db736d87b21e794a536dd46a1e895f135bc7aa1e587ae51b4d1b3078fed251c9465b6879e58049471ea961a1e4947d246c2528ec42b701c86de0ad857a226c13e149c02200e81c50adc01a1b7a3d61b4867e2108e0e0ad8526717a18622688c34f882aa536489b1e594fd149d6c65c2974e16493368e542b71b7801a2108e0e8f581a21b4867e0ad889a23188c2246927a35a96361e3a2368ea89450adc6d28f581a21b7867e2aa8d5e3468d6e0ada4122aa8d8a0aa85250adcd8a0ad4d6f2aa8d8e9038d09357cb3646d4d1b2aa867e35a8d8a3429d661494d0b34296664f64d0b88d87964139d5e3bf932e2a8c1d68e948c306888c624681a22268d8a5008dc6230904e4158f9e3bf8e9236e8c121e5894652794fa075824e03186320a183020508536100812211f9f6e10f494735aa405246d70235a9655231c89a362940236c901a8568dc6230cdfe88d87a2149489b36294025b593de5d196725358d6a5dfa2a5225caaa500471b27a88c23de8f867ec8f8a396901e08588ca36d452752094ba5e294b50add63e5b5978a5b4418f0208889006c2b61f3882620a87621b786d28f581a219f8526246a1ae2d38a922b288c600640cb36493c9006c01a2918d9226a96fe5bb96da5c18dc632f80ca38096f62c8891e3d68d0a25140cb26a90523dd896224796f5006caa200696fe5bb96da52f97062248dc632f81ce27aa1a5006d336063801a5b097860329749063d69e5cb976e032c5923719415006c9ea00696765ae8dc632f8892869401b27a8d1a5419742458915e0938592371862a3be8f023bf96463c4818e3a08e923d4904e35b8d5e1c6a2e60a188962268e0a31781160328019346c9aa2248f8e2948f063dd862a1648cbe7f597392a8d41a4eb93ca4f894124ff89ea4cd859222493c218a48c736288c62a88d1a40c939e4f38d6a4f5ce1289953c33c18f8d40cce123078dba406a15a88d8e0632f93d52a8d3a64f0932e4fd81d62a848c736288c640c96fa5b98cbe3848c1e38194ef8708db940cc1d240c96965c98e12753503340c966e3848c1e8e68db940cc1d22a8ce123078dba4068ef68569f8a3818cbe5cf48c736294ee34648c327a8a1a231821639e8e5a3e2903223048c723188d22a8564727a8efa3c09fb23a08a1a08588c63d454ef0748b4e26a81a2384964653b8cbe381904e3e78e7e3bf8a2a085863230480c60c0840201f964953bd6925c894ee35a9731591ce1227a8c1e36e8e52406901e8568f8a7ec8dfe2318ade2844d1b3848d1a406a15a37f8e063718cbe5b34d1b36c8dba35a8c1e5914aa33e2901a36d491b14982b61f3882a1d886de8f581a21b4867e2468d1a2a88d8a5e397768ef5d670aa93c15ddd78e38a9776757932e88d81d64138efe7e25d5f0749d4f7e29bf33bf904e88d57775e397764f6578f2aa978b35a8d255ddce2a2aa97764138dfe3708de60aa8d5234994d15ddcaaa3e78db235a96670aa94d12a8e18653f97425d293e232f89be3878aa22c68d9258cce068578b4153fd3361648d9237194fe18a533707581d24cd54ff3bf904e3878dfd346c67e346970a5d3941e5e285923718d92074941732f862a8ea8e09346c1a219f8d8a3468d5250094162b78e1236ca2ea40697463bda405505d4023848d8a87254032a78aba5054eab2c88a15347c8fa2388a8d346e10201c964a3464bfb2fe8bf62a34d1b3849b55246c5260ad87ce209882a1d886de8f581a21b4867e3aa8d523798dc201c964a0718042346891a5ad96c652796be59593aa32f8e1236281d685489ea2a7a2de41388923e78efe5a6a2028a08631246c6de0ad882a1b481a28f587ce19f8eaa3548de63708919346c6de1b481a21d887ce19f80c653e891b78f9c5d149c2b61f3882620a87621b786d28f5a102068867e01c81c600c964a14980c60fd8d1a2468de63708d1e50094fa717867e1b486de068a3d61d887ce840882a0fd882634794020319e3e53ed6c652796be59593aa3848d8a0758a9e37fa29e08554036d58e1e6318d6a4c14d1f3aa9b56387929a34785924ad4d1f78b8d1e759491b1b7807207180321498d1a0ad87ce8f581a21b4867e354891a3aadd6a7538dc659c4d1b86b8aca0404d032718f7d262cc9e7fa491b1b7807207180321498102229882a592819227f803a0ad813e3408bc23608d3e))) (q (q (ReplayFast.packedGroup 6 0x753caa62739015718c1221105c5f01b8bba70ac8f62205c1779e9d763449e7555bcc22307956d6dcdb72507868a5c25b731a386b64f1566736296656d3c5723365b2f13e84396bec1be28b5abf6af9ba66c783726575abf6af835a0e299856afd9d20d79c6d6a8cffe3ee5a9322f8c39686db820a09a196a3cbc62f38df165ccc1e54953af4eb83860db839e65053af4eb83920d899714ebd3ae65259c76719d066f0844a76359c7671844e1189b41671db661159cc965dd9c60e4836265d59c7718835e671591f6e086fe6cb58ff0d882d9105c4c610556fb2aa96f95e3dd3a1159c155e2d16e307914d5e1dcc66d88456762577f5df97866f8846a6ee578711884667a9577f6d89da211b9d89456d15a27389ca452515b45389ba45657775dd870e1be9d055dddea21c09d195d0d2b646282aa46f56ff00686e95bbc0821ba54671e4878e51956e76d39c1e1149b7152fc4fa3c254a363f8db903cc0f203980454ebc37a6c353a30f582ed3a0d4a23a094bd4dcd6c65d385925c2536f4dc86a61a3936d4dcd3721ad95d94c6d31a4e59b9217c9a694e5c5ee17a9ac54c6dde66ac86026de50db2f282f12abcabe88b48cb2fd8d9d032cd8a03246072729195020caae20a8e0e5b9927a1b788ca4eb8aaa5bb931a1b49392436801a020939688d90560438605020cf0209a8dd21cd873a863829a83a812a29981f228c8fbe02080452abc6de23293ae5b9927a1b4939219f8e2a2aa96fe181c6062c793a1181c6062d048cb23296e6287ce1e49e48cb1b4925e5bb91b649f801a2328a1e2158d8e2ab8fae3eda15a3e79f863548a3206d81c209489f25d04aaf5b9927a2ab972649b4a1f0948a1e09e576f362a065232d6ee00689f21b488ca28b8fbe07081b6354925e49f91b64219f863638252406a15a5d0d76e07c9742011576f863a23649857432cb811a7dc829a370876237f573f2c78b415cccdd62c557272c789ca2d048cb49f86d200696ee299925e2b096e649e8aae19f91b649a9f76094a18e20a827a49881a288d904e36381d23e78e7e28a821623488ca6478f555c8c16605680455c1c07e0218a2d5bfcd8e3eb8fb68568f9e88d8db28d893955bece2a272a14118bc2c20b2862d5bbd6e649e86de2cd56e700696cf2afa1ad5a5cf027dd825207081f2875829959bcf024e99f76094829a07081f2864566736ca1c237e564b24b8045591cc7224c56032b08911541c07201e8a2d53fc0723e154fb66482066a349173c0829e0a681f224553a77dd8f020948a6607c829a28b811a01e80452cfc0762cf4d0b0468179181c9ca4e842b71f08841006c6de0ad860634293ae22586d24e493aa0069fb64e58f864c687924eb8d8e4eb8e2a4e98b1a4e8949b27294133719015342c6060ad8d0a49e53238e88de54c7c7c209a87353beca662a1890d342c60600682aa3e191b5181d31e1818d0a19f8efa1b782b622594994c7c6063428b1a3be8d6a1b782b6225801a1b4867e50493223838d8a36c902e0438b4254194fe53e8f861e8931d541c9ca4f4532350493221818d0a3be8d6a1b782b6225801a1b4867e3e1884215d8e2a46294fe36d94f94c8d412209882a1d886063428efa35a86de0ad889600686d219f949a36294fa38a8db253f901a3a28ef68568e0637f8cb22ba8dc23e18dea1fc932284781d60a18632050830214f54ff3628d6a89954fb36293b2385a1cd536cb7e360549b35a81a6349cd8a3494d0b3be860600686de1b49fb63e1a3be3858d0951fc1d6505e2368eaa3a54cdc0765924f0309881ea0a54efb1b7801a3e182b66314e8316494d9181c2b600686de1818f8663148c704e8045181c2b64c1801a7ed8d6a50581a651f86d20ad86de225949a006827a2c4825616888c637aa11e4a681a616486066a448c719f8e0e231460719f8d8e0698d6a07485921c69ab60d486fe7e293363be8f023bd9aa23bc9fb23a0901a1818eaa286a2e68d38b9a01382c652dceb621a549b0ad92b551fc01a3e154171b782b635a94124f786d24f18d8e006867e3e193322a88ef64068e1278e54130069fb5500c1ea86353e33988fd94f5c98627753c324789654efc1f2886539f271891e224a1b14cdc3d22099a766b785c66ae50332a78ab24fd4a5336393d5235c8d65108a51382c16e0a642b700690324cd8a9e0ad926e38e827a2d38b4a2c489aa37a8de63248d5239692690adc6de00682b640c9336363867e35a939e06981d23828a9e38e8b4a1c692d5382c2b61b7801a40c93364e781d20698e0a35a8a9e3aa8f7a3bda3a54e7ce0a3e18e3a09e8b4a2c48dea32491922d389aa35a8a9e396932a07587927e28ef64068c1e8d34e0b2a79fb619f8e3a09e8b4e2d28b1226a8dea3798c92354926238293ce39693d1382cd8e06981d22a78e094cdc6de0068f864cd932e7ed82b640c81d2534949a8e98efe4138e1288d533749d801a7ed92b20ad87920759032363867e164862a3bf904e3718e12854503340c9309) (ReplayFast.packedGroup 6 0x1f69f8d1c4cd8a27a8a9e2c88f5236e8db22138be20278b923718c220c48ebe3e68c9632d89223e587123e448df27188dd536cb6653663ff3628dc632fa2d9237cb222198aba86a8c1e407902a7ec9442284820623763fb1d2856220863f77ed80728fa63f32b289d22d163ef2ae81a68f763eb3749faa1ce842e04f63e71dc877e4a063db07d87de7dd63d732f89b634c5fcf8568f8a2b8a3a5705cb228f1419307c819201158ff45c82ae4684d277f39c15340caaa3494b5f2a68d012a9caa62d74f2b2aa8f293dfca9a3df4f5b2a68f595edc77e5ed576326f976140ecd9240e580307a82914e5cb9a63f45f317c980123aca5e23a4db716e9395226c44a2264d6f35b8db528acaba28a4e6f2138e6d228c84e22863b3386a3b1572cb1a572636f0efa36d6cbcbf284c41ff02981fd4e8cc826cb503301a93a10b7caba40c42bf0af82dd813c47a813611b11ea1198f3c1de86363bf2af8a2d8eecace86b620b2b0a2098eccdc61dca3a73628dfd592c9a226788b659260b727ca0b5881e206283634f27c89932c5812e264629f09a82917d0cb822e18b7a2db9e0176ae3a237b5c1f7079daa17985fa6ea5dab7939ee617b9bc5728ca6219c5c1f7a49c1e1779ee5682cabe3ef511f32f911d663da0a663837a0e49b254c6de7676a836672851478d88e3a8a7a36238e8e0e2158b862db9afa4c6914642f90d22a78b1a362a34e5728fae856a3a63709f418e9d01637e87a232f909642ea3972caa2ed8d3c9ca42c51472159afa45b91662a78d8a2e18b6e360913a37b8d6a3708dd245187a237f904e3e78daa8c98c125e2911203ea34d7d0cd8237b5f3f7cf9daa33c9f414c6d31a8d88de22159afa2de8b6e1b786d620a8c3e42f90d2421906e4238d6a30887ae7c6531b8d88e3a3788dda2159afa3838b862cfa396068827a7fb90be434908635a931a60085ca79563972cf885e2e189f6010a3968bb8b1616b82768ec916e459913a35a931a8e99ad98ecd0be43490862a78b1a35a8d8a4c6a2ea8e9c5ba6a063972ca90ca42f90d242190ba2a789be3ca637f33689a58d8c8568d8a2226bea37d8e3c3d60bd637f2e08b860108b7a2db8d8285f85ae4cd9e026d590858d8c02a2e180422dba29e2ab8d8207193218a7d0ca0aa906172bcb1237a5c0f2888a8d682da0a72b835e70357332e08b862de8b6e45b914244e914678094155becb1e5be53af215885e27d97323ef4fcb4eba29e3f29b1e0e099858d3c8562168ad2243634371884958cdcdd237a62ef21789f68b9c25e3748b156becac66be62a721789f60948b158a7d3ae66d9b660d79c49780ce1e780628709d8b158a0cdea899c736833e1621cf5e032e28e1245b5de37789e026eb85c67945e0316e85b66f25de36e39de21779e01622c2fe15e82f9612c7be210583b1539ccd5fcc12283355cb2a58b41560db6675e85de763545f2ca8b262cb945e572814a56057df2aea39a28a559b1eb87a256657d75f797f261284625f557f311397f15f7d88a5f7845660e6163048a1621efa11d63ec01e62ac02e04f580b63e980a118846e62a580b5f7846a602625301ea21b2f18889880c7ea0c78671877d7fe875d85e11598f1873cb2a2c989dd58ece1e3849639872cbfe0ea8bbe0bd801e0d1591b13699195d5ccca5d561c71cea1b3048a161323cc8e2e24fc30b08fc1869c322030613b02a80fd5fcc44a5fc58fb63e988a11997f162bcb2638f58832ff834161bcbbe0f9806a0bd57cf0f397cd60ace623ac58232dc8cad607c7c620d54eb02a80a214f54df53a886653757eb1e896c95f3cbfe02a83495f1cc5a1064597165a13a0b957b330183415e8c0b20cf547732f94755e4d7f26228356608542b0198105293ca4e50a97a2620835a0e297b150aca4e0d497de5fa83660e597ce50a97915e8c3520d5837e0e0981e50a97a15ecc352293981a5e7942b02a8bfe0d144d71ec87aa50a44bf12f97b213a986d12fc4d613497c5061d8ae60a84be061582b60a989162bd7c664684ba62b470b2e180451c1c7061c24d732ea8d3a35c61931e2877e1dc94a57cec4221cf57b71eb879653044e30249f39061c49a13a84e25ed8186606582b12684c212d97be0619829861cc060d161730248315854cc5e106614302584e67ce606702a80457e2d5121e894217cecbea0c45eef0468175790d1aa78fd2060aa917578ec7025d058db301a089061cb2a2cb812a02c8185293ca4e63698820e197e9600c5e217a9bcd293ca4e628838e5f74a4f0df839a60046276f785ee7c646231898a4e18841ff08681fd788c04e7d85ab37889ab217d9b79788c5ca1719a6d775ccca3805ba33628e1237e5ad37889ad26e885d27755e237889ac217a9b85788c5ba16f9a795d7c9ca5d7576326d89ba5d8575f26f89ce5d75aff6bf9c0617a9e8175dc8f62ee806e22148eb2a188ea08d4e5b2a68e5975acdc685c5d6707d87ca0a7496341490563dd810e2588a3a2d05d5f32f939e364a2f1)) (q (ReplayFast.packedGroup 6 0x9f97423628dc68e9904e3e791a22aea51a36c653716b865a2dd8b8694d655f070a09227c827684797d66718b1655b8c7221c4adb7939d7e1189ba9092dfb609249571ec87ae57f494f2538ada255424b092867e9579e3b78e827e959c7a25d0655f19f80821b4a34e95693de95996d5956cd8a371a3a64138f9e3bf8db22a88aba4f155af59c95ae5528c9e0b4855e6da634f1e887ae5b55e7b1e892b578ec27e5d09e3e3718c228e9a1c236b453714ea34e14d5ad709f929a51f974164fd93e6b55c2b2798c4a3495aa704fa0ee7dc8dd65b94663172870259c424b6a9827a09682562c48b0e2be824a09fa4f26bf8dea37ba01235f9c2a04fa4fe198847615c882e93d8cdf7919dce78e9ced198d1a293ca57212588361d887c694b8cde2dc8b8230f81ee34989de27988a682d86622695c2b93c807a21d89e655b8c4a79e9e6e2509e756bfdafe04e848e9565aa76a99ad394691a16a9c27a095827e9578b122c3825a6b4857a37ba01235f88361d8813a70a847e64ca56e4ea93de371a3a64138f9e36b8d126a99d6e1729d5195be56e95ce5664a6656f096824a95b8eba2159fbe07b832603b867291486633618142198656f27988823498a2e0eda56b2988a6619c5c2b09e82569578b122c3825a6b48dee8048d7e70a929a468a56709f8aba294974170ac57a04e827a096825694b8b827efa4de0c98a2e0ff9c2a0fe5ad309f813e007807601e8062541887628d8a5e279a012958857605c899a8849ad24ea9592327a515958c40a0fe8bfe7e5655f6bf857a04ea55b93b88456bfcb3e947a11e09e825a2c3813e32b807a541887631a819e28d8a5e2798996378a2126bfa43e59c65572ae8a5193bcde2947a4ed55acc2255a6553870a1a965ccc2265c600f23ba00d2f5cbd67da654f0658735952c57620d654725e8b15950c57a2115e7f2799e7d94fc3be0f0a2f994ed3fa1ad969979fe51279f5e7b279a51679e89c64fe581f15c981d94dc0460fe83fe03b8c3994cca62299866d94bc83612587c611064df2998a62937867194acb268aa466b2c9827619a8951943c7a21eb928164fc20a084993d93ce4f24ea86b24d55b736dca50e4ea65271a992993a5cbce01e8889198caba0738db23a58285197c6621978a8d948ca5a2c5651f2f08bc628d593364c97416b5dad608199d5945c9e6945a51b1ad9279945de7a944c9c64b8650f1a996555dcca9e2ac9771942c91e26c8cca2588e05941c9b25cf44271098739940cdca93e64ff2f482f993ec5ae6d564f71e887b258564f31ad86c254c602b805a029736dd1273684626d464ef805888228d64eb1ada3ed939d27a8fb9305938cc9239664df0c98045936c16a011636b2188a0a8da41030408409935cd8a8fb62f71e79015806ca6280641038bd8101934cdb20828ea991ce47274c64cf1e8976d064c2527dd829a04681918bec90e8be8909932cbc6063633b363a339931c0aa04164c326789a622989e580ae02a28d64bf362a15a8dd62d31e88d8a3718d6a8b48dfd82ac68e82a64bb1b5825e3749fb61eea1a206ea4b71cea4b3048847604f47132b1871192bcd6a28548732b0887192adf6683a8b6a2df8cae37b64a71e89411928c10a3f29e3d927c1be917900a08d649b8bf8241830cd6a83064973078c2247d4cc733193c1924c01e0088171923c56615891dd7cec25e3749f39922cff23fda15a3da8dfe8c8cade8c8648716b8679920c1b6070804591fc25e1f49fa9326cc9a3258f9991ecaba1af8db93d7cab22c8886635a8f5d91dc91e224a3fd7e9c9c64af5dff8eb8279777db6a2269ccd64cde4e73d87027775927629992633f9931742c25e7e95a4f6939a221159a35738dce27479e161c09ea5738ddfe74286fa7385dff1c386fe77f647373d8da2750646f21689f62a3646b3278d31919cb1e866646384c8bb2608645f6be8ac683f87118bfca668bf56e75b9a45e119844a750645f770845a735645b2958a7208e6257298a255915c1e203061a722ba1a530ac86630a9f35889ca6e27e85ae19c5ca30799ca20905d87297a22575cdd72203881e7665d7376188167964807201880e200881e76248072019d722059e45201c8061ff9d6d914c8ae030644f1e28772521491324489062ee8889912cac690164470288062041516706f9166853513b44ea14d910cad208d823a03e86e190fdd2e78a87027b3643b47482ae4c161ef2a7a1ed90dd27a0ab91b590cc25e1f4a3f590acad26be81be23c8235884c9ca26d92fd411e3b237187461648f934128f121c54dbf27a8b223e440e332f80de34d8a3a4118ff1037cd8a884400303780020384daf36b8a3e36f4f7f2718c1e3df6427406a423856a3b1907cd8a905ccbe381a1ba4f060c32c88a9e30788668308dbd82acd8e82a8aa1904c15e7eb640b07880ea08d442f10b842204f64076be871235fa2e1881cab22c8886635aa2053e5ccbe4ab471306f8a3118bcd8a2a78db2355862e18c871218a4be3) (ReplayFast.packedGroup 6 0x634cc2260e4e473078e454f7c20a0848f7d4f6c6b6830535721993d921eda8e21e4d5738e8845248c102225892219f801a35593563588c224f7983b3628dc61e8904153bcd8a53b9d69355c1022488d56358dfb662a96fd355c102248867e2258d8a35597468fb9671355cd8a006867e37187a28e9904e3e78dba308957a8fb953124ecb662dc8c3d248d1a235889221b0893a15d9e3d24ec922358810224e8d2e1ee9b7134bcdd2097873a7ed807292c493b1b0889693d893a34b857a55249230408d56248825e1efa3f5248c89679e89224ad4d573588102355825e374983a634882e63898de37a848e8ae58d3374825e1ce812211d98d160ecd8a1ec9839355c89609fa4f635558d309798ce63482461ce58ab374825e1eea54e77f4d6335891a118bc7a2371a3a64138efe3e7905641281d618b583b58da3ee57a4d633588102868a526362a4e5430c8fe3124d630408d621a9929a040827e35888361d888961f1974224ec24e371a3a6082904a41493064959fb236f8ffe2c88cc23aa8a12368893a24d8d2934bc89609f922e5d08c9e371a3a6082904a41493064959fb23ff8cc21538d2e3aa4d6320d8762225827e355d742248cd8a073824e371a3a6412904e415930643090c67ec8dbe3e78e9227a891e248a4d20a18f563588d5602688de36e8c168104f0b573974658d8cc2327840e1538f095f9cd8a8e0547f35a97464fed4165c04f0b76f8f0a733500b5af957a3089ae5337c07e8074a4f57a959259c85371038c9e60e424b0468171040d6ce0928d5204085360979fb6374a17e070882e92d4537040824a354827e14d8df237b883220b8dca373a3a25fc81b616b9ad264c8cde327a4f615c922d14dc1020928d5223d81c206d8a4e14d88321b48de6824a50249e4537040848e040824a35488f66b481c248ba01e14d882e8469bb673e845679645370928d5209f88f606d81c2807914683685ae0409ad227c883e1998dda8138cde93d833249e80465f99f71040c24a354810214d825e7ed8dd285f81c237b882a39ee3ea87145370408e7a14d824a3548dee3728df28e881b616b81c2373810220a86d24fe813651fa0720be8fbe2d88b6e8828bbe2988a66920867a0cca4f6336900951fc13637b8dca8e881b616b81c23738496718914607ba4820cc867a2988d9a3efa23e8828bba92853fb48b82ee83b8c9e73895ad14dc10214d8e7b6b596ed14dc24a35488f607081021b4a09249e853620a86366d545370928d5223d81c204086d2451927a39e853a04da48207b8ca62108dda4fe833214d867914ecd9a3659f9114dc33206d85ae2dd8276847853a14d8b2a33553fb1b4867e09fa4f65d09e3e3628dc6308a3a64138f9e36e8aba468500b279956e7c29f163419d9d39ec8f6070a09206d922e8369e9293e48f728da016947a2e10bacd8a7a2a3a5040c24a35489f220d87620ba825e7eda1a237487be07081b66dc8d8a37ba1624688b3e1cf8aba517858e16a81362e1a48223d8dba3048c220409e3d23dc1ce4068ef618a9299040c10203b84090bac8361d8824a354827e4fe81a207081b6402813623d98aa37b8dca16b847e51f8e7a04d81c2432a48207b82e951fe4f20bea20a70a42eb0ba832688f8d9a19c4e7b6dc87f2451a48239e93aa4f7947e4f14e7b0c88d8a09f8aba39e84063048dba406a15a5d0a2364a64e7b07380c653a821632c8e7a8568e0562acb3e23dc24a35493fa070900a04d88f637b8dce94b8a4d23dc8f6293dad649e48f70928d524fe81c24028caa04d81b620d89f21f190ca92081ee23da4f249e98aa2b09e3e6bf8a4e2fea1316bfde3e79a925562ad56e312810a5609ba6674838278f48f794da4de0c98fbe0fe83fe23da2e14fedafe76a500b48b8c9e40282fe807a20a2efa5162799fea4fe500b0928d52211900a06d922e3279c1e376914662a89f2011a0ee5f59f71707dc1e49e60ff373843d7a4cdda918a55d7a2cc2253b5e6b3088556560500b93b9da9092d6ce092498b2af8a3283fa3bd220c8f24028881166de927608d127a2424b09281c206d898a0979e6a374a53a1eea4b6166653b374825e946a4aa83a989385f8dee20a84821ce459b79a898a374825e1ee873618f8642166873a1b4824a06d81c227ca432048a0ee86c842a37b8a2235f914678f80462e2925622e87b215598922a3651b374873e1cda16220a8de979ac98a097824a06d81c23749e6a92c873e1ce87ba20ba0ea85f5e6b262a1a220d87be468929a7e1925678ed01a8569039262e55a26286d219f9e39262c24a95681c209fa51a6b4898a7a5882e9599e69262dad27f18a2281f8d7e262988a94e648b922a46994eddea7969bb61719279262cde220b866695ca4f215e83c294f922e279898a94e657395c8c9e48b857a78e657309f9e6664c84ee93d655b09f9b728d3974295692795f0caba0738215517c13e83ba2aa0468b2a5f5945e277a2125f0656f04c844182dc8ae82d651b20d8762)))) (q (q (q (ReplayFast.packedGroup 6 0xffc5760efa38a0ea83c293da31e279a5127be9f0a79799f26f69e9e23485de5a64183040870606e81b20689b7206083fe031870a362862e03a893e0978dd249e8bd204d812230de4aa1cf4bd30689166853a3e245086a2444493f0409b721c181a2060870a362883609f87f2126893624f8a4f36596bd24fc6b28f8930524dd54a54f81d630d470b0ff818204088361d8870606e81a26dca1a21f18a4e03a865a04d82ee49e81224818c221ac870a362a4628f88f091c2d9c648b465b068893e459913a2a78b222858f7a7eca15a407a3265db954918bd56e3128bd2279a5121969ebe79da4fe1c243ff0ff81021c181ba2938ad27ee8a7229f81e218b8dd28bb9f7289c462f29f8a72072818204088361c181ba6dc827e1fc832a12681367dc82ee37695ae30d89365af862e595493724d94166a995a130dd532505953d293c182040870606e956e31289e6944865a7af9e7693f927a1c2c5de6fd43ff06081020799fba312956e0ff865b279a5127af9f462939e750ffc70604081e60609fba312956e06ea4fe37889e69449c2a6fd9ebe17792790cac1ca078973285341830ca81021c181ba06c827619680c603e80e60608dd20ff873e92a9f6604d87090ffc1ba06c81a204880464598f7e45341830409b721c181a219680c603e8bd227980e60ca883606e81b209fa1021fc914624da14e04d811a04881820ff4bd35af8f7e5a6493735a947e07597010ffe51279f9e267b285b649e41832798de281b81825f3852a349964a8849f3e30796ea1a39699060c3fe060853d196c32a04088361c19b72196893637487be37b8b3e10283fa2ff8bb20d38c3a0789fb924dc32a040870606e9b7224d8ad27ee81ca29c8a7e2a181e25cc8912638a2fa30d8c32853a23e7dc493704088360ca827e1fc87066dc865a362876206e81b2279914624d8bd204d811a36d8cde0bf8bbe1018d2614a8da25929cf936dc7620fe852a592930635a96565a69d5e5ad4bd3011a2fe0c88242297a456050816a8848bd235aa41e5ad4bd3907978124dc9e606e81b2068893604d811a0488bd233782fe2ef840614a964a3fa4bd35dc840a0fe8c122ff8daa30e901e2ec9fb25b98eaa573493727980468bf832209083fa50d84062978b3e2fca45605a8fe9196c27620d81b2375a0ea19687be1cfa09e10283fa9588c327ee81e20d3465b37581ba06c865a7ee81ca29c8a7e0789732865465b20d827e1fca56281b8bd204d8d824518b76011832250d432b040870620d87c68e2a1a206e9b720ca865a03989e624f813624d8dda2cf813e517811a0498a6a266a21263598ee293c5e649e499706c85ae8538136836465b20d87c68e2a1a207981ba06c82421969ca236d832624d813624fd16635a913924de0ee3c28d6a293432b040870624d9b728e2977220d87c686881ba06c81a224f88361f1a38a86881e60908a5e1969ca2279832a36d8dee2c28dce33689963fae2127d49f4e33c9dad36dca5a2958dda4519f72937465b16b865a2dd943524ddb7220d87c606ca1a28048d528e29772068893624fc0c64c18b222858f7e3de972a92f962924de38a06e81b29589ca281b8bd20c981361c28d811c1c1026dc827e7eda3a208c827a91680622be825609687063548dee2cf91468aa848e20d9c1e24f87f2126893655b8c4a6b9900a54c8d97595967218bc6a218b493f20d825a2c3823201881e61f1823a3658a5e2b49fbe279956e31280aa2669ae6884931a54c4707040827a09682562c38afa08c8062916a3a27ed9b721c1882e8aa857a12385727188dee25591463a58936279956e3129f127bf89427c24707040827a09682562c38232018a3a27ed9b7220d9c1e7188d8a1689daa37ba092894a162451870624dcad290280451c1d772279956e312a44679f8daa64b9b027049eda7d19a5e7cc9d3678b9dba36d901a0158bae24d893e1c18fe976ac10220d9fb609f87f28e8827a7078b0e2be8232018a45a93f8de28aa9146125851e1489fbe02b80ea26989e655b8c4a73ee2127cf5c6308c806289581e608e8a5e2b489e655b8c4a911810626680aa88486728049f45707c23201880e6096825645180456dcdafa2b181be855a40621588769029fbd6bfca9e8ba5ad7007813d2b9c11a365494b2b98949683c1d686058df1219031365c0a205c4d6319d866636585ad248c1be6be86de08c80fa01ba45d040c1022488d6238ea1ae2b2887a6378c4a4648e4646758df38e8b4e26aa1ae2b2801a3f88d5620f854615d8762637937e4d88cc23628c9e92258df3078fee45f4fe3006a541358e1ae38e8aca21e8fe219f801a3588c4a2aea4967cd993260e88664a94fe386b8aca38e8b4e26a8a562c98d563f8810a312a4966374fe320f8762151887a15e85768b08fe22ae9a0e6b493de48892464a98cc275aa21691a5ad34b78d1a4945a0f79c9cfa64c8866488924610392a564cd2de4ac8c1e60e58e323c88ee1028087021a311637de8e0849a0d) (ReplayFast.packedGroup 6 0x3da8a4f2938ded349d26a307886260e81a27ed9261325c31e1c28b222a78ace2d189aa2838c96362a2ea36c81a24069fb6856a3b24a94c971c28b222a7a3f2362878a8ba8db2068901a7eda15a381a3b23e54c3b499868e4a14a0f2c88866283494b3de8f828568f6e2528dfd11fc47e83b4c0b111a2a919ac68e3628a9e2c8866a8ba4bd3902a3152d4c6b22904a0f3078ab2283470b1c2927928ee3b2217dff68fe47171f49d091c2c31e1c2871636286ae217930687ba3e240681a28569fb68ec92b5217cad243281be21da40a7efa1551c5cd8a1ab92e2881a44a4c1465f362824e1e88dc660ea3a6412904e3c48f9e36a85e617087150c7c1022178b520518c0a466878a0c78bd226d8cbe3628e064148f767f58a3a4138f9e7f78db10c7c146302919a30e919226d8cbe1e28d8a38190523dd9fd628e888e4168f364138f9e905814a45f814246086ae36e8db23088d5245da016682831e19791890c7d1821ab88761e2906209390468fe918645e90360c7813623ca48207b80c130ec78a362919a32fa2f24e7475f093875d302c146302919e362a3f24648c1e3d79181302c78a0518c0a46291821ab8dd227c8d8a8fc9fb640d9192070a52a26aa1aa406901e8568f6a8e98e068c88cc2324917e37ba4327ce8d7a7d94c0b362a3b24138f9e8fc919286a8bd31ab91812d4c10221781464634ad72b289d22d44a4f3248951283ca0e3e09fb2510901e7f84a433088dad265c73a262cc8a24c49733078a29255cabe28c494f1639f3924fc85a83241470a981451c1c6b61a99641051c706051492f0c4832f39b8ecd051c146499a4d64b241470cb8146197c25e27c8b263748b168bb88762b2a3f209e9f7206d804624c88ae31c8c8a37b873a1cf865e83a48632c88c1e8f18f5a7ec8a46407a1a919ac1a27ed432f1c1832e49992be4f692c90cbc14609788620688dd22c989f22c581c27e9a2ee0738aba4af8d8a307a1aa406901e3948f728568f6a03180ce4e791f24b1892e24a9036920813e25e897219a8c9237b8d7e35e8b8a0cb80c207e92867d9903a7ce924119ac66a2538ad68de48632af950626241470a992a205187071ad9265051c24e0738aba499909e4268d8a5058dc61e8983a8fb92868e98c124b2904a41390524158abe40d8f6a3e78e7e3ff8e9226a8db20a18d523598d5a3078c163088fbe28c92be47c8862068a3f223c97c24b1808e32f870605192420c7893e8f5a46a3258c9a4878e4e3af856e3b8a27e100841a11f9c2d24fcd1225349371129bd1231c91e36f485f09f870a0a998fd1d7cdc62bba3b11c2c1024b3470726d814a0a18e8e331466307ba0b5196de5617d9bb1060dab26e69dca1749acd040c1028ee8181189cc0a0d243ff7029e860d69ca90e9cb7a2e18d9e91b432b2db8b7a30e4303217892e85342bb92c857286d8541063cb7a2168b82217a37d060c102060830206381b20ae825e85f8dd283aa2810aec10206381ba06f830206081a2362a34e0ca867e1b782ba24d8dc6308a3a660e904e2a78efe0e996bd0cac27e20f88461fc849a15d857224d82ee0ca8a4d0e9e3e22a89701063c30206081027ed827a2c48dea8478256168818e1b7825a8d8893630883a6312a4622b4a40a23143a76c19ede78c866274e430306081021b581e687fa4ba20f88461d887c606381a20c083a67ee80ea1c243a721e956e3129e8e0e996be39196990e9c6b2265432b06889961ac9e5a6ed85fa1719e9681f9de90c0c6d6063a4ba87fa38a279887a9449f2e7b39e820e985e616d9f5a81f9e29063c84608c827a91680622be8b128aa848e37a418304081821b5818e7ed81b294e418f04081821b58d8a1b7867e24d8c2206381a206f82ba60e8a422a793fa5af42bb59ca3e25d1418f1fd810206086de1b58936308a34e20a8832080827a09585a20638c4a2b4a40a4519fbe04e806201da46208d977e56b81ca5689416564418f7679af27849ea215785ca1d782ba3a78f21060c1021c181b2060882e0c0818e0978dd21ce873611da4a9063c1026dc870606883020638d8a060882e06ea10224da34e30883fe0ca80ea19681360bb857e1268a4e1aca3e26e782d2573432b2b4854606e9fba29c8a7e2a1832a244813626a89de15fa2aa9048dc232ca21e8e9418f0c0818220b81021c181ba6dc857a15d895634ba10245183fe2b480fa7ee8a7229f8a860ca8912277892e8aa811a3728dce269a35a3368efa2d8818d0ffe31e279a5127be9e9e7979e0e16d83a75af88665a64303060882e15181021c181ba06c81a26dc81e692e8d620c083fe1899fba031893e15c82ee49e899630886b20e98ed240a8dae35a974657387a20b49b9d265d57a5528a9e2c8a2d124fc10292e870606c818220b81e63589b720ff86267ee80aa93d870b15f8136196462792e81b20798d62189866e298824218bc0aa50a4627312956e92e81b20798d6206ea07e16b8b6a2e18dca0be8dee265833293d927a1899e61)) (q (ReplayFast.packedGroup 6 0x1ef843d6b1c9861cc4e433908fdd323c9f627e8afe2c08c8d6acc94223388696a9c44632b4d1f3478c496a1ca6619480b95bace125ba565f17286fa913965d02ee0b20d280ba2a3495f257924d69bc8261614bf71168bf5697da866979a6e17e85c66b15a876a19aa66f385da6df5aa717285fe6e45a8769a9a721739a8169bda5e6ad85d66ba5a5f18085f61749e0567cc02e00880fd2fdcba20b98ea23b58c5a3f748cb2fda1122325933089827964bc8fa31258ff2ea860201582e15adc0525ad80d5638cb9a0b858d70d682e1003c3120038419382c7ce38258d32b2a1ad632e1ba775588b8538f8561fc0a2342580305ba26d5fac9b690557c318d85a15e0d2c247282ae4bc577390d92655d6d8fe46357475d1975a6a185ca6e5575b17d85c66b257476f49aee1749e095cdd9ee2349eb95ccc8aa243572b00f802a04f57032f3a2e15bfc05e3a98f420af8c9e21a492b24a89a55bbc56649056eb3888e1e5d656e726da41d55bc7be55b56bf2c794a15add82a0af569b1258dee7e78dce11054a32aa94a15a5e0720be8bbe2435123448a31a576567b01aa09510cc12a10c553f89e82523e18f0254f56732e58fc221a8f423af56535949b9278185de77956535949bce16e9e55594c5b61719bb14cec23209081ba29c8a7e0789339592c25e83353b74ed9889590cb2e8a955233dca15a5484db32ae86be36c562b1b5a1fd575cb120958fed573c25286d829156bc09612c8311568db5a6e9836e6c455930948299040c7f604096e155ecd9218c4437321843555bc57220d556b3648e2640555671e1a381552d6ee1b9540309487c25009fb654fd69677f552325a8966291a2b125bce0686e896d51fdace6b685fa69b545f3228439510c24220d80aa0ef834550dd6fe1b94cc726d8cc52a6ca9a705542b2b4a409098c2626005407322a56d236cab2236471b2ad87194fece1e75353f32a7a40d4f7cb327d053db0f085854f4c04200a81c54edc02a2e2539781b8cde37b539327f89fa16a53572b4a2f9444caaa44447071c1939a1a393b5300cc02367534f01d847d408c142408534327da055290c6ba290533b7ef8b154c6cc1e34a516763b8456616514f7b99d0e1149d952f4c1e61b68bd144ecd6a8ce51132c6a4ad0c8c322915415f057a4d93f5cf423f5483b1f186d220e509b0cca4550c7cd6a0c74fef29c81e286545571558fed22cc8b22a350472c7a5092d4caaa2c68d6a5758b51410cdc63c8502b298a309402c26e8ab80453facc2288c4f97272a4a5237d3de2374f833e093421ac93993e0c6b61b095213dec04e2e882e13dbc55a3fb47831de87813d6cc1e8914f2336290413c2c07e0bb4ee34d593d13b4c6ae1ae86be4cf4eab2a78d6a82a4e9f03896a93a4c0e25cd4e8f03893f139bc0e25014e530da84e1391c566308888136fd33a052934d36dc3269144dab308856634d4d9701fa4fd359cbba30f430707587a60c14d5b4138f9e36a4863271886134bc0a20114c374e5a0de89f4bd3880866d1e0c78257c4a3302c8171283c55a45f494f097a155220e24a36b470b3088c1e559466b2b38b45198c876198a4810c7c9c628341031a686ae1af9391038c31e1c28ace2d180e26be81be28c88562f3888208d827a901825a21da2fd038c0e219a81024b240e30c7870a2b38b4619a80e234b8bd29018d6619a80e20c7870a2b38b4634b8bd29018d8a0979fb606e81b230d9296075877a4b7a1aa4068ef6856862a40e894d2f4c31e1c28ace3569afa06f88762158bd1356c66a0389296075927635694164ac4d5b19a80e20c7870a2b38b468fc89aa4a5877a2c981020979fb68bb81ba06c8c364bea41e04d8142052a14e49480ea078a1a68c04c37374a0ee30d494f253925134bc67e1a686ae5949afa06f8d2e6bea45e06f806e08c4d2f23c8231038c66a0c7870a2b381e6038a49e34b831e1c28ace07980e2927866a2c9810235686da08e82420398d6690c8dd28bba14e7dc81366328582205987d356c31e1c28ace07980e2927866a2d189aa356a432359d2de2ac9931356d2021e285666b44d2f1ab9275349cc1e55a40e30c781e619a870a2b38b4626aa3f28e2a42a349920203892f9349c6ba1ab952d325c7ae5fa475f097a3f519ac1021d78c96499928635a81d6505866a4a84c970c7870a0798ace325867e09080c608e81a21d781023498f7e4af4d270c78c961d781028e292661ac91f1325cd8a0c781e61d78a9e1c28ace2d189aa0408c9634981a27ed823a1b68d2e60e8c22307955134bd70e830965d349ca9e8f7886259e4c97040831e1d78a9e8e28c9647c98d24a84c97040875e3628a9e7ed81a28f79265038c91e1598c22038475f1d7869a1ab925e0c7870a1d7867e2b381e609080c608e81a21ae869a1ab8c963df9269325c31e479a38a497475f2a7831e1c28ace2d189aa3258d6a3498c9635a8d522c889ea0c7870a2b38b4626aa3f2362878a49c891e32f875e38192624128dd2) (ReplayFast.packedGroup 6 0x518565b39a8ec9593c50686155ef1bd85b1579c0aa8db834a04181e687a53e32348052327967144fc05a8314223029822203f513701aa38d44ccc2e4f880d944bccae3739f7144acd4e16b5013282805a0628d3a176901121fe45e21f4a331408a31448cbae21b8eb60af4dbb38b80e1055c15636e9279389dad25724dbb36e8e1649f4dbb389912236ea27a1d89266867925e364904649b51233e181b206e81de7e890868c69235389cdba38989b249b4e273898dba3e181b206e81de7e8814289e91265728fae5488cca4489235449cf8606f81e9448ce265728fae856a3da1f691228c6a2364494dbb36e9271410c7ce57b4dbb0779fa20569306421988925ac252855415725a81562b381de92791366bf496b055913e8888e0e19a81de7e8814289e87628fca42a5a996e65ac415749b81de2b3896a8fc8f6e8ee913e362a222383a27a0558dba596968255995e536ec1de7e88ace8888e0e44f8d8a25a8b2236ea3f23dba3ba0558d0936ed04e3e7904a7ec8a9e50a80a26b980b6068867e284a2b636e41570779fa28f68156058a14e9104f6f7e88b2e00d803e0e9a3da05e496b44f896a44a904a7ec9afe44c976644b496b44f8a9e19a89aa8888e0e89e87628ee896a5a496823078f6e579a3da1f6964e59a869a410496b44f866a26aa22238381de7e8814289e876259690523dd96e632f896a224968d596cd8a1d88cbe381513f19a89aa8888e0e0779fa2050a27a1d8913e8fc96ae5ae891e32f97ea2598d923dd965a414a1463808dc659d513f44f9aff19a81de7e889da4c1815a622592b33c8d1264a512b0779fa205693062cba3ba3e181ba06c80468bb912a8ec91255d9c25286f8a99575c26a2c54c7f31f89314e9ce324e9556b2c789b26e550bf09487c242f542f1e787b250b4fdf3849209133c79e1ec87aa50ba19e54e400f2fa8c5e133800d2d6e07a3b59ff22d68fdd526ce1a3628e0551fdef274484ce722546b1ab8d8a3868d6a6bf54034e49f663538b154c2c0fa7ee5307078a2d54bbc9fa16b52df0798676090862e08e52cb07782914a5e48e487855e47c4777470876f03892c104bc12e05e476b1db8776529876a51a47771d9877651b4fef30992e51e0c1e2400470b1c2920a30997651dbc76e1e04c3b30e92d1187c70e131861e57c41db0768fed31ecc7a25d893149dcd8a87b52530a2a545480d2027e09ebe3399ec1480dec67b58d0e7b8489b480891a2269cc1480db5e6f184526cd51d37969bd20d69c893f9cac606f9fb66bea15608c823a8e4806e5754d5b3628d5a9334fd70e283726c5465b51f8fe61964eef17e9b79165c5ce594442710985c217b9b7d109db9a1759dc9107c1967d987ba16b426f011826e10940170128b922348a0a21b8fd630b400b0028ede10780060058595002e0023bb8009467c04e85ca0de7d84f73077a29d291cf728569fd62918df942fc27a38cc07206441eb07a92ca38c927685f8dd237a8bc23608d46374825e8994e3307a92ca6ec919e38c930a42f8c2248050bf49d919e38c8c122cc90be4c2949a4a58d8e7ed81ba4bb8c1e5be92de3548ad203ea2fa8869f9d467d30a526956a4a54e334c28aaa52692963638e0e36e901a85681ea4b2927642fa3ce474949a4a58e0e1eb8e3249487be6c050bf467927607a92ca42f8e3a4c182aa50091d16ecce3a4c1549b52681ea4b2927662ad8aa7ed5acb1b5a1a1526c1ea4b292768f391d2383930a38e93062aa9bb2494949a6b25bb307a92ca49d87ba6c0c75e49d5acb38387b238c46871f0883d0c1c6860c157e71a9a1a94acc7ce20d52774c28e124c2927647492b26c08aaa933949b415810e5c992ed49dd27607aa19e4b252775f9927647481ea4b290be85a93065268e164c252775f9929649d81ea4b29aca8ee93056b2d2b24c28aa23bf904e38aa2355f9d29646781d249d868a4ac85921e58d9218a8efe413a23638493093e4c5923e4a235526e27a1d8949955ac68e49d549b07a92ca8ee93064bb8b1e4ac930a2aa8dc63629d6138cd7e64c241eb07a93060ac919e90e930a2aa8e3289e87624bb9aca55a8d8a52692b16e5ccca247896277552fb09a92f96b2c1ea4c18b1e4bb41eb6e48e0e07a9aca4745b9307a91d22cc9b034c280e24bb52fb1f69fa907ac1ea6e492dd07ad30a38b82526c092968fc92ee4be877e5b981420a481ea0779dfd6e4d30a6c0929638b869a363a1aa406a15a38b825236395668ec92524ac87da8fd5b034c281f68f69f7685192521d892b28ec8e1a4168f366c0919e1af855a208874649d5b0385192b24c2a3b24168f364138f9e3868d8a07d9f761d892761d186ae6c04d1b1568d196c0e1aa20892de1599b016b4d5223eb556b55a9ad2467a43a1f5c7d689e556b4a5930a4c192ee2728d921fd8b1e2aa869a38f956a5be8dc6354a17e4ac5b0707d9f75217c85e88d5b038e292016b9c1e203a9fb96b6deea6f4845a7445ad30ac93056b2e2220a9919d10ec43a))) (q (q (ReplayFast.packedGroup 6 0x2aa8f6e94182b24384f6f9088fad236c89242888da38b889245689d642e8b822de8cd638f8cbe7d54e372e18b6e2e08b7a78090ba3358e3e32f9f5d236d0ba45b8e3626f916a5728fae856936d224d0a22248f6e23690b93dbd0ba3db87724188cbe38b8ff242a489342890ba22488db4548e224db90523dd939e455489342890ba38b889243e89ba91d90fd224d0a245282a642e906230789ba2248e2e2158ace6be9b928ec8d8a27a88d9452cb3236e9149512c2b243a53fb0ab90694e2c1de0e953878efa06e682537f14b81794ddd08e867906941dc1de41d4eef59493763bb84254ddd652179842541dc03e00d90751a4c69215988214dbc772380536b07d803e00da3da05e9fa14d8c1d28cfa235380cdc632f8e0148acdd248a534309787e53dbcace0778f6d4c4cac628b522b2cb826a4d0511f2c9a2ed445df767e887ce34243e70f9967941de27a7e890471f38179410c8566be4f732c08af62a34aa7140a089292cb92234913d284dfba2b4a24d237ca122378aa61f087ca1f3876225a8f7257f961657a938a3848a493dcce2a48e923e2aa976e415810e5c990464e04a132848aa71f39259284c8de1f087ca1f3876238490422a98a1257f8f725854a1307a8d8a38487ca1f387622c69076371976e40593fa412904e26a92467ec8f9e39f923a7e18a2a07486a63e18c12068a36a2844aa71f388de4108e121f08aa64459615410caaa2a796352a9c762384976e4138f9e36288de1f287ce410963657e93863fa81de54686de4c29626055868e2a950431d88e125db904e3e787ca1f3923a44e9235237d8d21d888de41087ce4478e121f295f68ee937e29295e1447c7ce41098d258b504341087ce3849259410c7ca1f3923a237a2364138f9e36487624478a4a5f99041447c8de88d904e3e78d921f287ce447a1aa8ee936d447e3ba4e348df38e87c21f287ce57c8aae584a22e3648ace2b29376586960a38488dd446c11a6b58d09445d61241dc7ce1f087ca57c8f860688daa57750472929235237c8de5834f7329295e93d9cdc60ba4e4f0b08bea3934f5f3d79ace08499393d7c20a08199cd389cc2226f94a1346c3fa8e18409326c9be32f8e252adc796292cd923dca235227c7aa41146333078f21069c1a63268d1a3d98b2622786322b381de0e988be6bf463338e889e2cc917a4878f5e6f38ab648c92261df8c1e3fc89c63c88cc218c8dc64838a4a4864f670698c9a3d9921e86b8a665734f671fda22e2999f767e88a562d38b4a2c989da8b0816e1f84f5f1a5869a4da4d1b0699215326cb3232691ad069c1a63d9a3da3468abe516946222788be6ed9446362889e6f38f5e5144d1b8f694623628d1a4c4889e2c99bce86b921e1afa1aa406a15a8ec944a3749fb65ec907301ca2a9346dbce8ee921e8f6889e3d9944651886ae3628ab286a901a856a3b2512825e7eda156068945a21894511c6c35a75e44a32e08cd6445911e77841a70699232128921e8eea19e4d89311128d17a483866a26a8d1a22741a706984a259a889e48387866f38cc23fc41a7128920e4878e3a0809bce2278aae62a871a56c95d256581a675a904a7ec8a9a571471b2ab871a3629bce511945a51286b649da1c28dd471b3628aae2278b326f381ce0389072068958e1c695c141cdbce09e93362c48256379a0125d1958d1c6cd6a1ad8719128c1f67e8920e12889aa3309bce2278b4e38e921e1e192323fccd8a1afa55252644a34838cc26f3889e85184323fc921e38e87ca2d39ac67ca9d4a1e784a213195b27719cb6307a1067d74ff32279232346c7863464f738ea81d2164a16d36acd6a363868e4fc4c671b5a32d236c8da413489f488889e3198daa3d9cb323264dab46ba27a1f58f721d881426f392264858d925faa3f248a4c9b6f392260389231319c89e8ee9222227921e2cca3f26f39226486923248a8dba1dc96e646b81428c34a4f0778be1227c89e4884a4b05ba269227d17a2b2911a2cca3f22d189aa18cdbce489922a48c80e23628cbe46b8632856952238181421d8959118ccd8a48786be2479bce4068f663fca47a36c8d5218c8ade3708a4d18ccd523068c164878cbe6f38daa46b8d8a247907641c9ba28b6904e4148a4a2278efe3dd93c20509fa256481f61d8921618c862a34e8c663248c9a3af83127e7849a1f84c6732f891e8f5855a56b8ebe3b28f9a39aa12e31953678378fc1446d8d244653632cc9bce4d980e24da511b4d88b326f395be446944e03895b5446d5be4469bce86790be56795aa07494165625bcf38492315c1d70681a5bb75188c1e5135bb323f89e56e5c1e20905b7b1f1a13d6c0cb7636685ae19b5ad371b8386710597f3f5997d68edc4668e84ca7305a0770b9c461c09c3d5ecc9fe27c8b0677f576719197b15acc06607156a70899fc624353d34f48f855a4dfb63e187f1573c252573807209e568f2199a051decd92075877a1d18dc6164a1e55a0d4021cf56772ab801959ac2a6) (ReplayFast.packedGroup 6 0x1d998120cd986a28f97960e2804e0a89846456915261982d63ab8eb23c38f1e39893da6188d0e61690ba5eb808e1028c1e035440b1d586f627e89fe1b290fa18387e210247fb1838f790cdc2a234688120cd827e1d9981220b984e0a087fa5eb48130cd8cb20a88766604867e2bf8a6a29c8a5661d8df6613881228c83c28418b7a5eb89a65e582420e2821236f4a3328c98753dec2121b143370cd82a2346d8461d9981219f8a72295858620383be5e582420848cc24de48130a898461d998122048d1a3de8bfe0f0a13e5e5838a5458cca5564f7b6188da65d59621346ccb21d998122bf8a6a269a10628cccf661843370cd984e0a88cc2295882e88b963a61d433732c82a22c18b0229c87621ce82960cd879e51d87666048afe29a89a61fec11a28c4337330946d0a8c7666048b062c08afe29a8a72141850213f89a65eb984e0a8873a0cd828234694cd0cdc76660484fe140984e5eb82821d9981227e8b062c084fe1ce89fe611984e1be983e16c83361fe857615c8a7214082a229a8afe14189a6346943e515838e454a1326184d1b1d998121418cbe61a47fb611876660484fe61387fa2c18a7214082a25eb8a6a2bf8506269986a0a0861332f94e5102d84e1fe867e29b8a7260f866e1be86125b240035e5804e60d837e456867e0b3840a00098663de84663ac8d1a398808a03440031d998122ff804e45689f28948bb26158bae0b88eb23989a920004d1b0df867e0b382d63ab8ea63c38ee61b1856a183849a346537f22f88d28c798554dbc08e03547671d9915b17798451d9c766185983e27e860e45647671d9984545bcd2e5eb476745b8eae3c3835a27c89fe20387661b197ca080a3ad1d9c80e1d9536b8948d0e619516f0d689f245b922b27c8bae2e89856894986545bd8d60b6805e615a25245ad152611515b27f85a934bc06227d89fe0468d2d455d152601845e5f4515311b8456619514b295a521451c2a603451432d88b66336513b27c8b15263c03600f8171192c64a1938f71196d2d627292e117ccb2a29a898e2c54597196913a17c9a7217b9ae9109c59610996513bbc03200e8171165c5963bb513f2ed8d8144ec65a17c85de1799a81448c04e0b5911f60a80d9445c30a3b68fa91c9c7268014a3f0ef8a3d441c55a49550ff234886d43ec6ca1d5860e57b50bb046898602c937d2a2ca8a6a1495f130895d42ac05259c508f2eb96fd2d4ce2a2d44e4738b8e45291c05e29150132e990111dec6821de4323039832141dc05e4484b9f2e79ab135cc5d635c50633889565338c9fe338436f114836d411c82a59d504314a976507ecba644f40ef07e80ed063c18e03f4f83121a02d262c492436413304c89893b4c13251740df38480dd391c6ba39148632a7886138dce128ff4dfb3629fcd36dce125b94ce329ca225290ce2e2904cd72a79139325ced23e040ef03b8db52e1c78a3254b7b2ff83ce6de97cd2dbc20e0364a472eb94b60af4a3f02a964d14bc07a89496028d4439b14b98d90dbc4a604597c50d9c3660db8ce20e68396661436f0d9997a710839e71b43670d98a3e0da836e6744a3f0d999ae0de9d790d9c3660dd837266d471b28f871a56883660dd9b6528fca3e6b4837e0e39c4928fdb126c3839a6c7471b0d583621c649632cb8b1629c8295181c606468491f2e89e21225cad203d82350c3c30e1b1485b07d8d611d9c20a1b14193094807e3c08b2e0a5a27629981c64eb8191128cb6a89740ff03f84a21d982ae4324767128914642840ff44780fd128d06a48a80ff03f90950e9ccbe3888e050cac39a0e399490a3cb1e24789622918dfa3eb8a3e2d040ff03f90d105ecd8a2aa8dc6385a2f503fc32a451832a00d80fe41aa1ae299911503fd0ba03f910638a8aaa3718cbe6e89056043a50643f40ff1d9832a86784a21ba832a8678b2e21683a6215964203f884620d8dd60a38fbe22540ff0caa19e2cb885a0e98b7a128803600a834a2e08cd600f80fe0a382ba05e40ff1bd832a2e097f2215a19e2cb885a0e98b6e2de84a230f803600a80fe3be89e20108b8616c90ba56490ca20b93de26fa43d128c32a867885a2e08b7a33586f60108b8616c90ba215803e2db93d23ef96423759f4238d884620fa3c215e93b623784a21038cca7524e370ca93d27d0885a59088563ef8dc23758d528678b2e0e981ca42e867e0208e362aa904221088de3329665410c03e00d8576209817a5644e375059141225d642370889642e95921d890ca26f8e163629016236cb1a07a485b0ca803e00d8a667e890467dd476741d832b428832a4348e3641090ba38b90ca2b290aa41a908e236869a1d9906242381d22ae96423708aca215885a380a3a23c8904e0688c1239fa2c608550ab4da9069410cdba42c4e370ca90a238d8f6e2b488da4fe4f6f0ac906138dd0a24da93f9236cb2e4e2489388b8dd6590432b4288892236832a45b9042512432b23688566be90a2224832a3db978a38d4f6f42e9f42)) (q (ReplayFast.packedGroup 6 0x616418b27d89fe037806e02a804604d82a1004c2a211180560a598622e686020b98eb23d28eae39c8ea281e80de000984227e89fe28281fa22f81ae0d483c660481aa004818a89fa0ae60f429703782a2111800261089f20fd9d76615805e2eb82965f282da61c8a0a18082e63ac8f4a39281fa22f81af042820206b429703789f200084ba610417722f8109037c17660d800261082960fb97960138b062c080de841a0d2604984e0d784c23a8a07a0d585861ce84ce47840df05d983603780026108b0629c97ae0b3882620c829261398760a08e1e47542cf5e5829605d983600098420fb85861b1979605d983600098420a583ee03785860b88e3e61d4297618979601383921308eb2398817660d8002610829661a82ce035808e02497ae60483ba3018aa50b3c6ca5e5429700098425e5804e05d98360e484c23ac8e623a8a07a0a5840a33998650a5c0d6023809233d97ae60498760d583ba20c858505dc176616829634198690a5c176616829634898610a5cbf20cd979605d985a01383821308eb23d289f229a8a566198b9e6158bba01e891222141775e5804e0e084c23a98ee63ac8e623a8a07a05d88be1b298620a597ae02380d20b3876660442cf08082a2111800261084b20c2856a18387f61b9429705d829622f80de26189e10a5d79605d86ca61888be1d5986905dd7960e0804e1308eb2398936e5eb8ea281e80de000984205d98624f5986a12d8cf2604a0be61941770e0804e1308eb2398936e5eb8cfe61a90ba20440df5e5804e0b380de60d83821308eb239882d605d98621b2936e0a597ae10090ba33f98690a5d79603798360e091f603798365e5817661889f229a8a56243a2521b3417760d82d61fe839a61a88ee274804e0e084c23a8a07a0e6986a12d981200098420f28bfe3ac8e624db97ae02c834a1918b0629c811a0a5817523bc75660d439b0e0804e1308eb2398936e5eb8002610839a204d81202480d50e6c3ca0e647fb22f98361d5986a2fc83360a882ce125476700098420f28c491d5c04e0e084c23a8a07a000984212d98120f28bfe85e8cf261944b712d8e510b5c9f26168d2261882d622f88ce40998550b5c002610804e0e084c23ac8e624db80d65eb809260483ca2ff839a84c986a33b9865037d79600098420b580de0d483ee0ee9862604809201384c23ac8e621b280d5102c9f210242d7295883288b40df15197960008b062bf89f229a8a7216182d626a86c60e4835e61898122ffa10614184fe312a13632397ae0a489a661388ee2ed8282615987207a91da4738a0603746c70138b0629c84c23a88eb281e8e620d597ae0a4808e46a914647c44c30a884461b142d75e5804e0a884460b584c21b1d22a7d844c36168afe29a8ea23aca07a39883565eb899a02391fe26e80d50d5c49a144850261a84e260442e30a8835e604850661a8cea12398650b5d79629a8a560e4835e61898123128bfe0b842a30a8835684882d50b8cd6624142d700098420b5804e015979613097c90b5c3560a88002610858a0fa97960fb98620d582d62ea82a2000984216285820ee86c612698124d982e11b2c9f24df46c717e9845130c9f212ec9fe0f3c2265ac437f23490a90d5c2d635482a200098422c0883237942d761c82d62f089fa27c8d810b5d16a0b542db27e89f244f42d761c82a200098426f3987620c98662e889fa27c8d822ed8bce06998620b5985601798620a880026109bce61d88324878a6a29591de7d883ea0ee8eb25e5890e6048e62234809256e82b203642d700098422c183520e486f264c97950a8d8360a898620e1984611889f20009842477801a205921d0a8d8461189bce61d800261089f20a898120d591de00681a638f42a3611846200098422c18b020f291de0e097965f3864618e984e1ce983e17186fa56140030b38766604915a61182a260d880a118837e1b28bfe0b58eae3a98f0e3b9856a12682da5eb84c212e986a6138336125921e4778b7a5e58212000433727e89f62ec8f4d0b6cbfe61198362028b56822860e0f386c608497950b5c2a260d837e611846245682d60b683362e898651b2c2a260d98621b286cf34498651b2c2a260d837e456984611898622e682da3a98ee62028766604856a33f849a81798690cdc9f20178335102c8d20cde25261542a3456876660489fa27d833661a8c0628f9796013838a10287f60a88c6a2e28b8e2ec8bc20b8986261c8eae3688f0e08486cd0a8c40a1fd8766604833661a8a3e5e5838a01382a2611915a45482d63ab8f0e1b283c21fe98811b2c766604833661a8a3e5e5804e0e2840a611915245682d63ab900e3c78f0e1fd89fa27f98621b298561d598723688d7243e983d1d5c9f23a546cb1d998120cd986a28f9796013915a0e2984645482d63ac8f4a61988d22e7985a42e97ae02396b5102d8462038766604833661a8a3e5e58c0627e89f629a8a561028c6a2e28bb22f08bc66189872615890e36888d25d4440b) (ReplayFast.packedGroup 4 0x8029856282801229c8a5608d8a6a2958012304890e5e5985623489f208193f5005c0125e597ca01280025f489f229c8a5619f820e08f80560d483aa0f6981261880922f98b923688016615a02622f9131015c0125e5820e00097d22bf89f229aa00a6158a0a4d483720e89812618a1ca841850661a89a632f940d004c0025f4903200084865f4400327c89fe000984203780120f397c9004c29661880de00098422c18a72015806e5eb829200498360e184c23a8a07a06298120f191aa0a08cfe613904261a40132c18a7201b82925eb801261c80de0a880026108b022bf89fe29a81aa6048a3e61a89a606b84fe15c984e0a081fa83a8742864861107ed84e01582966188b9a0a884460009842183863a60f85d20b98ea23a18fc61be984506bc0aa0fa89fa27c83462d88d8106ac00261080de0fa806e5eb80560a598620d88be602584c23a8a07a06a8311062cbe656b406f34b80dd004c2a211180560a598622e686020b98ea281e80de00098420049856062981206b83ea01b41af0a598622f983620378ea281e983656b916d01bc2966188be60d88002610806e5eb809656b831260d81ab12684de69b984d01bc0de01b829661889f2028810623c936a))))) (q (q (ReplayFast.packedGroup 2 0x1838616814983d015c00239d97d1005c01200097d261c801601583520ea83d20f6981261098622e48da22f598622f997960248a6a295985624380522348c2e3f48fda81e8e620c580da1a2969d015c0023c297d1005c0025f4801661083d2015a02261840575f280025f4801661083d2) (ReplayFast.packedGroup 1 0x4c0025f4848600097d2005a086004979600097d2005a06e5f2804a0d483aa0f483da604984261880922f9805661588d22db8e5e81e8316)) (ReplayFast.packedGroup 0 0x1716d925d)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(2,501494231126517782435365),(3,5378642594998538279),(4,28366427178),(5,12515147017267),(6,28504847017),(32,25952604724),(33,55675557),(46,2273100658525699920039),(50,24467533336),(56,8812358572575),(59,13837221043335),(60,6837402350457993),(63,105667),(64,24467505721),(66,26887663753),(67,220001),(75,14183504092806),(76,54105771),(81,4060003876428070425),(85,41759284),(87,7296520127323780),(93,22588494409),(94,4263987181024815),(95,27694546063),(96,6486178581737525),(97,4295286040600321071),(99,51207310),(100,17686450224789),(102,32931931799),(103,31590016667),(105,59070508),(118,8811374824468100),(122,108628),(123,13356179985540),(127,12528190827145),(136,12735691428484),(140,24736245896),(145,7825385092896394),(146,23395376774),(152,41756302),(153,27824827531),(155,2309344500429030493316),(156,32932195507),(163,2310143074791104077),(164,21381065870),(166,25543128206),(167,25543126158),(173,17618139177119),(174,4294230509572934788),(175,20075359784997),(177,10278584881795109),(182,64344787),(183,14595412521561),(185,10280715588487684),(186,2310143829492658217),(192,14252218067590),(193,5588619080542999071),(194,10347922430381574),(195,302758161720031351425560),(196,10351220965264902),(198,10351222040579590),(199,4511926112784949),(200,6978554304994439),(202,3176313734648058376),(203,10386409640726022),(217,8175442374234153),(219,20493046666767),(223,3699591022661129),(233,26266698547774),(243,14593398482057),(249,61164169),(255,2180901626505864466473),(260,10488935200347663),(261,5372024636390266407),(262,10492233332577802),(263,16656067552917),(265,16792295131189),(267,25144678020),(268,12805221734031),(269,17273598859435),(270,8246431608559242),(287,44911236),(296,63820456),(301,20218437193225),(303,8389227854724655),(307,6803388200934952),(309,6415121815199272),(312,10351839440555529),(329,28494080651),(331,8354667072948872),(333,4257602190386683437),(334,17005571305133),(341,4264466602024489),(357,16792291452981),(358,4403832715787429944),(361,32931145365),(380,17207704499343),(385,30104658456),(391,3357093644141876775),(392,10911423485731878),(393,2051487103507484191878),(395,13766487779977),(396,2310143829495544888),(402,8846147426546359),(406,30117241416),(407,2310107476888676895),(408,2272956225645335882378),(409,13081444705446),(410,59089049),(417,17618139181215),(420,5769115597764849193),(449,6767926818668601),(450,26887639628),(452,64072345),(453,17205015961261),(454,8175442374248489),(457,7825388855981739),(459,25550480554),(460,62758062),(471,49903279),(474,6556823548625471),(475,6764211799621663),(477,6766274330017856),(478,4474699278879),(480,4439367835569164935),(501,25146769049),(513,25549692993),(526,17618138128041),(534,3429292678999260818),(535,2308134261940579885),(536,2310106169745895444),(538,11406618723912196),(539,11406619797654020),(540,8601304768549548),(541,55939717),(542,34415415493),(543,26895266436),(544,605581031157650915618864),(546,30657317508),(548,16866527512223),(549,13833189533829),(550,8315629300906029),(551,2310001441532833327),(552,14256690570497542),(556,4439684908055109270),(560,6555171318448698),(561,14680278366460442),(562,33212951720),(565,558200063828145752016918),(566,55624285),(567,25954172462),(570,16038668087956),(573,32811362964),(576,8177645703238340),(578,15970888681608),(581,13357121608836),(582,16240626391589),(583,10281332988987913),(584,28639056537),(586,16386830994574),(587,942191609002984492550),(588,31461054090),(589,4617465059608910379),(590,61723304),(591,13839362495620),(593,6556823548653631),(594,3147479865665548224574),(595,55932569),(597,32808217236),(599,7259952758678031),(600,17207031053978),(602,55918233),(603,1182721195461249104910),(604,13238136257932825),(610,62214309),(611,26218151055),(612,8812546828612751),(613,4510861583625041034),(615,16383207117966),(616,16383207115918),(617,16383071587470),(643,11977607111192),(644,8177095001846408),(645,11970670340647444),(646,11970669802981396),(647,58786356),(650,13238136266059289),(651,29046966420),(653,32805062804),(654,2310104793339424813),(655,32124522121),(656,25854794039849),(657,2678969353654309),(658,11407790846519817),(659,25144671897),(660,4265292308705335),(674,4151137043749097111),(678,23376050819604),(680,10915478337514015),(683,67224277),(685,8804026313241),(693,34418826953),(694,4257884089370046509),(697,23395376777),(699,13484010655749146),(717,20426549279),(718,32946890917),(719,121509),(721,59093200),(722,67224265),(723,67224272),(724,4263986234413588),(726,13689750181400079),(727,3665026206672904),(737,13219151773215),(743,11407237869474308),(756,2272414842472903294105),(760,25144671894),(765,1965401985063853572),(766,8213862748890262),(768,33215340214),(770,17209720637485),(771,151305),(778,1211069177261213453947433),(781,969428674005648034310),(782,25817546809),(784,16042292236455),(786,61182120),(787,13766485398046),(793,14869359047304),(798,4313266633564828810),(799,32132142730),(805,13216728019513),(806,8809134464526),(817,22962928639502),(821,13238136261078581),(823,31854774933),(824,14524822417062),(832,4265293523480596),(834,27694538374),(839,4439755275993698454),(841,7472853358531156),(853,30249676976),(854,2310108303677486623),(855,21246296628),(856,3429292678999256210),(859,12806295993407),(869,32927468181),(874,2310106995448637972),(875,13238136269230136),(876,6777925770117415449),(877,8325680102414),(878,8327961805343),(894,7444458510929656854),(896,26268040723515),(898,14250881662618),(905,1182775521371123118121),(908,26088128149),(909,4262817203522619),(912,1913118077396995599),(913,4265289222486057),(915,7335878853892539431),(917,193345),(918,4088820295309897),(920,207625),(922,207631),(923,4040582103040015896),(925,51730597),(926,8812405088662660),(927,215833),(928,6556821391173150),(930,211743),(931,1847417107871984270872),(932,4041778371691050015),(933,64334021),(934,36243501),(935,7890111706458143),(937,201509),(938,2310106167325256223),(941,166693),(942,28641167508),(944,64311461),(948,27291900075),(949,199467),(950,153383),(952,3825607232395179032),(954,59853357),(955,23395378831),(956,213813),(957,211767),(958,15969947823752),(959,215863),(960,49888915),(961,222007),(962,23129574037),(964,213819),(965,201533),(966,31452649643),(968,2310143831646960696),(969,204607),(970,2310106995455191572),(973,222017),(974,32945591468),(976,201541),(977,187205),(978,207685),(980,15102216357055510),(981,14820741380344854),(982,6633810580962841136),(983,12664283625497),(984,33611404939),(985,2310106373887389737),(986,213837),(987,26212352577),(988,17281662946454),(989,217935),(991,4263160532183048),(992,61170341),(993,81556),(994,14539266403634198),(995,15207769473322006),(996,1182791562897739508250),(997,1182720738959646029343),(998,7083676930625537058),(999,215929),(1000,208745),(1001,201589),(1002,10492441102145579),(1007,32805857988),(1008,20217631100425),(1010,8174891275718697),(1011,539356967590785183143979),(1013,5851883828957705),(1015,44106280),(1016,17620690885289),(1017,3843905800868813977),(1018,13238136261865001),(1019,26875056681),(1020,2310107887193848857),(1023,217969),(1024,4439367835568378503),(1026,2309344500429298928772),(1028,15721588245),(1029,1182793535769634971710),(1032,14321486192143),(1034,33200091784),(1036,23801711241),(1037,59091664),(1038,51304754735),(1039,30654171797),(1041,15487836451497),(1048,51302138415),(1052,17209720658069),(1053,2960444330364965),(1059,13834958335660069),(1062,3573301691450724487),(1071,26088928927),(1072,31327604873),(1078,31854776485),(1087,5840366359381545476),(1089,15416541872689),(1092,11971014608316948),(1093,515273876609958972247558),(1094,27694553231),(1095,5280754790071274500),(1096,665021086242160251398),(1097,41759316),(1098,33737500306),(1099,8354394077223051),(1101,15691842407049),(1102,17209721459866),(1103,32946901716),(1104,62769838),(1106,33611420826),(1107,4403828865601927213),(1109,8318034482592301),(1111,75923),(1112,59089089),(1113,7438218999912997),(1127,942587290595264055817),(1140,4618171372370163753),(1152,16386971770940),(1172,2309849608791141465743),(1181,13238136261079093),(1189,25814978609),(1196,13287601299103),(1202,21381067406),(1207,2272847681100185424025),(1211,28368791186),(1214,25144679071),(1217,27824829063),(1218,13837355266710),(1220,28639834772),(1222,6633810580965728329),(1223,17205822317727),(1224,67233940),(1229,67217573),(1230,4511213359162536584),(1232,13219822910619),(1235,87717),(1237,8178194516619912),(1240,2308944878365339161),(1243,9293627406422532),(1244,7894105629704243),(1245,26223078430),(1249,15490522110117),(1252,55405747),(1253,33599605397),(1256,16447756654218),(1257,28639329439),(1263,13352958760068),(1264,11759150178277902),(1269,32136864399),(1270,16037454372007),(1272,1967268544432590345),(1276,1182775522677465837588),(1278,26213925441),(1280,7824836412650645),(1281,27295046827),(1284,1182720738959646817339),(1285,4511922617346582),(1290,27017947271),(1291,6555859303554600),(1293,28502748312),(1296,1088140022896589839086230),(1305,6132946891992628),(1306,4263642640181780),(1309,7259959074774046),(1311,4620071603609303087),(1320,1182775521852833964088),(1327,16448965925035),(1334,64345812),(1335,1958964517782580133918),(1338,8385998717784711),(1339,2310107476888678447),(1342,3176525669672703001),(1343,81541),(1345,56732293),(1359,50953375),(1362,24878067764),(1370,2310142179021192239),(1371,13288006049453),(1374,10911423485725718),(1376,4185826495331068464),(1380,49888910),(1382,6556823255275551),(1394,24206461151824),(1395,45170326),(1397,8811376984815263),(1401,2124696457003528163972),(1418,28639063705),(1420,1182721196700620333118),(1424,65635999),(1425,31863707274),(1426,8812405492381362),(1430,151311),(1431,3465319673178121749),(1435,14663336681119),(1437,17622435721897),(1440,2309849325800975316117),(1443,2143357926891024847368),(1444,25683385492),(1445,3898195765886259332),(1446,4403828866153793674),(1449,2263913103147229590165),(1453,1299467443392221702),(1455,1182775521852830816824),(1459,59091649),(1464,13218607067193),(1466,58818689),(1467,13217506286633),(1470,4265433515727416),(1472,64327877),(1473,16865318754469),(1480,7296517979840132),(1481,24206461153357),(1482,100012),(1484,8178677567555720),(1485,4618591518413066812),(1487,12393708110520397),(1488,15418168782906),(1489,9019453372170293),(1494,15418974089240),(1495,27701330513),(1496,30117241423),(1499,26268051733563),(1500,30115183668),(1501,8175853869495859),(1503,8316592178887725),(1504,30115183692),(1505,3428939870628241453),(1507,2365368574519478876717),(1508,7858231926880297),(1512,12530342776463),(1516,108184),(1517,13219145481783),(1520,13150433142418),(1525,15348110280749),(1527,4511928658193945),(1530,4511719149042702),(1532,31455797931),(1536,27831131807),(1538,16247773284397),(1539,9020073733338250),(1543,13287603134125),(1544,31870273708),(1546,150281),(1550,2310107476888678431),(1554,17618139177135),(1563,31317904009),(1567,27694538377),(1568,16036111405223),(1570,13352959284358),(1572,4512197902166481562),(1573,2272847611142675662896),(1574,16383207117454),(1578,14594482204312),(1579,67485376),(1583,33199580821),(1585,30106267768),(1586,11795577138084911),(1591,46484105),(1592,10281059184822788),(1598,88199),(1599,20081801185813),(1606,4295286025266943503),(1607,1755653242558547256356),(1609,8390129547567212),(1610,16386429344305),(1611,31329723048),(1612,24870728329),(1615,8316176096614425),(1628,13766475698740),(1629,4185614698131509797),(1631,2996169743513440806),(1635,4295601049061874729),(1649,8174891812573229),(1660,22588495497),(1665,3212767088782106662),(1666,32808217284),(1667,6903670653176275999),(1670,3429009824099616799),(1678,3176526907431739439),(1683,4257390680574286350),(1687,16791486146613),(1699,67226309),(1704,189281),(1705,31871060013),(1711,4185825808144715817),(1713,32132914319),(1714,13288005787801),(1718,4620001234596689965),(1721,27026076295),(1726,55937177),(1727,15488776748697),(1728,4168023892954000530),(1729,49901215),(1739,32140284584),(1747,8425176207549101),(1749,9023990740877365),(1756,109209),(1765,14868143214727),(1772,31331558025),(1779,45154860),(1788,41775298103),(1795,2273370874297187904661),(1815,61180553),(1835,67229851),(1846,4617890172271352362),(1848,8316592448919611),(1849,4617890167421950501),(1858,17205419663021),(1881,25952075406),(1882,51304756783),(1884,17616928309313),(1889,26749511816),(1911,4257602202076471341),(1912,8386548874665013),(1919,28494606482),(1928,10280714513697289),(1934,50633666095),(1935,15415751233567),(1936,15415752863784),(1979,27690344070),(1998,25145466541),(2008,10280714513697284),(2009,32528492181),(2010,30646815381),(2011,31586339477),(2012,33612735627),(2013,49888918),(2014,21237908033),(2015,30115183736),(2018,3356811769602137128),(2019,25550470806),(2020,16661983364269),(2021,32944540872),(2022,25543124622),(2023,64084155),(2024,41757838),(2027,16383070510219),(2028,213845),(2029,95892),(2031,26078940292),(2032,16311525660298),(2033,64326293),(2034,8424900260371610),(2036,17271987721866),(2038,16935246204054),(2041,54104145),(2043,63530651),(2044,10351220562611727),(2046,12806297311397),(2047,32529540757),(2048,203557),(2051,31327619716),(2052,32932193938),(2054,14937676148390),(2055,31854774916),(2058,32805046932),(2060,61167781),(2061,64316069),(2062,64313509),(2063,33604335282),(2065,45174949),(2066,46485157),(2070,32812947635),(2072,16318115456154),(2073,6837263969882756),(2074,32928516740),(2075,32928516757),(2076,51728549),(2077,44124717),(2078,199463),(2079,32932193941),(2080,31455795371),(2082,15828877659791),(2083,31332585639),(2084,31853726340),(2085,31316855428),(2086,8283611403474586),(2087,32928254613),(2088,32677678254),(2089,25145463962),(2094,32528492167),(2100,13150296821903),(2101,16105367754383),(2102,63822508),(2104,16104159270543),(2105,33736451730),(2106,32931145362),(2107,45176452),(2108,49903274),(2109,25550480045),(2110,31869461163),(2111,17273598334602),(2112,25012299413),(2113,31319215759),(2114,17006251835059),(2115,25010198699),(2117,16311526185131),(2119,62223531),(2121,32944540840),(2122,31871062700),(2124,31870799016),(2125,31870767271),(2126,11567326368388),(2128,20218434833935),(2129,49114783),(2130,8177645703238280),(2131,13352152929414),(2132,10492576929961482),(2133,55915673),(2134,211839),(2135,196449),(2136,31860293291),(2137,25952075418),(2138,15487971180185),(2141,8175433353818161),(2143,67233979),(2145,16447352950406),(2146,67233947),(2147,25953123990),(2148,12806291751487),(2150,24206461155401),(2151,50687647),(2152,13288006053552),(2154,13238136269738552),(2155,59093185),(2156,62217387),(2157,45162116),(2160,196473),(2163,114385),(2164,32140282028),(2165,7860431464978981),(2166,1755761603414925012533),(2167,7860431487017005),(2168,45159561),(2171,6777925770109284405),(2172,3470297994296363876917),(2173,193365),(2174,16452052139151),(2175,28636704409),(2178,60140233),(2179,6777925770110070825),(2180,30118814285),(2181,196465),(2182,31865277060),(2183,13484425394298928),(2184,67224217),(2186,7613041099483272),(2187,67224280),(2189,51304756791),(2190,64084123),(2191,33749059778),(2192,6904022703862214704),(2194,6795936312805322800),(2196,62236869),(2197,33200091796),(2198,5588619561984085017),(2200,22588494470),(2204,3897946378871049348),(2205,25543128217),(2206,49888921),(2207,10351428197436934),(2209,17209720673429),(2210,14321487261326),(2211,28506688137),(2212,14321487286926),(2213,26267105918011),(2214,26888712329),(2215,25140472974),(2216,13764335571590),(2218,17209720658052),(2223,13764333998724),(2224,17622037526188),(2226,48053902),(2227,59089097),(2231,1182793253674836061721),(2232,59871429),(2233,29851489467),(2238,8178196531218568),(2241,14868144796296),(2243,41759374),(2245,26077105284),(2246,6837815472627332),(2247,55677125),(2250,14866129954951),(2251,14868151087752),(2252,16383207118025),(2253,67229883),(2254,6777925769841634869),(2256,4259643996797229732),(2257,45162121),(2258,6633809683578380335),(2261,32946903764),(2262,8530729728574633),(2263,13238136269221944),(2265,16384415342282),(2267,23800393865),(2268,1483949446017396906406933),(2272,26268050947119),(2274,27025822361),(2277,54363835),(2278,50633668151),(2279,4511930268806681),(2280,128660),(2282,196407),(2284,51302924859),(2285,8809381025897114),(2286,59081369),(2287,30254925972),(2290,1182774358907616520724),(2291,25953123993),(2292,25550480538),(2294,48062111),(2296,1182775520544470100500),(2297,25012240959),(2298,13081845249156),(2300,59088585),(2304,5588725115503012377),(2308,16383070527115),(2310,26275301355579),(2313,50631836219),(2315,10911423485731862),(2323,12803046145588),(2325,6977933679333511),(2326,28368253588),(2328,31870769320),(2329,24206461147721),(2332,2254762350482360162346),(2334,6777925770114269721),(2335,25146777261),(2336,14663325914246),(2337,2273315703342694476946),(2340,23395376773),(2341,26887647849),(2342,3897948511188619396),(2345,1182720738959646815775),(2348,46487172),(2352,16385354601614),(2353,13766487773828),(2354,31865277077),(2355,26268051731999),(2360,8346679073872457),(2362,2310108438563416601),(2365,7894104549654047),(2367,32927468164),(2369,12393708110519885),(2371,25012239903),(2374,13288006313114),(2380,14937676148402),(2386,13288408702633),(2389,4265288415604249),(2394,14936870577318)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28077,get4 s28077 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28077 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32f97153dec79e1ea96d53d3c82a20b9d6d3d1d8ca3314f1f362a3828708fe93c3c04e036982a0e64ee73689d8d3b8d25615492050e9c77e0e94ec33299f928d697313abcd529384e4f3938ecd395c786508469338b8fea39586913a1c55a4188786890428f26c828d21fc07a21f4e7333a92d1394c35e4674d673718d6531ecafe31e4b972e590fd2a2ca722a2439b01383992e7c0522e74e4b01ea00d390c51287e4e0304d912d37dc0625794dbf08a96a535ece123fc41db29f81d935ccb2a4944d671e58f91358cdd25924d4f39d938522ccb2a36688b11aac6aa5954d4304299ed34bc7861dc9615145c786388855a40e868289043fb14583f934ad4c621994c92d7cc262d74d1b21994f533ac55a4964ca3185951d325cec21254c8f4ea86824f14c470e29b5d2fcc5664814bd709981660114bcf36290612efe07a3f049b726d93c1155cc221554bab043878d227cd922274b9b93089dd2e4cb0a3794b7b79384666e649571038955008c02211049572559d1117fc5e217fa35d2dbc10a6764b57006a54912ec4ba4d14aa71e88e0117cc1322c5412f02d8a6a2c585f204b4aa32cb85aa168939235395d50d9c71a0d9806a8244a7b0d89c6928cd9ee6f483927b74a1b32596e1282cd3e3674a0701da01e81a8df127dd9b2115999124ddaaa1129a99246dcda2468936766491b739844e6dd489b226891a27d844e11a9b4527ddb6a1179b29246c89a246846e77749e3048a11e83f8de926ec9122e2443b0488439266cee24f34957845843637a49133728d7a3794813204a4f61e7947923bc4b270c4887000991613697b9216cb76366a485204e4f653547fb2b1875519dcd6219d8196895478f38797251d9d14a86b420b1d9820608299951d9d9360849a951d5ce765c18fbd1d0cbfa31146cf0e59ba919bca7229b866d1b2c06a0bb468f29e866d19ec18a20d430f186830d0d1cb4a276418b15c857a0d1867a06287ba1a39e4225391e247a8fde07a91fa481903a2a589ca857973d1b1c0e2482468f0d1818a1ee882e15c857a48291e62ab91e247a8fde07a9e3a335418b0d1882e15c857a47991e247b818a2ab81ea3f79d6a4138f9e8ee917648286b649d418b15e867a0d19e424818572062857a41b868e07a8a962c691ee1d88fde4828dc636284ce405468f87f8fe51a2caae88881c519ec67a0d187ca1f0857a1a28fde47b91ea2ad91751a2c5720d187ca25a867a23787c220b818a3e18486123a10237a8df23508d824508cc2778467b15e91e5184cb76828434783d834517bcdd211d8739135c72e8398739133c9ca47e44c324389d90d1c57a479848615e857206284ce17b84d60d184c21e5950d17bd512130834613544cf133818a15c857a17b920a1848f020d185a219e953a1a39b9e1719dcd19ec67a443953d19ec68e8764613062857a4828e0e15c906e46a91e247b9d6a38e904e79092063bf8aaa2a8813619791ea92581e62b49ae6853823917bde466ee861217b85ea7aba07e6b746137919bba16e9ded133c18a20f43473c081f60a7885a6c0a089062c4ce20c8826062857a15ca2222ab943686b8a5e2988a662b28b4e3798dea3298caa2768d822dd8d466d3867a822834626980322c39dfd133c832209818a15e85728888aae50d8b0a2c48b4a88b8b4e8598a5e2988a6613344d750b9f89133ddfe09e80320658eee276867a86189a5130c79e1ea9539062c82615e857213091e213386ea89e8189133c6d6790a14613344c315e883220984d61b5a19e4828e1213044d7135857a1ba44d7209a27a15e84d646a456b3848e1e55f44d715e920a384883215e920a47991ea075941647b848e8cd44c31309e422d28c4a3139f1d130de422cc80e247e418b135818a54344bb4d288664d440f31b780f208c44338858d29102cf4632843f735aa1ee87d8a190f9da0a40f89550f6d75a0f682b20a991d50f6d2ce0f2c2aa47043c726189d90e6cb9a0e49f610d5cb6260843372ef83da30f43178d98b450a8d4660a894810b8c78e51e42d72f98e410b3c5967ff84250a8c7921e695d90a5c39e67b423f1569235083c5924f241fb27f92ed06be39603f41ab1478431062c7ae50840df23ca28d01bd92a6494017301852a0d3401312aa151000d8462c18b0227e89fe005873a1cf85aa18d87ba004983600097d22cf986601b80025f480760049836610880a27c89fe5e5805607197ca08385e24e6405729c8a56090401727e89fe16b801600097d229b8a7201d805619c818a0eda095015c0025f48b3e6198076004805660d401727e89fe16b983e61180025f489f200585ce2ce9871005c9fa27f85ae60f80025f48b3e619807600498360059842015c056012c3e28254017037979600097d201d801260d8396005a096012401761180025f4818a0ed98121858015062c01260d80025f48b3e0159865037c01260d80025f48b3e619806f0f980573449861012d86203180025f48a6a295a072615890e2349525) (ReplayFast.packedGroup 6 0x722458b26a99ee013891e3ac8e621628bba1a0cd0e7b7458b01e99ee8b8888a22f8ac2035808a02380926949c8a84185028528d090b9dbd22e899ee01388ce2508b9e2918f4a0d48a320d7838a3ac9c8a7968cee0b98bfe7bc8506620863a8499b55122c44639d447b2f2848a44d441311190310afd3d628f9a5272283622d68ea20af43f311ea2c252fa1169049fc10dac9ca27392d50adcbc68b841cb32b8c762464147694a10672240d30fc88f27b78d0e7b3401703480160519906642a2c207282b62d2a336766a22204299ee10483820da839e6f49c8a7b78bca3104413409a3367668422744844609786f6374a17e262858a1048ea10adc1ca108849a1bd848e74484468889eea3ea8ede8008b4a111810a67b84866f4891e3128a31072d906642a2c2888825e1bd84460729d9a0ad9d128cd8b4a042902667b8dd285f84123a8898a6f48382162dbd20af97027ae4413641990a2c58ed61049a52264897a154def23419ecd13fc7f615496ed0adc4828cd41cb88885862d2818a0428c4a1218a31052c12209141470348016051814a15d9849052c2b60728b4a1a04147034814a051967621141470529d9a00580d2072a22216291c239c895605192c1052c01603481ca13f858a052858a00580d213f81ca1a0caae8c7876e7ae458b00582b603444ff641990a15ea2c1052cad605f814a69442b707282b512ac8c64c942b72d28999072e222097a22e2d38a662af8aca09ea31e8639f8e8a78be204680728af813e67b9eba641990a2769ac625e9ef21c981ca74440d31628016851801616284aa34a80d209787da05b84227e684d5034c2b612a844624b89864419d9a13f820205580d279686821ab9709034c3520fa83d20fb83ba67b9bd27b79c8a024804e0e68eb239880d113fc6aa13f49870ad92cd24bc58624b9d990adc4aa86786860ad857a8f386e91aacc8e1a586a90c4cbee027831124bcbf24b3458b34691d512ad906642a2c10f1d2fe26b92e10a5c44616240170a59906094801688b8b4e8888a662af8aca09e9f760a4a31e01c811a7aea2be40983c604f99ee05b8d727bc892e7448986072c4aa0729d9912ac4aa49281ea2199245261e19e2378fe25e8947d24bcc8683541cb1118586121848e0d49bd27ba891e3398ea27b7a07a3b593da42a40170058d29026d7625da89c65de40170a5809a60081ca7b3847202680164b3910676685868e28606495930e1af8d8a3a144734bc89c6196409b00581ca7b392ce11c816e8c3849a256825202689c64bc41cb00589e622f898628a816e8c39802126895a094809b69499020a682924c387620728d8a4688aba4ad929a8ec904e3e78efe3d5809a24b4a2b05ba30e600971e5b793ea2ad968524bc1d21a98a2a3fa957a305892d261c016094847207d8292298925511cc7e27ac8d2e3de961d005cd2a347a19e0059ece1818e8e4ad40170948e0a86780167ac8f7a35040172378cc27bc8986694829207c801672284ca12c9d1276694be11c88263f181893a3d29a2ad9279350d6161e595fd347cd1e34ac9de7b3a2124bc4d1f07782664c190ca6224a634f58cc27bc48c73a393fd052d1c2490814a4b1476f1db88c5266caae8c79eba888899a2984d1b43f930d20ed65a054429742e82960f6883a1db899b0a989451dbc76e4b4483b266a22e2ab8b4a20e8a9221e9eba34a8d1a1af8d1d346d502346950934acd2a5344d1f1dca3b23718f224138c1e3e794f249d948d298d1ca07a8866471499b2ab8ff1255d3e603893ed251d1a6038919520ecaae2d2887a41044ff1b99e590a5d0fa42e8b4a88b8abe8c7829613f894620e8955251c9462d2a22e2afa31e25596763f89e5a084a29a67b4957312810a7b797361c280e24b949472d2a22e2afa31e7ae899a25189563f88c4a7b7870a038941a21993fd255c95606949474e080e24e344ff2d2a22e2afa31e7ae91624439e5a40f821267b810a3f8a2990a5cb4a88b8abe8c791623f989460a5a50e7ac84fe2d29e5a355821215d8d4113fd04664b810a7b7973612ee4964b942972d2a22e2afa31e7ae91622998a62641990a26687a27ac82967968d5613f85763479c8a12e83767b742972af8826411992e766810a12e82967b7494788b8a662988b4a1fc9eb220f894659d80e23f64fe7458a22e2998a622d29906642910e20f8d561fc85763478fe5443e22e2d2967664b8fe543ed0ba47592f203898c542ee22242e419f0678b1542ed0ba47590fe7df50bb42ea3ba43e90ff03892f143ee3ba4c350bb8ee91d542ac00e722506f2799ecd410deba40fd32a4cb88664c94ff32d2a31e3fc50277f989da7b3500f1dc91bd3fcc8c67ae4fe73139edd3f6d9066428d1e1c29edd3f4d4068264fc77969bd2474838a28f99ed2a9da524f59ef1187dd4278d9f221879cb1231d4de53846cb37188c64128aa51acc4467e78dee83f8899182c6ca0bb807e08c42d30b486b21824307364903a8ea830526dccbe26d4f93)) (q (ReplayFast.packedGroup 6 0x6e6440b655835a673439b0e6840a792835a6f044c713184e10fcc3f27b444c71349a261319a31134c4de1349c31154d956679845a666452f1469b7e16f9a71146c5ba17a9ab5138da4a71d84ca73f440b102839912dd8fa046824a53f813d0e1c3867b044a71299bc265583a26e644a7129838a0e399e1129de4a0e499cd106dcfe6ee845a7a9440b0dd83626e643f36f0845a74143b7687845a68c439b71e9b160e39c690e1dd021169bbd0dfc64a1f9436f3ae9f9628d402393f802232542ef1149ce90b9ddf66ef85d26b842d74ef9fa10b1c2c668c849e68942c712988ed01ac06a84e41ef07b867108bca5e26942238888b4a042400f3b5800d072e14e8c541731199ed1036c4fa320808d034c4460ed408f11d8f19007c4460bb40170288105004c0160238012036801e11e9bd1007d90a64180da1238012018813e0459ede049811a09680d27b3801e0da83568a49fc9007c01e7b341172ec8e01034c0da1238012018813e0469a52049a4b274485463248b32641990a26a9bb208880d227989de7b78b8e2f09a8e22fa4c27bd9eba32c8a3e0179c8a2f99ff234c8ebe3b38ff63a98f423e89fb263898fe21b911230b40db2cf80120369ece018811683b891a051c9ca489411700480da7b39bd276681163489edd045c4463419ef204583526cb41170da88be71781467ae40db6f49d9a0188c922cc89aa6ec9ede0e1811683b813e744891a044811a0369a527bc84a687489e66a388be05c41172cc9bb27b7838626a8c92111848274480da7bc93d62799a5222f88f2129811605cdeba0b190762918ea22c695ca3b58fb21068f6a3188951036dbb233f9edd004cb3e00440d31238e0204f401f33e9ef1004c0d20079ece004848e641990a5ca836a242807a2f1852e8aa88aa88f40d30079ece67b801212399066428bb284a8e0281882766bb82062cc836a04f860601e8ad223a8905007d9ee6f4804e004848e1518c922cc990664289aa1aa89e6277835622f88a60fc80d27b7801e32c8c6a8749a8e7ae890e2a48cda1268506722837e34c9aa25c9401f67b804e22f88a664299060fc80d27b7848e0078bc26a39ef63799eba2c2a4c2046813e01c9aee63f8eb6292401f229848e641990a3808cae04fa06224a801e01c807a09481723be889679085760f640d312399066428bb2874a12a7bca06224a82768419aee722947e08180921388c0e03640132cf99ee641990a00480d20b5890a215807a8948bc614b88aa22b9fbe81889b9034dd9a6f48bb20b580d222f8bb27b383821338c32154a1d204e81467ae885622289127e441472728a45004d9ee7669bd20e08b320049ede27988be051839a111891a83b8c7601c9aee63f8f3a7bd41470e0804e3ac8e624db8cfe2a940136f49d9a2ec8012034c44607240133929eba2eb8b3227988be26a83820138c9278890762918ea23ac8b1a572a07a3b58e623ec936e3da9a5225493d62499ef200484b67449c8a146a1b1023c01602381466379eea2cc9bd203482227b386822cc9bd20889ece018a4b2744845a2e88c5a7179eba01789420da88be1028869088c35201899066429bb27b7838e0d89e5a72282228db80aa08b810618988e60afc6562a340d37ba8b320af9ece0b584ce0af9ece018a4b2744845a22f86860349eb90afc06292c9d121169bb27b789e623c9eba0af8589051deea766808e00582e60db81451a1c942291436f23f836d0b9c76e0b5c36a7b3408f02380760b984860b583520bb42d767b9eea3e09ede121807692c813e744811a3169a520b5a04a72284ca4f88e767ae42d747783aa0b59c890b9c08e01d99ee0059d9a0b983520e7a0967b7447f111a0310ede33627842e77669eea0b9836f3449edd0b9deea0b99d9a01d99ee2cc8e4a7ae805227988be0ed9a524db8e5e3b5836e11f43b72cc99ee27988fa23888be3929eba01480764f59ef21a19c8a0ed96951a1c09212d8eca39880d511fc47e744408f67b9eea0059bd20239d9a1a1814601384660e0891e3ac8e6222f936e6948b324f58cf27bc4687005808e005876e0b9dd9a7ba81473459ecd023dbd267b9eea641990a05184461169d12048808e0d788c9023deea6f481461169d1204884464e89ef267b8b320b9808e7b386863399edd1a1e4b201e9eba22f81224e89ef223889de2318ed2843857e16089a60fb868692448c713d84ee6949c8a850908e3af408f22f845a744812211193a27bc804e641990a26a88c6694808e0358e5e81ea142232dc8a13b8245231c1224e8a0e213d8c8a8cc91190b9cb3241b81224e89ef233b9ee9051dbd267b804e2cc82e67b386aa24781463ac8e4a3989ede23188be3399ef24f5936e69448c77b3876f2cc89e51aadbd267b9906642835228c835e0e29c8a79689de2798bfe64b8a8a2298a8e19588c9051deba7b38b3267b89e622f81467b796b60239a524f5858b3399ef1051d6b6023809205142e76f499ee0b99eba162835228c835e2eea08e) (ReplayFast.packedGroup 6 0x2aa8cc226e8e06415810e1e3928d263c27e28c82aa264898e19e499309f82222aa81d604b818e36281365a489922c789ca1e3901658c8fae2ba8ae232c8cc232f8e8a3e2828645f924e223814285389a26b989e5264c1a246581be1e6926d263caaa3fa891240b8baa492495719480ce26b929d22ecace039a14d1a7c25e1ce44bb4aa8ab649b40cf1b1869e3f88c4a04b80ce12e9e8d0c1c12e19e883e383830521ecb1e27296311bac8ba855467b04b8679033c12e1b18fe21a780ce2db46c704b818a211456b04b85724ac428f4bd828e4c044433f48441127c4268408595039c0e66e5422308891b21ea89b9008c0228d043431b0869e4a742e30b894d60b896161e996d50bad18a45f91a61e78555088c7ae26e41932978a860904187257887a0d0412f0888f86867818604b801a02086de15e96ce168819221088de1f381b604d867e189849e37c82ea354930e4ad91a29559299127c13a04d82522cb8ca61249b56377964244e93be0b58bd624c42eb37c8dea7f18a2237384428d083e20eb83de8be836a2799d2e76c849e729417b1819196462817a4694193088813a04d882a7dd819237696424ef41933e1882a564819200681b615e813a061953e03f8b828d0412f088a19e1ba812e0888f868678b2e061a27a25aa3ba8c381de055822a08985a220a88261f393365e882ea0668fca481412f088a19e1ba8b3208882523e1a19e2cb818689e896a8c381de055822a08985a220a88261f393365e882ea5369fc6066a3428be8fca32a8dde0da89e615a8d8204b9922197cd3e2a342eb3799b562c0895615a42230ba8186088801a1b480825b3865e1b1487b2ad8a3d1b1d1be45c86262ad91b9197d8c61898a369438d8a5d08aaa0aa84a3181898e4654223088865e5b3a1ae4588e3a2b2992e21e91aa47691ca07a84a2471465f088867e47591aa47691ca3878d8a30889ca5af42230ba818619f865e2cc96ce86b916238e8a922b2992e088887a26489e247e8fde1b149e3278868623f49e32618e1260e49934ae8a3a4aa465f0ba818628d974218998c67908aaa1978b350bac13a8ee86d61b7818619f89e226482ea52796c628e96a90bace1e49f925e3628aaa1e482ea50947931e4926e291c9ca26349938ee899228d4a3f52e970a5bc8a3b38480e128dd30e28cc62628ad0fe47549931b786d68ee89e219f899206881be28a8e1e4a78aaa46e865e47a4a2b1648a321e6c6261e64993168827a2648d5228a8e1e4a78aaa46e91ea3088d5928ac67e1648a2a28cc62622991da36487966834a2b2aa8e1e8e6a339278c95e2789261257c75a25749e338789e206881be4ae879a54e8b525b449e3168867e09e899235489e23648d8a5b649e34ae96fa4aa499388ea092697498f2c7941122ec1be21d88b9257d74e3a494d510ac592364842905ecb1e05e48ff07a92f64b989865a348bb50a9fbd168e10245785a122cd7264aa479b36a81e91d6ce125d344a33848c2910adbf218a42e30b894ba1e695fd0b8c7920b8426f38488fd066c4a244f4187374825e26489e2066873a11d8185066c7ba20a96928cd85a6358418721081ae37489e2097873654f819a351873a10a899226386f611187f638e9fb60658d967d9813a18386d662a864218e826e5ec8d7e288808a2e28bde22c88ba05f87322778a8e061895e0c68ebe3b18f163c9875a63a979278f87b5257d82e606983225797a9278c25e374989117ccb268fc85f10d0d41e39b93310cfc3420cf8b7682e49bb48e87b246e49af46e80e24a3498f0978dd21b49fb694685a6624418f263818d266d97254d8c265a74993374a3b50c8c16a22d8321261e4963fb492748f923a2499259255cfca2fea13230f8b668d0495322a92ad229e41a4ae443729684351dbce121db471f229871d251ce2a3d649433888e8522ace1e32647071a988a9040c1021c1451b1778519137caf231e43b30ef84dd01ac3b201a419320a81910fdca9e0fd492f0ef8df504bca7604b43670d4836503fc16e03fa319249c6a20ba49131ea8f1d233c77223349071b0a20d23fcc225f74437295824610d8f6122be19222b465f308865d07be06607b48fb142858123cc13e8aa811a29c9fa11dec77a4ae48ef07986da08e46cb09386c9239c8e646347071c196e123acace8cb48e749986b64b448e32b3a305233c7a21e79471232d2862ad92651ddc7764b448c74b481ea35a92651c7c71e47048af2e188ad0bacdc61e582e918ccab218c48af5ed94a922acd8e89648a71e2900d225d1860a991b9222d1b60a9918121ac50e199476f1dc8a391c7c7a24a846ab46982a647646874b980ce46946532519171004c62600442bf19482bd14acc0614a8cd9014c0522e5409b5d780991a0c2524d0413325e813119cc122878464b3879531189ce1e384930d17ac8de46c45bf1c797c1162c0a640042c70b19a39138cd467fb8279137c06293144d373a9e4e1169b99102c40a65f9c69102c40a0d78fd6))) (q (q (ReplayFast.packedGroup 6 0x7e813e8aa803a44a46775fe97fe2c5465b884865a26f92f1196e2124ba422f88b822e042462338687461aba2428ec45ff4528b4514bdd566d785d676541cb072852d125c496226814517bdbfa7008de270145e320b82bd0d3c02a0d3802e02c82d504dc1360514307742814509fc02a54f41af81fa05a7ff40435e39edd00fc74e359402b00a85fe428402b010803e0a9906a432802a2158abe2249a09010c03e1fd802a2159afa4398abe6828892188403f00a88566be8f6d00dcda2770402b00a85e217b8b3243480e242c402b17f81ae09f85ee00a804200f803644290f644090f28ec8a9e4138f9e15c8305178c5fe42885e209fc1ae09f85ee43481ea4258a9e196976e4138f9e17f90a215c9085196c7721e59376428462343790e243a8dba43545ff00a803e17f45ef00a803e17b90a217fc0ce04f45ef38b90d117ac5ea205881e79345eb764880e75f45e34fe90c915ec5ce15ac81676042cb0b29d522059dc90b2c81e2039d550b0d71a5c388665c4427309c946e1e2960509cc7b21e194c1069c2c20b28621063e03a80a414706981460aa85e24879bce46b907a484825285990be15a9215051d17a05181ea178921e58a9216178921e05181ea253962a15e959a075921a0939bce486a2364138efe364814607a81be1c487fa09c92121648d660638629178c1a60ac82ae45e857b46b9126051c1a6051921e15e82b245e457b178857a051921e0698b1a17a9fb6068944651a946117ac5e2051921e0698b1a48c9fb6068946a05545e348c921a051921e0698a966f3a3b24138f9e15c921115ec14648782ae0694573362a1f1051c14615c9221051c57a05186d62b481e608e81a28e291de48481a62d4923115ec57a06982aa48c857a05181a62809bce4d685e262a935d178cd8a2a58dc609387a2933904a4138f127ec8f9e444a1ee17fa37115ec5e2051d21605181a66f39fb648481a236a9231051d2164868d920698a962c69bce1e58146504457315e85720698b1a6f3a19a3eba15a485a236486457b15c81a62c69bce8668fba3ff8fb27ec8fae85689ce2a59fb60688a163549f9e324857a1ef920e40e8cc24c695a515ec25e3549f9e7ed80723748e7910bc42e86c4573280857a1ee85ea15c875e15f45eb15e81a62c69bce8668fba3ff8a02006a1a2151857648381a6330894648c45e386791ad15ee19e46b81a62c69bce8668fae856921a933923115cdaca62a41a7069922d15acab6486455711a84527419d0e3689ce90afdada0af9c221179b510afc45611b9d4502fc0be0af451b1ce863682944bb1179a15128c4f615f420b082993e1178f5d11ce10e226436b2de9d6d0d1c1e619d86650d0d6c63a7949d0c1d0ee01142eb553974a5cb8b5e5ce428f2528a99088c36a11c41cb060818f14685e216d9a69042c34645840cf0338e0e063a3ba5b38b4a1b18fe28c7810a384868631288fd063c626033418b5d09d6a415810e12891c905ecaba241412f1739d51033c18e04b817a033857215a8d5647540cf05e818e072818a867817a434929e4c3a16a38e96ce2d280ce469418b063817a072813a0a18f86867813604b8222355a1ae458a3ba0628a9226a82ea0d08925088cd8a43292564a692f24ad82d61ea903a050904e5fa8efe4bf816649ea14e90091a105ec18e04b817a15c981e15a956e20d91ba47691be1d891ca3638aaa291417b04d82228678f8604e828605e90d249688a64ae92f60b58cc24158dc6272810e0a395ca059a48207a417b0888286867818e2aa817a17a892619e417b3628aaa08882862cc8f868678cc20c1817a0d0867a1d8a382415810e1e384ba4a3434330889120d094ee4a043073628aaa0688b32094a19e89d896a1d888da05596321e689ca4a3428706b90bd088c18e47691b22aa8d8a08891be75a9056043878e472422306391b23308556472822221e41cb04b91da47591b238e83061d8883d063c18e0a1855604b981e49692ba3309d6a41490563ff810e072930e355916238e8b4a151857a06289aa2618d35072c2aa469962a1a8418f06380e204b8286607924a09f818e1ec830628d418f0a1855604b981e06382aa2cc817a45f418f0a1855604b827e607818e04e962a07a8b1a3628aaa072923e92989ca49241cb2c68d8a2aa8b3204d87b2330963227381ca196455704b87ba09785ee86843074588e3a26a85561b141cb6b981c90a1c27e0a18b328ee8e3a5b38b4a255428704b82864c390d20aa91a60c1956e22990564bd810e272a46657292e61ba81e90c1d29e0aa91a609f925a40e905604387921fc830649f479325386a34bd84a307a8a961e34287362812e263956e09f8a362aa86a20aa828612846a34a0928e2c78f95128e50e09f84a25d04287362a50e0a181d62aa86a250587911a8caaa47b88b22488fb607a8f9e33592610a1caaa0758c221a88fea60e8f224068aea2b78e8a8568dfa38994a20a18e0622392ae26a9021263c27e2638d8a4a6923a) (ReplayFast.packedGroup 6 0x2ebce4e0c64a932dba26116ec35a16e45733868571146cdd214649870d4898512dc4b60334633384863100ac02a03346231dc862123bc64262f47871ac8a911e0d9aa2c98456302807665b456b50f9576038957108ec78a1e191b108dc56a79541072c1868207988ee08d823a018810619387812eac9f665244530008452113845e6294453621845263d4a270d89981280c36230d44d31348a026cc846e73d4a03115845e6ea446711997da601846a5fb4467119846211b98a5119d8f61199885270d15600098f611697ed1e3dabe1e389c21e5837a0e89b11270c7966af99520dd994121bc9c2280886e6524a03119846a65549c366e996211899e525dc2a646a486f11b99b11d0dc966f8835e67e40b304680b201141775e7979a2c540eb62798a22c540ab25d8c7d019c60e171806600b808a02a81ee714a56a36680a60718a022899dd203aa12677640eb0178bae0d8a27e3af8f4205d886d029c5c602a9c5202998ba62d80ea1d09dda0d891ee1d1874e03391f11d0cbb61d045d31749af20d89a8926cc1ea4af88664b048cf27089b24b6463b4a8879e49045db1768ba909cc8ce09c433f18e833d2eec1ba2078782249400f0038ea1180de121759f19176c6026fa85da6e0460318085d27874bab6ae9a761759af52e8c0fe0b54b9f27292cd2e5c2b24994b8b499878a46d4b77320843d264cb762649da21139d1d264c46a2644b777a99cfe1149d8909ac26a1f6a3d124cc0ce00a884514fc62664141c33e181f67e881b6070811a7f680b601144df07986d606c9b020d180ce510a532111c1ae2989ffd108dfb606c8dd20978ace19a8b2604d8a46108881e83a93925009f6637b8c7224c897a1378b76352848e0c880ba14f4163094a2768c38f8605887e1083c446083418f111818d2e1c44641c4717111a081052c44605241471c5814523cc44623c413f111813d128c4461284b8383d8145008c022051460b1118609033c0ce0514b7b111a1b510dc44610d48fb11188f92dbc44663e4673111867112dc44612d494725181452d7cc96051435711183552d6c44680e4b53111a10d06ac44606a4b3711192952bac4467f04ae31118f092b7c4464464ad7111a1d12acc4468d14aa74be81452a5c44683f4a935a681452a2c4463b44a87111939529ec44681a4a771118cdd29cc4468454a63111a0d9292c44683b453b14e8145291df3a0514a3f111a46128ee47e0514a37111986d28cc4464364a23111a06d21cc44621c4a171119f69278c4467f447f31fc8145238cca605148c31119f6d124c49205142ff11182fd121c486051448f1238145120c482051413b04e814511dc47605142f311182f10bdc4460bd457f111857d160c446160443f111843d1d5ccaa0514247111824515bc56e051442310881451cec0ce57346df72b8eae86244af1dfa42d00fc24e00f44038c3a27a03387ce12d4163058881d0f8c25e7ed8dd21cea3d286c85a67e742db8c381ba04681b201180b2252987e25a81de0948b2e19a8ace23886e20b6a2e62a3813262fa0a50b6d392829a1b27e7a09e53682da02384010f7c0020f7844e11297ed0f7d88611597d90ebc6b20488495083cde2083418f0518ace2c9827a3e19fb68e88b0606381e608d80628aa420f12594da820418f1f989e2061cf8622b405371d99de7a69ea24f89ea500ac3d20f883de0eb84461b7801a02086d239d9ffa2808d4e2818e0e20a8a16014802a06387567db8ac282081864dc8e8223082aa083418706185925d0418728884ae0aa818512bd3b212b93b9288d4a652b84af3079775014dd5677b9df266f9c5677e805212b8bbe3cf4a171b7801a0208a0620a802a1d384463539741230d74e09f88c1281c44628149e35dfa11e5e149cf0338dda3788e3a20c83560518b062be825209d89ce23d801a894898a84c9a5e671899a033a2aa01893561b149cf033a0da7fb49bb33d9b6d268de4e3689ed1264c45e731403700d8992117914e3b99d6d264dcd672f8da2732498f033857e20d4957033a045003e07a003402b00a93a522ec02a22e415f00a815d252c02a5c841ef00a81ed0b5c02a0b5494700a8ec103cc02a03c492700aa499248c02a4ef491700a9afd076c02a076491300a9009241c02a4ce466300a866114ec02a14e48ff00a8e3122cc02a92048a700a8915226c02a59b489300aa359223c02a8c5487b00aa271215c02a88f481f00aa14d1fec02a7ef47f300a9f91011c02a01147b767b8cf667847ab113a47100dddb600d9d7d1e6d9466c283726cc479711b8796675835a66247970e2835e71c475b38787591e4c792702845674c479311b845e6d0478f1e3838e29e478f6c583766e641731e39bc205c9d8d1e3c78e118846e76d478f702846a6d945e3113994510ec0ce10e44730338472051431f554955e0c7955512fc49603385e205141fb12f985264697bd067c1fa06745bb16e8ca11bad7421d386c735792791a8c38a669467b1ed8f26399413f)) (q (ReplayFast.packedGroup 6 0x338ade564873201f827a0a7a1020b88de207e849e48d82a222142e335b81f10a7c27a20b883202582ba83c80ce2b795921cc898e38e807e13797b20b886660f081fa0fc829e1b18ce677841fb3768de22e1842607e92350b8c44609e42bb2f580cd0a7c1f20548c360a084ea51d429b2c3897a0a641134508ad5023dae6207407f2cf80ce01f80762db888d01fc9560ea83d620b88320338a2201f808e199a01a0658c661228fbe071408f023882e033811229c872d044c82e033807e0448b7a2294113025829e0448e3a0b84113033807e2de8e9a0498e3a033808e20b8096044429f25583aa023809620b88320338b3201da0f209f8b6e2de8e9a1fe812609e8a2237b8dca7ff866635b811304491423ba411302e8b9a7459f0e1179e9d023c096033808e03dcb663ba40bb26a865a6268221025ce3a20b809626a80ba196816e382829e2c3a28902ece3a025857602e84ce48140bb12e809602e857620b883203380f604482ba0c283fe312835a0dc83420a0836227291d5044c4a2044434326a989a0dc82820d0435b7259be20d69e650dcda46688835a68a434347389be475430b33b8c9e0c283420d89b266f28372117996619c9b490d8c4fa14481f205482824724343116846e0d69c8213e9c310c2c4d20c284fa11b9e510c2c4d213e9bad044cab204442bb343821a13e830a13440f70ae809626a883237883421c482222b48a1203d865a88689010d0c57628f80cd0aec5760338a3e02580ba15d882e20c80ce6318c226af99f2181875e1b08aea10d409715d882e20c80ce02582ba28c83622da8bc238e875e0d04363025a0fa03385760258a320ae882e20c8a6238e8de283c83430b3827e1b142f70e391e50aec09602e882e20c8e0e38e8de21c480ce15d82f60ae8a621d782cd0aee27a2fc8c9215183420ae88da32c8d32401810e5728be62d042f711e82f608c409712e80950c3cd3a2eb421b0c39baa0d89c71025c09602e857620b8832033821a19c878e24e875e5fc434b2fca4b1086ce3a025882e20c84f615da4b22fc82190c3c3760e39b223399b25025ce3a03380960e1430b0dd838e6c841f31e98419054da4e0ed846e0d2411304484d1025c83203384d202e8576277895a0258b7a2ac816e2fc9e42044c40a1e583b21e683721179b21025c0ce2db883213480ba15d882e5648096790a262129840a117846e1e64097033883213480ba15d849a20b8bf23a68112054809607c9cfe1169bb907cd59207c9b16687861a0a08c9e1d7834652c41f31169a3270c82820d68c9e50e409730c9a4e6f19c7e0a0835a186809620e8309054c20220c80ce13480ba126882e1fd87a605485de115846e70e835a0c3415320b80ce1e988322fc8e9a044959213480ba12687f60d2828207c9b226d1861a02586fe19e815107ccc9e1d794ca1d3949102ec83203384ee141850202e8e3a14781f22fc8e9a049a4c22e6865a0e1c386154845e11b9b3d154dd261159bf907cc51e15d883207c451f12e8e3a02e850213b857620b883203384d28db959279084a632798c61b09195129cc3214784a611586a1147c5520e29bc512ec076033857600744a70d282820ec821245c43b3651845e658434b12e9a4d086d59279041f318280cd02ec51e140857620b8832033898a0d58b6e38e8dda84d81f20d2821a1299e422fc80ba0158a5a302421b0d5a36e0ec80f608645af3768b85147c51e16b88326b98ad215d882e0338bf20d580ba0d2821b086892d16bc3b216b42f72f2807e0bd45af147883208c805615d80ce01c83563a68dda02e8a5a7dc421b298875e3a68dda06c821a16b866d086c21a06c9f7216b868d02ec056090902a3198a7e02e451f38e851d07cdd660a781f20d2451f14784ee20b80ce83c86e9147c50220b959110ddcf279284562629ba5042ce3a1488436033872220fa22e2d28b4e0428a5e276851e13447232ab801a14880ce15f8b4a8888b4e2768c4213e8cce1c89aa62f0a18a1494c430338b4e2d289da2ab801a88b8a5e148857e9048e9a01c827a2c389a61288722298a356862492b5dd9976647452338ea22e29788422d38b4a03389da1478e12246451f0338bd610e8522147892910dc67e3558e3a10d4c3774f9ee21159c191add2361ad93152f5cbd62d44c331e99ea52e4cc722e4443719f810a10d4b932e48c2f2f09aa5042c0ce88b883e0428a562978c0e30a89a614284b530acad61439141309c50a0924c0f2c98b0a1e4cb0e2e1827910dc67e033843615d8b4a20f8c4a13c83f236982bd10dc67e1c880ce88b843620f47230338e120af43f31e483f110dcbbe1c88435149c52609e4c078ee82952fec03a0098e991e9c7a611784566f847a76ce846e74742a348d82a252187a658f4bf3018807208c4a732858b6a7d944730338a7211c452701c85263a64be72aa96c12f8c0e25a240d303480cd2e5cb325dc81562e59181114c3de2cf84512f5c25e2efc27a2edc07229243a736483a5) (ReplayFast.packedGroup 6 0x36410b02e80da0aa905d02ec0ba42780da04280da419a30e050811242d896a22a81e902ed06643380da2aa8e1602e411343380da3858aaa41980ba4278112417a30e4c1815a207811e7ed9091047e3b24138f9e0368aaa25a81ea15c908102ec9ee213a19e02e9089045c1de4c182662078f85044c2b2036410b0ac905d036d0ce036909e431884e214810a422869a363877e044905e6dc866a07a89aa04590923718e3618c90b627490a5045d09e386884a7ed908206883f5044c0da4278e1a042908a363869a27b884e0748aba4d88f8e3d590923c1904e12b9062163907e0a9826a419410b036909e2128e1a362810a4179b7207a90822a785721ab83f640681a28569fb68ec9091042d0c6036909e3628e1a21388521af82a6419a1468f69b0607d8252424907e1d882923718cc2050863225b90a68fc90b5036d0c621289ee21380da422a19e433906638ea3ba45896ce2d2905e26a82de42981ce3628c1e23540db43190ce38480da41980e242b40db4338e125b381ea2a789ee21380bb0a184024249362417409727e89f22ce407f04d8045010c09601f882620c8b3e03380ba0108a5627e8afe2c08b0688b89622ef827a004869e00080727ff84562de97e25fd97a61c3828246f40bb0338b3e2bd8afa2ef811d010c07e033810a01c80962fe88321a2810a0338b863748dca37780723a6811609da062025807e20c801220980ce23f8b3e6a9818a2f1809601f88320048112025807e20c807292c8b3e0338042025807e20988fe02e814a036822a8be418b03380827ff874e0629b55042c0ce2fe809601f88322cf8f867ed932204296760208012804874e5d1818b387895d042c07e033809620c93222f08ad609e8b0e3779fb684780ba2cf835615fa132062810a2d2822e8888502482868666387b61e08cf66578456668418b025807e20c9322033835684c827a2989fee2db87fa01e8b0e7ed8f86025807e02e883200480ce15f8bc22b5a11e2098b3e052a2fa2428ad22e6974279080da1408929052c09601f883200480ce8478b3e08889e60529d2e1159c05052c8320048113033875a1d38a1d02ec09601f80ce0fa80622db8a921fe993101fc0962cf80ce02e8276044822601f884285897d60f7a0626a98bc22dba2a22a48872006407f02e827601f80cd044c0ba09d80ce044807f2ef809620a80ba2cf88fe01f41130628096052808202e82762cf80ce210801285881125f583de246a0626a98bb2671864a3f2839e0e4852a26e418b06280b9052c0ba052818b38e80720338bfa1a2414b02e80720258b3e0338a4a052807e20a88fd052cb3e02e80720338a4a0f78e9a5f5812624680121d3a2e61d641132ea846206240bb02e9fb684740bb05280ba0188b3e03397d60f78dde30240bb0528b3e3e1807e03383de5f580ba3778c0a01e9fb6071a2222ab8111071c0ce2f0807e00486ea4c48a62360414b2cf8f8601f9321044c0ce1488b4a2d38c0e1d993fe502941a26a86dd02ec0ce2cf814a04480ba081818b1789949052c14a062820624d418b27d844a666414b69c82066554113118845653e40bb699844e69840972cf80ba062a162033814a5f583de2118dda0258b863e140bb033818a052882e862827a01c8b7a85f8a620d58de62158bca0b38bb22e4a162071811208b80ba2e68a1e48d9f5669684da74b41c7033882e862827a01c8b7a85f82ce15d850e08b80ba2e68a1e7019f4a0bd9e81062c836054c05620f414b3788846054827a2c38b067ed8f860528de220f8bc20338ad63778b6e3028c262fc822e1ba8011054c14a378883e8588bc20338ad6377807209d8a220548c72818876614f80021158b7a02e8b9a5fe415330b80cd052cde237780ce2be827a2a1883e85880ce047cb2a2be8af22c9865a87398f219d845661740f30e8832901fc07e378809701580f20258bf2033807e0f797d63768c0903cce3a01580ce025807e0f797d616b829d025c056033807e5f583de03385ae02540db6318c227904097273827901fc496015c11e036805603c807e025882e033818a0528b2a054811237681c6267415307c81520a091b21e791bd062c82e564814b02584b5047c0f220b811e05282520a68961052c11e0338096036805603c8b2a38e807e20b88323838b6e279824a07e89c2052818907ec1122e681c72bf8791062cb6e09281f227081522048c0a0a0806201c8876082818a4c5414b2fc8c09047c82e2c4827a23f8b1209e80ce02580da0158e3a01f882e20c8dda3758dca07c82ce1b184de0a840db015882e83c405702580ce2d48286033812202589e203c8b2a2a28b52097913a0368e3a20ca4c23bb8ae6924814a01581c67ed40f338e807e025882e20c80ce2b795920ae80f22fc8072277865a0c2838503cc1fa20b883202582ba83c80ce2b795922638e3a01f811e09d82561fe80f20c284d207c81520b898c61ba82820c984c61ad430b378829f16586c507ec82e20c80960aea0f2)))) (q (q (q (ReplayFast.packedGroup 6 0x8d812e158802504bc12e17985c275542378888e0e2cc803a17a856232780365ab40af2b3811207b81ba0689b728888e0e19a802e07880e66b98926430862e00580c602b826a7e78dee0aa8b0a3728f7208d899a0a19d7a0ae82250a1cace6b98112039866a8888e0e6dc81a206e81ee00b8926430862e00580c602b826a7e782aa37b8b0a37281e23dc82362668d86370887e8c389aa0a1880620087ea1f98d9a2158bda4d3822653a8dfe0ae8cb288742878888e0e2cc803908dcd8626a84260be934e2d889da36789a61998cb21d8828608d82ea38190523ff82ba6818d360dd812d0aec566009412f04b9d6d0a1d20a0c78d6a1ab82ca349857a792426b0d98226482823735a81e9089d536549952e3df952907bc26a0a1866a04481ba0a481ee055a2223838b3200e880608d87e623a82ba22e808e430899a76e82267b642bb04d8122203914d07bc11205581b206ea2223838ace2c98b32376a11e076803a09088061f981ee04d84527dc41ef3a6853a07b4293097a0a610b9f9d0a1c11209a81ba2b3866a0aa829204f892602390c218b8366479426b04481ba6dc8ace8888e0e19a826a0aa829204f892602390c218b82850aadf9e06b42870d9920a0a186ae0c7413f2c9813d0a4c11206e8b2622e813f04d812604884528b9813d09ac1121098b3e0a488ba04d8122453826a0a142931098b3e06ea096166826a7659ee63449ed90a1c236009426b2038025044cace2c9827a916a25608c8bf204442272028235073c9962c541cb07381c9082cafe2c089a61cf850e22b98c260997f616e98cd07cc7e607c411f2b38b260898062047827900cc03222d893e27641037ed8dd21d787d209a403b5228be259f402700e80260a19b7207a403b4b092d20a48b322c9820a3e1827e01c876200e92be8fc8b4a4b182aa36d828605081ea0b589f288281367dc8122285810100ec0da4b092d20a48b32082827e1d88f860688d8a22f89c600e81ea26c828f2c8828d00ec8be4b482922cc820a09f87623e180722c989f240d81b627688e625286320b58dc27dc40274b080262cc82aa19a820a4b189d224540274b48d8a03692ce2e780262c78aaa5c991c23eca4a67ec8039009c7d6009403b4a8825e7eda15606880390aacb324b080da1dd81f6851a3da7e8863a4b482a30508db50a7c94e0f6429b10c8e050a4d2ce0328e3e0a492a20a680260f2429b5ba88c90a4cd8a4b380ca85f8d520f6a1464a186a65be92c10a1d2d24a180da0a192a288d904e3e78cd649942874b4928636480da7ed81a24998c3a8f892c109acb2a06c807209780460c081225a04267046816100ec1ea49991124b4402700992a209492ce8f681f6036863a490829237194fe25292c655a92c1009c03a009803a4a8928649980da0588ab603240273c08762009803209492ce09e881e4b082d603681a2851a3da4a89242371956a4b1894a06d81ea4b488e62318d01093c7d27ed85a629141031b9810237684d1092c27a54187f908bc0762de422b3748a95082c0da1dd420716982761cd41fb7e78dee22b87e6373871607c41df07ca0f222b41d78f484f282941cf0739c920d799f5073c39228941cb6f79b1a0de9959071c46e1179b9e4d39ced062c2b2032418389e850a8c3415b072818103ac0ea621415313f855a47840eb2c180ea605987a5f685c6280410f3208c6a12540cb0568152463818a46291a62aa8d8a7ed825e032917203681c645f87b2043a381071c0721efa3e9062d1a603291721e8815a0368aaa8a5810f415810e5c99195056c0ca056415303291720ab8189032c0ca462828646381c685191867ed88fe1f6917e460875214540cb05491a2032918e86b8a661ce4153054918e01081c60368152463827e1bd87ce2d488de3e184be2888df2015853646541c7033918e0628b3205483d9062c0ca056c0da19440cb03691a22c98f8605688fe01c918646980ca1a6818a4628dd21f6917e40e904e4148f9e3dda1aa464a3f2466919623c8cc604d81420b5418b03691a20569186469869a3e188fe1d88072371a2361db863241481364648f760b591968fc814226d9199056e3da8518a0e46291a61889181054c25209e88fe01c8b2e036815207a89f206d815a8518dd21f691867dc917e0b5894a466889e465415b094815207a918209e81b64698aaa1fd918a188a3b21519056043815a152917e8f691861b985a216482c9056c25209e807203681360b59196252a5064664153469825209e81a22c6946a460414b0288045047cb06044c58a1fe410b9098571036c0da3888e124b440db38386263848b4a4b9916226a96ce07a80ce01092f637c8c9e3548e5902ed0ce044909e04280ba03689ee2148e1604781ea2c6814a1b5815a42487ba054a1a1056c24e3718aee933414b036811e07a8e162aa80ba213908a07587ae37e901a3359081047cd8a0368e162aa8112427810a02e89ee213962a42281d63d49056253a236424411302e82ae) (ReplayFast.packedGroup 6 0x4d80162b3a222383866a2cc813a01786e2003827a207803200b801609e821e0689b7289e800a19f8ace8888e0e2c98b3200980a26239d8a6d88a8e17188ee75640a315681ea02880a633a929e1d78779029c9ae36e8eaa492875e4aa40a347291ba8f291d9017e27a00280168888e0e2cc86da014805e0ae808e55892c20389431023d20a47e8dba46a405f079866a2b38b266239d8a6d885f61719aae756881e19080322a3405b0c183e1014e27a8888e0e2cc802f00e927e46d8dba49b400f04e82768ca87f9002c00a12380160a586da16081820028b3e8888de21c48e0e2cca2522fe8a6216a800e09e9fb60619a5e1a0803a00b874a498402f6b79dee7ab90127a6400f0028bfa00582961b68a6216a85820608b3e8888de23768b2606e8b8692c829200087e600b400b002800e0a5813619a858600586e26dc81e6016805237b804e8e84053005866a00385860a586e20168a3a0799b720028136013805209ea0121679fed016cace0cc8656047805d014db722b3800e0668d52888866a161829600586e228e81e60028136060854619f8e0e26a8b32013827a88a847604e84861fe80de047942a361864e1508cb2014805a0238c4e1c280e22619209023cd363fe8f9e36b920a1c785d2784405b02a899a0a69af27249a567bf9d1a0168bf5014c0161b88ace88a811e193a2223838b3201480aa2669bdd014c08e3139a1a0149a761729bb9023da7e6f085ca6e240530a09a1a687965e684404f06e81b20f3881e00c80c1002c052003829604d808e207808a00581b26dc83ce019a0d2888866a16185020798b8221681ba05781ae183851213d81821268e0e0808b3212189da22f80a237b88562e3800a02a80a602b804e0d780b617185d672140b771585fa71940af02b9b7e6479b8e1ff8f9102bc0ae1ff86fa1738f9270940af6f29bc66cd9b16314870e2fa831a3b68415029c0a6655996a173994d029c0a667285fa66f40ab9138039029c5c617599e9002c0a680380ae02a99fe68099de66799c231785fa1c0800902bdb1a6f59b3a6fa9b826f89be62fa884a316830d02ac04e1d0835e71d9c5a7239c367279c9a34e884a1c08cba3f3404f013911e78840a707280a602a860244899f502acf0e67f8ce667e40a76ee9b1a6ce9b826f8870244540a30668dbd023cace09ea22a04e80a21fe405300386e2005400f0058ace1b683ea0f48052019808e0298582924800e04da32a21e40a715b850a13d81dd003c66a01480161b683ea019808e3909b720fb83d20ee8352888820205f87ee160a3f225e80262e081368c7876a207808a02981ae2c9827611d8b16375800e1879e167a999fa7c49ce27c085ce2349661003c0aa67d9f167249bde746800e24740ab3399eaa7c199fe7c99e1a6f988d21739121029d90e6458ce6644408f3e181820b68265019c66a76180b626081ba06c8d0a03f9eed014c0160f483ea1b6866a0149d8606e806604d803220740677618a6a8c381ba8888b2607e8dd630240538c380166dc83ee0f483ba0fa86da2b3866a915805e07e80523a584c1017c13604e8879014c0166dc83d21b6858207e8102536871622b81f1005cace19a9b7204480ae06e81b20178016011813604682968c3808e7e78dee0aa8dca373806602989da0149fad029c0fa8e28892243808607e40672a081922f4841207e40532b380ae044805e6dca31e19a89da0239f9e06c81ba005804604d8582126811a8c38cd225f850e1418346019802622b81fa07f8336014880e0719e65023c01604481b206e8046046a30e02b8ace04d829616081260d2a22219a8b263768b3e2e181da2418a6a000930a0ef89da7eb810230a8ce200bc8ae5fd845663940172b380ae044805e06e866a00b81e20399ae600c89261618296276862e005848e019cdee0aa8b0a3728f72269886a300405f04480ae06ea4b202b80c60449b722b3819a017829604d808e19a81ba249801618b881e93fa2221618dd6378854606c8e0e2c9827607b858a2c58d3e02a8d821508b62093a10a2829de2019839a082821a17780a5086dba616d9b89082cce608640671d88d52482831e1ab820a1d180665518c1e6e9420b2208ce679341ef04481ba02b80c693fa222378827619a8ace0a5813602389da2078032249801618b85860608a6e2bf89a6143875e4b781ae08240c78888dd637881122c988ba04d81227dca036270405f2cca2223838112055803a7f18de22b381ba06880ae6dc8c06161a4fe04d892602380c618b8016089899a0e683fe20387fe6909e6e71b9ba6798805e13c8bf673c40af2b3a2222c99b7204481a206e80ae37581da09080c604f813622e808e066a4fe18b81ee1c6822507be22202b8dd63789b720448ace06e8e0e2c981da090813e04d88ba023a4fe18b871a48281ee925958107bd20a0c785ea1ab881685d413f292845230240af04481b206ea2222c981ee02b87fa01181360468126048813e114a30e2c58dda0eb847e)) (q (ReplayFast.packedGroup 6 0x3788b4e1899d2d014c0422df8c6e31a88e231c805a2dc82b6324845619d9bfe014827623d836e3549bf633d85ed016c2220c59fe5014c45619d9bee09782767fb9a7a6e1870240482c220685ed013cb262ca89d60268eea87740470068e3d00fc9228a74037018811a052402f5a896ba038949500ac7f62e59279008c13622c8249007c042033801a8888aae72b8525006c0ce006867200680ce2ed801a033801e01e8a49007dfb600a80220108056007802e00680ce2d4803669780820fe883500dc0ce1c58b720488b7638e94da28b93122b086ea0db89e6480402b008801a015801e048802e00a87ce2268b55008c056008801a007802e048802a1f3827d00ac0ce11c89e24c740230068122033822a008801e00a804201580ce20a83ae006802e033a03e1c59b72536402b38e9e42010801e01580ce21b802a006801e033802220a812200ba03e10f402b157810e24e81720e49b6a3399b6d008c056010801e006812220d843a3218c8a00d80ce21b80220338056119980a00b802a2b682128a1815a4cf402b01580ce00a82120da846a11b9b5900ac0ce3279349008c042015801e006883610e8b722d980ce21b802200a846e11a9b5a03c8c3e05c40370338466602823240a82764528bb900ac02a0e086cd00add7e0e29b69007c01e0338ae200680460bc401f0078042033802a2d69f9d007c0ce006805620d80f610e401b0078056006883600f87ca1f3804212580ce00da07611f840500dc49601d834e2d88ee9007c03e09480420158496033801e08b92c9007c056010849601a80ce01080561258a36006883600f87c223787ca1f3822e09882c6013846a117801e68b9c2e1399cd20158496033861216c9cba1858f863278a2200d96f5013c056006883600f88de0b18042033804e1139a3612c9c39013c03e0158042006883623784960339cce71384ca08b9a3d007c056033801e1179cbd00fc05601084960338b5a015801a20d80420338e0e0139f9e88e8dee372827a107805a49f803e04b87c6153925900fd29e4ae91da00f927d013c052013405b125807629e847e00d401f0339e4e0bb8f4d006c056010849601d80ce006825e00a801d006c056010849620a827a03382762b8801a1b4802a06d84d500dc03601485561ea89a1013d14e0139dc1014d14e11a844e750404f1179cd5011cb667ed871500bc04e048802e35180560338de260284667fb8052065a07e1698072107872a6b2a1a218f824624481ce01188ee22d9c0d014c4e200b404f015804b010849500bc04200b40477fb827a00cc19677f402f015849604886b203340230da839631140170059ac217d9b85005c5ca1719a79003c7ee081400b003800a8888b26008827a06e801600b8bbe125402f376813d005c016008827a08781b26dc83ce06e800e0028ace29e88c229d8ae22a182fe7e787161b68dca2d88d9e3dc80668c388ae1f98991008c276094825e00888ae1a082560969b72003800a0058ace8888e0e2cc86e2168a32a0118076063820e176856200e4023003800a00586da2cda07609d818d003c66a00881ba04d81b20118032005a2220038de21c483ce00b848209d804a24589da014804e1f94053191851a915816a1fa404b00882760038482124866a2b381ba002813606c804600ca2223788712932801608783ce3768e0e2c98b328fc890e5918b1627e87f22518bde2ff86e2183851a014804a8f68152009405329b817662597da62c98162e98e51012c2ba023954215a92c255786ca50c402300b81362b38b2609e810604e825650a8045003c02e2b38b2604e800e09e810650a87f9003c00e005800a04e802e04da22219a81b220780320128dd6008804e05887e5013c4220b687ed008c66a2078032022849606c85be0879b722b38b2618386da1938646008819a2a3804e0518afe6b1806e03a404b0058ace1e19f9e37b8ba20df400f005800a04e9b7200b81362b3866a012800e02181b20f3821e2078032014890e7e78dee245837d00bc01689e802e01686da07981362b3866a2c9805e14e811e88a81ba06c881e00c8a8e27e87f20ce848283c8859017e27a00b805a0179fb61c7405b22b8dd2016405f009866a00b800a025813a04d881e00c801606c9b720f3a27a8888e0e2cc86da01780a202a81ae00887fe14b40231b683ce536819a36f8022276815e42640a33749f9e0c1a03e066833e1e28fca395409700b9b7289e813600280162b3866a2c98076012800e06c83ce087881e021803224389da12480527e78dee22b8b0202fa45605a8271014cb26025402f04d800a0058ace19a8b2600b80766dc800e087881e009803201480972ce80961974053207801606c9b720f381a201d804a89e800a19f8ace8888e0e19a8b32021803224389da02986da0c883e284080a27629d5a76985ce01440a3028823d029c07689e800a2cca092014805e0aa9d8a75685ce769400f2b3827a2cf934e0038b5e88e405f0ae808d00be27a) (ReplayFast.packedGroup 6 0x36280da001802604286ae35a93f24ad401b00180260068062009802e07a8a9e042801100bc00601d4023009a3e603680064a692b60748429006c04e46f4013001802a0094007009800a03282a6001800a032802601886be0368d8a0048942006a3e646e928248e8f861db804a01c81364a4928e00b82d5006c00a032802601886be362801225080da0069b068b2a3da1d8814248f8dc618c805e492a3f25fa924d006c01200280ca00980621af8aba03680aa46f801a8ec8dc61db905241686323c88f763cd805e2088aca8fc8cfe34891ce472888a4f0810a05081ea03b8021004c0261ff801201a91be1d191b501ac06200280ca8b2a3da050806a48f8cc235e805e8fc92ae36d92a901ae2ca050806200280ca1af8dc61d18632017a3f249c8db649b401300180264a08746497400700280ca01880da074800646f941646d4007183801200988168f98062036800a03280ba3e181a201b849a01a80061d4926101bc07a09f406b04d8f8601c81a2018800a03280ba12680064aa804a0b582a24ab400736381d21af8aba8ec826e5058dc65f78a52413905218c8c1a3058e7e3bf8f763ff805e08581a61c1862a2b280923f08d3a2d18ebe3b289aa3e98f9a3988e6a35d8cb603589ea8b78d3200188a2315814e2594013009800a03280622ae860e8f9869236381d21af80da250806e00485622088f2e3cc8ef68568dfa3e787060e98bee027831225c832d004c60e09f807a0128062183802600280ca1af8f8601c827e01e801215b813603682d614c806a7949d6e32f8cfe5f792ad01bc026183a3e600280ca07480621af80da01b91be7919416552407f06f8ac68ca824901ddb72007401b0098e2e46a8f6646f401309f801203287de1f6801a47a91ee3f78ab6479401b1f78d8a009801202987620328e2e159a24a05e4013004896a07a8d6a055401300980120068e461d8827d004c01a009801201f8076225407f0048026002807e4a682ae46e407f006802601dc77e391401b009801a46a82ae0a9920600280c9006c01247a8026026801a0028a4e48191ee2aa8a51006c01247a80261df8e2e02680ca01da39e79187da47b40130098012002a3da032897600980ae009801200280ca1afa3da0068e4629080aa407825e3bc827a068807e0289d6e0b48b81004c04600440af1d88e45026c6ba1a691e9020e3da007406302d800a0328b2602080da01880be026929e1a582a64768f8601c885e4ae8dd223c409b0188082030827e851a3da8b2809a4ae81aa02b9259030c0b6020800a1aa40bf02087621e2827e476406303680b602f91da09f8f861d8813604e81a20b592f605080c23618d924a7a1468f681c24ae925a07a8dc675a8f4641293027eca3f201840c302f91da02d813a04d82d605092f63e181a209f876203697ea4c0894a8fc81b601781ea21989c60a340bf02d800a03282a602040b74c380827de82b209480ca4b2a156045814207a88aa4c040af1d2840e1529cc1006c01a0ae400b006800902ac01a1c7400f006800d009c01a00940a70068a19028c01a2e2409b00688f9025c01a5dc408f0069781022c01a62b40870068581020c01a4b4407f00686f101ec01a1f8407700686ed01bc01a1f94017006801501ac01a1b94067006829d018ca9a017d2e601892a6006806a01792e200282de01981ea042926901ac0624a9801a01792e22af903601992e649a800a54186ae032876e01a813600889da05982d5017c0662cc805d018c066017806201ba1464a2406f006800a01b4063006800a018806f01a806d018d2e649a801a00280ca0068dd22c99fb600297b27dc80720b580661df8d9238892d693a806206d81e901bc0663888b3212a405326a8c92014406b47182a6019c01a4af4063050894a36d92d9017c05e4b882ae471a30e25a814207a811622a92d9017d2e20ac9191016c13a01f405723383c5014c55a8d2404b04d816e04e82d5010ca9e042401f0f6801b0068042007a3360158052015804a847805a012405703380562818056033804237a8dce1c586260af405b00680d1014c9560068931013c2ae4ad403b04a828a1c9844100bc1425fa40032f09aa62df802e7fb8b062be8c6e2388c0a01e807609d825200080420138b7e7fb82522cc800a8ef94da8629a5e383888a00e404f279977221d94da697402f09e807231b8c7200080422388c6a2fea1ce2de913a2e680170029dfd000cc7231b804e0058b3e000401709d85fd000c0020138c6a31c83168b39fe5000cc6e31c804e2c988e2014825e067804e2d38e0e2d18aca31a8f8631c83162cc8016000802e32f9ec5013c04231c88e231a8b7e2d9804e8cc8eea196805209482767fb9772005c0160b9405331c8c7631b8676459a1d6818404f2cf8c6e31c8b662388c7601382220ad8b7e00086267b39eb663b8de2818a2867b29fee6b8901277d400331b8c722d98c76238804e31a8b7e0ad805a0148002748a0628a19fee6a79cde4049d2a))) (q (q (ReplayFast.packedGroup 4 0x280ca0008dd2851814636282a608e91b22f38cc2413905235e8f9e3ff805e36c8aca8fc8d522d191ce0149f9d004c0620068006004801685f401b0008006097827a0049f9e120a0a6065805a04d8072851803e05996462a84017383800628a825e09e81a2019809602381ea2728f29004c00204d80060978012291804660340130008006097827a169801218d802618980468cd848e75c4013001800283c8482011a335000c006097827a01c8012000808607585a61f4a3e9000c006097827a0048a2201c8dd2000980a1198c09004c00685f8046001825e09e8dd285f808a2e189f227f8015001c062001801a00980120ab91be25aa30e04581ea0508951004c0260628019001c01a004800600982b20328aaa00a807e04281e9006c0064ad8012009801a032807e07a804200a401b001927a0018202007825209e807209f8b2e03680264ad87725db904e3e78d8a91e8c121af8aba4148f76004810a188802207a854607d808206d9fa24958142252811a02c80364bf8406332864e4bc93c21988055004c0060098062006802e07a896a03286be004804a4ad802218880823b8404b006802e07a896a062802500bc01a0948062001802609e81a200a8a9e) (ReplayFast.packedGroup 2 0x40e8aa6492400f0048006002825e09e80160068b26000800e7e7875612083e600ca0a5003c136097827a01c8dd21698a46829a3d2003803e04c97b200e401b0048006005800a2c9800204d825e09e8dd28fc801a7e785a682997b217c401b1209646500a0a5005c01200180da0098062)) (ReplayFast.packedGroup 1 0x1825e09e81a2000801200280ca01880261af80da0058d8a006805e86a901a85682a6003903607a8862472928e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1954:=zu 37 0 [39,33,45] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  intro h8 h16 h56 h63 h70 h72 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28077 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 9 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1038,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1038,Z1038⟩,⟨(R u16 Z1631 16),(zp false [17,51] [46] 0 1 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zp true [14,41] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1180,Z1180⟩,⟨Z1884,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,⟨(R u56 Z2849 56),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z565,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1327,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1327,Z1327⟩,⟨Z2155,(zp false [3,30,57] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u63 (R Z3235 u47 47) 63),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R u63 (R Z3235 u47 47) 63),(R u63 (R Z3235 u47 47) 63)⟩⟩,⟨⟨Z936,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z936,Z936⟩,⟨Z1471,(zp true [26,41,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.2.1.1,(zp false [9,51,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3578,(zp false [30,33,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1094 u81 81),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [20,27] [40] 1 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R Z2677 u120 120),(zp false [18,23,27] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z300,(zp true [26,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1200,(zp true [19,28,31] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1955,(zp false [3,17,18] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1390,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1390,Z1390⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,27,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3322,(zp false [24,57,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u81 81),(zp true [11,19,31] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1518,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1518,Z1518⟩,⟨(R Z2456 u47 47),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3633,(zp false [39,51,54] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (R (zp true [7,25] [32] 0 0 (by decide)) u8 8) u72 72) u90 90),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u70 Z1131 70),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1780 u102 102),(zp false [23,27] [46] 0 1 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z351 u72 72),(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(zp true [21,22,47] [] 0 0 (by decide)),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2029,(zp false [3,18,30] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [23,27,57] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1414,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1414,Z1414⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3437,(zp false [27,39,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z1001,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1001,Z1001⟩,⟨Z1580,(zp true [38,41,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),Z139,Z139⟩,⟨Z1158,(zp true [14,28,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1840,(zp false [24,30] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1311,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1311,Z1311⟩,⟨Z2060,(zp false [3,24,30] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z3105,(zp false [23,53,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1433,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1433,Z1433⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3501,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1022,(zp true [11,26,41] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1601,(zp false [6,39] [46] 0 1 (by decide)),Z1601,Z1601⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 57 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1063,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1063,Z1063⟩,⟨Z1638,(zp false [18,20] [40] 1 0 (by decide)),Z1638,Z1638⟩,⟨Z2628,(zp false [17,51,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z194,(zp true [19,47] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1184,(zp true [19,22,28] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1888,(zp false [30,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2853 56),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1361,(zp true [22,28,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2177,(zp false [6,9,17] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u63 (R u56 Z3269 56) 63),(zp false [24,30,51] [] 0 0 (by decide)),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z959,(zp true [11,14,21] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1483,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1483,Z1483⟩,⟨bk109.2.1.2.1.1,(zp false [17,18,27] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3591,(zp false [30,51,53] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 62 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1099,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1099,Z1099⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [20,30] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,24,27] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z326,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z326,Z326⟩,⟨Z1206,(zp true [19,31,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R Z1967 u6 6),(zp false [3,17,27] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2946,(zp false [23,24,27] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1394,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1394,Z1394⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3335,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z989,(zp true [11,19,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1530,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1530,Z1530⟩,⟨(R Z2486 u80 80),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3649,(zp false [39,54,57] [] 0 0 (by decide)),Z3649,Z3649⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u70 Z1140 70),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,30] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2734,(zp false [18,30,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1255,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨Z2038,(zp false [3,20,23] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1418,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1418,Z1418⟩,⟨Z2242,(zp false [9,20,24] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3465,(zp false [27,53,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1005,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨Z1584,(zp false [3,17] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1162,(zp true [14,28,41] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1853,(zp false [27,30] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2832,(zp false [20,23,54] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1315,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1315,Z1315⟩,⟨Z2080,(zp false [3,27,51] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [24,27,33] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z894,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z894,Z894⟩,⟨Z1444,(zp true [26,28,41] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3512,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩,⟨⟨Z1026,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1026,Z1026⟩,⟨Z1609,(zp false [17,20] [40] 1 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 59 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1070,(zp true [14,19,22] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1647,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1647,Z1647⟩,⟨(R u56 Z2646 56),(zp false [17,53,63] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1189,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1189,Z1189⟩,⟨bk45.1.1.2.2.2.2,(zp false [39,63] [40] 1 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u56 Z2859 56),(zp false [20,33,39] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z599,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z599,Z599⟩,⟨Z1381,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1381,Z1381⟩,⟨Z2197,(zp false [6,17,53] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u63 (R u56 Z3273 56) 63),(zp false [24,33,54] [] 0 0 (by decide)),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z968,(zp true [11,14,28] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1506,(zp true [28,35,38] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.2.1.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3603,(zp false [30,53,57] [] 0 0 (by decide)),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1106,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨Z1731,(zp false [20,51] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.2.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z343,(R (zp true [38,59] [32] 0 0 (by decide)) u124 124),Z343,Z343⟩,⟨(R u56 Z1216 56),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2017 u47 47),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2960,(zp false [23,24,39] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u72 72) u90 90),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1399,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1399,Z1399⟩,⟨bk107.2.1.1.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3357,(zp false [27,30,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z993,(zp true [11,21,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1572,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1572,Z1572⟩,⟨bk113.1.1.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1150,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1150,Z1150⟩,⟨Z1807,(zp false [23,51] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨(R Z2759 u62 62),(zp false [18,39,51] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z459,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [21,26,47] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2047,(zp false [3,20,51] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z3067,(zp false [23,30,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z776,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z776,Z776⟩,⟨Z1422,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u90 90) u102 102),Z1422,Z1422⟩,⟨bk43.2.1.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3488,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1009,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1009,Z1009⟩,⟨(R u63 Z1588 63),(zp false [3,27] [46] 0 1 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1166,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1166,Z1166⟩,⟨Z1869,(zp false [27,63] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2838 u120 120) u127 127),(zp false [20,24,53] [] 0 0 (by decide)),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1319,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u126 Z3195 126),(zp false [24,27,54] [] 0 0 (by decide)),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z907,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z907,Z907⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3525,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩,⟨⟨Z1030,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1030,Z1030⟩,⟨(R Z1620 u127 127),(zp false [17,24] [40] 1 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk49.2.1.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 52 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 59 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1089 u81 81),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1669,(zp false [18,54] [46] 0 1 (by decide)),Z1669,Z1669⟩,⟨Z2664,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [25,37] [32] 0 1 (by decide)) u90 90) u102 102),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1194,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1194,Z1194⟩,⟨(R Z1939 u102 102),(zp false [53,54] [40] 1 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2864 56),(zp false [20,51,53] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1385,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1385,Z1385⟩,⟨(R Z2204 u110 110),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3283,(zp false [24,51,63] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z979,(zp true [11,14,47] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R Z1514 u94 94),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,(zp false [17,20,27] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3616,(zp false [33,51,57] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (R (zp true [7,21] [16] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1122,(zp true [14,22,31] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1771,(zp false [20,57] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),Z1229,Z1229⟩,⟨Z2023,(zp false [3,18,23] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R Z2968 u62 62),(zp false [23,27,30] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u72 72) u90 90),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1410,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1410,Z1410⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3417,(zp false [27,33,63] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z997,(zp true [11,22,26] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R u63 Z1576 63),(zp true [35,41,47] [] 0 0 (by decide)),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72) u102 102),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1154,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1154,Z1154⟩,⟨bk107.1.1.2.2.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2787,(zp false [18,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1306 u81 81),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2051,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨Z3075,(zp false [23,39,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1428,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1428,Z1428⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3495,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1018,(zp true [11,26,28] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u63 Z1592 63),(zp false [6,20] [46] 0 1 (by decide)),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.1.2.2.1.1,(zp false [17,27,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [14,28] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1176,(zp true [14,35,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1876,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1876,Z1876⟩,⟨(R u56 Z2844 56),(zp false [20,27,51] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1323,(zp true [22,26,28] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,30,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.2.1.1.2.1,(zp false [9,30,51] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3564,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3564,Z3564⟩⟩,⟨⟨Z1034,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1034,Z1034⟩,⟨(R Z1624 u127 127),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,33,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 55 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1040,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1040,Z1040⟩,⟨(R u16 Z1633 16),(zp false [17,53] [40] 1 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z190 u72 72),(zp true [14,47] [32] 0 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1181,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨Z1885,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1885,Z1885⟩,⟨(R u56 Z2850 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1331,(zp true [22,28,31] [] 0 0 (by decide)),Z1331,Z1331⟩,⟨Z2169,(zp false [3,33,51] [] 0 0 (by decide)),Z2169,Z2169⟩,⟨(R u63 (R Z3236 u47 47) 63),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u63 (R Z3236 u47 47) 63),(R u63 (R Z3236 u47 47) 63)⟩⟩,⟨⟨Z941,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨Z1472,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1472,Z1472⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3579,(zp false [30,33,54] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(m.conC 6 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1095,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1095,Z1095⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2678 u124 124),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z315,(zp true [28,47] [32] 0 1 (by decide)),Z315,Z315⟩,⟨Z1201,(zp true [19,28,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1964,(zp false [3,17,20] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1391,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1391,Z1391⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,27,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3325,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z985 u81 81),(zp true [11,19,35] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1520,(zp true [28,41,47] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3635,(zp false [39,51,57] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u72 72) u90 90),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u70 Z1133 70),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1781,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z352,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z352,Z352⟩,⟨(R (R Z1252 u72 72) u120 120),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2032,(zp false [3,18,51] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2999,(zp false [23,27,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z750 u47 47),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1415,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1415,Z1415⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3439,(zp false [27,51,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1002,(zp true [11,22,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u63 Z1581 63),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),Z141,Z141⟩,⟨Z1159,(zp true [14,28,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1841,(zp false [24,57] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨(R u56 Z2797 56),(zp false [20,23,30] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1312,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1312,Z1312⟩,⟨(R u56 Z2061 56),(zp false [3,24,51] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(zp false [23,54,63] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1434,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z1434,Z1434⟩,⟨bk107.2.1.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3503,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1023,(zp true [11,26,47] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1603,(zp false [6,54] [46] 0 1 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 48 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1064,(zp true [11,41,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u16 Z1639 16),(zp false [18,23] [40] 1 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u56 Z2633 56),(zp false [17,51,63] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1185,(zp true [19,22,31] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1889,(zp false [30,54] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2856 56),(zp false [20,30,39] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z589,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),Z589,Z589⟩,⟨Z1362,(zp true [22,28,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2178,(zp false [6,17,20] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u63 Z3270 63),(zp false [24,30,53] [] 0 0 (by decide)),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z960,(zp true [11,14,22] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1489,(zp true [28,31,38] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3599,(zp false [30,51,54] [] 0 0 (by decide)),Z3599,Z3599⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 62 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1100,(zp true [14,21,38] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,33] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.2.1.1.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z340,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),Z340,Z340⟩,⟨(R u56 Z1208 56),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1969 u6 6),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2949,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1395,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1395,Z1395⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3337,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z990,(zp true [11,19,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R Z1541 u62 62),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3651,(zp false [39,54,63] [] 0 0 (by decide)),Z3651,Z3651⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1143 u94 94),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨bk43.1.1.2.2.1.2,(zp false [23,33] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u56 Z2737 56),(zp false [18,30,53] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1275,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1275,Z1275⟩,⟨Z2043,(zp false [3,20,27] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1419,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3467,(zp false [27,57,63] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z1006,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1006,Z1006⟩,⟨(R u63 Z1585 63),(zp false [3,20] [40] 1 0 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [11,14] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1163,(zp true [14,28,47] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1858,(zp false [27,39] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1316,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1316,Z1316⟩,⟨(R (R Z2096 u102 102) u120 120),(zp false [3,27,53] [] 0 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u126 Z3185 126),(zp false [24,27,39] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z904,(R (R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z904,Z904⟩,⟨Z1445,(zp true [26,28,47] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk45.1.2.2.2.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3517,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1027,(zp true [11,28,38] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1610,(zp false [17,20] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.2.1,(zp false [17,30,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 8 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1076,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1076,Z1076⟩,⟨Z1656,(zp false [18,30] [40] 1 0 (by decide)),Z1656,Z1656⟩,⟨(R u56 Z2647 56),(zp false [17,54,57] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1191,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1191,Z1191⟩,⟨bk45.1.1.2.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u56 Z2860 56),(zp false [20,39,53] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z605,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z605,Z605⟩,⟨Z1382,(zp true [22,35,41] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2201,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,⟨(R u63 Z3274 63),(zp false [24,39,57] [] 0 0 (by decide)),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z970,(zp true [11,14,35] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1507,(zp true [28,35,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,18,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3610,(zp false [30,54,57] [] 0 0 (by decide)),Z3610,Z3610⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1108,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1108,Z1108⟩,⟨Z1742,(zp false [20,53] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨Z2705,(zp false [18,24,57] [] 0 0 (by decide)),Z2705,Z2705⟩⟩,⟨⟨Z344,(zp true [41,47] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R u56 Z1219 56),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2020 u47 47),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2961,(zp false [23,24,57] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u72 72) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1407,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u102 102),Z1407,Z1407⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3386,(zp false [27,30,53] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨Z994,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z994,Z994⟩,⟨Z1573,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1573,Z1573⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1151,(zp true [14,26,28] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u126 Z2769 126),(zp false [18,39,63] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z475,(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z475,Z475⟩,⟨(R (R Z1302 u81 81) u90 90),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2048,(zp false [3,20,53] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z3070,(zp false [23,30,57] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1423,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u90 90) u102 102),Z1423,Z1423⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3489,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1014,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1014,Z1014⟩,⟨Z1589,(zp false [6,17] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [11,47] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1167,(zp true [14,31,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1870,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1870,Z1870⟩,⟨(R u56 Z2841 56),(zp false [20,24,63] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1320,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1320,Z1320⟩,⟨(R (R (R Z2101 u72 72) u102 102) u120 120),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R (R (R Z2101 u72 72) u102 102) u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(zp false [24,27,57] [] 0 0 (by decide)),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z908,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z908,Z908⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [26,35,41] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3546,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z1031,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1031,Z1031⟩,⟨(R Z1621 u127 127),(zp false [17,24] [46] 0 1 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 52 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1090 u81 81),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp false [20,23] [40] 1 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2670,(zp false [18,20,30] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1195,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1195,Z1195⟩,⟨Z1944,(zp false [3,9,20] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R u56 Z2865 56),(zp false [20,51,57] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1387,(zp true [22,41,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R Z2206 u110 110),(zp false [6,20,53] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u56 Z3284 56),(zp false [24,53,57] [] 0 0 (by decide)),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z980,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z980,Z980⟩,⟨(R Z1515 u94 94),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u16 Z2451 16),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3619,(zp false [33,51,63] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zp true [7,21] [32] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u70 Z1124 70),(zp true [14,22,38] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1772,(zp false [20,63] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1232,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1232,Z1232⟩,⟨Z2025,(zp false [3,18,24] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R Z2971 u62 62),(zp false [23,27,39] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1411,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),Z1411,Z1411⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3418,(zp false [27,39,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z998,(zp true [11,22,28] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1577,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk113.1.1.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1155,(zp true [14,26,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk107.1.1.2.2.2.1,(zp false [24,27] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u63 (R u56 Z2789 56) 63),(zp false [18,54,63] [] 0 0 (by decide)),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1308,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1308,Z1308⟩,⟨(R u56 Z2052 56),(zp false [3,23,51] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3076,(zp false [23,51,53] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1429,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1429,Z1429⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3496,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1019,(zp true [11,26,31] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1593,(zp false [6,23] [46] 0 1 (by decide)),Z1593,Z1593⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,27,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [14,31] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1177,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨Z1879,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨(R u56 Z2845 56),(zp false [20,27,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1324,(zp true [22,26,35] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,30,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u63 Z3220 63),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R u63 Z3220 63),(R u63 Z3220 63)⟩⟩,⟨⟨(R Z932 u81 81),(R (R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u102 102) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1466,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1466,Z1466⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3572,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1035,(zp true [11,35,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1625,(zp false [17,30] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 57 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1041,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1041,Z1041⟩,⟨Z1636,(zp false [17,53] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z192 u72 72),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1182,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1182,Z1182⟩,⟨Z1886,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R u56 Z2851 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1333,(zp true [22,28,35] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2175,(zp false [3,51,54] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z957,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z957,Z957⟩,⟨Z1473,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1473,Z1473⟩,⟨bk109.1.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3581,(zp false [30,39,51] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 62 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1096,(zp true [14,21,28] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [18,23,51] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z320,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z320,Z320⟩,⟨Z1203,(zp true [19,28,47] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R Z1965 u6 6),(zp false [3,17,23] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z618,Z618⟩,⟨Z1392,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u102 102),Z1392,Z1392⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3326,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z986 u81 81),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1521,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1521,Z1521⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [17,20,54] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3639,(zp false [39,51,63] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),Z88,Z88⟩,⟨Z1134,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1134,Z1134⟩,⟨(R Z1782 u102 102),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1253 u72 72) u120 120),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2034,(zp false [3,18,53] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨Z764,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z764,Z764⟩,⟨Z1416,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z1416,Z1416⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,18,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3460,(zp false [27,51,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z1003,(zp true [11,22,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u63 Z1582 63),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [17,24,51] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨Z156,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),Z156,Z156⟩,⟨Z1160,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1160,Z1160⟩,⟨Z1847,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1847,Z1847⟩,⟨(R u63 Z2807 63),(zp false [20,23,51] [] 0 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z512,(R (R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z512,Z512⟩,⟨Z1313,(zp true [21,38,47] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u56 Z2063 56),(zp false [3,24,57] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1435,(zp true [26,28,31] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3505,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩,⟨⟨Z1024,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1024,Z1024⟩,⟨Z1604,(zp false [9,20] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 48 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 59 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1065,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1065,Z1065⟩,⟨(R u16 Z1641 16),(zp false [18,23] [46] 0 1 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u56 Z2639 56),(zp false [17,53,54] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [21,35] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1186,(zp true [19,22,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1890,(zp false [30,54] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2857 56),(zp false [20,30,51] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z593,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z593,Z593⟩,⟨Z1365,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1365,Z1365⟩,⟨Z2179,(zp false [6,17,24] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨(R u63 Z3271 63),(zp false [24,30,54] [] 0 0 (by decide)),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z962,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z962,Z962⟩,⟨Z1492,(zp true [28,31,41] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3601,(zp false [30,51,57] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 62 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1102,(zp true [14,21,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(zp true [38,47] [32] 0 1 (by decide)),Z341,Z341⟩,⟨(R u56 Z1210 56),(zp true [19,31,38] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1996,(zp false [3,17,30] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2950,(zp false [23,24,30] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1397,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1397,Z1397⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,39,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3339,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z991,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),Z991,Z991⟩,⟨(R (R Z1543 u14 14) u62 62),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3653,(zp false [39,57,63] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1148,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1148,Z1148⟩,⟨bk43.1.1.2.2.1.1,(zp false [23,33] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u56 Z2746 56),(zp false [18,30,54] [] 0 0 (by decide)),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1293,(zp true [21,26,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2044,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2044,Z2044⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1420,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1420,Z1420⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3472,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3472,Z3472⟩⟩,⟨⟨Z1007,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1007,Z1007⟩,⟨Z1586,(zp false [3,23] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),Z165,Z165⟩,⟨Z1164,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1164,Z1164⟩,⟨Z1862,(zp false [27,51] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [20,23,63] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1317,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),(zp false [3,27,63] [] 0 0 (by decide)),(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨(R u126 Z3186 126),(zp false [24,27,51] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z905,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z905,Z905⟩,⟨Z1447,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk45.1.2.2.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3519,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1028,(zp true [11,28,41] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1612,(zp false [17,23] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨Z2574,(zp false [17,30,39] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 59 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1077,(zp true [14,19,26] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1658,(zp false [18,30] [46] 0 1 (by decide)),Z1658,Z1658⟩,⟨Z2648,(zp false [17,57,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1192,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1192,Z1192⟩,⟨bk109.1.1.2.2.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2861 56),(zp false [20,39,57] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z607,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z607,Z607⟩,⟨Z1383,(zp true [22,35,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R Z2202 u110 110),(zp false [6,18,53] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u56 Z3281 56),(zp false [24,39,63] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z971,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z971,Z971⟩,⟨Z1510,(zp true [28,35,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3613,(zp false [30,54,63] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1110,(zp true [14,22,26] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1754,(zp false [20,54] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.2.1.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z345,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z345,Z345⟩,⟨(R Z1222 u8 8),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2021 u47 47),(zp false [3,17,57] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2962,(zp false [23,24,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u72 72) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1408,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1408,Z1408⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3388,(zp false [27,30,57] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z995,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z995,Z995⟩,⟨Z1574,(zp true [35,38,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1152,(zp true [14,26,31] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u126 Z2778 126),(zp false [18,51,53] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [21,28,35] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2049,(zp false [3,20,63] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z3073,(zp false [23,39,51] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1425,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),Z1425,Z1425⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3491,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1016,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1016,Z1016⟩,⟨(R u63 Z1590 63),(zp false [6,18] [46] 0 1 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z176,Z176⟩,⟨Z1168,(zp true [14,31,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1873,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z1873,Z1873⟩,⟨(R u56 Z2842 56),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1321,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1321,Z1321⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(zp false [24,27,63] [] 0 0 (by decide)),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z922,(R (R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z922,Z922⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [26,35,47] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3553,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z1032,(zp true [11,31,47] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R Z1622 u127 127),(zp false [17,27] [46] 0 1 (by decide)),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1091 u81 81),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1673 u94 94),(zp false [20,23] [46] 0 1 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [18,20,53] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1196,(zp true [19,26,28] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1949,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1949,Z1949⟩,⟨bk49.2.2.2.1.1,(zp false [20,51,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1388,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z3306 126),(zp false [24,54,57] [] 0 0 (by decide)),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z982,(zp true [11,19,22] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R Z1516 u94 94),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u16 Z2454 16),(zp false [17,20,30] [] 0 0 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3620,(zp false [33,57,63] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1125,(zp true [14,22,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R Z1778 u102 102),(zp false [23,24] [40] 1 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1238,(zp true [19,41,47] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2026,(zp false [3,18,27] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u126 Z2978 126),(zp false [23,27,51] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1412,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1412,Z1412⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3432,(zp false [27,39,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z999,(zp true [11,22,31] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1578,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1578,Z1578⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1156,(zp true [14,26,47] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk107.1.2.1.1.1,(zp false [24,27] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u63 (R u56 Z2792 56) 63),(zp false [20,23,24] [] 0 0 (by decide)),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1309,(zp true [21,35,47] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u56 Z2055 56),(zp false [3,23,53] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3077,(zp false [23,51,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1431,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),Z1431,Z1431⟩,⟨bk43.2.2.1.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3498,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z1020,(zp true [11,26,35] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1599,(zp false [6,30] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z187,(zp true [14,35] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1178,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1178,Z1178⟩,⟨Z1880,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1880,Z1880⟩,⟨(R u56 Z2846 56),(zp false [20,27,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1325,(zp true [22,26,41] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,30,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u63 (R Z3232 u47 47) 63),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u63 (R Z3232 u47 47) 63),(R u63 (R Z3232 u47 47) 63)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1467,(zp true [26,38,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.2.1.1.1.2,(zp false [9,33,51] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3574,(zp false [30,33,39] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z1036,(zp true [11,35,47] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1626,(zp false [17,39] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 57 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1044,(zp true [11,38,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u16 Z1637 16),(zp false [17,57] [46] 0 1 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z193 u72 72),(zp true [19,26] [32] 0 1 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1183,(zp true [19,22,26] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1887,(zp false [30,51] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2852 56),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z579,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z579,Z579⟩,⟨Z1360,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨Z2176,(zp false [3,51,63] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3264,(zp false [24,30,39] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z958,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z958,Z958⟩,⟨Z1477,(zp true [28,31,35] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.1.1.2,(zp false [17,18,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3585,(zp false [30,39,53] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 62 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1097,(zp true [14,21,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [20,30] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [18,23,53] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(zp true [35,47] [32] 0 1 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1205 56),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1966 u6 6),(zp false [3,17,24] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1393,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z1393,Z1393⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3328,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z988 u81 81),(zp true [11,19,38] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1524,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1524,Z1524⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [17,20,57] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3641,(zp false [39,53,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u70 Z1137 70),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1784,(zp false [23,30] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨Z2731,(zp false [18,30,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z429,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z429,Z429⟩,⟨Z1254,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1254,Z1254⟩,⟨Z2035,(zp false [3,18,54] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z767,(R (R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z767,Z767⟩,⟨Z1417,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u90 90) u102 102),Z1417,Z1417⟩,⟨(R u107 Z2241 107),(zp false [9,20,23] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3464,(zp false [27,51,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z1004,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1004,Z1004⟩,⟨Z1583,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨Z2522,(zp false [17,24,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72) u124 124),Z161,Z161⟩,⟨Z1161,(zp true [14,28,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1850,(zp false [27,30] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2829,(zp false [20,23,53] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1314,(zp true [21,41,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u56 Z2066 56),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [24,27,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z883,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨Z1439,(zp true [26,28,38] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3506,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1025,(zp true [11,28,35] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1606,(zp false [17,18] [46] 0 1 (by decide)),Z1606,Z1606⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 48 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 59 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1067,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1067,Z1067⟩,⟨(R u16 Z1642 16),(zp false [18,27] [46] 0 1 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2645 56),(zp false [17,53,57] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [21,38] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1188,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1188,Z1188⟩,⟨bk45.1.1.2.2.1,(zp false [33,63] [40] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2858 56),(zp false [20,30,53] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z594,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z594,Z594⟩,⟨Z1371,(zp true [22,31,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2196,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2196,Z2196⟩,⟨(R u63 (R u56 Z3272 56) 63),(zp false [24,30,57] [] 0 0 (by decide)),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z967,(zp true [11,14,26] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1503,(zp true [28,31,47] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.2.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3602,(zp false [30,51,63] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1104,(zp true [14,21,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.2.1.2.1,(zp false [18,24,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z342,(R (zp true [38,59] [16] 0 0 (by decide)) u124 124),Z342,Z342⟩,⟨(R u56 Z1214 56),(zp true [19,31,41] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2006,(zp false [3,17,51] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2956,(zp false [23,24,33] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1398,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1398,Z1398⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,51,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3351,(zp false [27,30,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z992,(zp true [11,21,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R (R Z1545 u14 14) u62 62),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u49 Z2505 49),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3654,(zp false [51,54,63] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1149,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨bk43.1.1.2.2.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u56 Z2750 56),(zp false [18,30,57] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1296,(zp true [21,26,35] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2046,(zp false [3,20,30] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R (R Z3047 u124 124) u127 127),(zp false [23,30,51] [] 0 0 (by decide)),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1421,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1421,Z1421⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,20,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3473,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3473,Z3473⟩⟩,⟨⟨Z1008,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1008,Z1008⟩,⟨(R u63 Z1587 63),(zp false [3,23] [46] 0 1 (by decide)),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,27,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [11,31] [32] 0 1 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1165,(zp true [14,31,35] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1863,(zp false [27,63] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2837 u120 120) u127 127),(zp false [20,24,39] [] 0 0 (by decide)),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1318,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨(R (R (R Z2099 u72 72) u102 102) u120 120),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R (R (R Z2099 u72 72) u102 102) u120 120),(R (R (R Z2099 u72 72) u102 102) u120 120)⟩,⟨(R u126 Z3189 126),(zp false [24,27,53] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z906,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z906,Z906⟩,⟨Z1456,(zp true [26,31,47] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3521,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1029,(zp true [11,28,47] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1615,(zp false [17,23] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨Z2575,(zp false [17,30,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 59 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1082,(zp true [14,19,28] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1660,(zp false [18,39] [46] 0 1 (by decide)),Z1660,Z1660⟩,⟨Z2652,(zp false [18,20,23] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1193,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1193,Z1193⟩,⟨bk109.1.1.2.2.2.1,(zp false [51,57] [40] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2862 56),(zp false [20,39,63] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z611,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z611,Z611⟩,⟨Z1384,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1384,Z1384⟩,⟨(R Z2203 u110 110),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u56 Z3282 56),(zp false [24,51,57] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z972,(zp true [11,14,41] [] 0 0 (by decide)),Z972,Z972⟩,⟨(R Z1513 u94 94),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3614,(zp false [33,39,63] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1113,(zp true [14,22,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1755,(zp false [20,54] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z346,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z346,Z346⟩,⟨Z1228,(zp true [19,35,47] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R Z2022 u47 47),(zp false [3,17,63] [] 0 0 (by decide)),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2966,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2966,Z2966⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u72 72) u90 90) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1409,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1409,Z1409⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3403,(zp false [27,33,51] [] 0 0 (by decide)),Z3403,Z3403⟩⟩,⟨⟨Z996,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z996,Z996⟩,⟨Z1575,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1575,Z1575⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,23,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72) u102 102),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1153,(zp true [14,26,35] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk107.1.1.2.2.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [18,51,54] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [21,28,47] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2050,(zp false [3,23,27] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z3074,(zp false [23,39,57] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1426,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u102 102) u124 124),Z1426,Z1426⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,23,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3493,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1017,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1017,Z1017⟩,⟨(R u63 Z1591 63),(zp false [6,20] [40] 1 0 (by decide)),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,27,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z177,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),Z177,Z177⟩,⟨Z1175,(zp true [14,35,38] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1875,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1875,Z1875⟩,⟨(R u56 Z2843 56),(zp false [20,27,30] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1322,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1322,Z1322⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1464 u124 124),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3557,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z1033,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1033,Z1033⟩,⟨(R Z1623 u127 127),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk49.2.1.1.1.1,(zp false [17,33,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 7 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1093 u81 81),(zp true [14,19,38] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1674 u80 80) u94 94),(zp false [20,24] [40] 1 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [18,23,24] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1197,(zp true [19,26,47] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1954,(zp false [3,9,53] [] 0 0 (by decide)),Z1954,Z1954⟩,⟨bk113.2.2.2.1.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z615,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z615,Z615⟩,⟨Z1389,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1389,Z1389⟩,⟨bk43.2.1.1.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(zp false [24,54,63] [] 0 0 (by decide)),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z983 u81 81),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1517 u94 94),(zp true [28,38,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u16 Z2455 16),(zp false [17,20,39] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3632,(zp false [39,51,53] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u70 Z1127 70),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1779 u102 102),(zp false [23,27] [40] 1 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2028,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2028,Z2028⟩,⟨(R u126 Z2989 126),(zp false [23,27,53] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z724,(R (R (R (R (zp true [7,25,59] [] 0 0 (by decide)) u8 8) u72 72) u90 90) u124 124),Z724,Z724⟩,⟨Z1413,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u102 102),Z1413,Z1413⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3434,(zp false [27,39,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z1000,(zp true [11,22,35] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u63 Z1579 63),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1157,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1157,Z1157⟩,⟨Z1837,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1837,Z1837⟩,⟨(R u63 (R u56 Z2795 56) 63),(zp false [20,23,27] [] 0 0 (by decide)),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1310,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1310,Z1310⟩,⟨(R u56 Z2057 56),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3078,(zp false [23,53,54] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1432,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1432,Z1432⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,24,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3500,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1021,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1021,Z1021⟩,⟨Z1600,(zp false [6,30] [46] 0 1 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1179,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1179,Z1179⟩,⟨Z1882,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z1882,Z1882⟩,⟨(R u56 Z2847 56),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z559,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z559,Z559⟩,⟨Z1326,(zp true [22,26,47] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,30,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u63 (R Z3234 u47 47) 63),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u63 (R Z3234 u47 47) 63),(R u63 (R Z3234 u47 47) 63)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1468,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,39,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3575,(zp false [30,33,51] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z1037,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨(R u16 Z1628 16),(zp false [17,39] [46] 0 1 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.2.1.1,(zp false [17,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 55 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
