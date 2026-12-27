import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s32180 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 882809993186279486) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 9297933711458680799248) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 1008905279020630068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 9002677718788222386190) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 3288653839) (lf 7379472335485979164702) (lf 3288653839) (lf 3288653839)) (node (lf 123709085556881) (lf 9298167929425630068808) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 8781505944386189901844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 1116985077504344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 8855211866882985787432) (lf 1499191) (lf 1499191)) (node (lf 1007699) (lf 122606956314666) (lf 1007699) (lf 1007699)) (node (lf 1693419988264484952) (lf 1540256) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 19059671052) (lf 109964249694280) (lf 19059671052) (lf 19059671052)) (node (lf 46734412161093) (lf 7600878308063751618604) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 846773496096096264) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 8560081975002093977638) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 130854635290686) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 9297978747454954586128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465414) (lf 900819986669961270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1071960074937548814) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167489035) (lf 136352529055779) (lf 5167489035) (lf 5167489035)) (node (lf 3288702993) (lf 9150395795362336374814) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 855774099891798052) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844690577) (lf 1008900880973791267) (lf 114910844690577) (lf 114910844690577)) (node (lf 16711606441) (lf 8855256902879259574312) (lf 16711606441) (lf 16711606441)) (node (lf 794717) (lf 1728700) (lf 794717) (lf 794717)) (node (lf 17114816755) (lf 1099008062188847212) (lf 17114816755) (lf 17114816755))) (node (node (lf 10805829777) (lf 1117005970372755534) (lf 10805829777) (lf 10805829777)) (node (lf 13893165191) (lf 8265060173910305767468) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 720654015100207116) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 9002803834970951778346) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 9150512881256066826256) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 9298086854736732602422) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1098966279941685268) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 756691601501478942) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686353) (lf 9298059819944828796958) (lf 16174686353) (lf 16174686353)) (node (lf 1777863) (lf 9150666037728258162766) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 792727003643379754) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704425477) (lf 918841538447507508) (lf 5704425477) (lf 5704425477)) (node (lf 516151) (lf 9298077839840896450600) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 7231763262812585050120) (lf 1827023) (lf 1827023)) (node (lf 1139548161054572732) (lf 9002776810074652622884) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274414894044026257412) (lf 1144037463741677664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035269) (lf 9150593961442522431532) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755017) (lf 6272631652368769122316) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 104465013653546) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2751537159) (lf 3342701) (lf 2751537159) (lf 2751537159)) (node (lf 103915728511141) (lf 9372062961325334003728) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192721) (lf 9372080996614564446262) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317913796814) (lf 846773496901402644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394254614662) (lf 1080971123556745246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412517) (lf 8855446048566051340318) (lf 64324987412517) (lf 64324987412517)) (node (lf 729173) (lf 9298240000213807661152) (lf 729173) (lf 729173)) (node (lf 8523800691) (lf 1071953479075741744) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 927848737836482614) (lf 10671546503) (lf 10671546503)) (node (lf 12819341489) (lf 9150666016837537234984) (lf 12819341489) (lf 12819341489)) (node (lf 942115) (lf 6272631650169745866760) (lf 942115) (lf 942115)) (node (lf 9408965512754617893054) (lf 936852087592583204) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035920284480454790) (lf 9371657637358869921808) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7181295691) (lf 9371765743541136310324) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803273) (lf 96766418878476) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 12617908272) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 12752224318) (lf 1335429)) (node (lf 128104984289447) (lf 7527082309176361648144) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 1144013269855010868) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 765699907113009166) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 7449485327) (lf 8264916051025648255006) (lf 7449485327) (lf 7449485327)) (node (lf 132505178546321) (lf 9298276015816687157320) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074417) (lf 107762072190996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417992841) (lf 810742501865848876) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437512784544503480342) (lf 7379508369780556333096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 122608298491966) (lf 1810635) (lf 1810635)) (node (lf 16712114393) (lf 1098982773421408318) (lf 16712114393) (lf 16712114393))) (node (node (lf 1288081172555022350) (lf 1135017070347386952) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 125907840344261) (lf 9150404810258172526636) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 96766150443016) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 8560090982201348735014) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 130857722298476) (lf 4630618117)) (node (lf 876587) (lf 900799095949033488) (lf 876587) (lf 876587)) (node (lf 100949364644899552838074382) (lf 9298059833138968330294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 114358739402766) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217707533) (lf 878300893047848976) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 7527091324072197799966) (lf 7583703057) (lf 7583703057)) (node (lf 729159) (lf 9150666036628746534988) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 1071946882005975076) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850312) (lf 1080971124496269356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2039977) (lf 7600959370658021179432) (lf 2039977) (lf 2039977)) (node (lf 8389369933) (lf 13154017348) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 6494001601647080685604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123156108132496) (lf 123158389325908) (lf 123156108132496) (lf 123156108132496)) (node (lf 40136939708425) (lf 9371864818334892130348) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 846758103201513484) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 8560090984400371990570) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 1080943082922999824) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 1116992771199762486) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 9002749779680795328532) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301739535) (lf 810737553727979550) (lf 5301739535) (lf 5301739535)) (node (lf 3691405331) (lf 9150503881753393463326) (lf 3691405331) (lf 3691405331)) (node (lf 2023635) (lf 9372081009808703979598) (lf 2023635) (lf 2023635)) (node (lf 139104664461493) (lf 882798996190953514) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12080816274) (lf 98961684193332) (lf 12080816274) (lf 12080816274)) (node (lf 1040447) (lf 8855364989270316662824) (lf 1040447) (lf 1040447)) (node (lf 12986944728738600517712) (lf 8781316786604770230280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 7010555471708161441828) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565637) (lf 1135043458626453624) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668971721) (lf 9298239971626505338924) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 7010501415318493364236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 129753781469226) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899086345) (lf 3482023) (lf 4899086345) (lf 4899086345)) (node (lf 130303739076749) (lf 6715371534432717832222) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 9150503904843137646664) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 846774596413046804) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 1144021518340046878) (lf 44531361898509) (lf 44531361898509)) (node (lf 1387172460461588500) (lf 9150666011339979096094) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901705) (lf 9372081019704308629600) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 855781796473192498) (lf 17114800375) (lf 17114800375))) (node (node (lf 153933104447496) (lf 107214598209590) (lf 153933104447496) (lf 153933104447496)) (node (lf 12819243169) (lf 9372080988917983051816) (lf 12819243169) (lf 12819243169)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 12617809956) (lf 3326211) (lf 3326211))) (node (node (lf 26940786663461) (lf 756683907872915472) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772262603) (lf 9150485879449511854132) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 882808890453426188) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260741) (lf 7674728336952530599984) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1062977068025610344) (lf 1597575)) (node (lf 97318121808009) (lf 9150395787665754980368) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 1098966279539032078) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 7449600043) (lf 9371720695450234617886) (lf 7449600043) (lf 7449600043)) (node (lf 8855446076609906966672) (lf 8855365009061525962828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 127553281785876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114910844559503) (lf 918828887084204067) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819292327) (lf 9150395800859894513704) (lf 12819292327) (lf 12819292327)) (node (lf 2056395) (lf 1728672) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 1071964474192019524) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357582479) (lf 112163272949836) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026930679425286276) (lf 7600959372857044434988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 12617580552) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 104464745218086) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 1053936882281627786) (lf 9371846788543219826704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8191291231262545068174) (lf 8855355989767643299894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 792721505279934484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743109) (lf 107212048072720) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124826914660876304) (lf 8855256897381701435422) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 974931) (lf 9372081008709192351820) (lf 974931) (lf 974931)) (node (lf 68727597867093) (lf 792724804620124198) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 12013707411) (lf 12013707411)) (node (lf 172631513350186) (lf 9150485872852442087464) (lf 172631513350186) (lf 172631513350186)) (node (lf 16980386013) (lf 720652915320127496) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037532) (lf 8560036937906308562980) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 417827) (lf 138551552344148) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 9298086849239174463532) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 765699906978791436) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 882808892466692138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292621) (lf 8855446040869469945872) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 9150593966940080570422) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 6494019607249497178132) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 87420906365063) (lf 900827138461597726) (lf 87420906365063) (lf 87420906365063)) (node (lf 133602945163411) (lf 8265069173412979130398) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023623) (lf 1144037459110920276) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498612) (lf 1071950180540858410) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 1116991674574110772) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 1008898681950863400) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890896033) (lf 792721504474628104) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884494345342271550) (lf 9002803831672416895012) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412526037914533249156) (lf 6641539514444890226704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7969930299079227113608) (lf 9372080991117006307372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 6567806579146423091212) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 8707664940288851722288) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110512261177481) (lf 3277173) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709976289488486540) (lf 756691604454309918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858284177) (lf 9150512912042392404040) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 855787293226024980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175837705) (lf 878301994170105896) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058213) (lf 9372062969021915398174) (lf 12685058213) (lf 12685058213)) (node (lf 16711950553) (lf 9372081032898448162936) (lf 16711950553) (lf 16711950553)) (node (lf 16577880247) (lf 1071954578587369522) (lf 16577880247) (lf 16577880247))) (node (node (lf 153937533648904) (lf 1080963973643788342) (lf 153937533648904) (lf 153937533648904)) (node (lf 1450145) (lf 810742496564248620) (lf 1450145) (lf 1450145)) (node (lf 1990887) (lf 846767998537875464) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 9003074047650059616292) (lf 3178761) (lf 3178761))) (node (node (lf 57727649128487) (lf 6641602564839673528336) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 8855355988668131672116) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 12617613324) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 129754184122416) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 15973449838) (lf 1335443)) (node (lf 128104447385737) (lf 819734302656217104) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 9298276004821570879540) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 846770197963816974) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 7449403407) (lf 7600869293167915466782) (lf 7449403407) (lf 7449403407)) (node (lf 679955) (lf 1080976068271833164) (lf 679955) (lf 679955)) (node (lf 1085498367919390896) (lf 765702107344224292) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 97317584773261) (lf 94563637493795) (lf 97317584773261) (lf 97317584773261)) (node (lf 1499317) (lf 7527091329569755938856) (lf 1499317) (lf 1499317)) (node (lf 1810525) (lf 103365904850992) (lf 1810525) (lf 1810525)) (node (lf 1007723) (lf 1098992669026058320) (lf 1007723) (lf 1007723))) (node (node (lf 8191210140627843104918) (lf 1135019269370642508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 9298059827641410191404) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 114358336749576) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 6567833617236861780010) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9150503874056812068880) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 927841584434233398) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 882793497827508244) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918813498284261508) (lf 1116999919636250640) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686381) (lf 900806792530427934) (lf 16174686381) (lf 16174686381)) (node (lf 974871) (lf 1135020364117213262) (lf 974871) (lf 974871)) (node (lf 68727329169461) (lf 1062940782262845478) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 434197) (lf 819754091852234787) (lf 434197) (lf 434197)) (node (lf 16980091053) (lf 918826688598081576) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 6051171642093026263048) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 846770199440212004) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 1117015863829921888) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 1116987273641623596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 936836692819181580) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 1071960076816597034) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 9150666003643397701648) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418129) (lf 9298239977124063477814) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485263) (lf 8707628896098669903892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600770206283894702214) (lf 89620801552414) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089970077883973778) (lf 1080950779504394270) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777753) (lf 1135043453861691476) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 103365905481776) (lf 8121147507) (lf 8121147507))) (node (node (lf 450583) (lf 1135014320561684532) (lf 450583) (lf 450583)) (node (lf 17114325151) (lf 8855446054063609479208) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764448) (lf 1071944681372106760) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443678942) (lf 8707664933691781955620) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6912663591) (lf 711647911599128592) (lf 6912663591) (lf 6912663591)) (node (lf 8560262142083443753096) (lf 8264961099116549947444) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 93467883945996) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 1044938479454978096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900812293645844612) (lf 3424633) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228259883) (lf 9297915704756752678942) (lf 4228259883) (lf 4228259883)) (node (lf 123709085556937) (lf 1117002666804412488) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 1098981673104474132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389073414974177288) (lf 107213658685480) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443154597) (lf 7379472340983537303592) (lf 16443154597) (lf 16443154597)) (node (lf 761939) (lf 116009215295500) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 114361827065936) (lf 2039929) (lf 2039929))) (node (node (lf 86871821664394) (lf 1135014320695902262) (lf 86871821664394) (lf 86871821664394)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 6494019600652427411464) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 846770199574429734) (lf 3244301) (lf 3244301))) (node (node (lf 57727112224777) (lf 774698306382430224) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 927840484922605620) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 1098981675117740082) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1044939579771912254) (lf 1106053)) (node (lf 128104447402149) (lf 9371720687753653223440) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 1080962874132299828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 81373390077966) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 7449485351) (lf 7527046288075924013086) (lf 7449485351) (lf 7449485351)) (node (lf 132505178579089) (lf 9150666034429723279432) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 9002866873271107174420) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520417992845) (lf 1116999921246863400) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638307680295) (lf 9150359772062875484200) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007691) (lf 122607358967856) (lf 1007691) (lf 1007691)) (node (lf 1693419988130267224) (lf 1044939577892864062) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 156136825323532) (lf 1008916280780783688) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 819749695819005996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 7010555456314998652936) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 96768163708966) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 9003074065242245660740) (lf 2483101701)) (node (lf 1400875) (lf 9371765723749927010320) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 8265042165009354391606) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 12617629710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957189) (lf 878288798419763216) (lf 1140957189) (lf 1140957189)) (node (lf 7583703085) (lf 9297969747952281223198) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 9150593979034708475980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 882795697656070180) (lf 16577880243) (lf 16577880243))) (node (node (lf 6493974569610265067656) (lf 1008900885470511148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482921) (lf 9297978760649094119464) (lf 1482921) (lf 1482921)) (node (lf 6241820749) (lf 1540191) (lf 6241820749) (lf 6241820749)) (node (lf 17114816747) (lf 15839002732) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954577) (lf 1135020368882270286) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486430125394151096454) (lf 8855355984270085161004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 7231763265011608305676) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 96768432144426) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 9298086833846011674640) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 9371873831031705026614) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 10738630676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171471) (lf 756691603313459230) (lf 1171471) (lf 1171471)) (node (lf 1080961228892078224) (lf 9371846796239801221150) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 2023641) (lf 9298239990318203011150) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 801734202898137130) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704687637) (lf 927848737702264884) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 9371864816135868874792) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 8781289765007005958152) (lf 2089183) (lf 2089183)) (node (lf 1139548160517701820) (lf 93469494558756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99517413531813) (lf 1117024662070427760) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455598217) (lf 9298167914032467279916) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 6493992581253686394892) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326257) (lf 107763548586026) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4899020807) (lf 3285391) (lf 4899020807) (lf 4899020807)) (node (lf 97318390243469) (lf 9372080975723843518480) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 7600977402648716738632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788374734) (lf 7010555462912068419604) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1187857) (lf 1116999920575774750) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 9150593953745941037086) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 9372026976508780085344) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 1098975076840013872) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 100061195714595) (lf 12282224791) (lf 12282224791)) (node (lf 12819341473) (lf 9298239969427482083368) (lf 12819341473) (lf 12819341473)) (node (lf 106994141370981130044981282) (lf 6493992579054663139336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1044938478649671716) (lf 3162371) (lf 3162371))) (node (node (lf 8486322021408760414342) (lf 6346436645261274316816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214667) (lf 900818887158333492) (lf 5302214667) (lf 5302214667)) (node (lf 132506789159081) (lf 846774595876175884) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178821) (lf 8707718983484380266544) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1062957276816310340) (lf 1597573)) (node (lf 15637749927) (lf 810727103401459728) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 8855446060660679245876) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 792721504877281294) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 4228210727) (lf 8855211861385427648542) (lf 4228210727) (lf 4228210727)) (node (lf 132506252353681) (lf 9372062992111659581512) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 8560226080294565445652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316511015049) (lf 878300894926897196) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292339) (lf 810740297540993064) (lf 12819292339) (lf 12819292339)) (node (lf 2056413) (lf 134154579869812) (lf 2056413) (lf 2056413)) (node (lf 16712016089) (lf 12751994942) (lf 16712016089) (lf 16712016089))) (node (node (lf 1288081174635470870) (lf 1144024269602144328) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1026932878649893058) (lf 9297978762848117375020) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693637) (lf 8560090965708674318344) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 855787294433984550) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 134156257230956) (lf 2483200005)) (node (lf 94569476931722) (lf 8855337954478412857360) (lf 94569476931722) (lf 94569476931722)) (node (lf 131405666967695) (lf 9371846809433940754486) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 738678309751390228) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167751181) (lf 878301992559493136) (lf 5167751181) (lf 5167751181)) (node (lf 62125695672361) (lf 7600878300367170224158) (lf 62125695672361) (lf 62125695672361)) (node (lf 974937) (lf 9298239989218691383372) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 1098968479770247204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7674638256168252833928) (lf 1116987273641295907) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136351657132200) (lf 900812290088566824) (lf 136351657132200) (lf 136351657132200)) (node (lf 761933) (lf 13959323728) (lf 761933) (lf 761933)) (node (lf 1711436586065756268) (lf 6567788577942053109796) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 303139) (lf 131954482479188) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 927836086876094508) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 7674512144379207122956) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 8707664936990316838954) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 11068532859376786292748) (lf 1116971880478834704) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750412305) (lf 1135007169977679926) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 90169885884436) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301854223) (lf 878300893987373086) (lf 5301854223) (lf 5301854223)) (node (lf 7717969971) (lf 9298077834343338311710) (lf 7717969971) (lf 7717969971)) (node (lf 1728663) (lf 1080987063388209236) (lf 1728663) (lf 1728663)) (node (lf 1135043461982863588) (lf 936842191719497770) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 98966046916740) (lf 107214463991860) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341855) (lf 9150512894450206359592) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 81372987424776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 7231916400593078714404) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6641602578041397330052) (lf 1144050657881211000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035209) (lf 9372026947921477763116) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 8707601870102859120652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522869) (lf 130853293113386) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 7379454321087469649950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858316945) (lf 9298077857433082495048) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 7010564470111323176980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 810740302842593320) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058227) (lf 9298239963929923944478) (lf 12685058227) (lf 12685058227)) (node (lf 729161) (lf 9298276037806919712880) (lf 729161) (lf 729161)) (node (lf 16712130791) (lf 882803394237464626) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056275651919880) (lf 1008906383028650038) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1548465) (lf 6715425585324827770924) (lf 1548465) (lf 1548465)) (node (lf 1876163) (lf 6272640657369000624136) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8707718976887310499876) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 9298059832039456702516) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1044938477039058956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 107763951239216) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 15570796648) (lf 1204363)) (node (lf 128104984289445) (lf 9297969740255699828752) (lf 128104984289445) (lf 128104984289445)) (node (lf 8117504253868195217548) (lf 9150666023434607001652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 10738581518) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 7449436175) (lf 6715425577628246376478) (lf 7449436175) (lf 7449436175)) (node (lf 8855446076609906933904) (lf 9150512914241415659596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 129752305074196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88520417976457) (lf 918841537910636588) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282290327) (lf 9297969753449839362088) (lf 12282290327) (lf 12282290327)) (node (lf 1663131) (lf 1826976) (lf 1663131) (lf 1663131)) (node (lf 8389615723) (lf 1098986071956291652) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014166282383) (lf 1008918479804039244) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026932878448541828) (lf 900814489111822380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 8560145008904202862600) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 114360350015526) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 10000343173) (lf 10000343173)) (node (lf 128654337392778) (lf 7600977371862391160848) (lf 128654337392778) (lf 128654337392778)) (node (lf 8781650092566125297806) (lf 9150503894947532996662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 801728704534691860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112709673787525) (lf 1008913528579162128) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686313) (lf 9150404802561591132190) (lf 11879686313) (lf 11879686313)) (node (lf 679959) (lf 1008919572671791182) (lf 679959) (lf 679959)) (node (lf 68727597867061) (lf 103365234393126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 1144008871808172067) (lf 12013723795) (lf 12013723795)) (node (lf 172631513251882) (lf 9298059825442386935848) (lf 172631513251882) (lf 172631513251882)) (node (lf 16980353229) (lf 7674476113383164837896) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245757) (lf 91270471270436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351843) (lf 139648916504660) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 9371873825534146887724) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 792721504743063564) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 936852087995236394) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 9150593946049359642640) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388905489) (lf 9298167919530025418806) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 6567806583544469602324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124972175) (lf 918823944785068062) (lf 113810124972175) (lf 113810124972175)) (node (lf 819754100241744018) (lf 9150512888952648220702) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1630359) (lf 1117024657037197396) (lf 1630359) (lf 1630359)) (node (lf 1135041812513980596) (lf 1098971778305130538) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 188435) (lf 1116999922052169780) (lf 188435) (lf 188435)) (node (lf 8523341855) (lf 1116985074618368040) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 801728703729385480) (lf 123709622460577) (lf 123709622460577)) (node (lf 115457101795695841518534718) (lf 96768029491236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113556504708) (lf 6715326490739862650896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 7379517383576880857140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 846770197829599244) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 97868346441776) (lf 3506487) (lf 3506487)))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707709974640019669132) (lf 8264898036627138740254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353743) (lf 9298086864632337252424) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 936852086518841364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361882121) (lf 900812295390167080) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058197) (lf 9372080983420424912926) (lf 12685058197) (lf 12685058197)) (node (lf 16711885001) (lf 1044909887320645640) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 11946688562) (lf 17114783975) (lf 17114783975))) (node (node (lf 153937533632520) (lf 1080971125167358006) (lf 153937533632520) (lf 153937533632520)) (node (lf 104466222547104) (lf 8264952087519248678956) (lf 104466222547104) (lf 104466222547104)) (node (lf 1892547) (lf 7010510420318724866056) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 129753378816036) (lf 3227913) (lf 3227913))) (node (node (lf 57727112241161) (lf 6715389541134645952528) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 9150503893848021368884) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 104463000387596) (lf 7449976939) (lf 7449976939)) (node (lf 3293511) (lf 134152230699056) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 16376103028) (lf 1597587)) (node (lf 11879653513) (lf 8264961079325340647440) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898083468) (lf 9372062981116543303732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 846773496498749454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 7449600015) (lf 810734799982854174) (lf 7449600015) (lf 7449600015)) (node (lf 1728707) (lf 1117004865827668044) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 792723705108496420) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114909770817677) (lf 94568939421740) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711606453) (lf 7600878305864728363048) (lf 16711606453) (lf 16711606453)) (node (lf 6510321749) (lf 950363986791481392) (lf 6510321749) (lf 6510321749)) (node (lf 17114833147) (lf 13959954512) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104910) (lf 1144026468625399884) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217785703672605851654) (lf 9371846803936382615596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 127552476479496) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 846773498377797674) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 9298077826646756917264) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 8265069186607118663734) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 1044923084413141012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7527046280383705464964) (lf 1134996725959720976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 8265042151815214858270) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038938879508502) (lf 1144027563506171982) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676557187077582389300) (lf 1071947981517602854) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 696341) (lf 819754099167117364) (lf 696341) (lf 696341)) (node (lf 139100905971885) (lf 8265060171711282511912) (lf 139100905971885) (lf 139100905971885)) (node (lf 1040479) (lf 6272532570977943535624) (lf 1040479) (lf 1040479)) (node (lf 139104127525053) (lf 7010528450110397169700) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 29140078370853) (lf 1117015865977405536) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 1135001672419541036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1062937482385784844) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 1098981674580869162) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059277) (lf 9298239956233342550032) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192777) (lf 9372026953419035902006) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 9002776801278559600660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927820697673220230) (lf 107212987596830) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1089971177395601554) (lf 1116979577060229150) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288981) (lf 1144050653250650196) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 855780696961564720) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691241495) (lf 1144013272338382900) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 9150593959243499175976) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714698912) (lf 1098966279136378888) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443547838) (lf 97867541135396) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88859811120682653817520134) (lf 8855148803294062952464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8855256909476329340980) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 846773496364531724) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 1062952877964492848) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900812294115631238) (lf 3449251) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288686607) (lf 9371702681051725103134) (lf 3288686607) (lf 3288686607)) (node (lf 132505178579145) (lf 1135017065582329928) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 12617678868) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605750796) (lf 1008898686447255592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103915996881045) (lf 7527046293573482151976) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 122606285062156) (lf 761931) (lf 761931)) (node (lf 13872496543863466164312) (lf 127555966599272) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 19059081228) (lf 1144021519950659638) (lf 19059081228) (lf 19059081228)) (node (lf 1630403) (lf 9371756731943835041836) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 846770197561163784) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 8560054953404329705510) (lf 3293453) (lf 3293453))) (node (node (lf 57727649128457) (lf 8264916043329066860560) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 8265069185507607035956) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059)) (node (lf 3490121) (lf 12617924658) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1138821) (lf 3440973) (lf 1062953978281427006) (lf 1138821)) (node (lf 11879653543) (lf 6715425569931664982032) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 1116991671688134708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 738678309348737038) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 4228259855) (lf 7600833264370896437278) (lf 4228259855) (lf 4228259855)) (node (lf 132506252353737) (lf 9298239987019668127816) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 104463537258516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015053) (lf 1135014319756378152) (lf 97316511015053) (lf 97316511015053)) (node (lf 30239992635415) (lf 9297933724652820332584) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844770111562) (lf 116010423418930) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16712130793) (lf 1062953976402378814) (lf 16712130793) (lf 16712130793))) (node (node (lf 156136825323532) (lf 1080973874818842696) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 846774597621006374) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 129757942218856) (lf 4630585349)) (node (lf 368683) (lf 7527172381168909221904) (lf 368683) (lf 368683)) (node (lf 100949364644900102929465358) (lf 8855337975369133785142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 8781505941087655018510) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020038157) (lf 878294295977984016) (lf 3020038157) (lf 3020038157)) (node (lf 3288670225) (lf 9371756724247253647390) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 9298167931624653324364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 1044925284241702948) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638247921714299016) (lf 1008900880973979692) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 2039989) (lf 9371765736944066543656) (lf 2039989) (lf 2039989)) (node (lf 8389369941) (lf 1827004) (lf 8389369941) (lf 8389369941)) (node (lf 1144052860663513322) (lf 15973220462) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 15100813471) (lf 1144027568137027662) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 78074720927756) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 846774597889441834) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 9371873810140984098832) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434569) (lf 1008906378532257846) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 6272631656766815633428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080514063) (lf 878296495940796446) (lf 2080514063) (lf 2080514063)) (node (lf 1466419) (lf 918821191039942686) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 9298276019115222040654) (lf 1777815) (lf 1777815)) (node (lf 139104933028069) (lf 103365502828586) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 98966046916740) (lf 98961684070435) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341879) (lf 927833887852838952) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 9002650693891923230728) (lf 1826975) (lf 1826975)) (node (lf 9335178535360133824700) (lf 6567833613938326896676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413499013) (lf 1135039060579942512) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 9371954890327439704108) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 6567779557548658819084) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 114360618450986) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1140924421) (lf 3375473) (lf 1140924421) (lf 1140924421)) (node (lf 130304007577765) (lf 6346436652957855711262) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858317001) (lf 918844280784126024) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788341966) (lf 7674638249566820237332) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9346855575561) (lf 1134996726899245086) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 9298167906335885885470) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967257) (lf 9298276029010826690656) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 11812470832) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 100066497560630) (lf 12282159239) (lf 12282159239)) (node (lf 1564849) (lf 9372026945722454507560) (lf 1564849) (lf 1564849)) (node (lf 1892581) (lf 846766899026231304) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 1062952877159186468) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 7379454313390888255504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 8265042163909842763828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835670185) (lf 8707664920497642422284) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 8781505959779352690736) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 13154877508) (lf 1138823)) (node (lf 128104447402121) (lf 8264952072126085890064) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 9150593965840568942644) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 801728704132038670) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 2886000655) (lf 9150359766565317345310) (lf 2886000655) (lf 2886000655)) (node (lf 8265082710607389065360) (lf 9372081006510169096264) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856721) (lf 114359142055956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388647) (lf 8264952085320225423400) (lf 12282388647) (lf 12282388647)) (node (lf 1810587) (lf 134155385176180) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 936856485370658884) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1288081174635470862) (lf 927853686511222860) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 918844288368394372) (lf 9371765739143089799212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693605) (lf 97865662087176) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 12617826342) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 128654404575394) (lf 9150485859658302554128) (lf 128654404575394) (lf 128654404575394)) (node (lf 131405532717199) (lf 918834385179476022) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 747685509006147604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017446539126980612) (lf 900827137522073616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 819741999237611550) (lf 62125695672337) (lf 62125695672337)) (node (lf 729111) (lf 9298276018015710412876) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 11007164452) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422724115) (lf 1116999921515298860) (lf 3422724115) (lf 3422724115)) (node (lf 4228276267) (lf 8265042157312772997160) (lf 4228276267) (lf 4228276267)) (node (lf 1024093) (lf 15972810835) (lf 1024093) (lf 1024093)) (node (lf 1711436586065756252) (lf 846768000416923684) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 319523) (lf 136352529055828) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 8855364991469339918380) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 81373255860236) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 97867943788586) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292645) (lf 1134986279256752144) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434513) (lf 1144014369366638646) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 6567788569145960087572) (lf 8523735119) (lf 8523735119))) (node (node (lf 87420906365067) (lf 819744752982736926) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 9371864810638310735902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827015) (lf 1117015860944044116) (lf 1827015) (lf 1827015)) (node (lf 9298276040563618513076) (lf 1044928582776586282) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98966046916740) (lf 1008905283517022260) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309023) (lf 9298086847040151207976) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 738678308946083848) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 8560081973902582349860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113757855906) (lf 1144052856904466556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906121) (lf 9298276000423524368428) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 90169349013516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 134151828045866) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899282953) (lf 3178869) (lf 4899282953) (lf 4899282953)) (node (lf 8707709976289488486564) (lf 7527028273677414498334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573321) (lf 927851480038883400) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 9002812830075578630164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898505) (lf 878300894658461736) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170917) (lf 9372026940224896368670) (lf 12148170917) (lf 12148170917)) (node (lf 991321) (lf 9372063014101892137072) (lf 991321) (lf 991321)) (node (lf 16712130743) (lf 936846589766008882) (lf 16712130743) (lf 16712130743))) (node (node (lf 153937533648916) (lf 1008913531129298998) (lf 153937533648916) (lf 153937533648916)) (node (lf 1548449) (lf 7379508371979579588652) (lf 1548449) (lf 1548449)) (node (lf 1876131) (lf 6494001586253917896712) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 104464611000356) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 8855193839290336739344) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 918833285667848244) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 1062952875548573708) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 127555160834096) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1099008064067895404) (lf 1335435)) (node (lf 11342749833) (lf 9371756716550672252944) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 9298239976024551850036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 6272631653468280750094) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 4228177935) (lf 7379508364282998194206) (lf 4228177935) (lf 4228177935)) (node (lf 8855446076609772716176) (lf 9298086866831360507980) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 130851816718356) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 97316510998665) (lf 927836086473162787) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577388711) (lf 9371756729744811786280) (lf 16577388711) (lf 16577388711)) (node (lf 2056347) (lf 950363985986175012) (lf 2056347) (lf 2056347)) (node (lf 1024123) (lf 13154648132) (lf 1024123) (lf 1024123))) (node (node (lf 105014032031887) (lf 1080976073842098252) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 8855337969871575646252) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8781505937789120135176) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 8781695105466144456742) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8265060158517142978576) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 9298077847537477845046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167116) (lf 103364831641620) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552868493) (lf 1080971122617221136) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833321) (lf 9297978755151535980574) (lf 132503030833321) (lf 132503030833321)) (node (lf 974919) (lf 1080977167783460942) (lf 974919) (lf 974919)) (node (lf 66528306045013) (lf 855775199403425830) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 172051) (lf 1144008874291871788) (lf 172051) (lf 172051)) (node (lf 12685058221) (lf 9371846801737359360040) (lf 12685058221) (lf 12685058221)) (node (lf 138553499295948) (lf 5460875831733246869512) (lf 138553499295948) (lf 138553499295948)) (node (lf 139105067180221) (lf 6494019616045590200356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368227) (lf 139651063988308) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 1008900880974118956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 103364831576076) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 1044938479052324906) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 9298167898639304491024) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192781) (lf 9371954895824997842998) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 846770198366470164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089971177462849698) (lf 9298086841542593069086) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023575) (lf 1135039055815114836) (lf 2023575) (lf 2023575)) (node (lf 1135043461982748852) (lf 11409817642) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 253975) (lf 1135006070465789987) (lf 253975) (lf 253975)) (node (lf 12819292319) (lf 1134999473396285480) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 936836692550746120) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204578889967) (lf 846774597486788644) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1368103) (lf 7526983229984559317008) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 7527091336166825705524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 7010528436916257636364) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522871) (lf 855787295105073200) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 8855193846986918133790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573265) (lf 1008916274136907848) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 1062952876085444628) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398541) (lf 900827139132686376) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443220149) (lf 6641602578033813061672) (lf 16443220149) (lf 16443220149)) (node (lf 136354476007624) (lf 666609716234977292) (lf 136354476007624) (lf 136354476007624)) (node (lf 17114783927) (lf 104466222415934) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 1116999922186387510) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 8855247897879028072492) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 130852890460196) (lf 3293449) (lf 3293449))) (node (node (lf 26940786647049) (lf 7379472327789397770256) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 9298077846437966217268) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 107761535320076) (lf 7315742763) (lf 7315742763)) (node (lf 3408201) (lf 855787295239290930) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 127556100358206) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 8855256889685120040976) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 9372080995515052818484) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 96766553096206) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8264952079822667284510) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 1135019264605585484) (lf 1990867) (lf 1990867)) (node (lf 1085497268139327664) (lf 801730904363253796) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114910844559501) (lf 94563637682220) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499305) (lf 819747496795750440) (lf 1499305) (lf 1499305)) (node (lf 6510321741) (lf 936845485086998576) (lf 6510321741) (lf 6510321741)) (node (lf 16980599027) (lf 1071984265401319528) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627843072142) (lf 113262784577614) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 7600977387255553949740) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 130851011411976) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 7010555475006696325162) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9371864802941729341456) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 8855364996966898057270) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 1062937482922655764) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401546) (lf 1135014318145765392) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879653521) (lf 8855337962174994251806) (lf 11879653521) (lf 11879653521)) (node (lf 1777875) (lf 9150593980134220103758) (lf 1777875) (lf 1777875)) (node (lf 112434528969722038816768052) (lf 1098969579281874982) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5704425477) (lf 819754092724666420) (lf 5704425477) (lf 5704425477)) (node (lf 138551150149804) (lf 8855355982071061905448) (lf 138551150149804) (lf 138551150149804)) (node (lf 778271) (lf 6567680476157833232392) (lf 778271) (lf 778271)) (node (lf 1139548161054703836) (lf 8560054952304818077732) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044227608610) (lf 1135030262339436640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595147973) (lf 1144008871808499756) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1071944681640542220) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 12617859114) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 130304812884139) (lf 9372026932528314974224) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750363153) (lf 9298276005921082507318) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017742) (lf 93468420816916) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927828394321764490) (lf 1008895937332641822) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1482805) (lf 1134993975838146590) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 1144052852273938516) (lf 5973385289) (lf 5973385289)) (node (lf 8121147495) (lf 1044931881311469616) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671546515) (lf 1144021519816441908) (lf 10671546515) (lf 10671546515)) (node (lf 139650796011678) (lf 9298167911833444024360) (lf 139650796011678) (lf 139650796011678)) (node (lf 1013431976446263456) (lf 10738532360) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555359906676926) (lf 855787294299766820) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 819747502366670982) (lf 9150296708473952649232) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 9150404814656219037748) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 7010555458514021908492) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522875) (lf 1071960077219250224) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900812294115631236) (lf 3473785) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7449485355) (lf 6641602572536254922782) (lf 7449485355) (lf 7449485355)) (node (lf 114912724066449) (lf 1144024264971288648) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488510795824) (lf 7674701299961603538964) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389090457605750792) (lf 1008913530189774888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702859460773) (lf 774711500521963560) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 116009483894820) (lf 1007709) (lf 1007709)) (node (lf 1693419988264583256) (lf 129754989854828) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 156136825323532) (lf 918844288233209928) (lf 156136825323532) (lf 156136825323532)) (node (lf 1663171) (lf 7379517379178834346028) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 7010528434717234380808) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 6567833615037838524454) (lf 3375377) (lf 3375377))) (node (node (lf 97318121824421) (lf 8855211853688846254096) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162573) (lf 9150512901047276126260) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 134149814779916) (lf 16846282987) (lf 16846282987)) (node (lf 3244363) (lf 8560145031993947045938) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1098982775300456510) (lf 1204357)) (node (lf 97318121824393) (lf 7379508356586416799760) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871693) (lf 1135006070466052148) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 747685508603494414) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 7449600049) (lf 774706002963824670) (lf 7449600049) (lf 7449600049)) (node (lf 123709085524113) (lf 9372026963314640552008) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074449) (lf 7674728321559367811092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059469) (lf 1144021519011135528) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512784544503578646) (lf 9371720700947792756776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827037) (lf 122607493185586) (lf 1827037) (lf 1827037)) (node (lf 16712114409) (lf 1071961175657136190) (lf 16712114409) (lf 16712114409))) (node (node (lf 1302559) (lf 1117002671837872200) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 8855256905078282829868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 8781442887394336833544) (lf 7047258149) (lf 7047258149)) (node (lf 3391763) (lf 7010564480006927826982) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 130857453863016) (lf 2483134469)) (node (lf 352267) (lf 7600959357463881646096) (lf 352267) (lf 352267)) (node (lf 100949364644900102929432590) (lf 9150485880549023481910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 104463134605326) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167521805) (lf 774698303698001936) (lf 5167521805) (lf 5167521805)) (node (lf 7583703081) (lf 7379517371482252951582) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632852) (lf 9371954907919625748556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 1062939682751217700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638256168252850316) (lf 1008913530458210348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711590057) (lf 7527172394363048755240) (lf 16711590057) (lf 16711590057)) (node (lf 761941) (lf 12751364158) (lf 761941) (lf 761941)) (node (lf 2072701) (lf 16375873652) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 123156241842260) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 720657313635139596) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 7010564482205951082538) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 1008885487811330064) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523123217) (lf 1080963973643927606) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574799) (lf 846766899831537684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789811215) (lf 810734797835231262) (lf 43432789811215) (lf 43432789811215)) (node (lf 3691421747) (lf 8265060166213724373022) (lf 3691421747) (lf 3691421747)) (node (lf 1728711) (lf 9372062995410194464846) (lf 1728711) (lf 1728711)) (node (lf 139104933028021) (lf 855777398426681386) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10000416900) (lf 98966985932852) (lf 10000416900) (lf 10000416900)) (node (lf 516127) (lf 8265069178910537269288) (lf 516127) (lf 516127)) (node (lf 1843297) (lf 8559955857719852957704) (lf 1843297) (lf 1843297)) (node (lf 1139544861982818492) (lf 846773497975144484) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125906229502117) (lf 1144046259834699888) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 9150666019036560490540) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 846766899294666764) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 9003074050948594499626) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2751602697) (lf 3457393) (lf 2751602697) (lf 2751602697)) (node (lf 103915460010125) (lf 6641584558137745408030) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 8855355999663247949896) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 96766955749396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854093) (lf 1135014319085289502) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387172460461703188) (lf 9371954882630858309662) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 794713) (lf 9372063005305799114848) (lf 794713) (lf 794713)) (node (lf 16712130803) (lf 103366039699506) (lf 16712130803) (lf 16712130803))) (node (node (lf 819742003734659206) (lf 100061195821110) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564833) (lf 9298275998224501112872) (lf 1564833) (lf 1564833)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 1098981674178215972) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 7600815242275805528080) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8855337974269622157364) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 855787292689154060) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 104465416306736) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 13960183888) (lf 1204359)) (node (lf 11879653541) (lf 8855247882485865283600) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 9298167918430513791028) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 1071944681774759950) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 4228210703) (lf 9297933719155262193694) (lf 4228210703) (lf 4228210703)) (node (lf 8855378520966094717072) (lf 927853679062138956) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856689) (lf 8781695095570539806740) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114909770817679) (lf 900814488306286627) (lf 114909770817679) (lf 114909770817679)) (node (lf 12282388631) (lf 8855247895680004816936) (lf 12282388631) (lf 12282388631)) (node (lf 2056403) (lf 1310803) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1062957274937262148) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777367054) (lf 112161125466188) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1044938476770623496) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 9002866883166711824422) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 1053936882281627786) (lf 9298059812248247402512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 8265060179407863906358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 765699907515662356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743115) (lf 918841536031588368) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695639569) (lf 8264961087021922041886) (lf 62125695639569) (lf 62125695639569)) (node (lf 680007) (lf 9372062994310682837068) (lf 680007) (lf 680007)) (node (lf 68727597867109) (lf 765703206855852070) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10109185075051545919507) (lf 1135001675037114412) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 172631513350194) (lf 8855337967672552390696) (lf 172631513350194) (lf 172631513350194)) (node (lf 15101305037) (lf 5239505895649074839560) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065690716) (lf 7010510435711887654948) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 352291) (lf 138549404860500) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 9150512896649229615148) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 738678309214519308) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 855787294702420010) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511147) (lf 1143993478645710864) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750395977) (lf 8855446061760190873654) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 846767999343181844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431691) (lf 878301993499017246) (lf 113809185431691) (lf 113809185431691)) (node (lf 133602945179827) (lf 927828390294700062) (lf 133602945179827) (lf 133602945179827)) (node (lf 1826967) (lf 1135030259721961556) (lf 1826967) (lf 1826967)) (node (lf 1135043461982863540) (lf 1062942981286101034) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12080816260) (lf 1008913530995081268) (lf 12080816260) (lf 12080816260)) (node (lf 8523341879) (lf 9371873823335123632168) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 765699906710355976) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 8707655926492527198244) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412490009117514285188) (lf 6346391609265000529936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 9372062976718496792620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 6494019602851450667020) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 7010564485504485965872) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3195253) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 7600815249972386922526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595529) (lf 8855365006862502707272) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 97866467393556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398543) (lf 819747502097350696) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443154611) (lf 9298275992726942973982) (lf 16443154611) (lf 16443154611)) (node (lf 15101272265) (lf 9372081028500401651824) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 1062947379332612146) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056275651919880) (lf 1080963973643681827) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685025441) (lf 7527082324569524437036) (lf 12685025441) (lf 12685025441)) (node (lf 1925351) (lf 6567788562548890320904) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 127554355527716) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 9150341744470226436112) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 8265060178308352278580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579047833768) (lf 1098981672567603212) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162439) (lf 9003074054247129382960) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 15839232108) (lf 1597579)) (node (lf 15637749925) (lf 7527091316375616405520) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 9372026952319524274228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091627) (lf 6493992582353198022670) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 7449600039) (lf 7527082316872943042590) (lf 7449600039) (lf 7449600039)) (node (lf 696403) (lf 1008918473160163404) (lf 696403) (lf 696403)) (node (lf 1085498367919587504) (lf 134150351650836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114908697043081) (lf 927848737165393964) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 7379517376979811090472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 14161362986) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 1044949473497514064) (lf 1040507) (lf 1040507))) (node (node (lf 8191075032088930599054) (lf 1117004870861127756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 9150485875051465343020) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 104462731952136) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 127554489745446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8855355968876922372112) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 9371864823832450269238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 855771900063236116) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 774698310208405636) (lf 1116982327450206224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 9371765731446508404766) (lf 11879686289) (lf 11879686289)) (node (lf 581655) (lf 1117005965339295822) (lf 581655) (lf 581655)) (node (lf 66528305913909) (lf 1044926383753330726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 172037) (lf 1144021519279570988) (lf 172037) (lf 172037)) (node (lf 16980091061) (lf 7600977385056530694184) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 720654014831771656) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 6567806592340562624548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 1080958476085788716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 855771899526365196) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 1062952877561839658) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 9371954874934276915216) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 9150666024534118629430) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 7010528441314304147476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 711647915559436422) (lf 927848736225869854) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 1008893184392724510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002143725928598) (lf 1144046255204073556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 801737501433020464) (lf 2023543) (lf 2023543))) (node (node (lf 188423) (lf 1135006073083625524) (lf 188423) (lf 188423)) (node (lf 17114325175) (lf 1144006672785244200) (lf 17114325175) (lf 17114325175)) (node (lf 8302034753247350751392) (lf 1044923083607834632) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204578824383) (lf 7010564478907416199204) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3691323431) (lf 7600770206279531741200) (lf 3691323431) (lf 3691323431)) (node (lf 8560262142083443769480) (lf 819754093865517108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 8707628891700623392780) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 882808892869345328) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454313395251101828) (lf 3408249) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288686631) (lf 9150341752166807830558) (lf 3288686631) (lf 3288686631)) (node (lf 132505178595473) (lf 1080973869248577608) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 1071960075340202004) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509398537) (lf 927848736896958504) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148056213) (lf 6715389554328785485864) (lf 12148056213) (lf 12148056213)) (node (lf 778333) (lf 87970326142988) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 107764757299268) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 1135007172595253302) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 9150395803058917769260) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 6567806593440074252326) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128485) (lf 7527046280379342618640) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 9371864822732938641460) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 1062952878098710578) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 872488965) (lf 3473749) (lf 129755123646526) (lf 872488965)) (node (lf 15637749897) (lf 9150404794865009737744) (lf 15637749897) (lf 15637749897)) (node (lf 61028331806735) (lf 7600959378354602573878) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 936852086116188174) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140957195) (lf 3539327) (lf 1140957195) (lf 1140957195)) (node (lf 3288703017) (lf 8855247890182446678046) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 1144026463994544204) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 103365100175396) (lf 7852679219) (lf 7852679219))) (node (node (lf 114909770817673) (lf 107213927120940) (lf 114909770817673) (lf 114909770817673)) (node (lf 2039991) (lf 8264961092519480180776) (lf 2039991) (lf 2039991)) (node (lf 8389402717) (lf 1540179) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 15570567272) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 1008919579315667022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 918828887621337132) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 134149546344456) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 8707655929791062081578) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 8855364976076177129488) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 9150512902146787754038) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 1071944682177413140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 1144021517400522768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686377) (lf 9150485867354883948574) (lf 16174686377) (lf 16174686377)) (node (lf 1827033) (lf 9298167932724164952142) (lf 1827033) (lf 1827033)) (node (lf 112434676543674628493180980) (lf 11141382182) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5704687637) (lf 878301994975412276) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 9150503887250951602216) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 7010402333927667777544) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703804) (lf 8707628904894762926116) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 8855446056262632734764) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 10738565132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 8707718980185845383210) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1140924423) (lf 3244397) (lf 1140924423) (lf 1140924423)) (node (lf 130303739125901) (lf 9298275985030361579536) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843385361) (lf 9372062982216054931510) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374758) (lf 6567833605142233874452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394321764486) (lf 1008913529518686238) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 29140480991253) (lf 1144001175227105310) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 9150666047623862812768) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 1062946279820984368) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 918841538581725238) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 9371954888128416448552) (lf 1564861) (lf 1564861)) (node (lf 942147) (lf 6125057697579801018376) (lf 942147) (lf 942147)) (node (lf 1148553160883421374) (lf 882808892064038948) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1035927981128999074) (lf 9297870661063897497616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7181279307) (lf 9297978767246163886132) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899561) (lf 8707655913298387664908) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 1098981674983522352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 4228259879) (lf 6715389548831227346974) (lf 4228259879) (lf 4228259879)) (node (lf 132506252353741) (lf 9150593976835685220424) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 8560145015501272629268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389090457605734408) (lf 1080956280485314600) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857884217955877012) (lf 8264916056523206393896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 122606553661476) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 134153036365940) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 19059671060) (lf 927851487487967304) (lf 19059671060) (lf 19059671060)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 8781415865796572561416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 846773498109362214) (lf 3408145) (lf 3408145))) (node (node (lf 11342766245) (lf 9150359758868735950864) (lf 11342766245) (lf 11342766245)) (node (lf 59928551661581) (lf 9298086853637220974644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 7010429358823966933006) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 104465550524466) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p32180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c3d5c7e10f5544ce29784810aad44b61a7874ca19b14543a0481da2660c7c57b8159103a2c1c29d90cd06da0d9c8a58aff034a29941a89008a19f21ec3e850cda2660c7c57b8159064a2bd440e8b070a7643347938d1322962bfc867912d15f9452e29084e721ea05b48a4c83f228f21ec3c651458d72435a373c6eb0dce15fa87bd04721ed450e32b842ea283150c1ac81990a2a1d6a881c5370a9620ec44a8155068e440a886d10d0f4144fe39187210afd44f601c913b828a44e600980bea26f127439086a6a26b04ec57e5133864a04e457a513185263f72421c8451085207640e8a6515fa44be09d852702fe1e5c445878b02aa13840b6413182620b4a40ecafd0dd2150c24b84e10a4e04ec89587970f32222c43d878b103a05b4253815915ee0d6c18d875b15ea1c6c896c6b9160944ae09d852702fd44a657e911f15fd449e0bf9125a17a1e2a891c1552166062a890d04b02d9447e28d9037107a222c3cb807d827605fa03dc07b000601f288ec5310e8143162ec90c4a12716bc2c99092a23714f4062818ea23302f4888c0a71be11b1637485430d821b1438d9110a22f14f41a3818aa22b04ec865c4972195444e38a872ca2231d64887c64f0ca615fa883c53b220d443644a883aa1a714ec869510b8a8a0d54884c1630331441e2a6883b112a434e3d0889321a544160bb80cd032d435e270849721ad1f563f087d4a2071e840c55101907643fe44a8892a1fb178434e50fb81ca05f287cc5330c4e1d0a87bc53b0dca0d443a650cda19a2bf287ac4e70a9943ce324874ea1e31c5429e815b058e0d0c19787d911161e8c0c550ef8a7e433a1ebc39d07ad43b64458888a1d7223487084a6a1d32084422888f0e59439e05380691a6143961dd90e390361fd644587f4a1c321ec40e50df892e136c253906b206d437629d8711216a1d3486dc88921b3222c44b50d7894e05b486ac81b11161e2a869c18b09721d32868c81b11161e8a867c4f12175433629384970d52138409d90cb894e207443d879902fd43262d78758a18f1cb42a6905ba0b62222862c6e90a86173c2bf87230c9e1d62861c0c701f9430636086c50afd1ea642287a8a17f41740bf50bd91161e5a85dc5310ab142e6421884510fd42de2a186e90eb542d6388872ca16705fc858c7a1215f22543ca505382ee06620dfc02f037d0fb61f69052a15b023c51945bb8b7616e426b50ab8dea1d6a848c1b50b764242854c87f0f2321143c847bd8b2617a21dec597077a17b212fc105016d08c62fd808f04be08c23d7c7bd0f5d030639c859b0c79026604c8516817b02f400280c0a14f13cc26b50a58bf608b2851c68f0b2616d410485e8a14316d4104907c957b13042618abca13f16bc32f509d812a08ba84dc37707fe0e1a3f5c8390fd5103e05f8407880e103c28b509984a2023c115509784a208c284ac37709420e12849c6810bd5424602d81e2a11f17dc31b508d86ae197a3b1c7630001422e2cf863687270de42068392a1130ddc2c784a1070d1f160d9803f05f6074a3c9c8830f891dbe3b78792a10f144420b473f8e7e142c3a3508586f20e4a841c05b09ad42062d785eaa0ff16bc2f448718fd2218e431887084cf06cc01d8267039541f602b81e08f7b22143de486183ba077c006856f046518fe0d9863e8ed71dac43047b791061eda3dcc1b3008216940e847658eca1ee2428c5630ed621426cac5fb045d361e1bc80410b4a0e3a20dc379008216941c844158836142420a477b90721dea3f3c8730fcd35fe0d980410b4a073a648c85f0f6321cc3d841c18b1a00ac0e04c638c0a026c118484d8eca21342b14a338c0208ba31fc2d305aa001c2b481d28c7718ec2b3863e944f1df406fc8950f41037606e800d01bd28965138a33144a114421d8a3e944f318c5128a2b087e289a631cc6318ce11046374c6388b211346314a3388be114c2238c90944b28cc51b8445144935f658185c7172d35ce6b98d7d1b060a446c34d7d84fa09e46ca4d739af235fc1438d7c9ad735cc6b58d7904fe35f26b9d07d1ae609e46b6507d851609dc6c1507b8afe195431c4d43812a17ec1194d3ba0f634ec6a1828f1afd34ee14d82911a7541ee6be8d3f0526365283cc5b70bee199a55ec53f0aa61d64288842e8be317c45358abf0b8a2af283bc87d0ff321a43fc50758a7e13bc24385568be317c453b85c314e917c62e385c915d117be2f885650bdd359e0f881e91acd41ce29f84f10ab141c629f846707ce10c282ac54120a90f160478251016d0ef61e283bd09ad41be3008660a0db180c11745ff8bfa19721ecc17700390f4e1ec84c107a517f62ff85fd0a2d41ae41e90699116206a833c527094a41960be9063903a418643d8798a0bf14840be854b20bb1e5c82dc88b1079204e1ee84028edb1db4409505989de14fc23690530a12155282bc541073a0f9c2328430a0ab0e7421a5053873a14fc2368430a0a314fc23c852f0aa9413e35282d88ccb180411946638cca15bc331504d82e2412e3d088950f1141263a690478f52211444e5045813208c2821c5950bcd4106316857ea07f187c317857ea07b0b1c183503b92a625442bf503989da1bf281bc53709b6146c2a6503582b6062a819c53708c2139c2a750318a3a14dc22b854989ce1522817c08d0122145a816c1ab037d) (ReplayFast.packedGroup 6 0x43aa3d0c7a1112a468223cc53f0a5e11e42ab52338a7e13cc242855c960f14dc58352318a5a444a2a6c52d0a6e1534917c83d0f2f222c3cb922d8a5a05fa40dc81b11161e2c0b4521b8d72486a404c845101143ae24b852d21d548ae410888ea2bb14fc8ae47f5872e204c1db87f5100543ae396814321d548a687183b4a1eb14dc87a522789da1ac48ca918ba3161bfa912c0cd01a200728cac4ed0a5a4652911c2af1fc148861e983d10b2a16cc2f4521f90ea487644a87a122d1486e29691d4a43314dc2a652178d62431e38a90c693c705544f1521589da01b42e4921382e242a43805211869245b2907c52f08ce1042444c6db0e2214b435986fd10ee222c444872ca41b14f40aa818aa417116c33f50d38366434a904c71f0e3a15fa3fbc87b0fed480631092008f3f1f843cf52078a4e04ec902d12702d1480e298916aa403185c2bf51ff8a622bfa8fec70110ea224e44a853b11261d3285dc53f217547ee85c8700a3f3451c0b451f7912a224c86c50f38e2e43ca85fc13b0a4214dc85f8548a3eb189c39f5155912a224c879c3490a7643ca86cc71722a91f6637291f3235243643ec51078a421c5c1a59107095a12ac82451f38e2e0d148b24db9814e36e28d5c53b0e2e1b6c38091ab10e945ae29f81a322d5459e0359166a3e3139438b834b220d47be36f8700a3db20f44458797030142ae2a2835b215546a638b853b2351129624b84a4a3d7029c1ee8404a3d304e48f3c52723cb1adc86b51e38a4e478609d90d6a3bf12e438047d18f4a21ec3e88af4a2cf459c07e87f710f61e028eec5c50b922e528edc39707714766405877ca3af14ac8d250cb8a4e432a8eac1432195474e0a1817ea3a3433c1844767800220e43b351cf8a42453629e914c946706dc51951cd82aa05b28e5c06702e1472650180a71751471e4f980a716fd40d629e8351206945a629e9168a2870e748a151c5a17a1dfa894c7010c8e44a443e4821908a20823c2c7e10f09202e44a880aa38700cc0394d95806202da432c53b0db621920b9c1b71b2905a60b984ad02d147061a78af490cb192433f875121fe21928dfc70d226e43128dec9f908962eaa8ddc49709be050c35b8527094d46ce053844101f5459e2e484e900d60e5c22383b8a25319fc433c86910cd415629986270e793e3e28b873d22a6189c1f746eb8dd6173c3864f2f9f0e3e3c1708f2e960f05648a54b058b8a1c0257cc4e115f12bd60eb830894cb11bc82a49e38e2a1b6c8d9481da2522bd44f1881d160e06941ab919714ca2c140aa852d222e1e8444a888722cd46e6296813922b62c0e892816c903b44a457a881d16061b6c0d28a65236f05548dac71723670d2c824c53b209146c609c86b315fb13b457e50618a56029c3c6c78d20c205f28d7c4ed0a5a125c09d86b1094e46b68c586fca357225444991a8a32b125c09d9194a3530d243a651a78b860ee28d2c0a702f9468e1f38516a2db14dc28f871122d94636292918c95fb05b485486fc95eb20745818af515fa2c128d0c79503012bf68848afc95eb3c04894853f103a2c0c85d833709b22bd457e919f8286149c35b90caa33b1e74422888ea31b1c4436d849709be1ac48c6519b8a4e04ec0aa90d6a3331c54359872ca09341240c551978dea45c28b3c81d1606278c37a835722ce45c62a19170a2cf2c1438a9166a32b1ac425351098a5a44228c9c42b01b9442626f86b12229141e286850722114646445879702fd463e29f916aa31b129c40d88211116211443b8897111e1bec3a5866b0e51462e8348876a1bb1b6c86e50c78a6e139428f90c6a3130c1c8c3c32f230b1f3c8c1c88b0fb11f3644a87cca30321dc37e517fa1fe21d28bec397104b225441284baa2f71bbc379857ea2f31d043a185f70b3618e257fc53f090a13bc2aa4afb91362046434881095ef189c241841693c72bdc4f18aff15f6299289ac6b121ad2bee40e8b0309da056c29e8afa95ff069457f853702b244d48a55173814e06028b8c71b0eb544b6034817093c72bdc8968a650a7a056c4f184d915f72bf409d816d22e21e2257cc13b02d9278e8b98aff0a7e42ec2ac8af90a5e278c57d9177817a45d60538dbea1ef14f41a890f6a2e714f440e8b0309ca14842a6883b22e322543d09169869a40d2812c6df20792c0627285210a992be6582853f103a2c0c2ac855d0a5e122c2438afb0c762c042f78af90c1a170c812512d903a2c0c57b86df22d2130c26284d922e22bfc57e81590a4e04ec0b690d70f121aa435886b7112a2c1457a88930a620cdc8a08741160e1c3c29d912ca2e32bdc26c84c509862074581852122de4504583516f8a6e1b7c38b834522db1d34880854ca2d7122c2ad5169a2d22c1c1ac8af706823c2a8b4c54515ee45ac57f90bb160a1c448b48895112645528b4c54521762c14296881d22d22c0a8b5c53b103a2c0c27285210a9a20ec44a8893069e14ec40e8b030dbe1c5c3a65169910e459e39686b115f94596163832ea2c713a48b0c5c30e01457e29d835321e510d623b8434a2bb14bc23f8554a2b704e40bf5159896e05aa8abc06902d5455629d86e52259454e30b871f0e79434e2cc81cca15f1c441a5817f215e434a8a8c54506aa442c8298175003943de38890f72069453e44988950f2a05fa87ac52121e9453687a8155108e)) (q (ReplayFast.packedGroup 6 0x4aee95d889aa5eb108457d874aa5e70554063816b2553451c95452f189aa0662976c397018e4bb495452efa1aa129a976c7f70771456609f90d525d10eee1dd83b909424562975c0c501f14ba6292813f0d72129a973c51108314b9604e8418a5c7032407c52e1818a1f8296fc405100e1e6a96ed2af15f14b6e0278074a5b31c44967c6db259d4b5e0aa8189818e062296ac4eb070204ec43d5249a49201d2969c8110f4d4b460b684b90df94b3e323874aa59b00dc0188414a59713b40ac92a521ae1e2c35490690e7a1294288837f08214b262888417082200f41c852c78a621552962c52b03094b0e01c80b6859f1bc416786a6a583140c3a552bf81be40d225dc4bb0ff20ee257ec6b7027e2bf2444c4ed11114af62f985810b9a18544198854a577204421252b98e224ade36d874aa56b03141a9818f208e1d32959d2a5215247ba958c03300e94abe3b7889ea55b00c420950e3a1c6128a955c09514654aa63d28188a54f1b6c3a645fd8c9a1d42216c5fd085a0fba952c15902e14a8e1cb8422a54300dc1c6529f855203f294ec59b0c6d4a6e04580bea12f059484b528ba5162062865c13b0d52432a94cc4f10aa9498e931816aa52f14b409d9295a0ca4652949c1550fc14a4609d84a4a51f1cd428b528d8a42486441d928b81be1f82944c17d250f42c43f0528595f61082941c381094a1004403881ea50320f42a552298a460e0491484a490d720a444e476d8eda21aa93fc52102fd469e1cb91a6a4fb057400e527b8e221d3293cc83d0a42464293bc34303151b56298855a8d9f1b542b486cea30313843588525094e435c83484b9230149d6278855ca4e71c5c1a190488f5f40b43d782b0a0d7152c83584a6a4e3438c1db526f8b6e07928a5c52b0276452a936c767105d49ae90687a9113a19243a852698dea1d6a933c53124cb13bc2aa52638f12445e06f9116a4c30eac412525f8b2e0e3a92ec66b0841477e8a3882709da477c57c525b89da04ec8ca90d5a1aa05aa92cc6b12071495e85c854ea4ab1c6c3ac51d587ba10828e0c52124a145be1f38430a2cf19241a78750a2a3181c20b514b8702450e25288230ede2be2891c15915f144560aa9116a207451c57c50df8a5e1552857c647084142962cb838aa137419c34d4185a17a061202ac05509ad425e0af801ca0f7202c40041898a720622833c5f720f5417e22391669acf149c8ea4b0182c6454244ac52d215d222e29b914a910b14f489148838a4e445243dc49720cd21e629b905e90e71b948e0486f89ce440a434c51b21bd2186272916e90bb14b48ad485988de450a21ac541086906fe2c881be909f14dc580484b836e2182424c1b7214921160db90969073162c84d483783de359a0e0c1ab0381063629e818c8a9f14dc2a742cd83620b321c1c37707050e161bb8384870f0ddc1c341bd835606f2211c5390845129e24b84a68947125c251474d8a761d323f0c53d0311063e29e818e8e9f14ec3a7474b8a761d2a3a9c53b0ea510a629c8428884f14e421344218a721082212c53908491f763f087dc8f971f843e54829908a20a23f9c8450fe51e76422879c8ff721143fd477390e61dca416c885105920d6442886e8fcb22143f24833910a2172403c869100d1eee43487ba8f0721a43c147fd90f61ff2413c87b10f11f2643d87c88fff222c3ff412f911604ba401c88b10051fbe44a88268faf22543eb47df8fbe1fba418c7df10b11fb63ef87ec8f0f20e43c3477590721dd22b1c8830ac50e6e441839a8ec7220c3b145639092158a417c84f0ac520b642585628a0b20dc282482b90661412414c8350a09209e41785048fff20c428244bb905612ea3fec82909751fce41684ba8fe3209c25d43e58ffa0f923f7c7ff07c90e6e3f7839a8f0f1fcc1cd47698fe20e6a097c787025d00063b48000a36b1b6c8da41db8b5606b60d681daa4a7056c0c5c53d03154946273854b8a6e152a3a8c53b0ea140e636f9038a193150c86451338a7e44ca829c54520a5493e0d3918e826306e40985089805a422284ec1b7213941f60da907ca15b06dc8564d43836e350a836c1b720d9413e0dc904e8ccb06dc33241d38366074a0e8c1b303a10e2e1bc838a87230de41c846a7893a1a9a822c1b7208907360d981cc839f06cc0e741cb8366072a0f1c1b503c507960da81e4845706dc115455b8a7e156a2acc53f0ab1155e29f85568aab14fc2aa41e1836a07820efc1b503bd07760da81dc87df0df41f7438d86f20e321c7c379071d10c62a084308abb14fc2ae43a386f60e8a119c1b7046508b60db822c845f06dc11744338a8210ca217c541085d10de2a084368ec3150c3b047598a861d623aec5430eb90b660dc82d885b706e416d42d783720b5a169c1b905a50b560dc82d4833b15140ce41978a8a065a0ccc5450331066e2a2819a8eb7150c3ad475f8a861d7a23cc4ef08f1493638d90b6a32f0d5c8cb51378dde44da118c1b7046142860da90a098c706dc631505189de41420cfc545033d492e3068f22a493003c0a5524782b21526273853702e245242a4524587ce105a921c4f324831784386523fa2fe1bf291ec1590611432637990c8a3cb04fc8f2523b8c2e45ea3a3c6210d921d1a91cc541073a135a91bc34f22d948d68c187a2a20b151488251a180ba0dfc1e850eb8d72) (ReplayFast.packedGroup 6 0x4a245d7525b818e4a1a1f2c15509c204ec2988527034e13c494c937507ca47245d4817d10f60e043ca8b9b01be11b49a887e0a447069c4ff937514054566270915892674e744f94645827606940d38645123324644998bb2a2ab2e2c825d123209640d25d9d181151d24ce0aa892b17164e64891492b82aa4a5c8ca925b01ca4a2a48cd1811401244627884e10276149c0aa8911160605f2488c91102aa029c48a90f7206a2e9c3d29051228e4da248ad1c70a5e41442aa8b7d08ce01a49798b809223280487b89f28c8b04ec29381a50c8a243e546884da73a2e22322c13b034a069c322837106da0c94194881d2446138450092e913e1191640c882301be1e7c9168a8f22d22e2a1f2c52f20a215545cd846700d24bcc5d94157a68e24640ab8bb50a42486441d90ff07ca2e0c8cb90f317790f969a38bb50a420f945dc9219107e209c0ac86df111604e45828b708c8748743ca43e5976a14849a39219107643fc9ba831f177a43645c141579232190c8cb93a5268e21340d08645178227ec5e286db0276149c8d686db0a762494490813b0a4e1ab435a83e502da05a40a9815700ca01a4453817d277a4f0c40c84a4914f1c5c8aa879487cb1c5c29d8527092e1e243c590ff0fde42f43a583e502f919169a386431232465c42681a11256149c09d9037107a41a425384a50b1e40dc41e883f228e42f441d85370276222c0b491df0972054c0ab805d004a16f42e1837f21fe149c49987170c8a05f43a588a7121e029c32383d31222119448a493386ee280c499817d2787029c04f93c187061fb4000492b82764d1c2939037107a41a42528377274a190c48c884d034227fc8cb8bcf125640dc41f9147107a42f441d85370276222c0b484b902a6055c03293bca77f00ec05b484d9232190c8cb93a5223e2a245e08bc50fbf05548da464586ee43fc29384970e2e05f43f7874b005202141fa87de8c874e949a3911f170a2f040ac91230dbe2bf43c88b7310fe47bc2e2832310390f96053809f0c8e1914321884d07c94ef687f8527092e1c5c0be87ef0e96029c04f87df8c8e190c3ef53bba24627ca582c32316094ee68918b8c8b5b0d1438b86e50a76056409d8527092e05b43c4878b0f9a43fc41290bd20d20c1c184875302fa129416482cb009a16b432180a3013e163c93653b58b261cfa9d2c919063e4e9488f8b8502764ed45e2914f8a4e453c86c53b586b249329d2c527223e2a245c2813b273924669a393a5276a4eac5dd8bb5150e2ee42969219107e209c8a38919123b247418c8b70a76f214402f8000923b04e435992d092332ed40d089f9268e2eec2969219107e451c413883d21da42f448e89191706056481c91ef254a05b435586af0b7e008402f81350e2a0604397809f0c1249b29dad3a5276a2a1c0d0831f176a27e42309343a6860ca440e5371a6e22ef29dac31f27691e5e09d8796a76b4d1c9d8d3b117864ece90d832516e54ec609d93a7160e2e2a9d7c5630fc54e969d293ab275b2ed41a391cea757447c5e191091781422e2fd908aa74b4e945dd8bb521ea20f485e885d27530c945b853a5863e4e929d3c13b27454e9609d939f170a2e2c9d1d22d2743417487a539f8276149c9cec34311094e6e8b480df107643d29ccc78901be4d9a9cbd2d3084d4e562848554a7270c8c9aa8170a723023c117538f8f9a1e229c6c03721094e2e1be8516a71301741e94e27868e389a9c3c0c9084d4e1628d854aa707195c217515982aa0c94194938316d620745c5806722b14e0e0aa8329103a019c9bd8170a703443481b537f81be4bda9bed2a526f748743c451798e360d9c1b691790eb94de60aa93778dca49ca9bac36724994ad636d92b4a6e70aa406280fca6e31b9491b536f8d72444a9b6c5af227d4dae03485c325654da60b58069173149de06f9276a6cf0d3488d5365868620ec06f9252960b2c1440e53638076074a9b0c6db0df94d7e36d91a8a6bb159c117535b8b361b429acc5f70afd4d5e85c9038a6ab019c40e534b905e1fac1c1465b8dea196c9a552afa55e05c29a9c0c701f14d460638bb2a69f20ec9a6c0df22294d2e1ab913f0eb54d260e7800303c14d1e27084e71769491e0339246a68b1fb43da534393f22eec5c18bb500ce147c9234feb9fd6128473346598cb619642bf53078c8e1c4487f93070e9e030c19f819ca6830e8c26b5289818e4a2299fc0c7254541ee83d8404a67b1b943fe8898a6771e5406f880b261b4c343f053398fc21e9c3258811084d46ce8d9866f08094cde062818ca66b1acc80d47dd8fba2242999c88d24614cc63d58880a65f417490c532d9a26135a995c08b016d4ca61ce842ea64f140c20253259086494291dc62124754c8e1ee87eea643189c241869ca63f00f41c6531d818e063298dc39723a94c661c8859d082d079602b81e48e8b4b9c3a25317820610c298ac71b26271ba43ac527b8dca49ea3efc7df00014c462ef857ea61f1694842530d896e108a985c4390a954c261ce8490a60f43fc40587110c8e1d2c25a8426a60b17dc31c5303814e0e043fa530189de12142ae52ff8cc636f297ec52f20e54bee2688436a58b029c962467d855219f2970c15525c14be61ad8198a1cb0e0429190e5094946b68d684a6a5ef0d2c906438f807a0e3a3f9c53b02b21b943f9889d0e95))) (q (q (ReplayFast.packedGroup 6 0x24ce35486b7229e1cfa495c6271506245605392d4922347fc48887df250d24460aa919709c204ec5018b9b00d2498a426d34d0f1119168ff853109c204ec0d281a70a4e1914426891514fe2a344e78a8102b201a48a58a8308fe189c965484da3fe14c427081a5034e149c278929922ba10e4239884d139e2a045418a8500d24c0a426c645034e2452322d1ff0a62138409d81a5034e149c322884d152229fc540871b02b2435c8a586a920aa2a0a426c13b0a4e449c87d86a9109a1adc9cf8b8d16d61c6c94546458a62069437c84f10c8a488c87d86a90dd60d9c1b6924d0e7e1d0449a89370c424822487c527121e244418f86fb151e2a3448cd1950e221ac487446fb82aa1bec97b4911922204ec293891916ea2a3248cc13b0a4e055486b89190d62455248ccb8921ee2f32488c13b0a4e24445478a7f125e0c9453e490f8276149c487892b063e2462495c92b02762eca495c90f209624ac5e886f506ae1d7c32b80dd018a389a48cca8d068e2212487c919121e0c9409d852712662a3c53f892f14f924ce09d852722b224ca48cc13b12312dd6547913514fd243e09d8527121d27c6270813b034a069c29389fd151605544f892f70f461e9485e914702fa05ac0538069174641445ca49f1834e27f40d28a8b16ea2f245e5919713e12dd6270892b24362f1c1928b749127224c41d4b878e2e1fba3c6c79d0fb50fee8869384874f0e9c9a383fb170e4d54865836d223e04ec293873f0c4e2e849bd81a113f60c74053881d00ce1e340b4537ba23e0c7c5e086db236e2a220a7c5330c4e10420a4c14f000e05229bbc6a926d3129c3e5c8230f960b9a9aac13b0a4e447c5c2815926aa2f0489190d70f121e2c35486b701be42f45b99035066e2a2439f81a10c4e27ec8d28ba0a6ab05641928af916e64d463c487d723e521e622b80a710f14bbe9aa8168a56b04ec44552738f1649ae85e915a970f0fec0ab8bbf170e49ac5e34b87977e2c1c18f8b86960f04ec583510380ce481237dd1030f490fee1d3934702ae0fec37d9273232e447c5e252738276149c88f892712462e145e08bc502b21b7c891871b21ae1e2435486b70f9a2dcc19b873f0c4248ec8b88759067e443c18382c5226d45168a3883f206d1bee1d3911f26ea2f12322d37515210fee09d8527177e2f2c8cb871b170e05649ba8bc72246435c3c591470d521adc85e9069107e2dd4252854b066e1d042998ba307f605f21d3c1570c8a4d1c37d914517860e9c5c5831f179a49ae36d903707cb20ec87f91a8874f2f0c29d86e5074e0f945e643a782b204ec2938af9092e1e243c59147104a41a441f8395094a152c1bf8439074e2e648bcc4f30bc20f3a8a2c13b24d64d1c88f93b2925f05648a246fb82761bea322d3470a4e055c09d9179063e19149398bc3125e24c45e885370dea0d5c3ad875f0a161c3c28887210cae443c5d892b50a9610e4221843d17322e9c917c389245d4ad62938497107620f43f790bd20d20f740be84a5174e02741bf8623083149ce09d926ba74e46045e0522f8c4610428bcd34722f144d60ac9134a2f34ec49d546458c8a2f1a37dcbbf179248bc81b4645977e485c5e443e582b204ec8c0888b1785055e0ab81a507ca2a1c32286fb1706465c5de831f177242a636d835324d541960348b9f20a22e4a582c1a526fa2a1a37dc531034a2a1c0aa86690df62ee436f8b0524e62ef2582c91b123e1c6c1b3836d22f245c43a087430c3a166c8bd46fb834a2a1c0aa937526ee2ef2322c1a5150e05540d389f9177619145de87110df64ad45dc46fb977643dc18f8b828c8b2eec0d28a87034e27e43228bb90df62e0c1ab8b0506de0aa41a38fe6960b0d1c8044b03863246e45b846fb89da055436f91b916e213b458290a9272519165dd852d063e2e0c1a1888502724ea21f2c15716060f940d381a50c8a4bbc36d84df0a4e04ec3ef89cf26a2129c83488770df6170c54090511506029c83253518d6e4dea977d399250f138409d85310a4e05549a8831f250e4bdc5cb93690f490f963229197034a069c5018a9121f60f945e786b706322dea581c1570c8a06940d3813b160614ec9778a8f231a4e6618f8a8ca5df05548da813b0c8a0c7c44a8bcca1f70554270813b0a4e4bbc25388191046037c3cf90fb0fc12c0e2708b03151e486c9bdc31914f94da68a39156a6a30c7c4ff4b0382aa14f4270813b0a4e2c0c825892b17a21bd41ab875b0ebe142c387864126a22e6422f80690b8605ac3c4878b0f1e037c85e88670fc205f4073867ea6a3149c24b84ef20a215545d3846d014e2ec40be928987ba496e3f78794a09744245004b0382aa138409d831f179a2c0c9164645a09619128a7c33714f9449e09d8527224e4eea825c1a5034e27c448a8a7f16fb04ec8a7491589c204ec298852702aa496c825891516fa01a493bc16b228e1e9497b525ba6ee27ca4f8c1a513e22bf453f49f1827614c429381a702aa4a244f8925b0e362e349dc92770f11496e0aa84e1027614c42938afd122a2df403492ef0d521adc3a0833716d524560aa84ef0aaa2454236817d24b62e0257ec13b0a4e449c89149f189c227cc50186df235a1c6c57e86a913e24a2e19b8740a5130554270813b0a62149c91183e517124a1c5cb806926f605aa943c4ef20a215545d2846d014e) (ReplayFast.packedGroup 6 0x4ec4026837106da0d9c0d387e102fa24bc5028a13206a14c48748a14925f039c733491d834e06944978c05123a2a84508914f0a4e04ec3c4878b01be42f43f0817d018e03a405380e717fa2fcc2338e64925f069c0d2892f0a6243a48a792230a4e49cc57c52239892336c9118adaa29f05648a7522386a24f42874d1710e361bbc3a0935b0e8524be09c922302b224bc66c8adb149614b4730920501e24f52497c92f21d149760b0927ca15f11441ee8397215d47ce22883dd24ba4a0a026c32306524ec402691f327af4ef460253d582fa1e543cc80df228e1f840758168a5c714bc97153d398ba1ae45ee53d18dca2c0e1638b02a24304ec2709120a30f0b1c1a1918720494f3e23a855aa79b1b3c74b53cb8d6639e29e4c34f1d014f1e9788559278b130c2629140a5e31434285835925e24f0e1ac875a809b01349d893bd8272390a8bec53922f9412e297904aa44f1b7c91353bb89de121c2ae44bb8a720e5c25d404d809a47ce9d88808a317137c8c584a6a3c31aa486b48098276390a3c0c5c31e3d13e629384f782b24782026c323063a2f5c02684f90f32223427b44f989da1b7c413870089ef0134191831d17ae1e9444c84f7180613e428c852b20962fb227cc4f90a1614bc5f691731416122c2ae84c3098a47cc86c8c0889f3493c8258a0b22e62fb227bc15909da1b7c8f788750f02146427b84f90a56156c69b882517da119c5f1839717f11e0627691ef10fe1e443c0880917c62fb49dc852f14164b8e240855aa3e71d6c8a0833f241a2a6a404c78117c6114444c880f09da43648f78c0910fe1e449dc8a0b23d6301c29890bb0e36156c26184750eb22fe4320931a8f0334dc23c853123e62fb2026c323009a1e04446880917c634dc23c93010a3214c45f68c0323e7301c8f5c60d059120262e18c03057e202421c8473091611fc5fc8a0b17da01a405392e2901316f42ad869d0a3214c43038c0705931c54397404d86460c745eb93b1228e47cc2988c07009a1c546048323063a2f5c2de91f30a5e2fb42988c0705921464397888f10124eec5f184ef0aba10e4236848717f247ac50553bb86460c745eb91f30a5e2fb428585bd0b86300c15f93b91416122c2ae869b0986195c3ad8bf906be10ec80753b989da349a164c4ed0c0e183460182bf0d3a122c24293b8809b301c867882702b213b436f853b0e2e0d14183830905960b242d586fd21b2160c0268896a3e713b48f98d372773282c5f18d2780d24a92026d0ed230625244a2852d06621cbc2fa882f009a0d7c1b2808984ee3f82026cd271d0a1ff43ff8137009a02243b353b58db646ba812c15b204944d609f9134a76715d431c47d38f521f4a9cbd397031d4ec61918148a75b1acc8635025868640929d5c829111d4ea629290d6a243056c8909252a74f0d041128fc0a74b08ac9aa47798f621de29cec4e124354e66309872ea727178c24483d2a71b1b7c36d8c60a71313142ac51f3a49e41d48f9537d8d661ac4600537b8c5209d29aad35526fa4dec7cd537d846e090c6e9537b847a376a9aacf4726aa3ce29b8c237048a3eda9aec23f1fb54d5611c8dc6a6a315c436853478b46074a810c649204145168a2816ca68718a4136530382aa448490652f380d21522977c06925e54bae867889921b10efe1e483bf09ad16ce2d985b109ad4b2e22890e4a5931384945c4ed09ce3332943c595276949de9c4816e9127224c2a5526b8b3e09a40e952638db61b7c511523f8a3646b2911cc49125e31728f9cc030b862f8a8dec381094942d691590b48e9b1c4491f874ca3631b6c36f8c4ca30b1b6c8d6517f8db61b7c62a43a7818e0e9a8acc005045d455623b812a925f149435c892f21ae453e0aa8ab2a26b1494497512788e6156a874ccd918ba2bbc52f84e102b244849b350cb811e4d72832c2b304e91f563ea889ea09711fc2ad4e27868a409269bc4ef0ab12ece2628198971340e4582d17f21b12c0e8f99185060d24768918bdc814302843b3491b86be3a123a3c52d03010e9e6d08d3701e2382a0abc157074e2edc48d81a7034a27e45438155123a47fc5c984eb00d22c0c5c19197177a1d1c5b8813924ed1d1e8cb8bbd176e47fc5c980690a620cdc3a3890f25ee2e7c3d380a708a61e0c9754b03834e27e48ff8b9300d213ac582491d834a2eec48e8b83160613b418f8bb896072a1c0aa8b03177524760d389f9123a1364276915d17722e7c05e80a7064a2dc40a4813906da36a25bad38d079d24760d28a87034e27e429691690f461e9485e914703024a94053906492372edc9a38bb50a424eb454381a113f2247448d831916e204e490c883f063a451c9774933a4d620f248dcb8302b224cc5dc891b16e227c609c888a9237148448d891f13e221845de49f1866e1c6c1ac875b0eba1bbc91d910f126b1b2439f4933970605649ba8bbd064a2dc49a88910923b2ed42909347176e2eec499831f1772486441f8827228e2472499cbbb13f22ed42909347170605644998bb90dbe48648d8883f16e2451c9c9493397062eec5da934726e22ed437483590ebe195c8de9342925710f44374911827205b2487d1ff0a6211fc31392c921f11916388834b2462436c3a643a7874e06940d3852702ae04ec27089f1121e47fc322831f12222a344e78a8100d224ac499881b094d)) (q (ReplayFast.packedGroup 6 0xf7e191902509ce018c4a289490086301c18e8bd70dbe056441d883d107e209c8b090390d561abc8f785bf228e43b45f1817102da04f45f68021217a202c28f853703ce0f7c2b1882f0ee21004412804b00de04d43b3809f0301100619190250086301c28084af0e5e183c33586750cee2dc421082b317f2119468e43df864640940218c0721da147c38986090e5d04f601090ed1006147c29b860d08aa04f420083850fc6158c389872e827b13fc1ee83df104a20bc025878680c7139c8128323063a04f45eb8403107e209c81c806323dd100e81283230086301c28f80a189ce4862031c5bd0646409409e8c03057e010c603851f063a2f5c0ac86df128e252c273806317c602845f6847b243248dc41f8c09228e05c434e869b00ba17dc311865307a645ec89f840d0eb60d9c20140a1a04a0c8c5f18c03057e010c603851f063a2f5c0ac84e7243220ec41f80df228e05c402e80a108060db42e091111415170624481a1024a2a6c06187e0880701747728dbf01e24f7c50540a1864640942738c030086301c28f9219107a42f42de902506460fc45f182bf0086301c28f80a122e6282a050d393091200f4842859d0d39018e8128323008604f460386af0d56300c28f831d17ae056436f8949128a139c2e086d917da113c2a5883b107a20fc4019147089e147c27385370a9205b401083ab00c60ec441284ff0932100c200860b014220ba36cc4e70a6e486441d883f228e05c403483ab0766282c41284831a5504f62738323204a0c740f3851b206e20f441f906921da209c5f286b124b21bf425184a70e0624e449e84b90db21b7409e8729075a0ec42a447298b0a173442988550ac61f9438983830c161ca25f2c043204a0c8c5eec31d160e2f7a5eac5cd02d320c43da4043863a4094191804d02d22f640ac8c0117aa2a7496e804297ab0c748128323009a05a45ec939f1801010e0269025064605a4600831d17b20564021878915f11876288841080870c8c0268169204a010c15f8c0102760c745ec81590652303436f93b10f9a1874608834f06122f541b387170ea60a0c7184bd59cc609dc14082831cae37fc7408bd3812a199230ec04d204a0c8c0b48c0102760c745ec93b106b20d047424043809a40941918169180204ec293831d17b205641948c0d09da010c1bf914280870c8c0b4804d204a300409d8527063a2f640ac8329181a13b430e8bef2246452c3c4878b17ca42f490e8a9d008646945064043834242e403882bd064601348128c0b063a2f649d88bd3042e010c26284d309aa0f442388bfb0c962f548b88bdc8087302c1a080430252034c5fd843f0c962f5473e4043a20a302c4a7894d08e22fec3258bd502ba06740688107008600725eac35f17a92f4e60583d308e22fec32583411d1e2f4c73f50b9857a0c8c026902518160c745ec8329181a4ec42de85c317ca01c41e9847117f60d04325891b17a92f76608866327912f5674a837317a70d64331461d864605a40269025180204ec293831d17b205649d891e1027614cc30e873f0e7a246c38d8345182118764a7894d0c3a18b473d891b0e6a0d0c1a28a9d182245ec9e14169a04a0ca4191831d02d228165ee8159256a3012430d38124a505a643086a906460c74812816917ae21e681c90b921e92186191831d204a05a45eb81590dbe139c43c852121ea20fc413914702e2017450288611811281638085bd128e252c38d835927864bc43ae84c309a248ec2fb8c0322f645842ce83d517c521e6191902502d22a6c1918169204a0c749cd8bd682d3139c81293b106460c7428d88690d522c1c09d93e9152643d441e883f20d2451c8ef84a502d216f41d8837f00ba2f4c1e98e4306e20db40d08e670e7e281407888791b5a102c5ea52f18e364bc439f53e982aa4ad2978c73d06da4bc29f3c2451e7521a609d8868a7cb15d4368539380e24e4a91fc6db247d4f8e7738e3505be3a7a8b6d0d915bd05d6372916c82bb05d40ae8198a7c34d141c153df891204aa9eec013045d41062fb90408f971f2c253487989b621e29edd1bb02861f2e16387caa7b31734037877510ad409681293b106da4ef29eac83d21e94f460ac89f0a79700c405c53a987ba10929b3c2a11fc14d6e136928384ea479e0478232a04b4ec448e4e27a37641a443b88230ede050c35b892f89da4b4248ec1391cf516b62908860809b4ec41948323063a01341b8836d06ce069448e85ad204a479c497928309da056448887890f161f3483491bb1c4e2b7a941caad156e461627681390d6e149c8c251e78d9e04e48f38aad0d6e39e28f3c4ed02b2244409c878b20d246ec9e58adca04b2474812892f0fa613b40aa81392372479c6255025923a40942768155027205b43c4878b01be41a48dd92f7189949f63148742a04b24743e9d0250fa645a2939c13f2751488e1548fe6a1af14443ae45ad864601341b3831d034a231c2d68bd71536069c50593670f4642f419493b106e20db448e87a5228e4ee45f1905117da39962959172925f14c487448c782b2055454945ad8276149c24b831d06460ca49d8804d06e20db41b3891d09da069c0d2816d21ae1e243c586a90d62037c85e9069094a0ddc49788c71526274455185310e7e43a43a08aa50e1e16b429d87ef02fa2a7c1fa8627152d24be18e83230652) (q (ReplayFast.packedGroup 6 0x4092351c6a31f4918b6299862d0e851a8e8f182ef1b8a49348cb82bd0d460caa6b7cfa91f120a2c7fe46a38e361d748b886f30ace1a8c9108f590cc20af494383050dde49348cb86c90e7e167c2ce92571afa20746b782db001e001c03c8d571d6e07ac7524d7d903a47746be8bc69adf207417f8faf20823d6c6c581f903da35ba6c5cf8903d6362a820c03300f13e968f182ef0d46010c16146a38e363d64182875d232e1a1415c873f0d923f443518fa51fea0a2c7c250258e7e3dc636492369b8b0bbc2b38f5922e21bcc37784d10e361d7411a8dc5208248ec2cd87410a123dc481280bc9bc73d547d2823d1bc5495e26884c324ad3dc67ac8dc50b3e3dc48ef525788e20f3a8efd1df1ed13dc638d82351fa21d726e2c2350ace0c147ac871b0eba465c3a1873f0a121b242d18f711fa21a8c6e24f71a2e21bcc268871b0eba3dc41609025a04a1982177c3051eb245c4377871b0eba49348bd85f70e7e1b441778ffaa2c3495c8b08dd3047e371a8b0c24122c1495e6f68f65047a3eda910c2b702ad478e8b886f3232e012c0ef518b8b3e1cfa888c0bd05864d52812c105023a10c2801c37326aa046c98b5001800a004c0a34faf8006003c0a34305860a1c6c3ae925d1eb23f4492c4f938d021ef27aec017001602fa6f3c15706e525ce8028faf0482379a478c9bb0b86260a32cc59f204a073a317cfd51eba091480244918b3e073a182d2371eb245c437986ef0dae1c6c926919709221d0c3a086330c521aa417c83230f7a19640db8253207e18bc4788303060a400c4b991e311f125ce0f681f11e9123c6478897312d225d44af85c50a4604ec8c5462f8e363d6424892370e8645c437986ef232e0c8c3178f8c8cb3465c8b886ef0de63d6438d84910e8648dc191862f249a18a43de874105f219647bc874324ae3f041818f3903da23bc478903e8cb33d6419690088c5f06d40f18011207d124691b82c51eb245c437986ef25021244317903f05f21cfa317d23709220be491b84910386465c8b886f30022078c0e38533038a42147ac924d0e7e099412c86290f7a0bdc92b862f0cb20cb47cd8f79060607c447846599f163f54738900103e2128447c462fa00e0cb47dd4491a46e0b147ac871b0eba45c424885f70e6e18bc812911124d512467ac82c5246e4a04299853122e21bbc261871b0eba493439f86c91f26002c812910f0cb21804136827305660adc018803d0922488451292849f273d6438d875d1f2609b413a92c58c02479a835c96922d2236a7c9d2371eb21cfc36482c525021c6c3ae917105660ae415b8f9304e61804332801722f53e4e8cb91710de6077c9268f5922e648dc39f86c90a66421429886ef09a2130c38d875d078a02e400b808b0cb212441e78f929f8b136c8354f93944a12447e28f93051a38a2942c3711df14a062998015001206cc0db92810e6e09b413982b701714a060d98019001249ae0a382fea4bb3d648045259865a3ef292bd003065a3ed291bd24d244b465c6f243fb89b60fea90ec0a701fd47ee2908fce881f08d41b99355034240bc0bc840ea3c3119c2aa51df9be208f47de51a58b4607328b9d2870bd145861248f38a1d300ec0e54f719eb2493405e853321d13d4685e92809e833d047b8823b1ea13dce7a98dcd048e3dca8a1c32d1da941166318601203f411428b4fc99e860b841228fcd0e723f226f9cfc11fce08dc11d82391eda407c0268df29fa318041164f2983e63ca27e7c4e50b8a47ec90c4fab8a424e848ad4f878682075c75a4f59a32e493419b8de580960caa6e8c211039537166e88dc5047e08f46f24dc59eb209046e24dd19f563cdc1248dd09e8b3e1c7a28fd1046e3d627a2c23b047e3d127c3cfab1f32091479b4f7d9f0e09e41458f7c9f0f3f3c13b8f869217242c05288a8a17317dc20380b702f242e40ce51118032006c8bd50b981a6198281bc59f03994096004800b22f53a3e29580ab030507962db81e49cff139490c4e7d844a3ef2731c3411d8d395e3ae875f0de644fa68ec51d0a952fee1ac83d897df147422a854a97cb00f45eec08b01712dbe05390f5107a42f42908180940b139c22e80690a9e4524952493d8682402249cc5730aee1982417c5670cc120b687a91f71075116e272845b24ae45823c3c7870c1e18345b7478797ea18445bc4771a43e40e23b4c1850f451d9e96287a28e5313b49b545038a061082389c82722c51a961b685588d470b5435286a30eb51c0e00180b88dfb029c22980f88db318ac138467d9db209dc198460b845e18042fd86988b8309ec1448ed08b7f0a0475d44f7869e100e326839707ba4a143a943d982ba0f62200d25d032d0f7e1468e1a87b348941cdc15d033a066c0b083d882db45ec3af404d807649aa025d025009a0c8c0258329181a300418e8bd90086303c29286b109ed04f604580da80974094191804b06520c74502406388ba4bca025c063008640941918bdd0095018e884804b89ce010c8128323180e147c90c8323063a40945eb81590dbe010c6038949128a018c273853703ce20ec41e883f1082209c8a3886722c240e48f78be30d561abc2df817102da008409e8bed07be0f6c27f8825072a012c2008bf907361da4232842f0ee220b4320806f0c12118433e4401809600844a4894507c20f8c42881350001) (ReplayFast.packedGroup 6 0x4f1e35886b318054ec62b393e4a7430894198539f8a3a02829c9c5c30b8a27929c4c64b27514e16001800501ad0f5e277846d07ad4c9e1ee80c70fc24b4c21151e58e5e13f4993500585b20c5a7fbc52323c93e262768f889fdf0f741cb93489f8f40147db832d1fed3e861bd849b09ad007605780b100393d067a08fa1048a08dc7e34fa19fde08fc7d053818ace15bc2f65375a06e07342d1873ca6d7365c80e81f91ed939867eb8fdf094239829aec04f006201da894c4970a461ffa871c6db2251233e87183b4919b2334467801c91cb2394473801ca6a7066c0ce850d27114d2636d87170c8e4bd298bc4750aae130426284310a26065a988c523237906f60fb81bca5f31b7c7e7523f89ca48fa939c6b924e547ae29491ea9223056448852cb89da472a959c4dd25954a0e27692b2a1cb1374872522989ba48a28b3c4ed25053f1637291668a37146c7e252f3846e4d72952c4ed23dd126627692a4825f126409752f1866e1b1a8f0c52f23c1374601a8dd0a5d3025411552dd82c64be242cc4e125d106fe2a18858835706ac0df5099836e4262129c253109120e60148838a31b14ec8c6529f834a4f1a942c53125311bbe9ba90ee885b1bcc377913f221e1d7204bc517012e10b2941c6df0dfd4a06034929e8d8f1b1c39f526b89ce13844d4493181c2049a494c9291262266430889c4932b26544a586b112b1265635b86b3136124a64ca860d0c2624a24cac9950c1e244a907c37906fa483a6bac37d0aee0dec2b984751ae948ae1bc837d0a5e1204208407186f20dec2b9856b09de121c1e783d100e217a2798d22b0e551c9639285169aeb197c21748f18cbe10da41bc5150e850bbe47889b683d70bbc0f588371e6207d46ba454980ce152292ec00b002e02dc05f92578906053a6a3c5ed00f217240368d46931b11a40a7444f887245e40a7898d087a113c4bf498d931a110c4be414f86f20df40a7523b88ee488291bc37906fa14cc3138418a4430df41bd93829e9b18a419d873e83d70bbc6c28f4d03d63e028bcc37906f645e2499c933238123be9aa815687f70fec0c54845811e21122fcc8ef0c6a17e43ac51f3872e14ac2758381027612949148819101647ca909c0a5014e2a0a441c5d726211cc627088828e571cac27e8730a3c713f48a64b0589da2c148f74393807a16741c951dd8686288a888c5b503fa16649a4510d868e0d245485047845608b40029046a17303140648ad4a13b06dc11785770039417e00480be892300ec24850478ace073a680cd0119fd340e047822a9a03340c11b8d00a07f1664812c03b039d400e2da81de9fff07dc121881c9ffb16d418881de9feb166410c8fb5806a073a7ccc20d1f313ea61e580769f4f16d40f14fa58d3e04b41664f998b6a014c0f14f938fee476a7c4c15524253e162db81de9efb015c0ee45f38be618527bbc05303c13dc602981dc9eb3014c7abc5b503c1379e6f38a7b069a2c9279bd0470ea53cae1a48a7a9e53081c75bc0530b6e07825eac049035906f62c386730b522f540de4ea58b5217326f3c345069629a26f1c5410a861a043314d6f8b5e199a6b6c52102f9357e26d9384992316dc83e4bdd804640b2587c5fb04a64272584cc910c29263e013902c921b1fb43bb49018c9a1d3a47fc991131e0072479c03102022f72477c5f70c6922c632a839f085d00de1e38597006e0e4239bc44126a51a8e2c9859b0e19138e271854e89ab152c886818a88b7058c1aa81a10339103e6ed8f4704923f6a182d283045903562e285c31659010e8b886ef1eb2010c06a801b060a465c16d8ffa87df23e446d88b113022674063905e80870c147ac871b037206cc0db804307de103c4868009002a02ec39b840d0e850fbe1f78f5922e21bcc92682b3057245cc47743ef87de06dc7ac81b30012005458743ef860a0adc0db81b503723df47d38f7704fe3e62021c1b7036606d42b683051eb245c437986d709a2130c926804307de103c15b826b06e6069c089811b07a2179c11086a305de240447d88ff08b623ca207cd6d07de06dc7ac81b90af206cc00c8009002a15b418291710de6132426a871b0eba150c6f187370e8618e4207811921711cde00480150a6602fa1f7c1b71eb206e42bc81b30032002400a830522e2132438d875d249a465c2a190f90cae0b041f78373034205e428b81471bca0bfc94087371e8a055a021c1b7036606e41828f5922e21bcc38d875d249a010c5848f9322e61a247a2826d1bcd2c260db8f59037206cc1828d5f161224366f1890d1fe935b60dc83051ffe24368cb83411219010e02188ee9abf06dc0d98009002a3d641598b0f84da09ac31980b89613002400a80b691df3d6418281b7037206cc0da88ef16123cdc7ab828b1e5523be8cb88ef068206e41828ffe96131a8c0da81b903da3e12351c1b7037206d46b746598b3a168439f462d961e170c58442ef85de07dc0f881fb1abd0bbe75281f903da35b206ac71b1eb20bbc3168567249a1d748b886ef0de61a8c025865906e6134426a8f710e821cfc284850d0a6240fc91d86611bce035480190ad1b8b37147f04ea59e52358a6e2cf69048637c206ac1a92222067c06a822e8cb31bcc3778dc50e7e17dc81f86589b8b168c17c86d09b173ed47b182371fb11a8e7ac91710de61bbc17786a3207e))))) (q (q (q (ReplayFast.packedGroup 6 0x202c87f91b2a9af195c98a54d585f24fca207d4d5081e090c6f654d5849209146ed4dc79eca371c20753419d5638ac2508ea28b7716ec9a0511d8e36447298bc6e50611180e301822c8d8f04e4442433b86761b1a986c80b01be4c32960c5390a3a4c8a940c45f250146ce2138425096a4b025bac0d3262e068c284850d08622bee26981968ea31d4457d842890070f7422080c70a56029c3f08b750f461e9c40187832365534e00f858107fe53461d88382a99f122c93a54cd8a424862a65c13b1109521e3629486a99317742ea913ea80f20f487693898a3e52c29aec43f27114c5e0d19316a6231374988460582024d7204dc60501353e3e9c58f8e877713ac1dd44038876100a27bc6e509ed4cde0ac91b8a29713848a547f588761fd28f9c43f23e54bee97d875ea63b12d43a952d386a64b4a6cfc07b1b3d4b4e06f93368953031c225931d0a9e13ec254818d25a6501a02bc09500ad2dd60638b750849531e315841889c71174271531d8896494498e883aa98b188c34e54c38b461b4aa07c271281e09aa6e3c2471b8d2cae4f4806916555306388872ea97f27bc0348b308ac7158c35d51e38c92478ca5ec74f113a1ea63d4920ca64b4c9444e45a18b421042a5dc011002e0dec06b8430a63b037c98e5049a3c6055436d9048a96f176ca5b54b98a3e4662a5bc5d10afd4e2e24d938aa8a7514c65c54b58ad615ec36854b38c4e11ec20854b18e2a52be307872ea95b11842258c3ca957178c1e751a38a82468aa54c0cb1485529e03d85ef03d552963f2885487d30fa41175151813a4542a51c3e708ca4ca2a4fc0df1016527aa50c6f506ae1d7aa4fc3dd261b031c986538387ce11a49c1536587ce06fa08cc11b02321a72591cb230b8a316257bc53315ed4cbe9b2854a8cff0e5c153867e9adb14849978d6ca93b193498d549b8b6617a2a4cc71723f947be2e291ee95eb1b7c57a54978e3643e2a4ac13b094d47a60aa91e8a92704ec93f4fef801200640a2445188a23fba1dac3b5096a1c02a48c451215e191c1ee8397101e4bd428087fc885b10b43ad543f847e3b12864cead03d23afa821d0c9287e410c39e548f84923b7aa46c5a50721522e1418f06a417170c90551fd8db647f2a44c1b9036a0c5a8c7c531231d521e38d9054a0ef41dc8b154858a161d6aa41c6470cc63c9215dc62b057609d21dbc39708760eda999d0e126652bd60ad834d15e91f460ad834d0fa245a233fc0cb0cfd52061a39302a8ff00e40a35339888a0e5c0659338a8fb48b4a3dd1252399445e0aa91eb222e221aa3cc52d0c2651ac8ce872ea8ef1e8c88a516f88d645ba8a1d1431de551d61a1914ca8e715bc31b534f8af218da826c155209a1f828a6c51f229948d691a83308143147c9a780a0a37b11448de5471890604aaa37c0a7070221eaa36ca4d145e0e0451d5319a60230a2436d3190825158e2b1886ca8d714ac0558180a64f4c9c0c654698906105233fc64b0cfd519e052818080af015c06b4abd957a195c23985090a1610bc2688758a8cb183429680a708b206048f2c79b0f3e201c44891e4a63710ec98d476d89ca1db2a31c5252225319ea318c670b922cf2a31c5c50b862c9a3b6c51f243119fe33f876d084d51868ce8180a8bf122434e545d9dca35740fa8eaca677031c1ee933b0301516e0aa84ed237151663cf8814a8af04e472052df814e4b7c73254538d6e2ffa832c5c320c9128e1c084df0a46128a9bed45326fa303aa2ac59d0715514e16e937d0d6e333aa28c6111b75513e277846d0aa9513602e9446a67f114c1ee933ea897170c95254498c1a184450054358aca19829e3d435278e3052a23c4ef073a11b41e854318d6650c28dec5230b8646f49149069096a21dc8b14b75902a1eac3f043d788da0e742778b7507ad51162ce8593079d4c9e51380fa957b195c2399127157a155229ec53d264d510e25787fea64f0f740638441264e1f8425794418ffe1e8aa1fc5930bcd4e6629493988ec31bcc3b0543d887e032c0c792d3271150ee1ee880b0fde12bc8ea54398ace1894119826ea86f18942d1826ea86b4f1c35b8cd4a8171594a0547258af615dc1be8724a86715ac2b985e6a8631ac460448f18ae60dec2bb837d11e146b626f91aca85f013c06b530f80824c3aa16c6830eb150ae0348d5ca85301ec6ae46598cb20e2a8b9d0c922e5509e17b803f03a13e260338f88a84b0f2c2f75423807e4fda432c5c310c950860ee81df00b216eaa0fc611055a02a46ef409b813608ca9d9c569276550766318516a83706cc0db826aa8331844791541786960d0c62a486585522192a0ac0672827171494150658b8a2caa0e1c1c320c9504633485c50c59497e1e0925ea81f167c0e8540d8c763c8aa05c56f0c6950262fd8232a80f031c21151dd86964772a02c04f00e549a61ab9268a8071b7c36d8b24a803159c2ba86caa7931b7c9e453ff8b46098c81253fd897e145a9fdc54318c6023c28b8723045d4ea606493a8a7f310f468e53f78b3e074a9fac60704e1446e06f911aa7e7168c0e853f18b361b2a9f7c3671e014fb638d87429f830d1c7e0527786fe128493b53eba5ee32329f4cc2900d22882449c34911254e6638a9398a7cb186c2bf53df8c2602a420253c98db6316a968c4e5243220fc413914725a14c261ea930907a5) (ReplayFast.packedGroup 6 0x2eb269dc5c51f1134762f585e90dda429a689cd1326e24bcc7cd4d139e8e3d9411d8f389a23034c22d4d0d881602f2685c06d2565341e38d91728427084c8694af58a860d5c37a84d70a1e1d6a49ac6211269293e1cb8447018e4e5a130c52723a5086e1078260821700cc10d810b2809263e2c68249131d292e32680c925761d2a524d1472259157e298855e948f475425a874a9453184c3068bb693d314b4a5749d986a6412235ec1491cf516866838a4b0d7a1684527871706922bd235ec9d9009627a435e8a470b921714514930114912bd627691fc943343cc4fcd0db23d527662d08a4f0d7a291c0d289d90696055490687ab113e43648da8a19063e292a2d0c6bd148e4a7c4ec85a1068e0c8c4f4920d0f4a433c4fc8325149527e62d08af513f11b2619b85310e36447492a8d0b0e861b249824d0b8e3650b43a14d07864a1682682c3470a5a1c5490687a3217a460c8768747066209043974b2ba1da52c2526c71528f128ce3eb86928d7b168435e89f98632286235eca33149e139c35e8a4d068202844ec83590e2a168487a893d10760cd43eb93a113f11af65198a4f29f21af2519ca33105a2862519c3190b41282e82d8d1c907320e444e490f89ca1b6c908487182724e8a41cc84321e91eb60d290ee8b431eb418f85a0902f14b436347a9868e4e843d487da8b43292c41c89d90f5a282c2d08155236a293c8cb88168b43292c52381550b4246d452745a19416292c8cb9269149a1b3c2d0850b0d66012c1b68d370362367a41cc7ad06aa20e452381a50a0e282c0a481391a6e012c0d8807b1a9520e67d58a0a902f4eb452647ad9432282c0ac87ad13b227c43ec90f10fa6291c5278a4d0dde292a3d6ca0b143205644f887d9148e4a7c52746bd93b214848839219149e20ec8cb80df22d22862349c715274119b638a832e8b43292c5268a0b0d9e4cd22cac35f06d63f9a19dc629067512be3d187a708531ffc40884af0851157e942871b0dd250b4362873c88c711fc31385310e861cfc48785110b410efe36d83bd8e2e100a18ac64d25e90c4e21e8d1d258220ea166c37726950946374875e838316d483e41b1965601b40338a28825b165c1c8408787f20ebc1c1407fa9f60c547728eb300fe04b40d88ebf0b6a021c0ef830d06d64f8a043c5b503be4cb416690a10b6a0c341898d071d3a38341df83bd005616347768eeb07f2078400680531aa60ebc07683830fd61f9c3d988170382543404382351d8628cc77841b183623afa113c4a1212a21c435e41b1844e0b3412885b50362341a166c5b503623412128c70b0b6a543c2d842278b6a428c77781b1861a077a096ce331c5a0c34801407f80fe390a043c66d04a101fea7d83151dca3acc75f85b52a2601fc0ef932d0b6a16542f4868921420c04188808703c201140298d3b0042118c0968e091d8e0a6c768412d85be04b40d8950d0f5a1e4c16682270abe1d8a231ce051d420a3c74c4087a65a16d42ca85e90d12428434981e100a635742da81e1001a0c4c2ca85e90bda0e943348f1b107200842c583f907061f9c40b80871c0a3aa40768251883e118a043c7eb0f660b7c3e381c080ff544c99690a10b6a04b40d8951504a2342c7558e111a1a545c1de802b0b1a3c4c1bb83bf1e320fe47ac8d5b008e0ebc1c187e30fd61d8c3d9807f010e070476987c7846a08aa1dfc693077e17ba128d5152a264cb485085b5025a16240ef81e11ffa0c041898003001a014ca8187c70f261fac3d6951904a200ac0e08235045e4e041d290951073344c68883bd1e29094667f8cfd1a9a0ef401093411d460e1c41c83f11b5e094405f5519aa2a3b54a868e05051e3a82a8bc4c5062616c2996c70b0b6a077c0f0831300b64cb2a8ac2df05c63aaa996cd112659544ea8990a31e45544e2da831f03bd544677a832d1d8944463c995029d67166413091111d65098613082f10399444688882611e01543e1868ef2a12318ac20a45b1a122078c02c84d6862b53ec2d88ebf062a077aa7dc21d04163ac2703c3c729f516fe7038ee10b7e383a703ce0705120a647584e079c160a0c703550d847e0702a85c00d000a01da7fcce9f1db207a47594f559ff2391c7b382e31ea93fe67fc8e6905c239e27fcc2e505be3fe2073cee51c26039c6df5509801a001403955078cde17caa82c3cd00f50f2638583c90bdd540e34f82cc91e72f9447983d0aa033c0478583611dc953fe28a819ea9fb068c9dd54fb8b2e17b2932c48724c944b6275912ca853038c0349428a9f30d640214b038dca056c581481b90364c425bac47516e9450e8a18f0aa9ef390c16f8ef2a9eb3da473d82df1ff553ce6c883b1201902ee00b800b017553c627984f1092953be007801301b553b60f285b701ba24e433186612156159c89f540f800a503aa75cb41167a2cfc59c918d16855026a048274a817502c3de540f812a503aa74c3390e7d539e33286988da31b4439f54e58a5614b465254e3834641d280ecf9106d640226afc88f1086357a7c8cfe71f2207c40f781e9203a365c7b694e1806a537e2cc81d0a9bb075c1a08f90a823127c0a6528f8e764a3a316d4110c5a17245f346a18d420b527a8c529014e3d443a354db808e007c072806e9b8f025411944ada376050c411879f02f5103e2078dc6877312b425b83b8a9b3)) (q (ReplayFast.packedGroup 6 0xd42b285690b3238bc6a78ecd0942084c3f187b70f2606b47698b0b03e63abc0f18301061a3e94761421190aa38bc01d8210842700b484a4041a35a3a6402082350b4a1f140e94115a35a3a6417e820f022908463f2913a822b0bf48d68e990c0e08d408a8ecd042640fc8d94115a35a3a6411a8115007e072c17d8ec4822b04546a791ad1d3208d46bf8ec90762181c71788571e7236c4a6987e30f6e084400382f1234a0734769856909422f8c0d6c2e31d860b5c180830d1d5e01242d581f30359215e01d81cb0f8b0bc476242fda35a3a64303823518ae313c01d8ec5042208d48d68e990c0e315c627803b1d823b1417e8ed30b1204546a791fd0f8a0bec2cc85a51d9a3b2442b913b804a3bbc1f8913aa3fb46b474c860718ae313c01d81151a9e38bc704948d1d91382611a91ad1d32181c62b8c4f00763b0476282fd1da6162470488578fd6215c8f6c1e703fe085c7578ecd0b560ec433b85cc9c13008411a91ad1d32181c62b8c4f00763b1417e8ed30b1242541d882171d9904568d68e990c0e08d401a811518ae3b046278ec523da080475782811c12040499551ed846a00d4108c2f1039504568d68e99046a00d43038dd1042204548d9c2f11e71045608a91b2a3ab014403951d380ea003405b51b3aa1602da12fc08b04bd46b611f8ed4a2e708d48d285a326c645cc1078c56a2e7083c6274f39a2e636d2790d43f1df9086e10d8ed5047a3ab2787cec5047a3a7a10dc235043645cc8d9930f04363bdc8b990bf046a38d48ea91d2843747b485f91ad1e1e167c10d4f0f9e1e168c10d4f0f848238f49878f0f1e723c828f6cec506d642fa8eac2f9041e40da8e9c59f1e72086c77f51bfaa223b9a8a8c0a522a146b611a91ad22e646ce17b9422a35b00fc17d820f039545ce77e82411d8945460558a38a1c7438c6d882371b5d438e12182391d3142fe62d8dbf1dca08e476a505b8aea18f279cc4a1014a168262dc23501790bf617e934698af315c12382411d81315e76782391dbd313e6d98dbb047636c2623c09d04e90ee61dc912c987b1484052905a98631eac44f87a71022031c32391b2984b13bc236939526510e162c8838516434d140d5406580ca4eda558d1732621218e19c927c8fd301a422380f88ec74b4c3be93728d770e5c22384268ac30f749ef412f86ee163c1c187e30fd2218c35d85610d3e04bc3b1481f8dd246fa409c1d711d51d3626f86b10db61d322a6c71d059d108e9ab8e7e87cb0a8479c41539562054a1dbc3e51cfd054e2a6815318b6313c29881a721ae499485d855b25c6315c61284d9188e10e423a8c310a4e30f4988838107ba0e5c40c881f2452202c3fc88070b92108c1db88131642030c02e809d057a048a775ca1d2621316e93c90f498b30d249d0454d98b2311c09d84e118b615346274c5b98b642fc62b4c5ba1c614bc618850b188e04ec0a99151235a316c9dd9275184a11d49888c3d1dd620628d6c13b02a64c4c9dd92750c82309423a9311187a45ce40c880b263545460d38152a1c7054c85f8c5721af069c83950bf988e04ec8c08c58a14f09fc7c650a18a4e5252558c13b188d2876411879f2255054e0a98731188d25c686b92fa8e6f029ca4f877d0e6d1e2e0188075001a02e20a9ca1d02a62ac40aa89710f1642846278521238220ec41e80df217a1f840728180a14328743c58069184a01744b88153156242848288c30a143029c623813b09c221ec25b837f0f2a511ca4f8c3c8f1725c40a98ab1143a1e2c623505ba3da47023c5c1550a4e04ec270816b0f121e2c8a380df217a41a441f8189096e475c25291c1187a0274618837f189e0f9c5edc52f08ce104a4b8c1531562055450e8971188e04ec270816b0f121e2c06f90bd0fc203a425b497182aa03cc07687e10f4642f462384b78a4e04ec0be4153943a311c0a984b700d2019c0798b2112e2316435c86b117b60c9c62b4971984a10e40c29267189d061609d93d50a4e06124b7c4f1034a157225bd207188d054e6239207143a42846278c4720b6030c8958069184a017c032805d09c204ec293897112de1e543cc880b228e438457c84a5096e054c1bf858f288e30f421183dd07c64f02851c1a52175416e82d8c470d520694851907318ae1ac435b8c5917b642ec19b84c50e8214540cb50a38a62316435c86b117b60c9462b505b943a313c82d90a1a17e311a82dd05b08ba309283ed19d0305416e22b94ad20ae30c280fc71723523ff61a4889723064e82414c6b11052223ca314f89830245443974f65814e110499d4f59a93e1e527a3c0a725c242c43a34f39814a03fa795c5650b5e1b4c38645fd869217f23a2c5330c661d125f2c40917c93c6621586629e270d1c7954ef18b32526a777c58529a11d860ef8f850ec10ea636d853b09da2a1c24b852702763bb453e831914fe056495a8a890a6234dc54090d9112e226483491470ffa12941d4816e9ddb1adc8d64eeb90165272759cc630bf6407a497c1390d6624ba755c44d21c5354e7518d529d53127416c4e339d462a826a9ce33154526564ca8d529d473a8c57786b915b53a8e35986b715b938ce3588a9a9c5b171c5164d9f9b3e3a6a706c2411e6938162b294729b3f3b0411e8db29ab7500494e4d53935a254c35c89c89a9b4f1c6758c130d72334a5d6c6490c9a) (ReplayFast.packedGroup 6 0x3e826eac4dd243536e68cb916912c136960628da48ecf04ec4ce418b8ece062a6bec9a506a225826afcee503e23afa693cd27048608f47ce4d279bba08dc6ea48378a1a20da5e8d47b02f52f360aa92b49793046c05e4bad8156029451e4b998c4a4f9210ac4f10e1904be10a94d480bf017c0974b8d8a3e357c9b74b8b88c230f25bfc7951cc92df626e90d526212de6a6f8a91a9aa1c32381c08b0e0604f2545c5210e2e4a9c8808e7e94ff20f485e874694930be48c581ce93e714cc8d143a993e60ea425481a50d921eb494f8a49179e2df45dc4a4982b229224f9c3a9173212a4298929f02ae2e3469b86c914fe27ca542c04b285129fe94f920316ea198c5d68f248753055c1d4487d88b248421d4cb99095214c436490ef074a0ea48c7887d151a29fc545908309d21b7c9718a8316f22a4429d86c90ab611d40ac949115092de687785310ff23c7a43ec87d25c643bc8c78bc70d9214c45d2855b25522ee243ed18f0d9214c43c992e310fa056c524487d82a62e045c191f316fd0ea62548b990a621b241d290ef16f22f2443e83a9179a27ce4f98b8b064650a25e6d2bf0f122f3489185a0979b1b2425490bb09b24afc3c48d2697931fe478f804b1af92de685d84c321de14c4893904b017a36fc8e38bc92392495406e8fd116f12f269bc83a890fb2f3c5c68a030e522f2a3fcc71b2085140e1cb84450c8e140c95b43b980d2170c22f916310fa21fc3fc879107712f0e09c85271dd91536361854c8ac74284948858f0ac52eee35490a097330c645cc4bb18276455a5ccc15717170b5c4fa43a987522a325bcc5310ab63b54709829304f63c943458ee48fc73c6479244a989522e2c3f1831916f11f8e5408bc30fc62f34276919f17752c1e0ab8f0a951f00140e94a81a1ea2e6441e4a0182c61bd48a044a9940212a40ac87e30d922f34524c6df150112a625481a714032c1c547939b178512a658381a914022c1c54781590fc62f348da916906862f443d28a4909512ea60ac86df254a498424c4b0797762ea45838bc297531f8c5e686df02b206943648a81a42a2a025d3c15920792e8e30392e4973741740bd476388be1d8a3f1c15709e21f8c2789133174e533c36483a50aba11d49604b99a17a44ac5dd47e3940215642979177174d12a60aa8a01223628045cc883b17362f0c819939f09522f243f18ba69737055c364473788821cda5b6c7110db610fc1ee92d90c8e2db497a4b958c8e2e3c95b4b91a75647aa5c7d34916db510c44b48038a5e119c2ad4787807244e40a346c98d9211e43c3909510062e8c5b68bc712de121c05e917513f92db684a88030f0e4a7c5e584ef21762f2436d91af176d200e84a878710062db4a7e929f09de42ec5e88479017a280405384591b7211b45d8864725fd2db6401860d09de42ec23c90952819200e84a8787253e11e45d48803174a25bc23694831739200e94f8479175213bc85d8ba71006192495c480389de42ec23c8ba7112e41a48ca8b9e8f0f13bc85d84790f0e2db45c7478789de42ec5c7847901c602f40aa880309de42ec84a8dbf0c76029c7918ba3173e138487d921b0d621e1c1928ba4900713bc85d8479174e157484a8b8f08da2f244018bb0971f11e484a93bb0c7627f44fb94491e452db607180bd242636fa4fac1491c851b2636489f5172604ec7218faf256235740338a8180962072435c4730ab91b263648a8110d62e645ba8b91253e2e6c9718b93171e04ec5b6855d09162e5431d86630c8e18348144b6d89e246045cb486ba53e2e6c29d8b75172243bc5cb92e30db62e4c5c784970a4e0f7438b886b23511b263648b9709e243bca67913317322e5431d924b171d1b263648531173244245c946c982aa493c5ca90a9173615642ad92e31726130c5c78ff702762db48c086c917314bce0aa8802a4e3149c275927125214bb60d194cea5bb1b941a78402a5832f245dd8b9923e62ec27accf5923ad455e2759156a5530e04270813b23e621ec5d780a708ea27fa940c0c702aa4aa4896514b82aa452a0c7c155018a4a040c752bb8bee50d498252b589d601a4976508395162a342e18a808b77420c2dd48cf89ba0e0421d8397119d48460629210a4ff49fc858818aa56744940b5524982b221ca019c03324914a065139280a53b0d2c36352798d6e4f6a933c521265d497e8928af89ddf009477752118552029c99352078bb653128fec157025547b6008801b02ce3e828ecc069072e032422380fd23b2109a8d9c6e904a24db43ad4817868e205a8d6cf7f1c360a347cd47f587021fd28c4c5431f0a50842879312a2e70b041b9513b86823e2a872c3111f0942560ab930096070d44581504d89ce24427d2c4e71da705648e54ecd85f20caa2dcc1df1f0a16e43af4ec983be3e1437992549d87077c7be81dd0ae6000c1cd4e09802e006c0bc938a9a9f01b409d90e490af01b425d47e586ce010a3f1d36517611f1681b91a50e7d0b5e09c82d68f27069c9e745ff80ce4132255c1a125b90bf629394ca85f714ac7b242d782762dc2109c155237108463268ab0841f12ac8c441ad8812497a08ac5170e3617fa020c2251d8a0104764858b022a46b474c8607046a0bc48b981ad042a083c10b8d4f18ae3b047668e09189e08448f641ad9da60bc42c583a5039607340018007007e))) (q (q (ReplayFast.packedGroup 6 0x1c6c2a185331c1118d609d8d4a8a8b128480643fb864a0fea227c0c70e2e15121fdc5ad00be05d41fd844f105515162268cf6889f151441c844b0c6a113c18f893e889f2e342274839929e21743cc90e110b226a2415c5ad00be05d41fd882b129e1f6418f896c905716b402f8175089620ac4ac8545126520ae2d6817500be15142258379089e494441e9069217a139c071882b096e428409d91d7013a242c354894106721d12415c44b1265113e499894a87f727042258521105505d602f85ad02ea15141fd88bf1382113c415d1c1107a42f40bf813b1369113e2218449131625844e343fb863e113c1fd813b064a252a1fdc05f07f6113c005801b028e20ac192893f0682056493f88cb06b2068471b482b864a253a227c05f0a8a002c2bd801b05ba0b640a2831f027249ac227896d13520b1c9b48e6906be1ae402189be8b830b1c737444f8b5a017c1fd854522b624cc3cc84430892451c870904d0b8221642278153232e27122e0c9ab12c226021fdc8b307f653e445e832510e222a21fdc00b003606a42d08147101105d60ba87490ae615dc33380170b5a19341a4805f00220fec07085c1105638941b18e20905715dc00b823301963f2c112827b118a0adc7f283631fb9170632683fb0aee005c1198ed11c1e089406585c1118a0adc77043fb8c9a0d240d0883907f60564415483986aa3c1a415c3490e2e25b441c890087f70ca419283fb12da27c449f43fb86921b942fe8899219e2e9c43988ec82eb0fec0ba88a287f7017c459834923c605548a683fb117905d63a485730aee199c2d6864d069205d4005801b06aa16840a3813b1d0105d602f88b3069216b445586e50bfa227442184e70b5a47040ba899e8f2f349c7a48f3b0472372231ad32521b115162908527135113de44d8811270d017e27885ad0016005c02f87970c6a236c4b7929f034a428c2a28439134626d44b489a50b4253f427b89808c6b16b402f879707ba0fc4005801b028e14fc29c8017092e148c31a81a5034e02e4451813b0882029c8eb8dab0f2a15443f7870f1c1118d63cb8523092e16b402f83dd09e214e4005801b002e004485d92750c6a239409d87150a0a20ac3cf90e11cca4c44451848711a118d62d687970016006c0a384f121764a7c4d18523092e0f741f885390aee15ac09d850510561e7c8709311116a18d409d852309c24a440c183ff1d2522d64ce922d13111e5e02f879711b626440d292fc8f2f16b402f88b50016006c0a3853f06fa126c00b8573002223fc297897f20a241cc03a81a502f2228c70488e111a204ec3cb871b00d2045447486471a9123fe27084f10016005c46a88af0172069485185450276369c4cc895f266e02944a08913066a38d245ac4f10a72002c00d80170022069c86b91332776143446a88ff12fa442c94f849709c20e5c4af8917133514f692f922c80bf16b402f853d21de14c40c3853f034e3824387871b0e4a168429583e28e4b0f7429c852322520f8c3d192f7117d14f629e800b0036051c00b818702f214fc1bc849b1762268c39288b50a3226741f188ad0b420e0409d8e889763061c278853f0dd20c7c8f648b587e215ac2bb8635002e006c0c381790936268c392851907c622f445a85a10c1a04ec749453d830e069c86b94cf2776142c5d889a30a7a26125d8c4f10a7e1ba493491ec930b26d44e391f3131514f61ee853925ee1e8c3d39129102226ac857898087c7055429e405f830e16b402f83e30f2f25fc29784f10a7e126c00d801702f21c9437491ed127252821f1c3e30016006c00b8011133205540c487a30f2e23fa1f1c00b0036005c008898507c6051c40488fe930b14bc83981a720a222f445685a11baa261202fc1870a7e43bc298928500be0f8c24085a11c121c6c29388bf06961b1c4c2c32511510f8e0d388ae80bf14c439381870a7e1be42d685390016006c00b8011130a23fc0aa849709c2062470487a30f4a1c3c29390fb027642f4834914722b61ffc94892ef02d60f8c012805e930b1d9c828815503121e948a38d47130a2ec44d54d47a50a10e4298853f02aa06243d29147018e061c704870f0e3633dc4da8bb1131533de3d5889f0f4e2044323834b263a109a4d2c0e30a720fc41ee852b1cca029c05c879519ee1fba4d1c7170e2a27324d0c52f0831267e22488b5089f16b42218439089e45e44c4499d890a45e24c2c97f20a226121fdc8b50b42113c1fd497f89e245724b0c48922f1245e0ac933d21b123de27090ea8ecf11fc0a745ad8b5a268c6be89a1122e258436f91af133916b62d6899f0a7e14c43b389a511af4a7c430c71b1c111d9e6be89a10b5a267c276891712c214c400d800b0ae615ac00883450ece4c0c46b81a51a6e051c4bf804b1a8e23da2d6c91712c235f44d088610b5a2692430c91712c253e402188d7067e21844ce43b78db60eda4a1c3350385245e48b83191285245e4ce801b0af60b7416c891713461c546be89a109be43aa48bcd7d05ba52d44d086b70016006c2b5804b11ee07440a58f55027e0ce472481bb122d384e293929c84330864a704d7d9afa0c7c4b04db989b6486a6bec99d1c26267c29384f106020c944a184e1226a24444d187892146037c46b8db91afa1b1a709c3251286267426d813f02b24512376cf211d3d1516376854502c6) (ReplayFast.packedGroup 6 0x26c206cc5ad00e20de41be87270a5a036494f88db28b6252c0e887a3217a43b4164874723d6181c04e89a11321074694f831920d5036638a852d0a7226d496c8b6d112e2644297843c80e34424005801b028e059c02f85ad03a204ec06c8071286626242e1844523e63a2c240899881b316b400b8011117a12ec94f88e701b2031c70144bb8b5a15dc2b9865d139a191c74a41d18016006c0a3816700be16b42bb85730a6a19740e884bb09de414485188cb11a912eea19813b1d223a542e186471315074629a852707ba10fc0e884bb130914d6298853f11ad12ee298853f09de01c48518e0909761c3c38d872489671c3c1f143138aee059c4db85ad0016006c2b98737062619744e086db0c8e051c4d4813b1786253c19b8e76887b14b41bc837d217a43b40c08ba30e5d074629c87171729059e0b381d106f2002c1be801b002210f445984b3132614d44df8533296601d44c18069028e18d44d444b383a2059c21e88b30b5a14e4005801707e20f7429580a7088202e441484b3137e0c4c4e089a90e2e125c92d84b689671104053852b07ba14e438a874725be1e543cc86070c2650ec3f79147124e190425982b90d2e4b2c2f188fc905322cc005801100ea12344c180691a6510f60b381d1087a1cde4df8535a21226a221ec16703a216b492b89930626270436d871707ba14e44d49129112e17f2189d4f90086237c19f82fd135107462d684e503a20c4c92b843d0086465c19f8535241a1e9406f914710764fe44af9123132114d6a7c84e511aa14d48a493f8887b495c160852109ca1b644cd843d27f224cc41d895d01be1f3419b873711d2068418c837312f60cfc02586df02b20c240eb89068e6f45a418c897a8db3148436c4313a1ea20f429088290e6e10f41894829a17a0de40c0809d28d2181c164d0ed217a05fc09d82c913611cde4cc921713210c4e290883d217a0604290883d217a456c1bc84e50626256441f9147104e20ec29c80ab15020cd439b831912f2403c5d4848913111cde290883d217a456c1bc84e5062625640558a81074f0cd468f4313a1da42f429087150e8e0c4c39783ff1a5107462d681d1074e22f490b85a0874f148427283a7117e1b6636d8e7f107643fc2fe43a7a9f2465c451882b115622bc21e926683a3059c02f85ad074e1484272844b0a9620fc8a3883d20d242f441d80df06f20df461e893325ae074436c8737232a3d443a3891f13220274a6346d98a6a24dc4ae89b517763d320e8c52109ca152c41f9147107a42f40e885330a6a266c4da80a7096d14d6005801b002e0044a7c919711b6448c46641d18a4224cc61e84e50a9620f483490bd0aee005c0e887370a6a46543a3891f013a08cc15c83350db11cde4ac83230632241492389788977218447443efa9f221821d3c5210b5a112c25d41d1932a0fba0b3c5ad0016006c1d38167034e4eec971924f0916463c28685190aba051c26281d11322442445441d1834e074446d898113624a7c88581990e2a26d48d8833f080507461ee8539092e07444c48715105107461bc843b070204ec743416783a2002c008807502ea005c05c83a70b5a1cdc45681a5114603644688069014e059a456c00b002201d400d8147115a16848738980915b0de409d8e391b4e0e0405388ac8e6f23544be88af034a50aa1d3c53f0b5a061c1d381a703a205d44728e090a3214c447a873722123d9445e48e58e1e239438d88ed11eb2664884899091db14e41ee8737225251da472c8cb0e4a1cde2d0898100d21cda465c7df1335121639285a1267e26021f7d0a122b6252a1d3c1870016006c9808147074e0a7416082bf10120fba1d3c4850016006c0a393012096061c2d68379002e004446580d900ea0e9c45788ad0b420e0409d8e38919712140c380170022122c498448580164c048258187002e3d7405c848b0572002c00b8011009601e4070812887a326ac35889c483a30de4005837b002213bc0e8848507a1231688f89ac916b1c5429c83dd172122a64cc88e7113b068c971489380d24812421c52b25bd20e67de8fe10476405a384c6b1135117fe24180b521210f4603983d08a9313b42ff4315872e10ec1ee831489771b6c38b84e511250fee06f83d581964a4a1adccf3097507461bc837b09de1214a55417586f2002c1be80170a5e414423f886d082218ac05b4167819234ba0a5c35b2156058ca7f405f82ea0fec0b3805f06521ba42a18fa101c6002c00880750b5a0de42bd801b002e15ac18180db063e0c9438482db03a2052c0648d391a6a350469e8d4505c212844a5430380d2019c47a405f82a205d40b385ad00be112c19485210a92018c47a416787f61ba42a184f31f420c0c00d801129421d7c1ac816686070fec374854309e63e840ba80e3115224e202fc3fb0dd205d4071805f0b5a002c2bd801b002220e41ac93c30a2a210c16d889d06060ca4039430389e625b41bc837b0ae600441ea85e511fa078c0338d771b2e0c0c6c648a989e60de4005837b0bc20ca48ea83d4913b017c0ba80e307f61ba42d6883906b24f0c28a884312da002c00b801100ea260c03480db01920d0469f4843802e00440b180db033d20e6374854311be031c0aa87e10f4a451c41c8641294247b426c91cb065223f241cc31f11be05544b691ed068613cc52789829057)) (q (ReplayFast.packedGroup 6 0x18c5f5804b1bca0dac58994c91db607c4781492d8e36245c28a891315461c8c0d084ab03362f7c6e383411dea3b1c19e82b71db609f413b8f0703ca3ad2268c4d10ebd24ae86b8de4831f0d1c0c74927868e21f2489c3471225247e91c8bfe922f1c6c19f83591546244e38d82fd180d242e1638b1e920f07947c6473782721cda482c1552671127e24f90a71fc1127e09c8e708737127c754438b871a0e6c1c5490383fe439247fc2351fa123e62db81e111eb003433248f186223df2476d4a50b9923a610b94de91cf161c0f685ab0b99236e2d788da824304842aa48e58276300a471c6b90d662ee2470cb770d622dc246dc49d0936164c9ac44c78062131c25e807900e6045c1e748d7808e03ac03740398072504246ac4bd27f923467ed8ddb04823e6a467c8cf0486091c11c8f3e919f233c6e582371bad233e11d82451b8123362b285670cbd035e008801701ad232e395872f0d6214a464b48c5812a035a45fc01f01e601ba457d0e31b3d22b606294a889471ac425140fb855a03ea455c1a117f5022e045940e915306d4a7648a588ae3d420d5c02f0355136e29484da9147148c46748a189d64bba1c2c02f07091d9e27092908b231d9ca4340878b16021a1c3c591070d096612c908a842b1ba410a4873820e2f92430c4e12141087e10f950490571484a7246e386fa1b8a414c8f100bd12466ba805e825f00d4097426984d21242408d22100bd1e9e91d805e8ef3483c02f4767931a017a3a5c4e124ed1cde27693028e4b137c8de47098a7250ea32dc65b29410aee05a82ba8dc752ec02f46e18a6249f21c3c02f070d1b6623d90fc89ab148426a463596f6029431a8a148d8f00c4995465d853e3b0231ac09d01562fdc3138af718c6315a2f4c21729a906ae2c893e10355178e01f82f7039503a62c6902c804f009c3bc898e804f009c1fe80e9015916b612282471b5d163e7f58ff28ac714345d942278b1e089a2b0c5330679153e0e681cb0737159c8ac4177a5d205da127c24f25d20e6a2a2c58d17b9136e220856087370e6c1278177833605dc115439b849e0d849748fd10b7d093e127866517a606dc002801706be0e6a127c24f09b514d629a827f291514d676d82971dc1136e26d8ee48a07140c75d827d1d5d140e14182771da1136e75f82831e4912ee7828ecf05163ae225acad715ca1ac4571420f858e0d0c0ad86c7260613f410741418a4e028c0a0817c890b1c244df4449834e122c78d44218986495207dc0a501f50fee348855c87df203c44c850287a31b7c0ac882486eb12846d6435182724b42181c3dd0a7244a20e1c1a7299d059e18188a4829f069c9dd414786a21b9479b9034828b04ec74641158b8e476a03ec85d129501c61fd879480bf16b402f807100fa05144e1811511c6051c4dd814f11721124a7c89cb0c8e1c5c39388a106ea139c819883b107a202c87f90690e9612d437186e1084213ec1f089330ac626b20a7c5ad00be01c40a289c3028e26ec224807d022a238ca7c89cb0c8e139c2a7883b21fe536486c80c308b625d20a3c5ad00be01c40a289c300fa045447194f91396191c2bb85730cba428c0d284ef2866261c4d68379001600447888f1d07020ec44cb8d5925c601d208ac07d00be01c40a289c30b5a04544dd852108924944883883b1396037c8cb81c2822b005c00d818702f201f402f8071028a270c2d6800b06fa126c2b9853f0a6214d44d68147022a272c09d864725ee38fc22781a71171051603e807100be16b40a2816713961c5c97b87a701be204441d814f137614c48ff8767249e12144cb414f89ce47049fc8439029e265a0b3c187105614d4164899713761464495414580e2017c471807100be01f4a7c89cb0e2e16b429c800b0aee15ec00d85730ad6059c4ba835507a20c64283910b028a40ec28a813910c624b492e9237132e0f742958e8f01561e5467a87ee87a306940d089bb1172148422589330632254a0b3c05f00e216b403e94f913961f644a986e502b217f444c90cf10e60c8c481407d80be01c44e485ad00fa270c46289bb02ce493c57f88b902ea261c4cb89151359059e1bc800b003614bc4d68147132e04ec0b38e8911c60e040d29301130d0c4e85e9492838745a44ba4167892e14b438a8539027648b43ca80df0fde4b5c1ee88b9132e03660d392e280fb19a402f8071139214b438a85ad06f2002c1be85770036005c2b589ad092e22d44cb807d137614bc0a384e1027643ac4a98e7b066a18dc91580b7083101f64e4852d135a1c5426d844921d6152c4a9883d217a43b4a589231125a0cd41bc8545245901c62d6807109ca148406c84490a9620ec41e80df21fe42f40e8807d292626d4a7c919720d501f603885210b5a059c27280d90892152c41e90ed217a017c2b9856b00fa1c54a5894b924621ac4397891f1296181c19a8747013a070c2f483130b8a404a03ec52100fa26c2189c905242e23e2164c54307dd074638b92ce81b3059c2d6807103a2238406c94f90db2271a06cc16701b201c20e8c4e5220e53344e3883b01be45a40a9919701b327141e890c680e30c4c0b380710b5a002c2bb801b0ae603644e285351356051c32e89c70276193474a40d9a21226aa038c5ad00e2059c2bb857301b219744da86db0c8e46dc79281a511b5036606c80710a6a) (q (ReplayFast.packedGroup 6 0xec46882470476376200ec3570e420ba40b294a10ca61444189871b098a443c18f8149009607840af82d909a6018c391825b0d0200741b9830504da344c0ab401da9421c842888313221e0ba4262831f0e46142c38d806306ae134c0af816505b20524025865303c2096ca5b86870aaa4b242cb868108220cf41b685bb003a01ec2a445bb86ae1c8417481652942194c28883130a161c6c262910f063e052402581e106da0cf4391806309a6057c16c825b296e1a1c2aa92c90b2e1a04208943904de00146e380790246152618b84f513a22a5c4528a9c862f4b246ae921b0361096e367831703d615247aa833d06da189412d826f1b8e16ec35986b916a516ee7718ebd0502384212dcf5504b6450a2a4cb0b22122c4218bc317000a00c41199439067a23bc1b9431780e601e4a2f848928890ba618f82e9062e205c031421382aa084c939928a862f0c7c031850b062e2bfc27ac4f5225e301227ad109068e473c6004317863e528432b865300c6142c18b84d909ea493c025947d027630142d08b0b0a1f03142a4431786ae1bd4287854315ea16ec1d18317001e413a174c06305d2196e550910915350ba6031865b1c4e1acc296813909da217490291b90f3212e43e488270dfe0ba40fc831d14e1196ea5086570c82018c2858ad30cb6493c57f89dd157e032442e94590d751ab609c91028cb7018c5718db915b518c685992e088ab115450591ea8aa752c4519888689c7540413e8f2488c321c4031442582921b4c73c43e1858e04e40a48e68877714b4732860d014e47921ccc85d0f32451c413892e86270dec02f87a701ae195c21b42cd8a1615620dfc7210e36431434e82b9067a0dc477341918e4203e416a835904a2443c391871b0a2a068445582c103364f141b98dc7103e0cf40589436828b0db4804414186ae1bd40df94a081f3528432b83570dea14542558163037e067ca77904e81e7120c208406382820644031813901e61c6c07c8ae5041e314c1ab8251059a339207cc31301e60644031813901f209441b186bc81f3069ca5081390e361c3c1cc84ed06ce0eec0aa91cd0f12037c3f080c312e205140c480f887771c6c55a927915b90e6609c8aef041e3172189c0f32942142c8398de4859b13b4a404191a53e018c0798fab06b21c6c1288190837f058c18b819f063a32420a2ccc51882461c56a40f382821c6c0798063037e333c38d84e1028906fe38d814101e6018c0c8cce509da467c667416b8a561c243ca915a81f3083c51040f381f2069c28580f924ca052407980630272190438d870f0ab641cc971848b08ea1b3c495831d0bde064472082cd1c7635342e18cd881f303cc031850b01f206fc8398559278a05aa0dfc50b00c603cc07c855302721d5438d929f02d606fc56e820f063e312a0dfd29f0e36150c27082610e621e6435487f7228e0c7c10a891123da25dc2de94c918524fa41dd416b8e3605ac0df84e10b4105ae09c86410e361c3c0b5819120a211b41668cb915ba3d6464e42cd8a4e13848cf8261198a32b43848794832331ec7138c8882d713ac0b58add233e2bba0b5c13902aa21348ab40f9829204e42ad836d1ce503ce03181410e36142c21c80f901e605ac0c8855509e2136427781a7037e11342238c84832304e438d8ce1089a0644572820f199e314c713831f19c905ae079841d00be03e421c8063028204e43aa871b0a16156c67089bd088a3204667852709c2389c67294c9063e13cc629870d058e4dda079c0f9028203cc38d8063199e13847138ce5028b09843cc914712220c7c62940f38872018c285855b0aaa13c426084d909de10e409c871b0a224a7c0d381bf028a10c406180f315d6117c56040f382aa1f843d187a5217a451c0bd80f302d50516661845f18e503e60a0806302721d5c38d850b0cae03e465f929f249e2b5406e88ad02920d1c6ff40f98872018c0a0871b0a1603e427584470876051494c924f037f297c8cf85a0828b2044390871b0a22142c4de8a55194a443c16086230d3a165c20840f98872204432981410eae018c39087230e3605144de8c8101f2443ca5b844114aa0b04a2f8b990b3a167c254833d1fa20f4c9aa811306e5051621c871b0a164a7c57f9299028a32248f48c7a81f32044390871b0a22142c4de8ca501f232020c8d29f034229520a2c71b0a162b9457f924f1582111c4ef41419f56018a07cd22f221d018e38d85150e1e255448b891315464a7c6078521125a284c0318163033e030c0c8864101f20c7c60c814517fe112c8e0883b107a202c38490bd20d2109c212839907c2301c0a088610ece1ab435a82cc828b1c6c48b8913154624b40318515253e303c5098163033e064407c8beb0a2206fc2158c150292301c230814481f31904061871b12ae2564285806909c6117441d8847187a202c3c284a90d761bf407c8bff17ea027432d842b0c6249120c8d4a100c71c6c509929f181e14845ef815903220c4c031914717d620fc818925117ea112ca518bfe8627448c60341918e362f7c50983410e36145494f8c0f0a2206440cf84d3123e0c4c8e0491f8872112c2188bfe83231c6c94f8c0f0a4224c43aa850f03222f7c0ac804b1bca018c5898beb248e13cc225891e862720f41898c0692631c6c28a8bdf02b24a7c607895712b2066c0f28ef51d6a) (ReplayFast.packedGroup 6 0x20fc35586af11161f343eb90bd21da209c8a38135026e1d1c39792a509320d041988309010617d4230c0490b5649b221ec43d08ab2c7c88f8b1c887b0d0ca3a82fd16a1109620d82ba87c31a6434e86531c0d0ed609d906115f10e0e1609470866713c48f042e7919e3d3c7cf823d1bbd0aa64858b0c84f30d84021426f98ae313a013c249004d097627986e92481096e23992748427418c988419f86da3b920afc04f085604340af419b8cd617ca014c58b00520e0a0c8c66b2579057e04a80da82a3161c0fc902c827b1b043534105820a04f20a0c0411b763b3c11e8ea680fb1d0c29980b880cb16843948ab880c704e474b401d80c61c6c28a850b003a06e40d98fef00ca1bd41ab9489028213140a8831f0d9e057a032c01d00ca24ec1a0807d129a43d441e90bd2926251a03ed29f11920bf44a34065803a3fbc0db856d0372018c390871b00ca1ae40a186d3084a0d7c2dd4065837204e42e08964803b0194230801c80cb0074031881700fa052400e871b0272019494f831f1d464f32032c01d027201f4031852d0a2a4e7456b8141058a456c3cc87c900ca03f618f8ccc80fb052400e82d700c603f439082d500c64a7c6f2821300fa0f8207ec0fd15ae44d455740fd82721c8416a870f06b203f4163939d188903f67358e5f0682311442c827910321f5c199407d8a160952032c6b305cd00760c8801d253e0d6416b851502920194600813b1cce3a141548341141a12ac5ec406580ca1ba40c8801d06b20b5c031852d0e461454288870f0a16139c87a8455107a42f4876949300fa0604a5891130e5e2fb404e8b710d52181c07e84f329921c3207ec419083609d41378dc706da066a032c191003a4a7c03187210e461444387850b04b614b427390f508aa20f441f8847033e42f487688270fee1e1421e817f0302524c889872f026a027460285890d56181c3048419082e0dfc21c806517c6170c1da4065887225144a4847d071211942d0857f17f20aa404f85a70192019407e425b981a4424600401da53e0074031852d181643d441e90bd11ca05fa0c8c25b032209740d384d3153a43d441e90bd29262a6a269c347062d097612d82d7003a3c2c772804b04ba0d1c54f425d868e0a9c533425b85ae0074031871b067e1d5c12d84e306ce3c04792833d0cde3c8c12e827d1da9096e12d8a9e83230b5c00e819109a6274427a8a9e89a7134c0c844f58552138e77283631fc1134e031801d067e096c3ab82d70a5a1c3c17e920d0f4642f48c190ed03020cc4a58872f013a088c3038b7109c60d8c138425b8a5a2394442419185ae007412d84d3032227449118a9e83230c7c00e871b03223f9c15482fd0b41134e12d834700c60c7c32d448d86820d1c549425b8096018c296825b062f051478542d786d6093a12dc347068229a44e986ad1525093e1b88f00839314b4a309230837f01ec0d88d90833f2fcc8848bec832335343988c0281f3402492c8ffa803b007407c81911bc905b63908723221e05b20c8c01d00c61c8438780f905aa067c0c88fef10ba1e543cc87d721c221644b28139036e06d416391651c9a0a2c7294191803a0d64128865700be06440cf80f9253e018c296832910ba1e6487088590b421ab458e93d116a1067e00e835904a2195c02f80f90dd24a7c03187210e461c6c28a85110a160724862910f0322093c025819f0e460ae4116801d06b2094434586850cae017c39080f905aa06fc1b89510833f0b541b982d7045a055c0cf859b0b46344a0cfc157045a1c34262819f05d24d5481b825a85d34cac001813c85af14b4312869d26b610e4a6187b90e1a1364279848d083202743a38799217a451c41e854b1802448c5ec424f8dd200741ac82510e42195c02f81c9221e064407c82d50e36145419e82b906523e141b693c52282066c127881f02c204f4a1b41c9803a0d6407c81b512760d040e482d7065223aa16bc36d1f0d07260da804b10263e2a00ec1c90e42007416a806302920b5c09c8e69058e205c10942d78292144417483130dd2072400e80630a5a1c8438d870f062e0d1c17e8885241a251c3d180df218a42f48c1883b03020cc4349809d04460b5c15c82710c4a1b4c887870d042a1a6c26c930b18010c5e5498a9b068204ec738813b06ce38d2174c01d1bc9072638d833d003a018c296850b029237940e4881704264f4489a8ad704ab13c43524213a73a2ab20e4c1c9068e144418982b90e420b5438d870f118e483417e87a30f4a251c85e9183228e43140c08331013a088c10994370da5084e4a3881f042a13642798c0106be0db40b88be310de0ecc78141c995262a6c1a0813b1235007603187210e36142c37a8357003a06e42b681b31fde52242628151063e1b340afc15f1eaa1a9410989f111b9057e4a89109128d0076a5080630e421c8c38d850b05d213140af831f05b20524367801d05721a14345837106d608b42aa81c91eaa13d43768a7c83930ba4262850b2942007434585550e460ae4116831f00960dac1b886850d120b0426980630f72072c6e883cf00760c5c27a8f3914f900761ab872105d20594a5086530a220c4c38d910f009607840af82d90e4600740e4833d06da09548a145bb9d06396c1968e6c8393167c1b9825b0392425c04585499fc2388c1408f8c84b708b40e581571f8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228c55d42d1997a0b4466688a318fd0c2e23b869d0d3216bc328857f002e0dec1be82331256040c13880cc85a3326c564886121a2483211dc477213507367ef8def04723eea049c019012618a40e68119016223a20e6c2c10032024c31481cd06da1cfc138831d27e6001411d848905a2199434b42d186da18a4138831f270208ca11dc2c10319073608f82190d3906360928bd30d31024e00c836d0125033e0678165847237c2091c51111624822067cfb905063de2066c15700ff234403f80cd047237b2066cfb700ff091c11d8dd2803300641af807e8117004c00380be80ff0c64045801900fe0b0418e80cd0c521cfc09794d50162048a03fc07f05820c7418f801906220c2c18c808b06aa0cfc8cb8235125e033437682c1046a24bc9aa918f0c4e033c89e93e2819f08d44978163053e46b2045c019011608d406692e906aa0cfc1af830b063a033a0b1cb15161a299c8248b10819f0b048c780c326aa0404376862726aa027411a913d27c6033c112865d1619033e067945d14cd033e29087a10319022e00c8355058201fc067862906721cfc18c831d011604bca6a80030162455407040cf80fe0064066c35f0632024e18e87c480ff00641608093063a01fa049c2c10c520ce439f8319063e4ec49ad407f903a0c44133401985820dcc19b8339063a24bc00c807f0d2e1a648698093020e04341738097a8ba2072049c2c1063a0dcc19c8337003201fc34b90d3232e116c1e780ce80ff0b041b98339063a24bc19b91970e761ce439a8627206e01fc22d80cf0c6a025c78981bb1a0233f404988ae812f0b043cb80971a12024a04bcd171a2a08dc68d409385820dcc19c902f017e001c0188179025211dc7c7407f85820dcc19c8337231e465c03f8093019e344406880cd012d033e8868f0a812f017c0708b0112123eac491409385820dcc19c831d066e40dc497862700fe4a6c457407f85820dcc19c831d066e40dc00c892f012601fc2da869b020e0434457881d26d635cc04b81f903ea3fb204bcf7505223d0a049c00b00120b041b987350e72480437886a7061a01fe049801905820dcc19c831d125e0cdc81b84c7115e041c34d85030a6a01fa049c2c1103e0dca048c2e105c6392a00cc1630a2e0244160831d06e60ce419b809308ee033c00c83cf21a61a7200cc6550a821cec39c87350c4e1884704801902f2025c264839b122e132ca4440198032419c37882d10d4d024e8cb82c1063a145c0b186f7012232441b98339066e199c2b285af039a4c841e7873b0e6a024c266800f00260382049c4cb099e059404b809301c11bde160837306720cdc2b38617039a0f3a0b1c2c1063a02446488373063e0cdc8cb815d0a0e058c68884cd0cce4ec48a9451785820c740488c9106e60ce419b84c6899b15c437b9004898f20747728ebf04ce07c48698f1e84cf4324772409185820dcc19c831d125e0cdc8cb845b04ce02441e784cd098e049c3438ee51d5a3c7c7ff8dbe899b2074094868703d60c348a144c7903a0b0408b869d0b5e3ddc886901c879f0b041b983391261024639d87350c4e18843418681024e04a40189085017e0034046809100f2131c46a8517099a0f3a498c92f11d5099e13381cb006a048a48bc7390e6a245a497cd0304564ba40938123001a00142448078925b0d0462a492b88ee10c248fc139041d246e8318e8e922f1a9c90048cf8f2a1f5c9d0484784f2233a3c2c785108d244e09d93411c6208dc71748eb808223bc4758ede92171a6434b8489270123be0208ece91d708dc75346358c6a231e1af80428c6b089431a836d06720cdc46388cf06c23b1c42488c31a063c1475082491b6d233e1b68339066e233c42488c31a0616b647585ad1d4e090c6dd48eb9d36523c6d948cf844a0db476a48c7868e0d24552463586be18d23dcc82d17ad18d61b683390c6a05dc4634635866e0ce41b6836b0f7253e44ad895d1822148487a8225107a42f40c080a50c6a285460b83d9054600141158ec08f7353e429890a326a6156c262814925d2012c0cc851526ea08943dc8c09162a04ec14f8e508f7308941a48f3b1f3a1e5c3dc81071a19231e11288c6919b0db445742e7919e0b9a464c6db203d231e1a48ec69013052440448c3845a08ac2b38a8e918308dc1218dd890e321c47a948a58bee1a0484f42e785ce22941248e0c914b370c11f8dce908f211c7a4488b8026001c05b4885a8d641749fc48719f4608f46f0486f9fe221361248de0908f3f8c11f8f9c8f7309143dc481f866e0522409cdcd1ea608e47a147e18e761cd475947c9a46a45a23c2c7851ed61ee611b8fbe8f0b08ec9f347578b464d8a3aac2d505a615d49ee470f9cb239441228e44825b00f409646fd814a12b2369c13909da2f42366c29d1ee609141218dfa8d832edc5e58153068a1d3235dcf2306de3fc235ac2f92349108621090ba89ab055427384d48d6701a453546ad866a3c021ebc8cd20fe198c46683d68d4b2d8c2e18b328cdf29ec53a8a79231a29c232dcb4316ca18345b445f3911e1e740bd45c1803a49a22ddc34906822c922d3ca73069a2c7a2c5c6e90b1300743ad44f586d63c02269c04b00f512ae4fc90d8887b10f40418a7288fb0d04349408394d24f445338083064a29da041c1590a3e1c5446088c30dbe1db4863883b107a) (ReplayFast.packedGroup 6 0x362c9908125046e058c1d2838f1f620eb41d88fb3022e35ea0b1c019012e033c0258123024a08dc16082cf1b1619a40b184890d36078c0fb858701c60a0470c81011af6008c1684163812e0b041678019019e012c0918d8b024a07dc11b85871a261884990866901c60e3c7d8802f04ce1a6c7c2816305a235ec08082811c31099e08d8ec4824b025c16082cf0032033c02581231b16161c68986210c0e0274990866901c604941338d8100460f7c21c848b091211dc341811b071e0dcc19f8fd707620b44211cb2d16522c9c58b83dd0a3a056420288010f9a0c2498b86d724aa2cd21efc2c1059e006404b80cf0096048c1338d810046362c09285871a261884990866901c61a6c1ef82d103c73e140b1400d83c6000c00680be87bf0e941d983b1071e3fa2168c0490b564f62133c2cf0582044c08b810106e61a6c872816307be3b02092c2c103da07e40b18f711b01048e160881d024a099c7f681ed03f23e0c0918d8884cf0b040fb81f503d2366c0918f96824b0b047b78f5303f607c46b48f330247045c029926f0d35033e16782c1019e4d5404b8157009620747568f1f03ee3b92070ce2304f63ee41448e18819f012c067409386fa024a067c2c10f8a24d40e78035019e038417c873f0d0647f2070c2c1095d033e3e28935039e000c00c81dd0582025c067881d02ae357c78f40cf85820b3c0674097859e0b04943809704ce06cc7fa84230342127c1688217024a01fc3e281cf0d020c9417c8003000a002c07081230e82142445893290bd912be167816582ca3f82067c0cf1fc105960b28fbc893f0b0404b826702ae108e7fa82d102550efe1df8fa31c3a0a347c143bf9c460e7e13d8fbc84cf0b3c73e80190582012c40e815704ce3e64a2e40cd86f60df4217805e812f0b3c160868d019a046c08b82d10096344c04b42d1842e40fa066c68d0e7e12241678019058201fc066870705a2085c76642d18e7e4a1c02582d1103a16d413340cd85821a3406682cf893e0b3c160839f077e127c25b82cf095e0b045e490ad0d310efe25b836d250e0b3c0ab849f0e7e1334160840f1fea063424483bf084615bc16844b7859e0b0425b44c7866e131a108c5a7042113361bd837d00be11dc25644cb811e08c483687428993505c557834515cd131e31a8b72896f012c49744af8582120c3138c630d3242b457b44ad885e4aac6318430893f0b3c30b822c88471cfc2d181b70afe174c1e7d159039d0efe2ba86c322b24d1a1cfcfd10d2d0d4655693d115350b4602587070bd90b3e0258019067218a416082d1059e068439f832b10960be49bd83050c021a6408385be85a30ce419483be859f0ce416081b706220b4419f8373059e00646f242cf867218a439f82c105f24dec04782ce86230ce4314873f00320b043d386c51bca012c49a86c305f2443c485935a85a30ce4314873f0d520064160804b077e0cac1a882f905764dec04786650d321a5c21c848b091211dc2de92c9073e0b44188917f15ae487c37f439f873e04ec28d43bf8c521cfc38386970c0219949ad800529a90d4602583390c521cfc354801905820cac17c82bb26f6023c33286990d2e10e424484770b7a122c1a8439f8a42152c41d80df22d2108c56d4351873e0efc1a88c4518922a2c62643bf9552135461743518a46228c1a8439f984613545534351955630ec62191f1187d0c3642486030e850c2e34c85af0d39058e7bc82371efd024e1bd892b00bd0066049801906da0b040b181570c524dec13680af059f046ca73417d881e340c6894163863e0c6400c81a7259205f404981a106da465c1608149059e0c2c1a8830d03420e7c0a4919703420d9c18e816306a6299c09d829f1ccd058e0d081a702c60a7c7f3439f95362764602430d8d520c321a8c6a902920d44186cf5506ce0c3424f435198122fdc09d80ab1ad90c2e96491970a420e7c1a8929d06150d460a4835110d22a6a1a8c3bf06a22b6a1dfc143247e391c18e81bb14ed0e7e1cf8aa515e22b3456f80ab09590e7e1858d6719b60efc64f430b8616466c604430ba99a20fc413936110d23012167c2c121f24c84313871d250e1b420bec31f00320d9c0be8319061611dc04981a1034e0db48cb82c1079e0b3c0ab862926f609b405794e6859f18bc31382ce861705f423b8093003206840d3836d0582237c46e84af126a1534091830b0c522124900815726aa0e7c08190f920ce10d2257ca9d095e0c7c57144af9c4e2b5a167c2cf192e300466683bf81561b4a167c2fd044202ac1a98ca68443055492f84b682fb024c00c81a1034e0db48cb82c1079e12bc31486271092055c1df93550d52044c08d839b02fa1a6c83c822103d608465a882fd14e505f6314884926aa027430b86210c4e0f3c02f8681042248242bf8741059e14640be8ad115ce19341128fb882fb48343d190bd096e05f409c8c008737005482f4211879e17442e7839b0276084490687a3217a12da108cad1158e2b9c1088aba895f00640d3919703420f3c1b682c10e7e1aa41df90f909064c8438f8d6f0d310f3e1a3834915cd0efe1df8cd1192e2b5c659864d07aa14ec38b852b01960f7425743bf892e2184293881901be48345688ac715ce14e41ee8b8681270c64049439b999a334464b8cb3077e31d2188c8611032037c9068ad1158e)) (q (ReplayFast.packedGroup 6 0x62456280cf0b42068c5ba916b29fa533c2458c8f0a1a319464d855d072e13a42628199032e0cfc0618189158a045464e929f2216327c8d88c2d0e2219343f984ff0ea1033e0c48ac5034a4c0463280e3285201a40f38d5d0f164a846df8f15014a033c5cf8ead056a00d496d80e684cf183c791418980962ce40c485a1034e4eec63282671936533c93a8c99087211d42e3867f191d099e0258b39031216840d393bb18ca01b408a8c9d0b92516c9418bed063230b20fcc36f1b75062608a8c9d02aa031494987a30f4a42f48a3885d17da0c9464d92cb00962ce208ac267158a045464c91ff000e31942d0818919364a14192847317da323c09c88a08313099c56281f90fbe327a08ac267158a05540fc8c9f0a7614c40c485a10f26069c86b9265191e42ec64d8c650c8e11141cb84d90db60fbc3fe8501022906261338ac503f2327c0c48c6500d21d8a0c4c267158a05540fc8c9f0a6213bca2792c7191e10e4618818884cf099c3d68c9a84cf099c64c91ff18ca480c2d081f9193e1b6c29881a50daa449c21c8c8f072e17f432684f684cf07e464f86db0a620b1413385a0858b07e464f86db0772319427790a284cf2dd4a718c8f18ca08ee38983ee83f34a7c3779197158a326c61687710fa61aa45f683372239058e0528df08253337438a852d0252327c23c852f20960f9c199846718fa335c66d85570b86130483880c302c62dd456f92930f4642f48768f8882c71684034845f1aaa3c5c96d8037255904a666e812919b6096c93a8cd7087211d41dd85a0825333740b18267224e04a20b1ccdd07ba32ec0b1812999ae47aca3281290475058e1ee8cbb07b63374980847318fa15742608431085e030c5e981f907e6114c3a385a10f2a2dd406f816283f31be466e8ef91d9608945de81f9066a0b12133c52f193e33741678cdb149a099c5de42cf84b649d466b843908ea183442185a084cf14bc64f8cdd03f2099a162c6cf18120524a2b42678e2a14b48898887111e04a43ce8adf1cca06942d08b75197614e41ee8d0f0fdd07e6a18833503f23c0211dc5a116ea2b7a0fcc1a7034a16847a38ade83c710ec65d4129a69a221a091c05d00d216840d382bd025604a404e80c30246327c306852907ba41ec9514123936a26cc059812302c74a4c56f413d888a41dc08341318d4a2d9a092d0111ec609246f5412386aa0f6208cc33526b5045627f92f482274bd427f87f2820f13ac036811481e707441ee8b8e819f2c841c340c1a6aa09ac40e40af8076537a04bc8e311c102466c88f6903f2404a045c0d308ee10cc21a851315f500667b38fdf048637ba006c2352722344a003c2c1000e0ce416793430c5209c4058873f001a17a408c400d8582001c19c82cf268618a439f81b304e202c4057883700320dcc18885e9012e024c200835c800f0b3c00c800d066e0db48c78107000e024404580bf9d5a3bcc35081311e4e0b947214091866e131c5b5882d21ea2dec41d94f901be445453e408b858a0db40674007809600340838337059e006416080070e720b9c1af832b00861e14383869d0d2e045c7c28112800f003419b8149020e001c16782c1119a0032003c2c1000e4c84060800d0c6a041c1b68337059e006492e81230736022c1af832b0086024431086170e761cd4373813d0e1a08ec25e84bf205e02fc7c7803102f23b0c0f585bb1e5e09dc76d4007801a18d4083836d066e0b3c00c82c1000e4974091832b0e0a490c2ec85cf024a142c2888735241200241cd839101e504962e7870524ba41541cd891701233d040488f448247048c16a400785ce1cec39a868d024a04ac093832b0e0a013c92185cf00f2002400382d3122d0306006810705820b3c1b680c1115d049602f80930a82034c704411383d616ea060c00d02261cd439d86170c4e030431082cf1a2e041c1b6833700320b0492e839b01160b4c1af832b00861b9c48b86a70b9e1bac11d84bf205e02fc7c7803102f23b0c0f585bb1d8d044e083800d066e0b3c00c82c105ce044c7a282d50d42048e169871d0026001c82a80be8227003408382cf05820b9c31a83370032044c091870f05be3cd41af832b00863cec383869d1e7a045c6b081fb0b75048e40f800c82273d0417082e302923912083c00d066e006431f836d059e033e1af9142801b033c006803b020e24d419181ce820f4fdc9a3873e812f0b04083869d04d20c8c026400d858204940b18019012e033c02593210246078c34d811303d616dc00641e38582046c74d4123859e0b0409281631e6a006404b80cf0096048c68986210c0e362c04e932103c6358c13384390916122423b86830236041c1c783731c2e3d2c19f83b1051a108a133c2c102c6049404b80cf009600641678f350d36099c0818e17051a3e14796426785823a6a0f1c2c10227044c74d4163824a025c16082cf0032033c025826702c6045c080869b1c2a3e141408f2c82c7099c16780cf024a058c1408e1502063a620b1c09705820b3c00c80cf0096048c6c58267024a35840fd93211a2618840b18f2d03c6181c04e8019058210e4245848908ee1a0c08d8373067e108a133c097019e0064025812504ee3cb4133811b1d3d099e16081e39f0a1a6a0b1c3a5071e3d7c1d683b11ec2045c6b24125859e0b0400c8097019e012c0918d130c42) (ReplayFast.packedGroup 6 0x336463d938d22c504f609e8f0080cb2ab40328ada899b3f8425fc369201104f609e8157097e069c2d082ad06e23f8225fc13d07e2000425f43bb999e1c541dd89e8897f2ed425f84cd188a3c049648ccd075a334426a81a115ae45a43d2882709c747bc25844d58b4206a4a7c8ccf099f1c5429689e9233a519a266c4bf099a33448cb8319076d133625f8ccd11922ed225fcf01063e31145da83ad19a212fc0d08ad7068640241b482a309c512fe37485a1035202941ac93c31be20944390888b1fa20b6c07c43b98e2e3ff48794351868a0d2c556413d827a0ee425f8351253e414402584cd25c6134c0d88d5c899b19a402585ef034e0d9c26981b11b2e366c2f89065068631220c7c18f18f10d4625f83b9027a0d441f88001134e26a466692c9188a333c0ac87150a5a0edc0258b5123de21d443b887f0fae43b43c8872f0c0e4b2c2d080b5056e09d413881c5044622ac198834315ad12fe09e84af25fa0c941b3858a895f0fc40008325093f052448e8c008773021409e43b7999a0524367937d180204e473c413d87e2000425783b9076e31346688cdb0dbe13b40258b5723de21fc3c8849f08f2200c63e813d1975127e24f8ed30b410ede1dc84af0cd20fc400084b7097e11e402586690bde0edc6248c7916a6056486c84eb00da4aba25fc49f034a012c1b3905109a606c42f78d9b1b2e0d2c2f844b7999a311458285c50963012c5a843b9864a0ee2257c319077112262448ccc893f069c0d08ccd19a212263ef8ad688fb2b6c55c845f10c911de1a4900887c333443ec8c44877305241dc891d07c1113e56f8add11122b6a1f0c3f100023004604852f113a435c54d87df18090ee62d083b907bf052448e43b987e200046008c090a5e0f7c54d81a508f241cc5f18c050db60ee21efc34b02aa48348da844f180a0ccc5fc415b97ae2f8c5fc815b26710f6e8b68aac876f419478f4037858202d401b8382875b1b9480f4387866a0e1a01bc4830c5617fc01b869c85cb089447742cf87b6441c54d429b85ca312a0eccc4922d22b6a0d1c15322d22b620b8d0f323521b6c66941378e2e1c5466e408387b643cc601400180020c7c04180858dea0d5c0d14083863214841ed8fab076e3012030ce7106da38da000c0a103b214842a38537075a4b241f98fab21ea20ec41e883f1082037c85e90ed228e219c041896712c631240a98bd705362ab4a7c8c4b0e2a48b43a3872d27121cbc35786ab026e04d404e8b830c0e18244a18b1d059e12e425886dd02e21fbc4288061010a0002041c3ad07e643d441d80df22d220f487690bd0fae3eac290834107c2020c1ac8de507be11f423b8553160d11f666a8693176d11de66c92f9086b012c5aa43df866a24f2041d1690a420b941ef8a9b15b62b6438a87470e5e4be404e86071286020a1f0c53329f20d441f08a8687e743d441d90ff07e6054c211d0f318990fce290882d19ae336c97c83f287c3010c423830d044a0d9c76243ad875a3eac1928bd6875b0eb43748fab21ea20ec06f9169064a0ec600e83b087771f7416543ad864a0c1a1a8c533067218cc9f64307875a0f6a165c3412741076633485210a8e02841dd85a106a24b246f29219107620f441f90ff217a43b48a3840107c2076462587150e8e519c397809d1706181c15c833512863f841528b1c83b3151c96485210b42486441f9147104e20f487690bd10761f5c3e682dd02b23e942118879140a1b7c952858306820c1c18482cb03b2173442a8833106a1afc38a94670e5e0cc4114861488470c8c5a94401880231349af8c48880343647d283f380962d5a1f0c337292d0d460508325075a0d441ed858b29f2164419f91cf11b10f6e7d58c0887b3189c97843bb8a8e0eec9648de507b606341f08965170643d41ec883b269a2ab21f0c2c1000e148490c883b01be1f5c1ef8359034205dc1b982eb22850f7e8b482e508fa2a1a1edcde5000e0f6c6258c4d121e31221edc54725920b0400383db034243d441681591076336c66e87cd0fae0d0436f871527420c245de83350cf90f6e29092191076037c87f916922d90f663d382c106b20684455837302ee02cc17888ae831b0b04241862b0bfe02d44a1833504e20f840c643bb800e0c941a8c3ad06a22f5c6048c070dd20074a3a83b1a7862a6a1d6cfab0f710d469e88c4b189a205c374801d27860d421cdcdc5072308c473e438f886e017a1c3d0bd21da0604397809d27e90c5e23d92068537139c0aa91cf251a0c5c142829b2416308218bc4e702aa4a341ea80c320ae30e2188d5091b290b968b48adc85c70d3c80442cf9f9e2c72162caad12222a6a15dc2c10bfe18ac15d86d90835033e052817a8143028464f80cf192e148416283b719350b16162831f18590b160678c97014220b464f42b585423782050c2b5158a033c64b82c501423272162d197185a033c64b82c519364f441928bec858b0ad45629197185a010c19f925301be20ec067884f192d0ad615a8c2d06b20d0418b42b586b21bd40d1c3190b1106261ac8115864a162a067c0cf19320624562929f034a327c08a896f0aba156c64d84ef0a1a319488585c3160a30b208ac0cf19320624562929f193e069408a935306aa43cc61688990fb2433c5f6924906462ce208ac189158a06940678c99253e327c32487e2819f))) (q (q (ReplayFast.packedGroup 6 0x4f618f829a8107018409e80370142088c56b94f901060c42111c52b044631148b487a3217a456c15d42238a56465c66892f726fe1eac3ca889f28d6456c5da8c01067643cc665413d80c2020c6228ccf006e0284295813d199629345da82b904462b5c0c4831187c20aee1928c0084471c541a187c921e245a41118c01070e1e8a09ec037014247ac255888719a2037c8b4818915ad020e18f806080c73b4c9c7924880c300dc050806100c604f40e38083000e2dbc2d04083a44a43d47d5883b21fe020a0e3cfab180d04f609e80370142018403181c706320aec00385a1206220ec41f90ff228e100215dcc4b105a33720e3c13d006e028403080630632071c19b800729f206a478041c7936226bc87a883b107a037c85e829b28d60d642548107057204662b38625038e046209ec06100c604f418c83f2827b00dc05090f5107e209c41d80df0a3a4b2418c813d29f2010c0d181d9067e473c55692f9009629c209eccd919aa312c8f7832316a901860318ccf00c20524600813d02720db473d406180c2332c00385a1006e02842958ccd0576334418c8c4521b22e2444b86a9217a3d34a338bb480c30c440a48c0102720edc6688489069201821dbc04306be39ea188cccd0576334418c84b6857753e48cb8ad7188a1b7c3e884b080c7018c01b818d8e2a14dc050852921ea20f485e90ed0e8e1cbc1fb87ff1a3e05b61b68d0e80c7333439392c9006e02840b6818d15ae018c18c8c45149a2ed415c833500962d4415d837306b2334416cd2eb24910aee0d085a11cca4494769406380c633320c6c7150142516c9a6947918021e544438bb50e8e232c15c8335013a0ffc3038275261e40320b6c0a1199647ac443888f111a202c3ce88271cca16849a68ad702da138c622416d9a22116c65980c326b904b63ca87d718b10186a7c8cd1029230043ec8139188a0d5403040fd857e105418883d281df31f463d90f71841018e0a48c010d9e4df40314037806e03bc82580fd08f231dc9718a850b41048e0528dbe81df00dc07e81a5034e1684091816d20a211fc297836d01de055c31582b9025a1a641f38641031a2ae45678447201d063638b834b297903be11a80a501de37c49c2932a82db2b640aa9379236a054c18f8cd2824700dc0d385a1034a048c07e8cd708fe414463e806906da03bc6c8938525b500de01b8f0102da0aec0d085a107e2000407e8ccb05b22ed431582b90db231d4034803703190b662d0803707e200040918cd101fa332c11a80a51be2222c1db8ccf0a66189c3a191f507b21c743ab814918020b64a7a43b78b4202943a3879521fe436418f8c44857700dc1f880010246334438b80fd19962b5c0d482bb0f522ed20b6c03707e200040918cd101fa332c666816d23ea1aa45c48c450632127a0b6c3b7063231141a2814586ce051201bc36d07e200040918cd101fa332c0b680370b4204f41ec8335176a333c29683bb15ae1c5c11a9467203e1e7c3728891188a1cbc1aa817700810eee38b834b25ee54043d187ab2306227c198827d0e9d00de0b6836d07e2000407e8ccb000e00dc192833c82db0fc4000812319a2333436d901f176a0ce419a8ccf11123002091c0fd02464a7c0b6836d253e05b40d3905107621684828929f08fe2af406e80efa01e388c07780ed1fc2364415f807a8763168463b8069031b134c6c8416da0a214bc2ad92e32096119c2d08ad918ee4a0465a412d8d3a1044096841682bb08943e4412382463c041f8800101fa332c091815d176a12bc15c949707e200044d489a7199a0edc0c68319035231141ac81590dbe041c191831716a2485463a415d87e2000407e8ccb0246525c66787150f522b5c1ac81a11352269c083804b037e0dc418b412387e200041b68123176a0cd409ec149277a3002091c1230e2a211c667412382460d640ae4123846a1ea456b8177274e2804622410782da10b207ec13d01fa14bc12a80fd027a041c091836d08f214bc2ac855b25c6136421c84670b420ec45dc833502924f5a1d8c3bb066a05249de8c0917c60ec45fc43bb97262eac5de83b18b8601a47c983ee841f113c54d417193c6516c604412381fa14bc09e825501fa4144297929f020e04f410785590ab64b8c261843908ce168409183350292007493493bd02b60ec2091cb9317722a1c5d585c31799041e07e852f027a095409e836d020e18d419b81492779041e07e813d07760db423c8137020e13540918cdd21b2312a091c66913d22234413817119b631f48d89162820f04dc26389e9110e223c06f90ff0f3a1fec879852d08f2336c63e88031976519c27685c3088a16848ed81070902048c5ab44c799ba232466c43bb827a211c1dd80fd20a24a7c09e84c725c616842678cd918f61ca462544c786c60dbc0d380650b420ab47f38343099e312a1ddc23509d204f207ec3f1000204f407e8bb509ee31141dd8cd107c21c5c86c84c7112e333c87689e887772ed41dd94f90c6a247c56b43bb87762ed227bc31f07e2000409e80fd176a333427b88c919a113de1f88001027a03f4274d19706320cf2107c36d027905763d48ad681fb0cd40a48c0102720db407e8c4507c20b1c1078ad706b205741698e6e81fb0cd407e85c119a103f619c83351802333c44480fc81ff471407f44d5912e2264876882713d2) (ReplayFast.packedGroup 6 0x69436a84390a6234dc877929f02b631f463c871701cd020e0308531034a34dc01b80a10a56020c2d080a71b7e1e2c6ae804b0361020e29881a51a6e43bc94f8b750cc6020c65a8c6d197632dc2e1834920422c141aa8c3881071b5421c853907ba020c38b864d1a5a1ffc4068897148d020e2988d3721de31f466d8cd70c96170c813804b0bdd019607780370142019400385a1014e01848ff808302522ae409b8ace8253020c03280070b4200dc05080a700c247fc094813d26fe2dfa09ec5a1014232ec63e813788e6114c0348df70f163662094c5a10a6200dc38d8abd10c6037405e8da48107019400385a1006e0284053806123fe10741ee844105f6236455c815b06da020c094814515b504a656f8717000e1684073c6db1495020e02f855f010501960308037014204a4073806521de0db43778137027a05161928149123a2a6a09ec717006e0284295937f25ee1e543d5832522b6227c8af8c02826f0184877836d064a052448e8c0880cb01842988065027a513c2d0813715b20d2423e41378b421f7c0c78cd280cb01942d0803701422b7c4938cd680cb16840308531006e0284021833f026e513c032815b18ee21f455c406580860cfc8cb85a106da0ec443e8064826f2b3c43e8cb481cf00dc05081290b4214ac22080e70dde04dc38b83e315b20c94323816b1535039e01b80a10252168422083dd083a029c2958145026e020c06e836d067209e405e80e6828b11041ee85390e2e0f8c56c8b9515b504de56f92f319ad020e298852b232e4fb488e86070d521014400880501be209c0ec9039010504a629881a721ae4eec3c98129026e04f665b87df159d04de38b853b0a560f7409b92f71a1e510209bcad915b6114455c41298a621e4c0d393bb21ae04a465b8cbb196a31b43fc87808253069c29887932776435c0948421232e010c320833f026e4c6c4078815104e1eac906808315b2512c56d413798ee2ae40aa943c82532b7c66b890518f903be0308037014203bc94f81a5027a4c040948cdd18f604dc0ad94cf16ea33640c58cb8825303bc09e8129028a01840d2825b25da1c4429d9301006e1684050852b02b639946368d0f2511051603080370142051403081a526021c4401b80a102b631e4a3c8f0111122e4c19a8be2828b06949808b7522d6122c286855d221613140cb819901860cfc388852b028a30e465b8c6d160a17240258b44828b14ec1ee864d1202225c214889a8253018407781a5027a4c0494f8037014214ac63e8715025232ec29c83dd072e10ec0ad94cf028a336a0adc0a10b42029c0348dbf0f1635720a2c1a526024a7c63e84eb22d6122c2868d2b22161ffc62691b102b21fc209ec06101de069494f8037028a41cc286910b027a312c66e87d9031904f60d290730a1a442c4b78439014204f40df8711034a41cc286910b253e2dd49dd815b02a632d496e8c7682b712ac8f590db084504f60d2929f0a56335c38a812923d632ec09e8886828b0184077929f02b6051466a8cd91896337458285c50869051601b80a1028a068c0dfc5a1014e1d1ca32879523ee054a0d1d29f16ea1c4429d8037014214ac0d18cd302a64f2465a888902b243641a283dd1806225c44c918321da1ffc867833127320c2436082b7066a09dc68c41a38a7614ac2558c4916da30e20c5c6db0629056e03080ef034a056c18c8149277a301a0adc06101de00dc0508145006e028418c8a1919a622246014145834a4a7c2958cd70c1a1c54094872f1976221c21f813d8c961c22077c061006e0284077814502b6070c2d0813d15ba312c0aa8343031604e40c6413d80c2070c2d080370142029c09e87490e8e1e5487f937f07b504f601b80a100c2070c2d080a703921d1c354879501be04f403081c304ba0c94025858b06be06fa0adc14501de00dc050852b02b62b7462591690f4642f48ad818d864a301a0adc145006e02840ad81a30b4105c637486a30bf1056e03081a7028a03bc01b818d00c2069c93a847527763c0419a81491c8604e4472815b1535051618f80ef81de05c41a8814505363c2a0b8c037014203bc111852b041d03be01b80a100c2071c07785a1060e00dc05080ef0b42029c0e3817100c2078c55e8c4d15be190c3a341e3806e028407785a1014e05c40f18f011bca36fc19a80bc83c7029c29587150e8e51e43ca87990f3e055c06f914703b213b40f1853907ba0f8c28283a70589078e61c9169159d03be03081c702e200dc050924f034e122c9dd850b0aba3c6c26182bb15be03bc09481e285771d6c14dc35f1e01071e0b8803701420a6c2d081c70347029ca3287472162068a14dc061006e069c9dd8de50576335466c8c4b18f60a6c36f933122c50aee356818d857602820b8c18d006e02842958061059e16840b88cdd15ba2af493484b3197105c618c8170860f337456e8abd05f632e20b8c5c115be05c466d42cfa49e069c24593bb0a163c6c934812903c631f20c6c037014214ac0c68223041f0c6410742bb8c7628a4791420f8e92083c4f1929d1809088e56e87df19b1071e66a892715b9063601b80a1010a337466b911715bd04f656f91691899020e55683d5187101860418061027a0634a7c8325063e0c1a0c6c037031a0c940e3413d806e063487a883b01be3eac09e8325059e2a6c8cb848d239d)) (q (ReplayFast.packedGroup 6 0x10246c88f291f1a07b47948f8d09c63ef411f85f50b020a34711804f020a10ac80786750c2a217c3d880e90056042c73d44098b020fc40a887b30f6a1fac3b58eef0c2a403433a8409201d14061d287e70ee600a445f900d0782403a145c28b2011138e3008844881b16a46c883f108161034807900d29e619c42c288ed1ddd08362f182ed041a39ea126cd91049a4032106cffb21121a7c9d7410982123c02080c1011c45014e0298fe10a023e3413b8fbd0403095c85640539fc240642718117006a014c100807280ef013c03b402f9ed200bc80b8fe1048a16341068f8d03d203a43da876b2a0e406428b850382be144a106c053041a140a28cc28117a6388a126d4f31dde5294126451784ee3ef2282c5051f79144e1408e22887f10fc64884c7898e3f82282c2771f19140e01881171f5106ae1fc81aa849b19ac752416983da239c0b4898e821b09349554077821a01da08fc11f1e0114061008eb689ff0a2480c4293852640621fec28720110f0e1fe83ff201e0f0c80644fb852a388a27bc42b20dd13a647a926e89c70a0c7c644418e2e1102030c4ef00c1137613e8fbc89ab019c359442983e207a40f7901308523da2267c23d1be1108e13b827b04fa108a04dc5fb01360264119447d84a63ef2041c47d19c2020c65244c784fa406223ec47d177e18345d044bb995a1f7c56544b7808212ea259c0a5015628ea258c5690aea18da257c5272529129e0208e3c87eb04ec24b852d23d6221c44787ef0f3a20840c183f50801127e0208efc85773bf415d8e9e88db00cc236448d8062474a23ec60f0c263282019c033091a18d423e448d82720db44fa44898f522b8a23ec3dd006511de2b4905a88b713347804457888e387a1eec2350679098606380fb0efa1dfc98690bd09f6519a019c03304c2115c1ee8b7308ee116c5bb4477875243dc18f8b6a88b70f745b989e30751115e5e28b7b08b60ea2130c03304c2114e1a5845185fa00da216d0b325250b8e3ef8ce484c300cc130842d05c63072216c42d006e0bf418f834317c110b660d841da21200da130c261063e00dc39882e30859098609c845b006e13841308799228e244463083390d790f76709803683ef4fbc80441d594c24604531403380660f740ea82e316e5075601983dd03ee075454441f780660f740ea8bc5083a0d5423b835506da0c7c885850717821454276831d103a4dd41a491ab0b2a07dc7b6441d80660f740ea841c889f13b4222c5c5235510fe13d8e2287bb1c9c1d482e3867211b20eac33907bd03be2e38d5681a710fc07740338066034c6078c1103aa0c7c22b8c0c83ab012c5868bd9073a2f640ac81d505c50e7619f927b0faa49220eac6e500962c341b5835f068a43641ee81d51131044e09d803681a700cc089845b19d20c7c069433397a64062089c033022633942298ce882270e6423e8ce680671144227803315462a9408989d1034e1112089c71109e20e7454f9465152e414419990df152a2a6421c8113063e2a4a1cec97f152e0e74919836d08db00dc0a4825c873b2a5448a80368067114422784f108b600cc4ef81a703864eec8999275006e2bac5608acb08ea47cc56a403395e604e427880e3091a2bac01990511596029c22c817b0f2a122456a846d073a41644798df68913202c22c8647275100ce2468aeb01c62bcc09c8ac1091201a4199803315a9123609c897f091248cc1b683de89132b2c56081bf006d11f638888f7006d116e9ce803688a3113c2288aa115462a9422bc52d123200da229d185006d114609c844f02921b3c1ed8e96889f0694222c809006d1106222811389d61b943238397022500ce32386631d2a00cc6ce441d883a2f1221ac1a506e510b635c86b719e107260e490d8885308646c844258a5a4372211d019120e388a0eac1d523a10766250803681a70764629409380be034c0498828883b2e143ec8b7284531c641148330882f149c29580a0882304ec77543e189be1ac40e3422787c2072a016c02d044d0f6e1ed8e32833716040cd419f86d6067a202c1032655009e040802682a3008c0a8402987fe00a2080c1010d8d10062938766810f009404341ad807a06b21f9c6530c9e195c02f857e87df4c54327865329ae017c86043e3874a50a21f0c2f114910f760f38f9087a313b41e843db8df2354a0c8c5a903210f6613a826b0c3608ca1eac0c50193032456943bba32220321dbc45718790e3e1bd837d071d0ec65008c50875f3c2475082e11dd10e9e345900e870f0a347de435182a6075c5ac433b985e075c59d43158862017a189c1b71cf90c462ff847908490c1e29c9322859f143486642c581564b5215dc2491b690a6e62a81d716bd084e109817a84bb04ec73d425b88b24872111c0b50e89083e3ec815281ff03fca3341e3814a17cc4f441d98fb2303a0e4c303112d071e85a84a6837f1374a3741b1872e10ec91441a39c6a3bdc2508efe831f0ebc77b418d9c3644c47cd418b9d623b740f98d5082d700c4a8580b8815f09b4057827082b70cfc17e414586fa0c4a09ec2250e1d04de89f93128253034c8b740f38902437a077c7170a7603ca073c4ed00d2469a041c611095101961508dce80c311b42ae403781de01940308531034a34dc01b80832406449c073815b18d9039e01b80a107ba018404192030b42) (q (ReplayFast.packedGroup 6 0x1804182401f8096093c7f08021003e23e480c8287051240244788e22804f09246f84021a02e3494690801f004e19a4010802b1fc219dc8098203008900ae01080271f7a405c00f829d03fa00ac80c8c911c4613d414784cc805707f43348d251a4219ac02290128043009c3348fbd202e007c7b4823f00423f8413686790cee403c809820b103a07d46c88f99063e5092010cf69004e19a480b801f006a079c10482072026364433586752032403c15982bd005637c40108e23085622a2013c01f009207fc00f90171f7a17d40248f69047e01442638027063a0794711405183ce081c15982bd057e36444fe810107e24462024c0351f7a007c21f8fe0808b16640149002807b13d414884cc806b3ef400f80351922388c8728044806b3ef480c8f01052212fa018cf7d005f3e14070818c805b064c02b40298b6a3d5c02d8058803f3e3400f8fe10052007c2828fe0803f3e3480b801f053a00b4809802f1f7a00c4335901917a6388c14a845a8063079c15982bd006237c415f829d006a3da401e810d20320a5c22d403d9c460a647e89018806b09244c78169177e27f43da83a508ba029c3b5900f1e02066c24984cd203210ac27d40318b0242b405e83c520320fc401e8031049900be1458f8c805700ac05e4027873e3f82010c98f0f661dd43bd82490046009c010900e805b087400f4025811e095c9df402181020394a6d80ad074a0fc424a401f85ae405c7c68fe1003e008480981f1004a00b401a802f103a01246f8827100a20a04711815f00ee40641d283c3032101467f081f11be2405c33b900f01ea0a044f681091c4501267f0901303e22074185802c805f0b5c7c68021202600947f09017005a00d411a8839048e073c8658df0805b3f840f890171ed2091440e826d00530a0414183331c4500967f081f10b560094014881d0506406408f81f1009100a67f09017046a20e41238df121964092012cd91202e16047f086771ed20544122802301f2403a010c2d71f1a007c02880211b2200941928218804b00846c890171fc2087c00f8025103a3da413a8029201e0f2c08b81ad02d640341f8802e8053087c02983a5078e06ac8064021803e3f840129017005a0084807828320320e9c1d283c1201a01546f880f1021624340144055843e0094024c30b103900860248025043e19e407b8b5905060ac480c87bf074e1dcc28083a500de00845cd90f4805b405c7f0821f004a20747b4826d005a15141d287b30fd60a0c80c85af2102165c8068087201e13dc2894051a02e3f8410f8025103a349469085ef074a01446c89425078e0f34807900d0cf20fe40d58b3d1ed2105496680b523aa3bc2028c5ef074a405c7f0821f004a207401681ed05064062016c0491fc2405c7b4826d004615143d98775050601bc46b901901ee388c2d784f7201d00960f481ef08523da46c882dd0b3204bca1382ed203639ec7fd869f00a21be401283a5078e00b480640519cf6406c2f783c703b1007e7f090170cd2007c37c805120261a7434b85ab0b0207c414085cb1c46214c41887b70f8601540af851680ab3f840f885ab1b2205445ea830108463ef410092ab1be208d407882b080a33f8480b85e1043e009440e80511b22147402a811f8a3209c202acfe100a7181428940518bc2009410f866905064064343900f01ee0ac43df87b10fce15140438f6908364032012cd251a4207a40f78f691b2200d4385870500f2014402a401f9fc2405c08f90130d3a1a5c0f8801f004a014c6f88247103a140c13840259fc207c480b8f69048a2074281826c803f3f8408f901303e2405c2c085ab0d3a19a46c88151003e038ca2f84831b0e4034a798024803f19a408f90130d3a16ac7f081f102a236440248439202e160468f8d230a3637c4078801f048e27bc4f582d10562148427283ab0f7e152c3b2883b07a2076a28dc03b1fc20a04711830b265505466c890170b023f847b482450046054440e87af0f6a09d407588311c46173443994f2823f3f8480b811f0a36364428e82811c46042480b8fe1043e1a1c80785af1c0e403429a8035280914d640e90171ed209d40d583a50c09147680b8fe1043e207434c83cb0502388c03b8605006a09d228dc21f103a19a4024828320321a1c80780f705621efc3d885451ed206bc2808df10617095c28b421f846a091c1228df1207e3da208fcfe103d207bc2148f691b220bdc01a8599025e39ec80d811f0616381c0ecc1d92019047e6928d21079617b408f821f23aa16ca012c02505a1042e024810a89c7142c84344d58a164b9a204cf8d1f7a0a2e1b2828a80b3016468e43a78b3242020eec1df03ba159400181ce86ef180c3ac428d8c061d72131c0c509a9097e19281ca841b15c479541f3846a08b20f6c59920fd06be2d785990bd9042e00f806e820b091480841018b1a2c242a240f981ee1eba074cfbd008b0a3c804402b8b020fc42718fbd035e17d40158f690076098c02281e727fe072c6bf901b201a0ddc0748d911e523e342d5820c81d307cc7c6890305da03e2022c02b1ed2098c2718fbd008a36447948f8d051a0402022c02b1ed2098c01d83f1008a3e342718fbd051a097c711404580ba16dc0fe8c9103c235fc7118045201a53cc77780250fda1ddc03780e301da0e9c161402b89c63ef42fa83f1047e) (ReplayFast.packedGroup 6 0x284016854708da01c4043d109159501c60168335034a246407180bd02460ea2016c0d90059016617a8214805b14bc12a802c808f056403b402d8a5e41442a3802d08ce47842ad84c109860694838804700b200ca023c36307ce1d6c9c2801d066a011a02cd1e1098241c429784670ab606941f39051066a4e14023c40510d900b6016929f00b2011c52089dd006e01c4895404780b200b494f9051006e138409d80c70e4e021c90d8046810f04ec828912b0f32451c0438c7115a605548ab4087a2561e5406f83350a4e414408792d7157e2ba40438a8d088e047a063c03702760164016929f0a5e4144063833706720db40a483a90266156a063cc89198a2284577405989da00b494f80370a4e04ec02c80c70e4e0ce48cb804307520cfc31a82fd0d6e1f2c4e940c7805a016401b929f221244bc4ef4059806e0164393833907521bf431a4059806e04ec828805906da412c063910902921b3ca298e40818f149c19a910918e6330c22f812e80b300dc09d929f20a20db4825910900b20cd40a486cf1c821adc0634059875202940bd87950f321e6c06f87f70f060162063d12f1545016602c844d01ce03ec0638ac080b34b5c575402d8a5e414401680590e4e0cdc19c836d0752412c2ad90bb0c6a10e42628037029204e40998a61145a03943ec8a1f06aa06740618a4114c229642938139072e191c1dd8426826702946d3840b1a06129a02cc02d00b229048288c7100d2151c01b813b02022b4c0d2904b08da0cd4099410182aa040202cc02d0a5e151c01b852700b2298452f8151034a412c2ad855914b210e4262930708da221c19a94b113fd0546072803680b300dc01690510a8e043c019803702760cd402c81339c863ebc9588d5d00d2322464186c90e2a078a02cc1a502ae44ac3ca879f01be224496b8ae900b22bba087c13b20a2412c0d2810f008e287409d886110b20f6c4508c88821f0cd40ab912b014a1e543cd80df0f064b5c55f80c90fd100b62a3802d021b0cdc019402d805a043420e8a42821b00b42979051006e0434825855b0872149c2a39109021e04be66183a918e60ab403480f8821b00dc2a381a5025e01a408680a502ae043e19a8032821b04ec0bd81090f320554870919515a900b6828810d021e00dc09d81332096075436d802d0476296a099c037034a04cc8848a62826704ec29383e10df6277a087c41d145d0436086810f006d04360869051006e44ac3ca879921fe43848ca8c8503a23232097c547034a04ba086d0510a8e412c23f81a5006e04ec097810d00d20dfc099879902f6027405284150c56055a099c13b23f104be01b803302760cd40ab80a502f61e543cc80df21c246549f58ac0823f0ab407c410f8276149c449410d872e01a4223927081ff4b5c51380fe80b3016456d40a98e2e0cc201ec9df15ba2b045658ad509be02a401e410b8276125c388852d060e1e5440c8887030610041ff94c08213138409d92b302f50246358809082031384895813b256503fe22690c281f3029407f40f1827603c471e40f78df62bba07ac7df13bd03c63c38dba81d7229c91640e989c204ec959922c81cb298437d89dc81c32a345e7813b112902b60368b7c81233cc48ca4087957e01a44ee4077827614f2037c53b07e9016e36f923c80b31494a58404794222a845f488a117f900f629187f4805b137c3588525038d00ae5698447157d00a6033806d1459008e6c8801f01ca008c01482c10d0a1a4415f868f057240648079013076600b440e802b161e03847de8f69047a03d46f8402ba032388c076841f005500b6011801f00521a3c15c82bf01ca02b4048402b93ca29944f3402980460a74072801f0052094c7de802b192200f480c402b803e008c1298fbd1c460a4c01480e5003e17dc47c805901d100a607282050047364400f8fe10052008c0fd90130d02406414381f6804700ac01480e50046388c0438c9120323f840e0869b021e011c01683fc808f13747f04023805600a47f08d9109fe03ac0238669003e1a0c340900f20260ecc01187750f820ac413d82351fa23ef2015c05b203203e4015405b805601bc072402b80523f846c88e2309fe388c7f080eb0056404c0f38669003e1a0c80783b300b63ef41188df129b61dd43e088ff0561016e711827b1fc100ae00f868100ed00a67f080e51b22007c014901303f6012c01580c31922021c80c867316b2148408089ed01e203dc6f8900f24a210341348bc900b621cc41e930929e23da411a83a5201a41a45b081bd23760e12080c1a114ea0554273928c80df0c740f2402b9fc2388c27f8fe11c46039400f85f70b6e0a1413d865f00de4022014c0e50052406401580f99fc2007c6a184dc805740640158e2280ef00ac80c40299a4a348400f820b005101be7de835709d100a62c9802900ed008e00f88bf00de37c401182691ed103d620680bc81cb039407a801f161e102207ac0e51f1a3f8400f82771a863ef2072cf8d0a92388c00f8253070d03860fe8265015b40dc18c81dc810f23c41b9408194be287c4ee871502b901de7d380110b6a1ef42c985eb09e606d42fb88db1bc61b9c2d8405b8816125202cc5b7211a3e1202bc34102a50156445817880a704cc169405186f60df418a4049814a01166d48de9094237ba01acf0f1b6900ae1448fe08043))))) (q (q (q (ReplayFast.packedGroup 6 0x42e2938036810f029404340e580d20294a3387990f36451c3c193b907ca10e40728fd1044a0a846e7848d1af10396408869929421d7c311861912d645ea032c0a5066a02f46df8335017a0dbc1b1822501f6019201ec335007a12a4072841d178d039619a802d01ca27ec4ff80eda42e00da072c0e5019240ca072c335018700b4037c41d178100f61b6803d018601bc52c841d14b501be0168335014a01bc6708c3d0a42112c22e818119863214076879a80df029419a852d01ca01bc61e9467089611743cd8cc1190603b63dd94a31fa208941508041049501be052806e81cb00b420e8cde818703b4061802d01c9030e296810b018643d2085c60f005a294c078c091006d03b6156819e81cb2954065d0f5019320f485e9493006d030e595883c810f4a5c01b406f94fe1db202cd40721e900f601b83350c7600b40378059007a0db4133406f895244245d24059994a28ec5c58caa807b328490b8ca8805b00b4037811f064a00b601e806f005a01640d38037010e14c438d8337067209e408684210f264aec0a486351fa21cf40a1813d2762168c9a88660810f01bc0438059006e069c01e802d066a032406580e501860394055863b01e1039620886c88197032419a8059005a00f431d8037029e032c072910908223212072c1a72831032619a806f253e00b40648cad159234145d240c9806e01bc94f802d221244bc565405980de00b429f80590a621c6c19c836d04f204342ac8421097a411485f40c38c261844675405980de0164043c01d24d2379202cc03700de4a7c016833500b2021c09d80c30192245410980ab139d03860fc941e8187105c208813b085a44ac061879920b2438420080c528da4424516408780b200f401b806f253e043c04380c9122a47cc4eb40c980b200b419a80bd007a18ec01b806f253e021c06486c901565142064c03d00de4a7c01b808700b200b419a80bd0c760dbc0ab941f0156277c94b89dc810f2ba48848aea80b300dc016806f253e0164080912b00ba1e64870840106fe021ca2380e4810f00dc0168335007a01bc94f808700b244ac3cc90e108020dfc3ca80df0202017420b813b085a038409180c90872289407683d3147228ec50b85bd244d039620b813b085a44ac3cc90e108020314a3691091471038603792690a1600b401e929f006e021c02c833501c2123c512855b0192055a070c4ef1a6e15540ab8439019344ac3cc90e1019228e48ca8a3a819309840528c95252e324a043ccab221232a202cc087159100f6085812f00de038400e9269007a043494f8abd005a00dc0648059029e122c5648aa115a6039455f40c981c2052401b810b025e01bc00e9269007a043494f8abd00b22a840a180c8825f0384037811f86be162a064c0dd0d9e27741ed80c91c01042e03780e1003a49a437c8de481c300f419a80e102ae042a070c03d066a01bc94f8abd005a038408f8baf174a2a345cb843b05f611244ff411f823e00da091ca83173a4b5c4fb411f807a0cd488483a881970ea435881570d924ccc25140598e620bf41a693d2807b01bc46383dd006e44bc192803d006e01bc94f805901c20b1455f403d806e0cdc02c806f005a03842958abd027600f42089109085a032c639403da53e2af409d803d249e122c0d3850b0aba130c3ac864101ce246c8ca40e795aa2ac4560403d8df202ac94b803c80b301bc94f803701ce44bc0378abd00be00b456488d300b1039e01b9109023d01660738058823f00b419b806f253e2b2c087d12f006d04363938339075100f64ef8ac115de01a401e410b80de41cc02c92750a161a1c98940fb9fa20a3207bc38108763c32073d0c505ea0bac89b40e5806e052409f80e681c30db498040a182b20ed2037c54700660c940374071a14a515434e406f8a8e04342a3803301c203dc0168071082e00dc0a780e5066a02842548bcf178e1c5403740a1858a04ec24b8c8919161c4437d8e8f157e1e545ba80a081c301c407b802d082e053c072854708da0cd4927850d006e069c09d80fb2622206487f82c5095203845ba910b179e43640858b8081f732245cb9399015641f207bc02d01ca32bc038854708da0cd45d280f7077232a207bc037034e493c28686fb1592442c1d68c3280e3151c08680e500e2297c072807114c21c440168a390a8e11b419a947913fd039e21d838115623a1c32090a528aa1a52072c54708da0cdc2a3846d005a039c0728335083a00dc0a783a9191a0b1465840e581ca00da073c54708da01c4016833501ce298c5018a4d1479039e03885a101cb4ed436d854708da0cd480f83a8818f1ce47f840a1860e31c2038c547006600b403880e3066a02f406380a71b7e02840168071066a031c5268156818f038c05e8037195e2e9437d9151159206946df40a180e200dc016841701c602840a480c706720db405e83a90c6a45440a18da6818f00dc20b8cad183204ec27080a702f606fc3cc8c89228e43844888861094a31741bf80c707b606941aa85071a6d031e09d81bf19120bec080944d1989028624b802d066e0cd46788cad01ee0ea4a3581a50e2e24543ca8c89060e0184662407180e2029c01b854708da00b40718335017a04ec1798dac80e3151c086802d014201c48848cb080e300b40508071030e1b6c01684bb0d621912038c02d082e) (ReplayFast.packedGroup 6 0x162018c181005a079c023833f006200dc09d812d03ae3dfc72782f71f5e3cb40fa91c31ae1011e0168373034a011c50f8a2313c6274a023c047006d0056042810d253e00b40c0801500ee051408c8009020e0cfc1b3904b006e0bf455a89df01422b2a03bd29f021e2bac55a89df282a2bba00ac0770219002600a8009036606dca0d80b90c5609b203bd29f006e44248a78076831b1704195418786aa10d2086c10d01960c642e0846c821b032c086835f0002079c0cf846d003a1d8415294dd143504369f7810c830b00c47c6410d83ce04320c0c1e7065505fe0b68fe082f7069c1b9416d854a0a9c528416b86a6274a0b4c1c51ff1057e924834f0faa49ea0aec4ed00c505460658b5a8297302c1cc8ce0827f3c7c1b88fec827b035c41441398c5a2c4460985c717d104d61ab858a82672c8c62e412f8ae615dc32f80cc80df1e34037412d9442287c3a68a2282474e4c716411f9cfa132c6e2402f805e0efa089c359034245ca086c0231ee23e34804827f021900c64258030821b093c7f0408d854e0d047ea4055811a0152085c3eb07d103f601d825e8067000401940fb805a0c42078c0010ac103b6016846281c300b437040c380020bfa05fc001067900e60008038814700b488e409f85ba02fa02cc02d1fc1000619b8000807b19348ec400180b200b401e80cb19d21c5c19a84a918b21f6c3ce800114aa022e085946680030164016803d019633a438b8335095200043d48ae48003068402c802d007a032c6748717066a12a462c9183112e000404186db0dca339418d8c5281070d2438b87530bfa19040458cbe80df1c5c62c405980b200b401e8083064a1074673405980de0c940418001066a19a401682dd018627ec490892517821b6c2968711069246a4212889711321aac35790bd230643b44139147219e39943a3817f0cda08a43978615013e028c09a885b00b24442061c52d0e2200b446480e114a501be19a8325010600b403780c300de0c940418711005a2324244406f866a0c94041802d00de0004041831903421c441a4802d18b20eb48c1889712021d3c61d8641011503ae7b986cd109a1aea074c23501d22124366886f1ee503a643888c1102503965669169186d02ce8ee89e0800300b400080b3066a12a4670803d077233a2059c0b3007a00b40008ce3066a2f14307832501e2339a061ca8913c62f02059c0b3018503860969466818700040168335177e0c944648cde8167044c075400181060cd425490f5107a42f4a3580008107147c87a883d217a044c0bf40818b8a2c1201ec325007901761a187c88003524c0004059a54a1264230805a80af14a445a403d819600f419a80c3095100f601e805701960cd40168ce500b20894059805d15ca0d640bb8a010646314c5ae829f0101017619a80b3005a26f43d4911509fa1e8c3d290bd228e51ac0c08ca5013a020c1c1835700ba126462940b3805a08941b181a101f63f04572408186820dac7ce4059805a089467082a3066a01640878ae506b228040bb8e6318a50166016836f06c6068407d8ae5068e3e7202bc03d0102015c38a836d00b20cfc01b88cf22550166160833501f60bd417982f111d622bc01b83931225015e05983350e2a016411287a915d206841ac8a0102ee015c76340b38eda20f487690bd0a5a1c543a3872f048e067a040ca4d007a020416087a7066a00b420e8ca313721c543d48ae303420d644558177020e0bc4059862305cd020e3d3833501f6041c19183190aca188c0ef84b6810310740168cdf0e2a27a4447879d225600da032c7a915c100f619a803d07e202f403284a90a56020429b90f5107620f485e90ed0e2a1d1c39783f702da1fba040c02d13f6029c1b68dbe80cb00f4016808100ca020c52f83b719c9020e016808314a6139ca358715110a1e5452087d70cae52841658a1e810700b45b7946b0e2a1e543cd87d7100e136c65e86572942048a032c081007a00b40328a5f19d6339422c8c3c810300f401684ed0102020c5268a5528d622143cc8a43228e195ca508a210193448c01b408381560fc419a80bd1b7e0dbc15a4081805a0204276803d00ca295452d8bef20ba51aa040c335007a0fc405580bd00ca0edc1f8863b005a338404180e080cb0cd401e83f10c7602ac05e861306da36ea01ec335007a12a4016841d01962f0201ec03d066a0194074810d01da032419f835706b20202064c8b9116e139c29080e5020e2904064862308f60c5c1c485db01f903b61af841d117622f408380ed06d60c5a064c0c9145903b6273852101ca03b45218a2f0193110c064854a821b00b452a841d14a503a6016882b147228ec51a876d0e2a20ec41e87d7217a43b43a3872f0482091c198833f01f6086c1b78fa280cb019405281850001039632b84d12705019601e802d00ca0394086811f18fe01a4074412385963142074c02d19ca3334398810101d212d40ac83b0823f00b467280a50e8e1e543eb80df0e2a4d946668cbd0e624b5c25a82cb076104360728087005a00dc293813b22561cc43188799096a451c500912318a503960528335005a0dbc1b181a901ca33944dd89b90e2a1d1c08387950f360c5c31187d70f0631fc03482cb18a20f94a5090ab029610e432b82e909c50396016836306de0cd404389bd137e041c18b8c8101ca)) (q (ReplayFast.packedGroup 6 0x21d437f86a90e7e0b3c30f819704663df47bd8f9504fa3e02031c007034e42ec36a83c9097a14c418c802d0a7e0adc38d80a31d924fb417c809b03d6045c135405980b60cac042805880b7019c0658031019601dc004805b000e019c5af806306322c7c5ad86db068a056486c8899219e0c248a3889720d22d6458280d50b7a2e2419c80370d522c7c0ac852708020dfc3a5822308e20cec0698b4680ef032c033807719ce11b418c82d918a101de06580670012016c003846d063201dc22782d902a501de065806722fe002402d800719c63154276815923de21d43e68c55125a0a6c184406780b653e48cb80cb00ce084202dc009056e032c03b808316be11b40008319064a2c7c5ad85bb21b2225c44c9183219e02a4044805a810701dc0658009014e33a406081a101720c641928c5319ca1b94040924919c2433c44c80828183032c6748ae501820c9417140c181960d2c6078b0318a60c7c39b8ce4814f01dc0658009056e14b4053800106320c94060815f18a245fc27691a92356225c2de85c50b9243b40a98c232982181ca2f40c185360612053c07701710236036843b09d60d2432684030e1212e43c4816e80ef032c00482b700ce23ec5ae88fd011a22ac00280b1014e00040e28076814f06240c6408d887a0c6418f8b0d07322d6a033c009056e019c00080a706b2068418c80cb0b7202344b5896d02d222aa046c00106b2044c04683512275023600083590119029e065806700020c640fb80a186820d1c55740678b82002415b832b003a0454989835f1f0a019a03ec001000a071405883d880ef502406040679fc2008c7c681e903e23da410c9012802b010c236400980960054016800900ce01dc18c85bb03ed01de00a805900cf002400a8067253e02140878a6880cf2bf401b401580960054004806700c60c6422a4067802a0024065806714e653e45af90d91132451c064406786861142031c33901960f7c58640158012032c00a8323064a2d7420e8b5a802b012c0658b0d16ba14b442e87150f2a1e7c3eb889123322d6c18f82a9163e0cbc3ec833f022a2d7a004c0150672002403e80e1002a01f42988009064a0c640f380df00ee019c050806302a6114c55981a521461b5469b83c909a603bc6134063814201dc00a800900fa037c1929379014e2ba485184d900c5029e00a800900fa037c03b806726f2028429881e7055e03941928345014e17bc26985f10189029e69b905106ce0dc45648d83014e54249e58ddc814301dc00a800900fa037c29883250632079c36d84ed0142054c15785c51a7604fc75585ef09de513c8518aaa8143037c0ae807781be0054004807d014214c4192831903ce01dc52c8a1f068a03fc4ee81a521461b5469b83c909a600a40918d9306ca0a9c6c240ff821a287a03bc01500120c6403e80df09da041c18c832509da1b6c050853103ce05640868077034a428c36a8d3708720f2401b84d3010228ac2e4806d1a9e0d6c51b8467147d037e00a800900fa028429883250632079c096806701be33b462f82af01fe2bc40d290a30daa34dc1e484d301de322a07fc15922d203fc3d28cc7228e513c8968c8a81bf0054004807d025a019c05085310632079c06f81530b8a143c55b81a521461b5469b83c909a6355a06fc0150672002418c807d014204b4033853101be03960d28d3709a6357206fc06709321e2406f91690ede22043c7878315da0abc2e291670d521cfc319825b01c904b60508531064a0c640f38a61144629740ac84ed24c6171408689e1034a428c36a8d3708720f2401b84d3146201b41ad8d4f148a119c51e410da3ba448401b40e1857218a40708f4d0e3e0be49ad40c59b260d946c240a18a620c9418c81e700861f9476480a306ca34dc17c94a680fb00241928319002a0ce40f380a1057218a47a686a905f24dec9a180372592032c04786650d2e16f403e80c510c241a443b810d09f23142086c6db0dfd031627c8c5481430024192831901420314065810d18a24b24031410d89da018c083c44502a503160658a5314a2020450d40a1802a0ce400480c5064a0c6405080670196339c62a941319c5028652b80a114c10316192831903ce53e402187e51a0e3b241b280cb02da3ac40c58edd06a25424a1785c51c162b8c0628a5280fb53e438d87e51d9201f49c285be8013002405cc0cb08d9028652e926323f5002600a833900861f941b280a121de0024065817e80130ce4314800907de53a2050c1e703190056086801506e200be0168f00802b043400a802f0a8e00c6192846c805f043400a84f1063e0c9401681e7253e0454374801d23120d9c3ac9275232600bc0f38665000a2de47fc4015821a0054018831900b100c60188015021a028408380b918ba0d140ac812d19d604cc0d2845115dd04ce8258037076a32b2096c06702b20d1438b82af025a0d9c0d28d8315de134c0a380ff0c823094662412d9aa200dc26983b508f232b205cc10703ce02e427687df00c62ad40d283e3263102e60f380b8820f00b46788c6102b24b2c3c480df0f9a45a457981a506e60cfc0eb805a817313b40318133235502865318a2114be2c143ef85c50b92277c52d8a2f034a4c0203bc9d313ba02044ed40598a8e11b2018c015021a151c018831908d9011e0168186806300540868031054a) (ReplayFast.packedGroup 6 0x15cc2b5846b02520144066865f00ea18dc20a8103012101d629982c880e7015c09780570046044441440578046070c01187a70126015c01b80cb0df6237a02bc0230f4e015a011c009001615ac011832503a5008e03985770012005c117856b004618dc04040238016025c039812f027a15dc0048017045e017c2b580110f5a020431c846500ea008c054c00101710206004800b002e02dc00e8081011101ce004800b002e02dc02f837d0aee0dec1178073014f1b8c06b80a9086d01ce2bb8009002e08bc00580b7003a15ac053807301120afc0e7808181020dbc0a0407380e61a4434280cc80e715dc0048017045e025c005856b064a074c194805f001615cc008807303c235ac058846f0d1a02ba058c0110ae607840058073019a45e445280af83d6059a053c5770012005c117800b016e00742b580a7015201440c98329039e02b434288ae815b00240448361010102a6341868b0111029e004800b002e02dc00e805f0a820df424d856b019a0e3c23481950652073c04d80a706c24a3c17340a7802e4e943488080813715dc2b580bf0c7a020204bc57b0afa15ac04b83f3028a0d64128409780be1ba42a0849b0036005c04b94f90e36465c0bc86e313e653c48f64097802e0024115800b016e15dc2b58637011200242bd857d0ad60ca41b282c307e60942048c009003a004400d80170016427402085770ad6051431b8f22811b08bc044c009003a002c2b5807f05ce00040e94083801202fa040c577002e08bc03c407f80fe09c400e407d80be0de41be8bda80f309cc8b0801d8106032c03e832500f201f4374801d16e617049e18b85123e2a2203cc02d00f101f6040807d0952055c36780971e4d0206065807d0e4e0ea45e08b730106465c0408b848107032c03e846c810349e401b407d800201e60ab8f0080ef53e4236407186d25402036cbad1bdd019e2d688eb011e4b0a031cead1e4609246df405b8fbe29ca02cc7692419015e06589c0809f02cc1a7816a808f032c0198f008013012c004805b0a8e00b40d38047064a070c86b90ef09e24bf493a850b08ea11b415b81710dd24c4c106906f04e209b405780b11521011e004805b006e069c02c8047009e14c400380d920ea1e4c5b08b3f166247cc5a5404f892e069c01682b71db2013c59f805709164c040388ef9166204ec0c7881a80af2cfc5b3802d16c2183477e940b1df619ec02b8ef908ea2d2a027c02d01f6120423c85ef16c23be433d8efa808f0164004805b006e069c01682b70a4e04ec0278531000e05ec06c90750f260cfc17e8063253e011ca01806700da4c4440c90ff00ee47cc2fe8b6480ef2c6c5a48fc5169d01b65978b3501a62ca2033cb27167a2cdc5a184411631018e5368a6b0be206c4537404f8012016c02c82b7006e069c016804f029e0dcc19f82fd00c6122c0448b41166629e494f8b75008e2da45a694030779018e01b814f0276018c033866f16ea01b45b18b3323e62d32036d3b50cb60242033d29f221229e2031d4eb253e29b2027c13b01f6120405a84790bde049c0959109009e04c48208e3a80b3002402d8037034e00b415b80590632149c033813b00c6493c06c848b26020dcc286855d067e131417e8077253e2dd40cb807d1efa034403c806d0106317c6138c3f0e2e0232036cc3318d2075c0368d7080ef453c55f80ad1591018e270813b00ce0c6424b81a700ee14c406c86d500c641d43c984390102020c0a98c2723e630fa041c159015a322c04d8c70810330cc6578ca918d2324c0ac86e50b8e215a03bc4e10276019c18c81a7005a0adc0a780a700ee0dcc19f82fd0102020c62e8cf10dca02a2041c13b0a4e125c38a8083015a4c448a7815910322dd41838c3e8107320c64584ab184d02066568c33073a32ba03bc13b005a4a7c1b9833f05fa2afc56485f11a162ba2033c5270632069c26f80770daa018c21c808300ce17246a7406789be020c2988793034e41d4003806702a630ac0698c1e80cf137c04185310f26069c83a800700ce1c5c04080c118dd019e0ac86df000e069c85d86d507921314298879320ea00b415b817b09be321c2e28066810700b415b817b067e069c298907501b2001c6338083293230da041c0d9000e069c298907518ce42ec36a83c9098a1e4c01682b702f61b7c0ac806680ef137c18c81a7005a0adc09d8077249e0364245930106e6142c038855d067e130c17e808301124e340548c29186a2ad407b8b75188102a624b8159015202b46468ac10e2e2dd463980c1a4920c0c3e740a998d62b2c0368b7502de32548be8788811304ec29391950122208c303879f0d3a1a640c181af188d020e09d929f157a1d6408c86410ca617b434e86070122039c565407782760c640d382b700ee022488480a70106054c61487251869020e0ac8083015a32340408c84814f00b424080b5024e04ac0278079038a3df47fc40898a4e069c277848720ea11e42849109271a029c044815318c230d40698c40811344240448082814f121c1eb93288113442404485c519de330c04dc717039102260ac91090276137c24b8b050e02332443a887710fe14e441290690f220e5420091a102dd020e6588081195501de09d81a7005a4a7c0a792e306e60cfc17e9109156a2b2c56081590159019e19f835d0cc644140eb83090f9a))) (q (q (ReplayFast.packedGroup 6 0x35611a838a81a708d42a740d1846a178a066c2351ab5032611a8602818f08d442440c5846a4fea060c235208d02fe11a932a817b08d481b40bb846a182a05bc2351afd02a611a8c62813f08d40e94097846a073a037c2350395019611a82c280bf08d431d405d846a18f2021c275003900c6135801c802b08d431b40118022025c02f802f0012007400a8a5d064a232452c401580120074016802f014a37c4445803728fe0972008c0150062004400480150062338c00e8ce10a5a294403794668063010c0a98319002a010c0a9814b026a337a008c0110061010e0218009003a005467080bf0e2a0d041128ef508b601741508ae103422942021c009003a00546708715044a01741d68ae106b2338a00ac015067e010c1a48ce2802b005400081f6802b005402f806519c617041ac8153123e2b82032c01500be1c5c1078009003a0d540324077805252fa033c047006d015600485e31afe1ad401c801d00aa001401d873f02e600dc0228371034501160e68e61008a08e472a84a11f6101560048226807300041b6836b016e00b4004801d0c6a02a401c800700ee0dac02a836d06be010c0338b1f14d22c94290929c80cf0b1c04f405586da002400e863503763a6c155815306be010c750834506862bb201cc0a906d601dc1b680010012007405d806719fe33f474e80390b5a1f84457403986da33f467f8009003a18d405a8055007203c471595150e721ccca0e88ea8177002400e875505a6222c457406786d60db4004801d0c6a02ec76b82e105be3b8c718873900cd02ee004801d0c6a0dac03b836d048653dc1b68009003a019c39a873b007222bc67d8cf91d6500e61b680670e6a002400e80b500aa00e41188d01080d019e0048067003902a600085c1015102de004801d206e43a42a7826e816b00240198007017901de00080cb00ed011e7308045048e39d480584a1202900c601780470062339a023c097005e011c6728325181d011e017846d064a0c64628832302be0542008c011008d002e0058e568167002c09b40b180164802057c00b236502b6005888280a3002c9044047808e00bc0658ce8808f032c02381a1005e0144573402f834e00ba053c56d269d02867b181051fb102460048090813700240be801c812f0b7423640938b1e024c11c8dfd06ea37d2049cfcd1cba12847e1408986de0024044801c812322bc00e408d9b7a36c41488db680b7002c70286370af217dc09b404186c2002400e802708fa133c7b440279ed2009c80b403380b6002400088c306da002400e804106da00cc79140738012007431a80be80b700cc02d8009003a0dac1b688ea80b7005c1b580730067002442480090c76231c0258033011a002400e863b0c6a00b4048831f012606ec5af805b16b5024e1b580090002012c81b863b06da007439c88af227a0e4c9a0803681230024000804b0066023431d836d003a18d439c93b305aa00b42648009000240dc1af83ae80670234004863b29f200ca046c0090c7600747d5863481133b54756823d1b7d0206348807880fb06dc0d9941b26aa007203ac26d1a260072038c07106be0dac03a8009003a18d40db81b31be601f40408f531f460b8411f80c71fe502060db81b3065a3f2203ec1b7036606e47ad8fad046e3f4a03ac08300e30024189801c80bf017c54f80cb181600b40d2814911ca38d202fc009003a01c450780a500be305c60188e50a4e0d4c02c4071801200740658c0b034e053c60188e525c62f9c2708bf1070202ac43d405f80be283c004801d014a01c454f8221006d01c6065929f1815017e0658c0b00be4a7c54f405f80be032c605802d001200740d3814f18064b8c5f38bf1070201c40218c150c761b3c6a6804b0c26408c09c85ef263e106c092407182b6300a02fc0cb1816002400e929f0dde2a7c6828c1480af159441740518012341400e40238a16187200dc0091091005e0048d0280231b6c004901f0039002e0088009003a005c016805f001615dc2b5801b08ea1e4c0d38051019a14bc94d92ab0c7a3ce200dc0110012007400b802d00be002c1be857706f615ac00d8473004612b431e80bb00fe458415f81ce8037004400480170aee15ac31b87791252006a011c07d2096015c0ba401b8af6008c2b580110d9640ac4ca8001202d005e004801d0022032c4df80231376121401b857b0ad61b2c005801b002e00040a6894f03a646ec0a190e11c9212bc44682490e55005e00880cb004626ec242857b0ad61b2c80d401180ea00440388009003a032c00b8007025e26dc011805f0aee15cc2b5846b08e2264c31c8f5d0bce0bbc30880ab1bf1005e004800b0aee005c05b8081027901d603880750922004409e40758a620234008c0710016005c0048011012602dc0658033116600240b1801c8023002400e805f001615dc00d80170ad6004429881a5224e156c84e84670c720b92038c5770ad6002400e82c900ea465c02194f9045a024406586391eba14c40508089136e0a8c0384091a9f20512040c22f0101023602f8473249e1b8a040c05f06fa0dec05340578236040c02840238012005c02b85770ad6020431c8f5d00460232039c00901d60072011c073001202047ae80570aee15ac31c80230016005c1178089057a073c04d80ad2499020600480570046017c1bc857706f6) (ReplayFast.packedGroup 6 0x85c10e85d70bbe00ac03a92c50165003e10a80a30036005c37484f1005a150c019805d00be0c9c10b85d70bbe0c84059806b015a127489b82d30092003c00983a30cca4784030406b8c0217dc03a406182e201d202fc05d00660854030805d0066085400b802d0e46017c285836720e5018600b802d2626420484983a70ace021a02fc25121260e9c043405d80a6142c1b8907280a70d9485b4033842a006c2ee80af06ca005c10a85dd0baa006c05780b3009a179487284f1014641440b8802d00fe00cc0308703077d01368378665012a0fb2019c215003617741b380ae80370c940384017864a00b41ef8016800300041b68009009a006c0b283710003006c004800100660134029869102c9014e02980090096167c07d805d0066013402f82c10255017e00490bf04360d9404640538012000402940078012027c19180968003001c000804d0111001e000804d012100060048033000202f415f8007010501762fb804d00661a1400480910b3e0174003c007217d013e087803080670024019804d02ca0024019805f009a013c8ef4053809a00d2027c055057a086c6df404d80120e4405a808280931c2c26b830f00a5011662d800880873ce4004403d8b3e00fc04b40278aba156c261948480331d7c3ae84c30599000e0178027000600f401b807300964c040148009005a316c022837300860cfc0268049157a013c358801901820732027c0dd18b6277ca3684b3115a368a026c0450012012c016853100aa040a024c00918b600dc0248a2f13be452c51d40498d621d340364045807a01cc024804b260200a4004802d008a02dca2a80d50131012601686d50d221cfa022c3650052002462d8027000600f401b8073260200b4022946d096637a2022c6b1200e37bc055834713a9009e01e807300520024016802f18b601341b28027008a13141fd8f38808b00f401780730052002462d804d06ca009c01681990a1a156c3488f38800701cc01e80290012038c62d8045009a0d9400191270ac621aa001c03d008a038c03980290012316c0268365004e4d4c01b802d000613140b083fb01b60264800930f0091000e01e804501c601cc014800918b601341b29353006e4c04016905301b6000c7d7838d00910136014802d00fa023c0264045805200240718c5b00e600f40259301005a01ec03580e508e62af4893886b008a14242608365086210bc9c286850d1202644b9806f0632013a035c03d2602038c02580290012316c07180dd00f6029469882631b41013e6f3804f0692020403585c91b1d02066158343158501ce01e802900a21be4004802d00e65004040809923ce0aea04cc00900f201d41608c5a810304149f8407380520024016918f0daa316c03980810061023e004802d006e4c3c025805501a2011c045c5fb0b3e017203ec029005a00c402880458062002401b930f0096034402240518012012c086403d8df20dc401e802d034e00a40048c5b018e059201ec02d034e00a40048c5b00fe00f447f8696807b069c014800918b600b4015930f006e166403f807d01161544028803d2802011c80087c68117002447f869880e714c4004802d01cd010605480c901321f1a013c0d90011005e00b800900e639f200bc009018e010400b8009057e034c03980268083002403993670081013600480c701350106020808b05820024039808f01c220e40268164811f0b04004807307360b04004807300ea00ac08d808f0175022e0398f00808301cc004804113a2022c01481a51412316c2d093010156281c1c080b11426184c6f694551bd102c62d08a09140e0e0400480ab00e619646f4408b8196283201ec56f007901060048073068e08948048fbd01c2035c02080e8807b15d401e4087860a01d2034c0f700110166077800880a307cc0044043a8aa4c3c98f802a80630594018403d816201443a1402b881e010a014c03d0a5e25fc088802b15fe00dc02c89dd020200a402589ee80571074088802b007a03b402c80f4805700f4015852f12fe01a420e924f14c101a601e802b0a5e03b49278a62807b00f402cc1a5209500f6071852f08fe00f41f39051001245742609071270a02fc436403d81da016485c80e301ba00f4015852f08fe03b46648aff1c52111c646403d80d2016429780ed15aa002457f82a1007a2b02034d2d30f2a022c004405992fe11fc0169051001201641ea80370a4a01a455f813b085901a61ea80e301ba01a422b8ad3014a05540844059810e0022015c059022225fc076802b14be002494f8d0513b900ae02c81110a5e2bfc55e897f08fe00b401b929f01ba0f54293813b085a00ac70f40598a5e2bfc55e80ed006e149c09d811300124a7c02c86b1019d016605282a1022a03e456a834700b104563188ac081f301a422380f8822700dc08880ed0276149c55e929f2212277c456842c822314bc92740e588e6002405480e50742231447f8432819f04ec4309063019d043e02580548023032c008410d846a1ad2085c2352721041e11a908e820b08d423b405b846a016a053c235014d007611a90e88013002400e4103846a047a07fc2351b2903f611a837681f708d47da40f7846a042a078c235096103be11a80fc81d708d41e740e7846a0c32072c2350959038611a88c281bf08d444540d9846a05da06bc2351a05)) (q (ReplayFast.packedGroup 5 0x7405b801f007a0334049400580360024025800300aa004c0328037001202dc0028007007e400404b85670041001602a80090b46500404b800500410076004804b00060192005c00b0035000e00d80090052000c8a88c5b00390086119801e800f001c023401f800e01fa00ec0071be1005612280148037001c00f8009018e004600880088033001c7f04017800e3da200ac007202d004e045802904b100460038e7c8003000400580450052004400a83250025005600390510052002437c85ef20264e4c15680651fc1004e022905100ed003e0038d90801b542407f40078096001a005c0010171001e01c808280030024025800706ca0dc400c800b0d16000408e806480030024003837106ca0064000802d001e00343008f38801f0024025800706e20d9400c800b0d160192006c00d0012012c005800706e20d9400c82c108ea015c0758001005a001c1b880428017001c1b88365004d001e004800d00960344005930f00a200040168067001a002c00080070ace011401681a7002e0022006c001005a026c0008009005a0d941b880190096006c03c801309861bcc2ae868b20de11d4032400b80024a7c007800d0016001c00a800d0016001c00dc001001200b41b890990dd9005604e9051005200240168037009617bc05082210be1001e01d8006801b41442978001005a0034015807f083601a420c400d8a5e0004004802d06ca0dc400c855911fe012c26180790eb602dc26a400b80020024016800b06ca0dc484c86ed00960024016801d05da46fa005c00b0002005400640178216127a00ac009090200b40128838801b159c0008009005a0032005c52f0002002401690df0ab612f4261837106ce1d6c28a802309c61694062807480030024007802d000200a42978017014603c400a81a706e20d9c00580850b3a167c6f2801b21be130c3ad85110826037c16d947f0185006e00480010816371200ac0010052002400b80a30a5e00b42ac855b097a130c20580150b3e006c3af88ff0069006e004854306ca01040184017800214bc0148009001e166c005855b08160334297855909860024016917101ce0d94027400b80121f941b380a7020e002a00ac015020e1c8c3ac4013801223fc07e400f802e00bc007800906520192007c0170dd213c400486ef001e1a8c02d400f801e00b4028809a801f003c28580530025003e009800f09e204848394013801e004c989850b21ad004e016801b042a003c2788017014603cc0b88013004201d402c807e804308542d7802d0036003c2788017014603cc0b88013004201341d34021805a13c400b80a3001e03cc0b880208027) (q (ReplayFast.packedGroup 1 0x2400182310021001600880010012031c06b80628007006400a80168003002c19280090096006c001800d0002003a001c009009600dc0018055000a) (ReplayFast.packedGroup 0 0x1b005e00141b88001001203a400283710002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32180 : (runProg 6 (evenMask 217) (s32180,get4 s32180 0) p32180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h64 h76 h78 h87 h92 h93 h96 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32180 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7769 u30 30),(R u1 Z18 1)⟩,⟨Z1018,Z4811,Z1018,Z1018⟩,⟨Z1964,(R Z5638 u106 106),Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z7051,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1154 23),Z5213,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2090,Z5809,Z2090,Z2090⟩,⟨Z2867,Z7269,Z2867,Z2867⟩⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨Z1360,Z5323,Z1360,Z1360⟩,⟨(R u45 Z2307 45),(R Z6244 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4600 u106 106),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1742,Z5447,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6820 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3394,Z7507,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R (R Z7816 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1038,Z4847,Z1038,Z1038⟩,⟨Z2017,(R Z5674 u106 106),Z2017,Z2017⟩,⟨Z2771,(R Z7142 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z256 14),Z3962,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1204 23),Z5244,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2175,Z5828,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z7299 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z399,Z4349,Z399,Z399⟩,⟨(R u92 Z1448 92),Z5359,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 Z3143 109),(R Z7393 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u96 Z811 96),Z4664,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u107 Z1828 107),Z5483,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6885 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7576,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z4886,Z1105,Z1105⟩,⟨Z2053,Z5691,Z2053,Z2053⟩,⟨Z2787,(R Z7186 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z299 u78 78),Z4189,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u96 Z1247 96),Z5283,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u107 Z2228 107),Z5847,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2973,(R Z7320 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z477 14),Z4440,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5395,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6741,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3207 u128 128),Z7421,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z908,Z4708,Z908,Z908⟩,⟨Z1875,Z5500,Z1875,Z1875⟩,⟨Z2636,Z6933,Z2636,Z2636⟩,⟨Z3550,(R (R Z7611 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3817,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1132,Z4902,Z1132,Z1132⟩,⟨Z2069,Z5707,Z2069,Z2069⟩,⟨(R Z2836 u87 87),(R Z7229 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),Z4240,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1316,Z5303,Z1316,Z1316⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5864,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u43 Z3011 43),(R Z7340 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4488,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1653 96),Z5412,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2503 49),Z6780,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3263,(R Z7455 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R Z985 u87 87),Z4783,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1904 45),Z5597,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2671,(R (R Z6981 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3620,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1022,Z4830,Z1022,Z1022⟩,⟨Z1982,(R Z5642 u106 106),Z1982,Z1982⟩,⟨Z2736,(R Z7055 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1158 23),Z5217,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2094,Z5814,Z2094,Z2094⟩,⟨Z2873,(R (R Z7277 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z384,Z4318,Z384,Z384⟩,⟨(R Z1385 u28 28),Z5343,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),(R Z6264 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u92 Z3094 92),(R Z7375 u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4616,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1769,Z5451,Z1769,Z1769⟩,⟨(R u49 Z2527 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,Z7517,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7850 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z4870 u106 106),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2022,Z5678,Z2022,Z2022⟩,⟨Z2775,(R (R Z7162 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z263,Z4000,Z263,Z263⟩,⟨(R u23 Z1211 23),Z5250,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u43 Z2212 43),Z5832,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R Z7304 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z404,Z4356,Z404,Z404⟩,⟨(R u96 (R u92 Z1457 92) 96),Z5383,(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨(R u45 Z2337 45),(R (R Z6649 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),Z7399,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4676 u106 106),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1841,Z5487,Z1841,Z1841⟩,⟨(R u49 Z2576 49),(R Z6908 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,Z7583,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z4890 u106 106),Z1114,Z1114⟩,⟨Z2057,(R Z5695 u106 106),Z2057,Z2057⟩,⟨(R u23 Z2796 23),Z7200,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u23 Z310 23),Z4202,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u29 Z1266 29),Z5289,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2233 107),Z5852,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2990,(R Z7325 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4447 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5399,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R Z2456 u64 64),Z6761,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,Z7426,Z3211,Z3211⟩⟩,⟨⟨Z928,Z4724,Z928,Z928⟩,⟨Z1880,Z5504,Z1880,Z1880⟩,⟨Z2648,Z6938,Z2648,Z2648⟩,⟨Z3566,(R (R Z7629 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3830,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1140,Z5196,Z1140,Z1140⟩,⟨Z2078,Z5793,Z2078,Z2078⟩,⟨Z2840,(R Z7239 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z357,Z4252,Z357,Z357⟩,⟨(R (R Z1333 u28 28) u30 30),Z5307,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2250 43),Z5868,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),(R Z7345 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4492 u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u96 Z1659 96),Z5417,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2508 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z990,(R Z4793 u106 106),Z990,Z990⟩,⟨(R u109 Z1924 109),Z5622,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,(R Z7002 u30 30),Z2676,Z2676⟩,⟨Z3637,Z7667,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7787 u30 30),(R u65 Z27 65)⟩,⟨Z1027,Z4835,Z1027,Z1027⟩,⟨Z1990,Z5646,Z1990,Z1990⟩,⟨Z2750,(R Z7066 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1163 23),Z5221,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2099,Z5819,Z2099,Z2099⟩,⟨Z2882,(R (R Z7286 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z389,Z4337,Z389,Z389⟩,⟨(R u92 Z1391 92),Z5349,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2325 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),(R Z7380 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z755,(R Z4628 u106 106),Z755,Z755⟩,⟨(R Z1781 u106 106),Z5474,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2532 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3437,(R (R Z7545 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u93 93),Z4875,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2044,Z5683,Z2044,Z2044⟩,⟨Z2779,(R Z7176 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z285,(R Z4028 u106 106),Z285,Z285⟩,⟨(R Z1227 u32 32),Z5254,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u43 Z2217 43),Z5837,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2958,(R Z7308 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5387,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2358 109),(R Z6715 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7406,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4688 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z5492,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6919 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,(R Z7598 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1124,Z4894,Z1124,Z1124⟩,⟨Z2061,Z5699,Z2061,Z2061⟩,⟨Z2816,Z7215,Z2816,Z2816⟩⟩,⟨⟨Z331,Z4220,Z331,Z331⟩,⟨Z1296,Z5293,Z1296,Z1296⟩,⟨(R u107 Z2238 107),(R Z5856 u106 106),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2996 u106 106),(R Z7329 u16 16),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨Z1591,(R Z5403 u106 106),Z1591,Z1591⟩,⟨Z2476,(R Z6767 u16 16),Z2476,Z2476⟩,⟨(R Z3236 u64 64),Z7432,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z933,Z4771,Z933,Z933⟩,⟨Z1885,Z5508,Z1885,Z1885⟩,⟨Z2660,Z6960,Z2660,Z2660⟩,⟨Z3575,Z7639,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z186,Z3847,Z186,Z186⟩,⟨Z1145,(R Z5202 u106 106),Z1145,Z1145⟩,⟨Z2082,Z5799,Z2082,Z2082⟩,⟨Z2846,(R Z7257 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z365,Z4268,Z365,Z365⟩,⟨(R u92 Z1344 92),Z5311,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2274 107),Z5872,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3041 107),(R Z7350 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4499,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R Z5437 u106 106),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u113 Z2512 113),(R Z6797 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,Z7484,Z3351,Z3351⟩⟩,⟨⟨Z996,Z4800,Z996,Z996⟩,⟨Z1943,Z5628,Z1943,Z1943⟩,⟨Z2680,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2680,Z2680⟩,⟨Z3644,(R (R Z7684 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1031,(R Z4843 u106 106),Z1031,Z1031⟩,⟨Z1994,Z5650,Z1994,Z1994⟩,⟨Z2763,(R Z7098 u30 30),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),Z5240,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5824 u106 106),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2890 u128 128),(R Z7294 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z393,(R Z4345 u106 106),Z393,Z393⟩,⟨(R u96 (R u92 Z1440 92) 96),Z5355,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨Z2329,(R Z6457 u30 30),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7386 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z773,Z4644,Z773,Z773⟩,⟨(R u43 Z1801 43),Z5479,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,Z7567,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,Z4880,Z1098,Z1098⟩,⟨Z2049,(R Z5687 u106 106),Z2049,Z2049⟩,⟨Z2783,(R Z7181 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R Z295 u78 78),Z4040,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u96 Z1242 96),(R Z5279 u106 106),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u43 Z2224 43),(R Z5841 u106 106),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2965,(R Z7316 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4421,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u96 Z1560 96),(R Z5391 u106 106),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6733,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3202,(R Z7414 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4698,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,(R Z5496 u106 106),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z6926 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,(R Z7602 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z4898,Z1128,Z1128⟩,⟨Z2065,Z5703,Z2065,Z2065⟩,⟨Z2827,Z7223,Z2827,Z2827⟩⟩,⟨⟨Z348,(R Z4230 u106 106),Z348,Z348⟩,⟨(R Z1305 u93 93),(R Z5299 u106 106),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2242,(R Z5860 u106 106),Z2242,Z2242⟩,⟨(R u43 Z3002 43),(R (R Z7334 u16 16) u30 30),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4464,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u96 Z1608 96),Z5408,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2484 u128 128),(R Z6776 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3258 u128 128),Z7440,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u23 Z954 23),(R Z4778 u106 106),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1889,Z5593,Z1889,Z1889⟩,⟨Z2665,(R (R Z6970 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3591,(R Z7655 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3860,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1150 23),Z5206,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2086,(R Z5804 u106 106),Z2086,Z2086⟩,⟨Z2856,(R Z7263 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R Z375 u16 16),(R Z4292 u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1348 92),Z5318,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2298 45),(R Z6038 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3052,(R (R Z7364 u16 16) u30 30),Z3052,Z3052⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4508,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5441,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6806,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R Z7492 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z1005,(R Z4807 u106 106),Z1005,Z1005⟩,⟨Z1955,(R Z5632 u106 106),Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z7027,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3656,(R Z7703 u30 30),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7771 u30 30),(R u65 Z19 65)⟩,⟨Z1019,Z4812,Z1019,Z1019⟩,⟨Z1965,(R Z5639 u106 106),Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1155 23),Z5214,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2091,Z5811,Z2091,Z2091⟩,⟨Z2869,Z7270,Z2869,Z2869⟩⟩,⟨⟨Z381,Z4304,Z381,Z381⟩,⟨Z1371,Z5324,Z1371,Z1371⟩,⟨(R u45 Z2309 45),(R Z6248 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7372 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4604,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1754,(R Z5448 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z6821,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z7511 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,Z7828,(R u1 Z38 1)⟩,⟨Z1042,Z4848,Z1042,Z1042⟩,⟨Z2018,Z5675,Z2018,Z2018⟩,⟨Z2772,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z258 14),Z3984,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1205 23),Z5245,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2176,Z5829,Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R Z7300 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z400,Z4350,Z400,Z400⟩,⟨(R u96 (R u92 Z1450 92) 96),Z5361,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u45 Z2334 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z812,Z4668,Z812,Z812⟩,⟨Z1833,Z5484,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6894,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R (R Z7577 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z1107,Z4887,Z1107,Z1107⟩,⟨Z2054,Z5692,Z2054,Z2054⟩,⟨Z2789,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z300,Z4191,Z300,Z300⟩,⟨(R Z1250 u87 87),Z5284,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2229 107),Z5848,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R Z7321 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z478 14),Z4444,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1584 29),Z5396,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6745,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3208 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z920,Z4712,Z920,Z920⟩,⟨Z1876,Z5501,Z1876,Z1876⟩,⟨Z2645,Z6934,Z2645,Z2645⟩,⟨Z3551,(R (R Z7617 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3823,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1133,Z4903,Z1133,Z1133⟩,⟨Z2072,Z5789,Z2072,Z2072⟩,⟨(R Z2837 u87 87),Z7230,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z353,Z4244,Z353,Z353⟩,⟨Z1317,Z5304,Z1317,Z1317⟩,⟨(R u43 Z2247 43),Z5865,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),(R Z7341 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4489 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1654 96),Z5413,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2505 49),Z6781,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R Z7456 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z986,Z4784,Z986,Z986⟩,⟨(R u45 Z1905 45),(R Z5619 u106 106),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2673,(R Z6983 u30 30),Z2673,Z2673⟩,⟨Z3632,Z7663,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R Z7778 u30 30),(R u65 Z23 65)⟩,⟨(R u92 Z1024 92),(R Z4832 u106 106),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1985,Z5643,Z1985,Z1985⟩,⟨Z2742,(R Z7056 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1159 23),Z5218,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2095,Z5815,Z2095,Z2095⟩,⟨Z2876,Z7278,Z2876,Z2876⟩⟩,⟨⟨Z385,Z4320,Z385,Z385⟩,⟨(R u92 Z1387 92),(R Z5346 u106 106),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2316 109),(R Z6286 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u92 Z3098 92),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4620,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1778 u106 106),Z5452,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2528 49),Z6834,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R Z7531 u30 30),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R (R Z7851 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4872,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2032,Z5679,Z2032,Z2032⟩,⟨Z2776,(R Z7173 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z267 14),Z4004,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1214,Z5251,Z1214,Z1214⟩,⟨(R u43 Z2213 43),Z5833,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,(R Z7305 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z405,Z4357,Z405,Z405⟩,⟨(R u92 (R Z1463 u76 76) 92),(R Z5384 u106 106),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6669 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7400,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4680 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,(R Z5488 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6911,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,Z7584,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1119 u30 30),(R Z4891 u106 106),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2058,(R Z5696 u106 106),Z2058,Z2058⟩,⟨(R u23 Z2797 23),(R (R Z7201 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u23 Z320 23),Z4204,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u29 Z1267 29),Z5290,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2234 107),(R Z5853 u106 106),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2993 u106 106),(R Z7326 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4448 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1588 29),Z5400,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2457 u16 16),(R (R Z6763 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),Z7427,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z930,Z4728,Z930,Z930⟩,⟨Z1882,Z5505,Z1882,Z1882⟩,⟨Z2650,Z6942,Z2650,Z2650⟩,⟨Z3570,(R (R Z7631 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,⟨Z1142,Z5199,Z1142,Z1142⟩,⟨Z2079,Z5794,Z2079,Z2079⟩,⟨Z2841,Z7240,Z2841,Z2841⟩⟩,⟨⟨Z359,Z4262,Z359,Z359⟩,⟨(R u92 Z1334 92),Z5308,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5869,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3033 107),(R Z7346 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4494,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z5431,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u113 Z2509 113),Z6793,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7464,Z3328,Z3328⟩⟩,⟨⟨Z992,Z4794,Z992,Z992⟩,⟨(R u109 Z1925 109),Z5623,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z7004 u30 30),Z2677,Z2677⟩,⟨Z3639,(R (R Z7672 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1028,Z4836,Z1028,Z1028⟩,⟨Z1991,Z5647,Z1991,Z1991⟩,⟨Z2754,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1164 23),Z5235,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2100,Z5820,Z2100,Z2100⟩,⟨Z2885,(R (R Z7289 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z390,Z4340,Z390,Z390⟩,⟨(R u92 Z1394 92),Z5350,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3113 45),(R Z7381 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨(R Z1782 u106 106),(R Z5475 u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2549 113),Z6858,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3439,(R (R Z7556 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4876,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2046,Z5684,Z2046,Z2046⟩,⟨Z2780,(R Z7177 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,⟨(R u96 Z1238 96),Z5255,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u43 Z2218 43),(R Z5838 u106 106),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2959,(R (R Z7311 u16 16) u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),Z4365,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5388,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2363 109),Z6725,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3191,(R (R Z7410 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4690 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,Z5493,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z6920 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,(R Z7599 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,Z4895,Z1125,Z1125⟩,⟨Z2062,Z5700,Z2062,Z2062⟩,⟨Z2818,Z7216,Z2818,Z2818⟩⟩,⟨⟨Z335,Z4222,Z335,Z335⟩,⟨(R Z1301 u93 93),Z5295,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2239 107),(R Z5857 u106 106),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2997 u106 106),(R Z7330 u16 16),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4460,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u23 Z1592 23),(R Z5405 u106 106),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2479,(R Z6768 u16 16),Z2479,Z2479⟩,⟨Z3237,(R (R Z7433 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z934,Z4772,Z934,Z934⟩,⟨Z1886,Z5589,Z1886,Z1886⟩,⟨Z2661,(R Z6962 u30 30),Z2661,Z2661⟩,⟨Z3578,(R (R Z7642 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3854,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨Z2847,(R Z7259 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z366,Z4278,Z366,Z366⟩,⟨(R u92 Z1345 92),Z5312,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2276 107),Z6009,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4500,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R u96 Z1675 96) u128 128),Z5438,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u113 Z2513 113),Z6798,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3353,(R (R Z7485 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z999,Z4801,Z999,Z999⟩,⟨Z1947,Z5629,Z1947,Z1947⟩,⟨(R u49 Z2682 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3649,(R (R Z7687 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u92 Z1032 92),Z4844,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1995,Z5651,Z1995,Z1995⟩,⟨Z2764,(R Z7109 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1168 23),(R Z5241 u106 106),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5825 u106 106),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u128 128),(R Z7295 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z394,(R Z4346 u106 106),Z394,Z394⟩,⟨(R u92 Z1443 92),Z5356,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2330 45),Z6462,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z774,Z4648,Z774,Z774⟩,⟨Z1807,Z5480,Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R Z7569 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,Z4881,Z1099,Z1099⟩,⟨Z2050,Z5688,Z2050,Z2050⟩,⟨Z2784,(R Z7183 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z296,Z4042,Z296,Z296⟩,⟨Z1243,Z5280,Z1243,Z1243⟩,⟨(R u43 Z2225 43),(R Z5842 u106 106),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2968,(R Z7317 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4422,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1563,Z5392,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6735,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3204,Z7415,Z3204,Z3204⟩⟩,⟨⟨Z894,Z4700,Z894,Z894⟩,⟨Z1863,(R Z5497 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z6928 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3531,(R Z7603 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z4899,Z1129,Z1129⟩,⟨Z2066,Z5704,Z2066,Z2066⟩,⟨Z2830,Z7225,Z2830,Z2830⟩⟩,⟨⟨(R Z349 u87 87),(R Z4232 u106 106),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1306 u93 93),(R Z5300 u106 106),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2243 43),(R Z5861 u106 106),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R Z7335 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4466,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1617,Z5409,Z1617,Z1617⟩,⟨(R Z2485 u128 128),(R Z6777 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3260 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z960,Z4780,Z960,Z960⟩,⟨Z1890,Z5594,Z1890,Z1890⟩,⟨Z2666,(R Z6973 u30 30),Z2666,Z2666⟩,⟨Z3595,(R Z7656 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3861,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1151 23),Z5207,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2087,(R Z5805 u106 106),Z2087,Z2087⟩,⟨Z2859,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z377 u16 16),Z4294,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1350,Z5319,Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z6040 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3073 u64 64),(R (R Z7365 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4512,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5442,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6809 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3378,Z7496,Z3378,Z3378⟩⟩,⟨⟨Z1008,Z4808,Z1008,Z1008⟩,⟨Z1956,Z5633,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3658,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R Z7772 u30 30),(R u65 Z20 65)⟩,⟨(R u92 Z1020 92),Z4826,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1967,(R Z5640 u106 106),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z7053 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1156 23),Z5215,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2092,Z5812,Z2092,Z2092⟩,⟨Z2870,(R (R Z7271 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z382,Z4308,Z382,Z382⟩,⟨Z1374,Z5325,Z1374,Z1374⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6250 u16 16),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u92 Z3087 92),(R Z7373 u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4608,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1755,Z5449,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,(R Z7513 u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R (R Z7845 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4868,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z2020,Z5676,Z2020,Z2020⟩,⟨Z2773,Z7149,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z261 14),Z3988,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u23 Z1207 23),Z5246,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2177,Z5830,Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R Z7302 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z402,Z4351,Z402,Z402⟩,⟨(R u96 (R u92 Z1452 92) 96),Z5362,(R u96 (R u92 Z1452 92) 96),(R u96 (R u92 Z1452 92) 96)⟩,⟨(R u45 Z2335 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u96 Z813 96),Z4672,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1837,Z5485,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,(R Z7579 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1108,Z4888,Z1108,Z1108⟩,⟨Z2055,(R Z5693 u106 106),Z2055,Z2055⟩,⟨Z2792,Z7189,Z2792,Z2792⟩⟩,⟨⟨(R u23 Z308 23),Z4196,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1254,(R Z5286 u106 106),Z1254,Z1254⟩,⟨(R u107 Z2230 107),Z5850,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2983,(R (R Z7323 u16 16) u30 30),Z2983,Z2983⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4445 u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1585 29),(R Z5397 u106 106),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6746,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3209,Z7423,Z3209,Z3209⟩⟩,⟨⟨Z926,Z4716,Z926,Z926⟩,⟨Z1877,Z5502,Z1877,Z1877⟩,⟨Z2646,Z6935,Z2646,Z2646⟩,⟨Z3553,(R (R Z7622 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3826,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1134,Z5193,Z1134,Z1134⟩,⟨Z2076,(R Z5790 u106 106),Z2076,Z2076⟩,⟨(R Z2838 u87 87),Z7232,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z354,Z4246,Z354,Z354⟩,⟨Z1327,Z5305,Z1327,Z1327⟩,⟨(R u43 Z2248 43),Z5866,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4490 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 (R u92 Z1656 92) 96),Z5414,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u113 Z2506 113),(R Z6784 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3322,(R Z7457 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z988 u87 87),Z4790,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1913,Z5620,Z1913,Z1913⟩,⟨Z2674,Z6988,Z2674,Z2674⟩,⟨Z3633,Z7664,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1025,Z4833,Z1025,Z1025⟩,⟨Z1988,Z5644,Z1988,Z1988⟩,⟨Z2748,(R Z7057 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1160 23),Z5219,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2097,Z5816,Z2097,Z2097⟩,⟨Z2878,(R (R Z7282 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z386,Z4322,Z386,Z386⟩,⟨(R u92 Z1388 92),Z5347,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2317 109),(R Z6288 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),(R Z7377 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4624,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1779 u106 106),Z5453,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2529 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4873,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2038,(R Z5681 u106 106),Z2038,Z2038⟩,⟨Z2777,(R Z7174 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z270,Z4016,Z270,Z270⟩,⟨Z1217,(R Z5252 u106 106),Z1217,Z1217⟩,⟨(R u43 Z2214 43),Z5835,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u1 Z414 1),Z4360,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1477 29),Z5385,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6705 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7402 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4684 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,Z5490,Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,(R (R Z7587 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1122,(R Z4892 u106 106),Z1122,Z1122⟩,⟨Z2059,(R Z5697 u106 106),Z2059,Z2059⟩,⟨(R u23 Z2807 23),Z7204,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z328,Z4206,Z328,Z328⟩,⟨Z1278,Z5291,Z1278,Z1278⟩,⟨(R u107 Z2235 107),(R Z5854 u106 106),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2994,(R Z7327 u16 16),Z2994,Z2994⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4450,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u23 Z1589 23),Z5401,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6764 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z7429,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z931,Z4732,Z931,Z931⟩,⟨Z1883,Z5506,Z1883,Z1883⟩,⟨Z2651,(R (R Z6945 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3572,(R (R Z7632 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3842,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1143,Z5200,Z1143,Z1143⟩,⟨Z2080,(R Z5796 u106 106),Z2080,Z2080⟩,⟨Z2843,Z7246,Z2843,Z2843⟩⟩,⟨⟨Z360,Z4264,Z360,Z360⟩,⟨(R u92 Z1335 92),Z5309,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5870,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3035 107),(R Z7347 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4496,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u96 (R u92 Z1663 92) 96),Z5434,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u113 Z2510 113),Z6794,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,(R (R Z7467 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z993,Z4795,Z993,Z993⟩,⟨(R u109 Z1931 109),(R Z5626 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,(R Z7005 u30 30),Z2678,Z2678⟩,⟨Z3641,(R (R Z7681 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R Z7792 u30 30),(R u65 Z29 65)⟩,⟨(R u92 Z1029 92),Z4837,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1992,Z5648,Z1992,Z1992⟩,⟨Z2757,Z7069,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1165 23),Z5238,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2101,Z5821,Z2101,Z2101⟩,⟨(R Z2887 u128 128),(R (R Z7291 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z391,Z4341,Z391,Z391⟩,⟨(R u92 Z1395 92),Z5351,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2327 109),Z6318,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z764,Z4636,Z764,Z764⟩,⟨Z1784,Z5477,Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6860,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z7558,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z4878,Z1095,Z1095⟩,⟨Z2047,Z5685,Z2047,Z2047⟩,⟨Z2781,(R (R Z7179 u16 16) u30 30),Z2781,Z2781⟩⟩,⟨⟨Z289,Z4036,Z289,Z289⟩,⟨Z1240,Z5256,Z1240,Z1240⟩,⟨(R u43 Z2222 43),(R Z5839 u106 106),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2960,(R Z7312 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4366,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u96 Z1556 96),Z5389,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6731,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3193,Z7411,Z3193,Z3193⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4692 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z5494 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,(R Z7600 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,Z4896,Z1126,Z1126⟩,⟨Z2063,Z5701,Z2063,Z2063⟩,⟨Z2819,(R Z7218 u30 30),Z2819,Z2819⟩⟩,⟨⟨Z341,Z4224,Z341,Z341⟩,⟨(R Z1302 u93 93),Z5296,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2240 107),(R Z5858 u106 106),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2998 u106 106),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4461,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u96 Z1604 96),(R Z5406 u106 106),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2482 u128 128),(R Z6773 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3248,(R Z7435 u30 30),Z3248,Z3248⟩⟩,⟨⟨Z936,Z4776,Z936,Z936⟩,⟨Z1887,Z5590,Z1887,Z1887⟩,⟨Z2662,Z6963,Z2662,Z2662⟩,⟨Z3579,(R Z7652 u30 30),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3858,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1147,Z5204,Z1147,Z1147⟩,⟨Z2084,(R Z5802 u106 106),Z2084,Z2084⟩,⟨Z2852,(R Z7261 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z369,Z4280,Z369,Z369⟩,⟨(R u92 Z1346 92),Z5314,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6033,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u107 Z3044 107),(R (R Z7362 u16 16) u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4504,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1678,Z5439,Z1678,Z1678⟩,⟨(R u113 Z2515 113),Z6801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R (R Z7487 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1001,Z4804,Z1001,Z1001⟩,⟨Z1950,Z5630,Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3653,(R Z7697 u30 30),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3710,(R (R Z7811 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u92 Z1033 92),Z4845,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1996,Z5652,Z1996,Z1996⟩,⟨Z2768,(R (R Z7117 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1201,Z5242,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5826 u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u128 128),(R Z7296 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z395,(R Z4347 u106 106),Z395,Z395⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z5357 u106 106),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u45 Z2331 45),Z6469,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3137 109),(R Z7389 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z775,(R Z4652 u106 106),Z775,Z775⟩,⟨(R u107 Z1815 107),Z5481,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,Z7570,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z4882,Z1101,Z1101⟩,⟨Z2051,Z5689,Z2051,Z2051⟩,⟨Z2785,(R Z7184 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z297 u78 78),Z4044,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u96 Z1244 96),Z5281,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u107 Z2226 107),Z5844,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2970,(R Z7318 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u12 Z474 12),Z4423,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5393,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6737,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3205 u128 128),Z7418,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z905,Z4702,Z905,Z905⟩,⟨Z1866,(R Z5498 u106 106),Z1866,Z1866⟩,⟨Z2628,(R Z6929 u16 16),Z2628,Z2628⟩,⟨Z3546,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨Z1130,Z4900,Z1130,Z1130⟩,⟨Z2067,Z5705,Z2067,Z2067⟩,⟨Z2834,(R (R Z7226 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z350 u87 87),Z4234,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1307,(R Z5301 u106 106),Z1307,Z1307⟩,⟨(R u43 Z2244 43),(R Z5862 u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3007 43),(R Z7338 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4468,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5410,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2486 u128 128),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3261 u128 128),(R Z7453 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z983 u87 87),Z4781,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1892 45),Z5595,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,Z6974,Z2668,Z2668⟩,⟨Z3596,(R Z7657 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3862,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1152 23),Z5209,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2088,(R Z5806 u106 106),Z2088,Z2088⟩,⟨(R Z2864 u64 64),Z7266,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4296,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1351,(R Z5321 u106 106),Z1351,Z1351⟩,⟨(R u45 Z2300 45),(R Z6234 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7366 u16 16) u30 30),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4592,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5445,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),Z6810,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3392,Z7501,Z3392,Z3392⟩⟩,⟨⟨Z1016,Z4809,Z1016,Z1016⟩,⟨Z1959,Z5635,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3665,Z7707,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7774 u30 30),(R u65 Z21 65)⟩,⟨Z1021,Z4829,Z1021,Z1021⟩,⟨Z1979,(R Z5641 u106 106),Z1979,Z1979⟩,⟨Z2734,(R Z7054 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1157 23),(R Z5216 u106 106),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2093,Z5813,Z2093,Z2093⟩,⟨Z2872,Z7272,Z2872,Z2872⟩⟩,⟨⟨Z383,Z4312,Z383,Z383⟩,⟨(R Z1383 u28 28),Z5326,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2313 109),(R Z6252 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u92 Z3093 92),(R Z7374 u16 16),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z724,Z4612,Z724,Z724⟩,⟨Z1756,Z5450,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6826,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3403,Z7514,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R (R Z7847 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4869,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z2021,Z5677,Z2021,Z2021⟩,⟨Z2774,(R (R Z7151 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u14 Z262 14),Z3989,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1208 23),Z5249,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2178,Z5831,Z2178,Z2178⟩,⟨Z2942,(R Z7303 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z403,Z4352,Z403,Z403⟩,⟨(R u92 Z1454 92),Z5382,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6625 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3158,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u96 Z823 96),(R Z4674 u106 106),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1838,Z5486,Z1838,Z1838⟩,⟨Z2575,(R Z6901 u16 16),Z2575,Z2575⟩,⟨Z3464,Z7580,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R Z4889 u106 106),Z1111,Z1111⟩,⟨Z2056,(R Z5694 u106 106),Z2056,Z2056⟩,⟨Z2795,(R Z7193 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z309,Z4201,Z309,Z309⟩,⟨(R u29 Z1255 29),Z5287,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2232 107),Z5851,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2985,(R Z7324 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4446 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5398,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨Z2435,Z6759,Z2435,Z2435⟩,⟨(R Z3210 u128 128),(R Z7425 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z927,Z4720,Z927,Z927⟩,⟨Z1879,Z5503,Z1879,Z1879⟩,⟨Z2647,(R Z6937 u30 30),Z2647,Z2647⟩,⟨Z3560,Z7628,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3829,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1138,Z5195,Z1138,Z1138⟩,⟨Z2077,Z5792,Z2077,Z2077⟩,⟨(R Z2839 u87 87),(R (R Z7237 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z356,Z4248,Z356,Z356⟩,⟨(R (R Z1330 u28 28) u30 30),Z5306,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5867,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u107 Z3028 107),(R (R Z7344 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4491 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u96 (R u92 Z1657 92) 96),Z5415,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z7459 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z989,Z4792,Z989,Z989⟩,⟨(R u109 Z1918 109),Z5621,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z7001 u30 30),Z2675,Z2675⟩,⟨Z3635,(R (R Z7666 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u92 Z1026 92),Z4834,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1989,Z5645,Z1989,Z1989⟩,⟨Z2749,(R Z7065 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1162 23),Z5220,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2098,(R Z5817 u106 106),Z2098,Z2098⟩,⟨Z2879,Z7284,Z2879,Z2879⟩⟩,⟨⟨Z388,Z4333,Z388,Z388⟩,⟨(R u92 Z1389 92),Z5348,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2323 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z7379 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),(R Z4626 u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,Z5473,Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6851 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,Z7544,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1091 u87 87),Z4874,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2043,Z5682,Z2043,Z2043⟩,⟨Z2778,(R Z7175 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z276,Z4020,Z276,Z276⟩,⟨Z1220,Z5253,Z1220,Z1220⟩,⟨(R u43 Z2216 43),Z5836,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2957,(R Z7307 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R Z429 u13 13),Z4362,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5386,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2357 109),Z6713,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7403,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4686 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,Z5491,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6917 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R Z7597 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1123,(R Z4893 u106 106),Z1123,Z1123⟩,⟨Z2060,Z5698,Z2060,Z2060⟩,⟨Z2815,(R Z7206 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z330,Z4208,Z330,Z330⟩,⟨Z1284,(R Z5292 u106 106),Z1284,Z1284⟩,⟨(R u107 Z2237 107),(R Z5855 u106 106),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2995 u106 106),(R Z7328 u16 16),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4452,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u23 Z1590 23),Z5402,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6766 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z7430,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z932,Z4769,Z932,Z932⟩,⟨Z1884,Z5507,Z1884,Z1884⟩,⟨Z2659,Z6959,Z2659,Z2659⟩,⟨Z3574,Z7635,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3843,Z164,Z164⟩,⟨Z1144,Z5201,Z1144,Z1144⟩,⟨Z2081,Z5798,Z2081,Z2081⟩,⟨Z2844,(R (R Z7247 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z363,Z4266,Z363,Z363⟩,⟨(R u92 Z1337 92),Z5310,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2273 107),Z5871,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3037 107),(R Z7349 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4497,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u96 Z1665 96),Z5435,(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2511 113),Z6795,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,(R (R Z7482 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z995,Z4796,Z995,Z995⟩,⟨Z1939,Z5627,Z1939,Z1939⟩,⟨Z2679,(R Z7007 u30 30),Z2679,Z2679⟩,⟨Z3642,Z7683,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u92 Z1030 92),Z4841,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1993,Z5649,Z1993,Z1993⟩,⟨Z2762,Z7070,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1166 23),Z5239,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5823 u106 106),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z392,Z4344,Z392,Z392⟩,⟨Z1412,Z5354,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7383 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z772,Z4640,Z772,Z772⟩,⟨(R u43 Z1789 43),Z5478,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R (R Z7560 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,Z4879,Z1096,Z1096⟩,⟨Z2048,Z5686,Z2048,Z2048⟩,⟨Z2782,(R Z7180 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R Z294 u78 78),Z4038,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u96 Z1241 96),Z5257,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u43 Z2223 43),(R Z5840 u106 106),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2962,(R Z7315 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4368,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u96 Z1558 96),Z5390,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3201,Z7412,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4696,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z5495 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z6924 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,(R Z7601 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z4897,Z1127,Z1127⟩,⟨Z2064,Z5702,Z2064,Z2064⟩,⟨Z2821,Z7219,Z2821,Z2821⟩⟩,⟨⟨(R Z347 u87 87),Z4228,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1304,(R Z5298 u106 106),Z1304,Z1304⟩,⟨(R u107 Z2241 107),(R Z5859 u106 106),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R Z7332 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4462,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u96 Z1605 96),(R Z5407 u106 106),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2483,(R Z6774 u16 16),Z2483,Z2483⟩,⟨Z3252,Z7436,Z3252,Z3252⟩⟩,⟨⟨(R u23 Z941 23),Z4777,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1888,(R Z5592 u106 106),Z1888,Z1888⟩,⟨Z2663,Z6967,Z2663,Z2663⟩,⟨Z3589,(R Z7653 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z190,Z3859,Z190,Z190⟩,⟨(R u23 Z1149 23),Z5205,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2085,(R Z5803 u106 106),Z2085,Z2085⟩,⟨Z2853,(R Z7262 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z372,Z4288,Z372,Z372⟩,⟨(R u92 Z1347 92),Z5315,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2297 45),(R Z6037 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3045 107),(R (R Z7363 u16 16) u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4506,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5440,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨Z1002,Z4805,Z1002,Z1002⟩,⟨Z1953,Z5631,Z1953,Z1953⟩,⟨(R u113 Z2708 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3654,(R Z7701 u30 30),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3712,(R (R Z7814 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u92 Z1035 92),Z4846,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2006,Z5673,Z2006,Z2006⟩,⟨Z2769,(R Z7139 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z249 14),Z3886,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1202 23),Z5243,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5827 u106 106),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z397,(R Z4348 u106 106),Z397,Z397⟩,⟨(R u96 (R u92 Z1446 92) 96),Z5358,(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨(R u45 Z2332 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨(R u107 Z1827 107),(R Z5482 u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,Z7574,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z4885,Z1102,Z1102⟩,⟨Z2052,Z5690,Z2052,Z2052⟩,⟨Z2786,(R Z7185 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R Z298 u78 78),Z4048,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 Z1245 96),Z5282,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u107 Z2227 107),Z5845,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2971,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u12 Z475 12),Z4424,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1572,Z5394,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6740,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3206 u128 128),Z7419,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z906,Z4704,Z906,Z906⟩,⟨Z1869,Z5499,Z1869,Z1869⟩,⟨Z2633,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2633,Z2633⟩,⟨Z3547,Z7608,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3813,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1131,Z4901,Z1131,Z1131⟩,⟨Z2068,Z5706,Z2068,Z2068⟩,⟨(R Z2835 u87 87),Z7227,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),Z4236,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1315,(R Z5302 u106 106),Z1315,Z1315⟩,⟨(R u43 Z2245 43),Z5863,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R Z7339 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4484,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z5411,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u49 Z2502 49),Z6779,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3262 u128 128),(R Z7454 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z984 u87 87),Z4782,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1898 45),Z5596,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2669,Z6978,Z2669,Z2669⟩,⟨Z3613,(R Z7658 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u23 Z1153 23),Z5210,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2089,Z5808,Z2089,Z2089⟩,⟨(R Z2865 u64 64),Z7267,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4298,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1358,Z5322,Z1358,Z1358⟩,⟨(R u45 Z2306 45),(R Z6236 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3076 u28 28),(R (R Z7368 u16 16) u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4596,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1731,Z5446,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6815,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,(R Z7503 u30 30),Z3393,Z3393⟩⟩,⟨⟨(R u92 Z1017 92),Z4810,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1962,Z5636,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z7045,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3670,(R (R Z7711 u64 64) u128 128),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32180 ok32180)
