import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s35183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 127554758180906) (lf 57349)) (node (lf 8412490009117514285188) (lf 1008913531397734458) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 532543) (lf 7822320299542938452008) (lf 532543) (lf 532543)) (node (lf 141302345474257) (lf 1098994319367241776) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205152083657170948) (lf 3473749) (lf 6494001601647080685604) (lf 9740205152083657170948)) (node (lf 1053944578930204834) (lf 92368641032232) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13490512007) (lf 7822347328837284118582) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 17180983304) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394321764490) (lf 89620802043934) (lf 7231979452087373643814) (lf 927828394321764490)) (node (lf 4362477613) (lf 7379454317788934766616) (lf 4362477613) (lf 4362477613)) (node (lf 8191291231262545068174) (lf 1004396184519131144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407344877774) (lf 9395732492) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573028832560988168) (lf 774711505823563816) (lf 8781713125362212110384) (lf 10330573028832560988168)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 15839518828) (lf 2023635) (lf 2023635)) (node (lf 16577798329) (lf 738668408241160206) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335435) (lf 3211569) (lf 101167015591986) (lf 1335435)) (node (lf 57727112241189) (lf 927851487487967304) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 7084387488397454164012) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876163) (lf 122608297689148) (lf 1876163) (lf 1876163))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 7674638258362913259556) (lf 6198790635083801870468)) (node (lf 26941055082509) (lf 900819990696493110) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 8855337977568157040698) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 1153012773199069192) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 936845489248256140) (lf 105564056191040) (lf 882798990016872490) (lf 936845489248256140)) (node (lf 106114751733905) (lf 7600878297068635340824) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085573321) (lf 1004393985764278284) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 8781388846397831544844) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269907) (lf 837764092583575587) (lf 1071964470836232252) (lf 1269907)) (node (lf 12953526455) (lf 864777994974527518) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1062965521542905892) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 8707745986390446866446) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 12751192124) (lf 10000343173)) (node (lf 57728185999369) (lf 1080977173353726030) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691389105) (lf 8265042159511796252716) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 1071979320820219984) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3285391) (lf 1153025969217847332) (lf 13624500363)) (node (lf 97318390243469) (lf 954868683783176256) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1080969471202000960) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 8560117987306438590472) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220755) (lf 123158389719136) (lf 1153049059365027882) (lf 1220755)) (node (lf 12282388627) (lf 8855301930079440338968) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 1004393985898496014) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 8707691942095406694412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 954857684640038947) (lf 8781713133058793504830) (lf 1302559)) (node (lf 12416524441) (lf 8855392005370522796062) (lf 12416524441) (lf 12416524441)) (node (lf 1810643) (lf 950373881725190182) (lf 1810643) (lf 1810643)) (node (lf 141303419248833) (lf 91270471270436) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 127556503011396) (lf 11208302727)) (node (lf 128104447385737) (lf 1008889889079164952) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 8855274924974350483510) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 6493893499862860808200) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3506557) (lf 6789167522324991524902) (lf 774698310208405636)) (node (lf 4228259855) (lf 1080980468466057300) (lf 4228259855) (lf 4228259855)) (node (lf 100344237589254090412032012) (lf 8855446071655795523656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211047) (lf 8781695088973470040072) (lf 7584211047) (lf 7584211047))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 7231979457584931782704) (lf 10671562903)) (node (lf 134152768077988) (lf 6346436652957855711262) (lf 134152768077988) (lf 134152768077988)) (node (lf 9003002017000365523092) (lf 1062972117538930708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403390463279188) (lf 1153049057351761932) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1351843) (lf 107214598144054) (lf 1153052362060709992) (lf 1351843)) (node (lf 1126004372998013082) (lf 7822239234749645635624) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794717) (lf 1062972119015325738) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 101166210285606) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 17181261866) (lf 155659)) (node (lf 100616656707719) (lf 107215269232704) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228341815) (lf 8265069178910537269288) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214564942032) (lf 1062965522482430002) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 92919001325703) (lf 3424599) (lf 1153012775078117412) (lf 92919001325703)) (node (lf 1417261) (lf 1080956279210246184) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 8855392018564662329398) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 6789140484234552836104) (lf 16175145191) (lf 16175145191))) (node (node (lf 97316511015053) (lf 92369916657704) (lf 8707908129171172032550) (lf 97316511015053)) (node (lf 7583834161) (lf 6862963498122637312024) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 122604673794056) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 129751768203276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094446217) (lf 819747495654899752) (lf 1044936275599523896) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 819741998700740638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 2097235) (lf 1826967) (lf 1826967)) (node (lf 16443580633) (lf 747675607495917582) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1089541) (lf 3309875) (lf 129754318340146) (lf 1089541)) (node (lf 31338833174537) (lf 954873085252239432) (lf 31338833174537) (lf 31338833174537)) (node (lf 105565935550622) (lf 7822257251347178405932) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892547) (lf 129757338239036) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399558) (lf 3195235) (lf 1153018272636338212) (lf 7379454317793767399558)) (node (lf 59926672416781) (lf 1008906381753581622) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 8855364999165921312826) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 7674611221371986198536) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 109964250185800) (lf 1071950177185005610) (lf 10134659219)) (node (lf 864788446778294416) (lf 7084387477402337886232) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 122604942229516) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107185) (lf 8707610877302113878028) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579275) (lf 864785697394393132) (lf 140751447654460) (lf 10671579275)) (node (lf 106115288719529) (lf 8855301933377975222302) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272265) (lf 1004396186532397094) (lf 15101272265) (lf 15101272265)) (node (lf 208914994790492) (lf 8781713106670514438158) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 15838576700) (lf 11074117765)) (node (lf 128104447402149) (lf 1080987066810892384) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624272048) (lf 1008900880974053420) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564549) (lf 1099005866588143720) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206988890263601156) (lf 3506545) (lf 8781532974780047196196) (lf 1206988890263601156)) (node (lf 792728653582860428) (lf 927851484065415240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772278987) (lf 8265096213702441074752) (lf 15772278987) (lf 15772278987)) (node (lf 7315497005) (lf 1044909887320457224) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295441557) (lf 878288798956634136) (lf 1153019372953288752) (lf 14295441557)) (node (lf 102816619585683) (lf 8265042148516679974936) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 1004400582968360974) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 936825693676208140) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1288063580368977934) (lf 1008900880973791267) (lf 1153035866970128452) (lf 1288063580368977934)) (node (lf 34638710399003) (lf 7084324435803647606824) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056415) (lf 1062972118746890278) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 101166076067876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 129756331606096) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 819742003264143390) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 90169080578056) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789794823) (lf 3408255) (lf 792724797909237798) (lf 43432789794823)) (node (lf 2886000655) (lf 6715326495137909162008) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114897932) (lf 1008922871206674508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960527) (lf 1153055654153191432) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159251) (lf 774708756708950046) (lf 7674728336952530599984) (lf 12282159251)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 974931) (lf 14966669354) (lf 974931) (lf 974931)) (node (lf 16443547861) (lf 90169483231246) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 1153055660998295662) (lf 1351717)) (node (lf 4094124077) (lf 7379535391378320605224) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 950357389721616432) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 127554489745446) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 104465416306736) (lf 1204357)) (node (lf 1035927981128999074) (lf 954870336271843392) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228309023) (lf 6863008545114027376684) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 1004407182856798264) (lf 827459) (lf 827459))) (node (node (lf 92918464454789) (lf 3391835) (lf 7010528450110397169700) (lf 92918464454789)) (node (lf 59926672416811) (lf 900814493138354220) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 7600923351756606799930) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 8707601867903835865096) (lf 15638257833) (lf 15638257833))) (node (node (lf 114910844559503) (lf 107213927612460) (lf 7010555475006696325162) (lf 114910844559503)) (node (lf 62126769446953) (lf 7600833261072361553944) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 1071979315988381704) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 6272631652368769122316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822186296669536392) (lf 107213658619944) (lf 7231979461982978293816) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 7084387480700872769566) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002143725928598) (lf 1004396186398179364) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248755897) (lf 828740400788733966) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 104465953177656) (lf 4630585349)) (node (lf 26940786647049) (lf 1080973874818842696) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 864785691555921964) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925283) (lf 17181696060) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3211625) (lf 855774093315112996) (lf 2885787659)) (node (lf 59927477723149) (lf 102264245682234) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311039013001) (lf 900825483691229248) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846282987) (lf 6789194527430081380360) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 113262785069134) (lf 1153025969620500522) (lf 7748434236364146507923)) (node (lf 1080969475564830864) (lf 7822257240352062128152) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132505178546321) (lf 1004417075508805644) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 7010528436916257636364) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403094669) (lf 900827139401121836) (lf 1071986461069115452) (lf 10403094669)) (node (lf 12953526441) (lf 8265042151815214858270) (lf 12953526441) (lf 12953526441)) (node (lf 14564270233) (lf 1004400584578973734) (lf 14564270233) (lf 14564270233)) (node (lf 25636552814) (lf 96766955749396) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 107764890763326) (lf 13221798021)) (node (lf 101716168335497) (lf 774702708455473176) (lf 101716168335497) (lf 101716168335497)) (node (lf 140750441873584) (lf 8855364991469339918380) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443580645) (lf 1099008066416705644) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006484530044932) (lf 3252619) (lf 1153035864822644772) (lf 1207006484530044932)) (node (lf 1062946280693858444) (lf 113259361976396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710789) (lf 954873077803089992) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 7231979435594699227144) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1745045) (lf 819744752580083736) (lf 1153022671488221232) (lf 1745045)) (node (lf 12013838485) (lf 1008889885857775640) (lf 12013838485) (lf 12013838485)) (node (lf 64327135043605) (lf 1004417075643023374) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 140746884087820) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 999903581552459926) (lf 1080958476085461027) (lf 1153055658179723332) (lf 999903581552459926)) (node (lf 11584834534455803985946) (lf 7822194198753371848744) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1728667) (lf 140752454991910) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 114360215797796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3359055) (lf 130857453863016) (lf 1122313)) (node (lf 1400875) (lf 954849992085504030) (lf 1400875) (lf 1400875)) (node (lf 954873085387358340) (lf 7600959378354602573878) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 97865662087176) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 3539327) (lf 828753594928267302) (lf 87420906365063)) (node (lf 7449436175) (lf 711652309108768792) (lf 7449436175) (lf 7449436175)) (node (lf 12322785372643846045710) (lf 8855446074954330406990) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 909391) (lf 639588116927201292) (lf 909391) (lf 909391))) (node (node (lf 6715326495144419672198) (lf 837759151492251678) (lf 8560226095687728234544) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 6715389548831227346974) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974871) (lf 14161477688) (lf 974871) (lf 974871)) (node (lf 974903) (lf 9529950222) (lf 974903) (lf 974903))) (node (node (lf 10773348921001831055364) (lf 1080963973643788342) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356244535) (lf 8855274917277769089064) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827023) (lf 122607358148656) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 17181229094) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 129754184122416) (lf 1204359)) (node (lf 1384489) (lf 1080969471201927232) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 7600878308063751618604) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 1071979319209607224) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001391241) (lf 3375457) (lf 1153014974101405732) (lf 92919001391241)) (node (lf 33538124898317) (lf 1008900884195442732) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877768) (lf 900822185156345914) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145161) (lf 6789149491433807593480) (lf 16175145161) (lf 16175145161))) (node (node (lf 114910844559497) (lf 107214598701110) (lf 1153018273038991402) (lf 114910844559497)) (node (lf 132503030833321) (lf 6863008534118911098904) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843418185) (lf 1004384090159480844) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 7010501415318493364236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080595987) (lf 1080971124227833896) (lf 1071961172301299772) (lf 2080595987)) (node (lf 11511056563710617518104) (lf 7822257243650597011486) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385241) (lf 116009483075620) (lf 5973385241) (lf 5973385241)) (node (lf 1153056760913395896) (lf 1071934784022216718) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 129754720993336) (lf 2483200005)) (node (lf 57727112224777) (lf 123158389325900) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 8855301941074556616748) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 140751649882174) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3195245) (lf 1062939679261163556) (lf 13624254603)) (node (lf 130304007577771) (lf 1080966174814896186) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 8855337980866691924032) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 8560081958509419560968) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243006692703223812) (lf 116561319952468) (lf 1153029268155433002) (lf 1243006692703223812)) (node (lf 11289920813158002606098) (lf 864774696439644184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080978823360086160) (lf 1099000914021089292) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 8707655913298387664908) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14765211796) (lf 927836086473162787) (lf 8560172060188781084734) (lf 14765211796)) (node (lf 1515689) (lf 1008893184392658974) (lf 1515689) (lf 1515689)) (node (lf 680011) (lf 122606687060006) (lf 680011) (lf 680011)) (node (lf 210014640652350) (lf 127553281785876) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 130854635290686) (lf 2617368583)) (node (lf 97318121808009) (lf 900803498022076440) (lf 97318121808009) (lf 97318121808009)) (node (lf 614467) (lf 7084387493895012302902) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 6051162634893771505672) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940485) (lf 3375485) (lf 8781713118765142343716) (lf 9731940485)) (node (lf 7449485355) (lf 954876380364570702) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162573) (lf 8265069196502723313736) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 1153029265873731592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1677910023) (lf 900809545872900120) (lf 1044931877553012784) (lf 1677910023)) (node (lf 16443187365) (lf 8855364980474223640600) (lf 16443187365) (lf 16443187365)) (node (lf 134704470204565) (lf 1071979316391034894) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1153029266142167052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 878304194132918326) (lf 8781713142954398154832) (lf 303139)) (node (lf 138001528610987) (lf 7084369471799921393704) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 1004407181917274154) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 17181212708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3244369) (lf 134156257230956) (lf 40134926082057)) (node (lf 129205167038635) (lf 819747500822282280) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630279) (lf 927841584031563830) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 114358336749576) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955783) (lf 89620399390744) (lf 936839987327369254) (lf 113810124955783)) (node (lf 11142328850567661961254) (lf 6346436649659320827928) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858267791) (lf 14966390792) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957436268774) (lf 91268860657676) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330428896601853558792) (lf 107212987531294) (lf 1153035865627951152) (lf 10330428896601853558792)) (node (lf 93696104730988573316399126) (lf 774706002426953758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777863) (lf 14966833214) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 129751902421006) (lf 16577880247) (lf 16577880247))) (node (node (lf 11342749829) (lf 927848738104918074) (lf 11342749829) (lf 11342749829)) (node (lf 4362592311) (lf 7822284270745919422504) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 1044957720908464176) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424537) (lf 11408998442) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 129753781469226) (lf 90117)) (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 9445746397716005191888) (lf 1099000916437008432) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 84122371432583) (lf 3490133) (lf 747687702123823140) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 927833891879370792) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503843527) (lf 8265069186607118663734) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 6125057697579801018376) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394321764486) (lf 86871082819614) (lf 8781505954281794551846) (lf 927828394321764486)) (node (lf 7583703085) (lf 756688305382555672) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 1004399483054063624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 104463000387596) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560971784) (lf 878296496611885096) (lf 1153051258790969392) (lf 10330573028832560971784)) (node (lf 105015642841255) (lf 6863008537417445982238) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 15973638254) (lf 1728663) (lf 1728663)) (node (lf 17248985321) (lf 8560027918612425900046) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597579) (lf 3244337) (lf 11945869362) (lf 1597579)) (node (lf 31339370061863) (lf 954873077803057187) (lf 31339370061863) (lf 31339370061863)) (node (lf 105565935583414) (lf 7379535393577343860780) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876131) (lf 127557509644348) (lf 1876131) (lf 1876131))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 8560081973902582349860) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 100065222426678) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 954865381221695546) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 6494019600652427411464) (lf 1925227) (lf 1925227))) (node (node (lf 936845489248256136) (lf 105562780491840) (lf 936842186350624810) (lf 936845489248256136)) (node (lf 132504104607913) (lf 7822239225953552613400) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178595529) (lf 1004396184787566604) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 1153011673955860492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 837764099630121004) (lf 140750642249788) (lf 1269899)) (node (lf 12416639145) (lf 7600923336363444011038) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 1062972118612672548) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 1153029266276384782) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 13153894460) (lf 11074084997)) (node (lf 97318121824421) (lf 1008922877850550356) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744825) (lf 8855337969871575646252) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 1062977069569114216) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7674728330355460833316) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1008911879311720512) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 7822347334334842257472) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 1153022668803866632) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408787) (lf 131952335257712) (lf 8781713122063677227050) (lf 14295408787)) (node (lf 16308953267) (lf 900803493458673688) (lf 16308953267) (lf 16308953267)) (node (lf 680003) (lf 1004396184921784334) (lf 680003) (lf 680003)) (node (lf 141303419314385) (lf 1153022669072302092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1288046537603203086) (lf 954857689941966892) (lf 1153051259730493502) (lf 1288046537603203086)) (node (lf 1531963) (lf 8855446048566051340318) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 1004417077253636134) (lf 1810635) (lf 1810635)) (node (lf 141303352131776) (lf 93469494558756) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 129755526299716) (lf 13355786375)) (node (lf 128104984289417) (lf 1080947483117223960) (lf 128104984289417) (lf 128104984289417)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 639585917903945736) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3539325) (lf 1153014974235623462) (lf 1171471)) (node (lf 7449600049) (lf 1080987065535823968) (lf 7449600049) (lf 7449600049)) (node (lf 100344827885064449117683724) (lf 954876376337989708) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 1153049057083326472) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 7674701315354766327856) (lf 10268893319)) (node (lf 134152768077972) (lf 6715371534432717832222) (lf 134152768077972) (lf 134152768077972)) (node (lf 729159) (lf 14966620196) (lf 729159) (lf 729159)) (node (lf 2007283) (lf 8781713105571002810380) (lf 2007283) (lf 2007283))) (node (node (lf 1368227) (lf 927848737836482614) (lf 1153055660595642472) (lf 1368227)) (node (lf 1126002723126591642) (lf 8264961092519480180776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 1071979318270083114) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 11140562982) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 97868346441776) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 927847081589604387) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228341791) (lf 8265096200508301541416) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564909264) (lf 1071972721737187378) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110511187370119) (lf 3473751) (lf 6494019616045590200356) (lf 110511187370119)) (node (lf 26941055131685) (lf 819749699845537836) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 8855446061760190873654) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 738665109706276872) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114908697059469) (lf 92368640958504) (lf 1153049059096592422) (lf 114908697059469)) (node (lf 35737416605737) (lf 7084324427007554584600) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 1004407179635572744) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 130851279847436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 828746454143238280) (lf 837761900606865448) (lf 1062950674377441336) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 7822239229252087496734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 2097363) (lf 2023623) (lf 2023623)) (node (lf 16443449529) (lf 765690006005432334) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 872488965) (lf 3359031) (lf 130853829984306) (lf 872488965)) (node (lf 57728185999399) (lf 1008916278633300040) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015844192414) (lf 8264979109117012951084) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892515) (lf 130856044576828) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399556) (lf 3228003) (lf 828752495416639524) (lf 7379454317793767399556)) (node (lf 33538124849165) (lf 1080963975791640630) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 8265096210403906191418) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 8560054936911655288840) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 9664299075) (lf 140748897353770) (lf 10403094675)) (node (lf 1080969475564863656) (lf 7379535382582227583000) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178595473) (lf 950363984375562252) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363561) (lf 6494019602851450667020) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550660251) (lf 878307491996762156) (lf 1062977062656868412) (lf 12550660251)) (node (lf 12953526455) (lf 900806791993557022) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 950356289538883622) (lf 1843417) (lf 1843417)) (node (lf 208914994659388) (lf 1153052356020912142) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 15972810812) (lf 13221601413)) (node (lf 101716705222823) (lf 1080987068958376032) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620231119024) (lf 1080958476085723180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564517) (lf 140753059438696) (lf 7852564517) (lf 7852564517))) (node (node (lf 1207006482449645572) (lf 3424627) (lf 8560226089090658467876) (lf 1207006482449645572)) (node (lf 1062946280693907620) (lf 954873081829687368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893197963) (lf 8855392024062220468288) (lf 13893197963) (lf 13893197963)) (node (lf 110016382146554406048989228) (lf 1062924286098374664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876933) (lf 878294296514854936) (lf 828759092486406192) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 8855337958876459368472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 1004403881503293454) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014928) (lf 1044912086343712780) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551816850382935736334) (lf 1008900885470511148) (lf 8707908145663846449220) (lf 10551816850382935736334)) (node (lf 33539064487979) (lf 7379472340983537303592) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 1071979318001647654) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 11006345252) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 130855843250256) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 837756401773658142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 3441023) (lf 7010555472807673069606) (lf 5301854223)) (node (lf 7449436199) (lf 6862900447727854010392) (lf 7449436199) (lf 7449436199)) (node (lf 1695823) (lf 1080980466318344268) (lf 1695823) (lf 1695823)) (node (lf 909419) (lf 78074720927756) (lf 909419) (lf 909419))) (node (node (lf 10671546503) (lf 878296495940796446) (lf 8560172052492199690288) (lf 10671546503)) (node (lf 34638441930803) (lf 756691603917439006) (lf 34638441930803) (lf 34638441930803)) (node (lf 679959) (lf 14161412144) (lf 679959) (lf 679959)) (node (lf 2023543) (lf 93468018163726) (lf 2023543) (lf 2023543))) (node (node (lf 10773096719422698307588) (lf 1008913531129298998) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362575917) (lf 837761894768394280) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 950360688256548912) (lf 1843421) (lf 1843421)) (node (lf 3293453) (lf 129753513033766) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 107763951239216) (lf 1335429)) (node (lf 1035920284480454790) (lf 1008913531800387648) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 516151) (lf 7084369473998944649260) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1044957721445335096) (lf 942183) (lf 942183))) (node (node (lf 110510650499205) (lf 3490139) (lf 7674611236765148987428) (lf 110510650499205)) (node (lf 33538124898341) (lf 94567664287788) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 8781388844198808289288) (lf 16175145189) (lf 16175145189))) (node (node (lf 97316510998665) (lf 100065222246435) (lf 7674638261661448142890) (lf 97316510998665)) (node (lf 11216124835161333661736) (lf 7822194189957278826520) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843434569) (lf 1098994316682887176) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 6493992581253686394892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850667656) (lf 927848736896958504) (lf 1153029269094957112) (lf 972878684850667656)) (node (lf 35737953558553) (lf 7379535385880762466334) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 950356289404665892) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 882783596854083598) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 107764488110136) (lf 1409392645)) (node (lf 57727649128485) (lf 113262784528460) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356228145) (lf 7600923344060025405484) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1044957721847988286) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3260777) (lf 882795691481989156) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 927843787484020794) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035209) (lf 7600959383852160712768) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 792708305234821128) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 116557896908835) (lf 7674728333653995716650) (lf 1220629)) (node (lf 1466419) (lf 8264979098121896673304) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 1044957718492545036) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 8707628891700623392780) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14832279693) (lf 94563100622883) (lf 140753326932028) (lf 14832279693)) (node (lf 12953526425) (lf 8855337962174994251806) (lf 12953526425) (lf 12953526425)) (node (lf 1777817) (lf 950360687585460262) (lf 1777817) (lf 1777817)) (node (lf 25636552766) (lf 9932603412) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1105927) (lf 3178821) (lf 114361960628286) (lf 1105927)) (node (lf 128105521160359) (lf 819738704729260056) (lf 128105521160359) (lf 128105521160359)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 140753327874156) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940491) (lf 3449251) (lf 8707908128071660404772) (lf 9731940491)) (node (lf 3288686631) (lf 116557896908876) (lf 3288686631) (lf 3288686631)) (node (lf 42336231399437) (lf 1008916274136842312) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152620) (lf 8560145008904202862600) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295408773) (lf 878301993096364056) (lf 855780690384879664) (lf 14295408773)) (node (lf 16443138213) (lf 1080947480969445400) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632900) (lf 1044957718626762766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 8707718963693170966540) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552459918) (lf 1080958479508570156) (lf 8707908152260916215888) (lf 999903581552459918)) (node (lf 11584834533905444192282) (lf 8264916056523206393896) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056395) (lf 1004399485335765034) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666164743) (lf 3408207) (lf 134155988795496) (lf 22541666164743)) (node (lf 3959791659) (lf 1008893187614048286) (lf 3959791659) (lf 3959791659)) (node (lf 1026930679425286276) (lf 7822320307239519846454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 101164197019656) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 10939924547) (lf 8560118003799113007142) (lf 113809185431687)) (node (lf 7449600039) (lf 7822131139562495524888) (lf 7449600039) (lf 7449600039)) (node (lf 12322920481182758551566) (lf 8855446078252865290324) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192090831) (lf 8707502790911056789516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1253401) (lf 878304192522305566) (lf 8707800048277673082928) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 6862963501421172195358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557378146326) (lf 14966784056) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2023667) (lf 104463134605326) (lf 2023667) (lf 2023667))) (node (node (lf 10773348923200854310916) (lf 1080971125167358006) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592315) (lf 7379562412976084877352) (lf 4362592315) (lf 4362592315)) (node (lf 1826975) (lf 1004407182319927344) (lf 1826975) (lf 1826975)) (node (lf 3293461) (lf 96768432144426) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 130853695766576) (lf 1335431)) (node (lf 26940786663461) (lf 1080971125838446656) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 7822239236948668891180) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 1098994319904112696) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 3408225) (lf 6789194542823244169252) (lf 110511187435657)) (node (lf 59927477723179) (lf 1080958478233501740) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485861384) (lf 7600959380553625829434) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145129) (lf 747672308961034248) (lf 16175145129) (lf 16175145129))) (node (node (lf 792713258540826760) (lf 102264245608506) (lf 828755793951522858) (lf 792713258540826760)) (node (lf 106114751766673) (lf 7084369463003828371480) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 14966423564) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 7674584201973245181964) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2080595979) (lf 819749693805658147) (lf 140750239547452) (lf 2080595979)) (node (lf 1405158271937331240) (lf 8264979101420431556638) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510288969) (lf 122606552842276) (lf 6510288969) (lf 6510288969)) (node (lf 1108019664322756792) (lf 140747018305550) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 130854232637496) (lf 4630683653)) (node (lf 31339370061833) (lf 131954482479180) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047702576) (lf 900814488574951468) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 140752455188542) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3244397) (lf 1071946878650122276) (lf 10403045515)) (node (lf 95119232770189) (lf 900825488254632000) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 927847081589702720) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 8707655911099364409352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243039678052057092) (lf 123154966773795) (lf 8560226092389193351210) (lf 1243039678052057092)) (node (lf 11289920815357025861650) (lf 7600923333064909127704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1080987069898670224) (lf 140752454778892) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856689) (lf 8781442889593360089100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14765211788) (lf 927836092177694764) (lf 1153029269497610302) (lf 14765211788)) (node (lf 1515673) (lf 1080950779504328734) (lf 1515673) (lf 1515673)) (node (lf 614427) (lf 1004407181648838694) (lf 614427) (lf 614427)) (node (lf 17248952545) (lf 129752305074196) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 134153170223166) (lf 4764852231)) (node (lf 128104984289445) (lf 83572548010008) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 7379535399074901999670) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 7231754255613330292744) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3391869) (lf 1153051257985663012) (lf 95117487743109)) (node (lf 4228259879) (lf 1008919575893114958) (lf 4228259879) (lf 4228259879)) (node (lf 51132458639373) (lf 8855365006862502707272) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302001836) (lf 8707800026287440527368) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 1062946276330930224) (lf 3691192343)) (node (lf 16443187349) (lf 8265096191712208519192) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834406084) (lf 140752454795278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 8707800028486463782924) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 864791194952532022) (lf 1153051260938453072) (lf 319523)) (node (lf 855786745484361882) (lf 7379517376979811090472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 1004410480452206634) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 93469628776486) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152082650513412) (lf 3375445) (lf 17181802604) (lf 9740205152082650513412)) (node (lf 129204227498123) (lf 837761899331797032) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302198343) (lf 954863182198439990) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 127552476479496) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 711647915559436422) (lf 83572547936280) (lf 1044926379994873894) (lf 711647915559436422)) (node (lf 11142328850567661928462) (lf 6715371531134182948888) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405666967695) (lf 1004392885984198664) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913796814) (lf 93467883945996) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573011789929414664) (lf 927848736225869854) (lf 8707908134668730171440) (lf 10330573011789929414664)) (node (lf 101717107957927) (lf 7600833264370896437278) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 14966980688) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 130851414065166) (lf 16577781943) (lf 16577781943))) (node (node (lf 15369314469) (lf 1008908577555300387) (lf 15369314469) (lf 15369314469)) (node (lf 35738356211743) (lf 8265006128515753967656) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556802136) (lf 1062965522348212272) (lf 193520556802136) (lf 193520556802136)) (node (lf 3522841) (lf 104465013653546) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 130853293113386) (lf 90119)) (node (lf 3691323431) (lf 900827140743299136) (lf 3691323431) (lf 3691323431)) (node (lf 4228341815) (lf 8855337967672552390696) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714764496) (lf 140751649767472) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92918464454791) (lf 3359063) (lf 8560036937906308562980) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 954855489643642920) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165191) (lf 8855364996966898057270) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960348811304) (lf 6272631650169745866760) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 927828394254614662) (lf 107212988088350) (lf 1153025969352065062) (lf 927828394254614662)) (node (lf 4362477609) (lf 8855193843688383250456) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125265038) (lf 1004403881100640264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 114358605185036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122774184073) (lf 819747494782369827) (lf 1153052358302613552) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 7084369466302363254814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827015) (lf 15973736558) (lf 1827015) (lf 1827015)) (node (lf 17248985305) (lf 8707601871202370748430) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1597587) (lf 3162419) (lf 104465550524466) (lf 1597587)) (node (lf 26940786663433) (lf 954873083104755784) (lf 26940786663433) (lf 26940786663433)) (node (lf 864796144299327646) (lf 837764093791649836) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 127558314950716) (lf 1925351) (lf 1925351))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 8707655926492527198244) (lf 7379454313395251101828)) (node (lf 33538393350157) (lf 927841588460765238) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614601) (lf 1008908577555447866) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 765686707470549000) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248239752) (lf 107215269789760) (lf 1044928579018129450) (lf 936845489248239752)) (node (lf 132503030800529) (lf 8264961083723387158552) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858284177) (lf 950356287794053132) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363565) (lf 6494001588452941152268) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1532059) (lf 837764093187670060) (lf 1044949469739221052) (lf 1532059)) (node (lf 12416639129) (lf 7822284265248361283614) (lf 12416639129) (lf 12416639129)) (node (lf 1777877) (lf 1071979317867429924) (lf 1777877) (lf 1777877)) (node (lf 138004951548090) (lf 8707908115977032499214) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13959299132) (lf 13221568645)) (node (lf 101716168335525) (lf 1080980469741125716) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744817) (lf 927836086473424940) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 1062977070374420584) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3457393) (lf 8560172045895129923620) (lf 1155085)) (node (lf 130304007577741) (lf 1080969473349779520) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181279307) (lf 8265069192104676802624) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 882780298319200264) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268876933) (lf 131951059927107) (lf 1153051258388316202) (lf 10268876933)) (node (lf 12550824083) (lf 7600959361861928157208) (lf 12550824083) (lf 12550824083)) (node (lf 942163) (lf 1004399483456716814) (lf 942163) (lf 942163)) (node (lf 141303419314353) (lf 855760899175579660) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1288063580369010710) (lf 954857684640227372) (lf 1153052359242137662) (lf 1288063580369010710)) (node (lf 34638710399027) (lf 6715389554328785485864) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 1044957720237375526) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 17181474884) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 756691608480841758) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 46734412128261) (lf 864791189114060854) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 1152999579059339272) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794827) (lf 3359103) (lf 6567833615037838524454) (lf 43432789794827)) (node (lf 7449485327) (lf 6198817661073102192664) (lf 7449485327) (lf 7449485327)) (node (lf 100344827939109294114947084) (lf 1008919572671742028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925807) (lf 8781713103371979554824) (lf 925807) (lf 925807))) (node (node (lf 12282175639) (lf 1080953530968047640) (lf 8707718983484380266544) (lf 12282175639)) (node (lf 134152365310100) (lf 6862945487022662680606) (lf 134152365310100) (lf 134152365310100)) (node (lf 974937) (lf 14966636582) (lf 974937) (lf 974937)) (node (lf 2007269) (lf 1153051256375050252) (lf 2007269) (lf 2007269))) (node (node (lf 1400995) (lf 954863187500105782) (lf 1153052362329145452) (lf 1400995)) (node (lf 35738222026797) (lf 8855256902879259574312) (lf 35738222026797) (lf 35738222026797)) (node (lf 761941) (lf 1099000916034355242) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 104464745218086) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 101166881374256) (lf 1106053)) (node (lf 127005875298439) (lf 927847081589628992) (lf 127005875298439) (lf 127005875298439)) (node (lf 516155) (lf 8855392010868080934952) (lf 516155) (lf 516155)) (node (lf 843877) (lf 116010825252920) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3490135) (lf 6789167521225479897124) (lf 110512261111943)) (node (lf 33538393350187) (lf 837764098355052588) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874309) (lf 7379562422871689527354) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 7231862342004387381256) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97316511015049) (lf 107213659177000) (lf 6789194546121779052586) (lf 97316511015049)) (node (lf 62125695672361) (lf 7379472332187444281368) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412365) (lf 1044957718224109576) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 17181016076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972861642219094152) (lf 878304193193394216) (lf 1071957873766400056) (lf 972861642219094152)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 2097375) (lf 1630359) (lf 1630359)) (node (lf 17248887001) (lf 7231916388498450808846) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 17181327410) (lf 1409359877)) (node (lf 57727112241161) (lf 1008916280780783688) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 8855274919476792344620) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 130856849883196) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3309923) (lf 8707691955289546227748) (lf 1138699)) (node (lf 59927477723173) (lf 864793392700719162) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 8855392020763685584954) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8707628889501600137224) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 13087408204) (lf 8707718980185845383210) (lf 12013707411)) (node (lf 1080961228892078224) (lf 837753098675372056) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353737) (lf 1004407179904008204) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 6789167508031340363788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627475) (lf 900814488306286627) (lf 1071984262045827132) (lf 12550627475)) (node (lf 12416639145) (lf 7600959365160463040542) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 1004399485067329574) (lf 15101272217) (lf 15101272217)) (node (lf 208914457788476) (lf 91269397528596) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 16375513148) (lf 11074183301)) (node (lf 97318121824393) (lf 711652313672171544) (lf 97318121824393) (lf 97318121824393)) (node (lf 140750441922744) (lf 7822347323339725979692) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 1071986467847127148) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270128132100) (lf 3178869) (lf 8707800041680603316260) (lf 9887797121270128132100)) (node (lf 1062946280693907596) (lf 1008916277358231624) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1053955576127045770) (lf 8855446067257749012544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057873069) (lf 1071931485487333384) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220741) (lf 774708756306296856) (lf 8560118009296671146032) (lf 1220741)) (node (lf 12416606373) (lf 927825091357147160) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 122605076447246) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 1062926485121630220) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014031999119) (lf 1008900880973979692) (lf 8781713136357328388164) (lf 105014031999119)) (node (lf 34638576115755) (lf 774711499985092648) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 1098994318696153126) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 104464611000356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 17181573200) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 864777999537930270) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111478853765) (lf 8855301946572114755638) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 93467615510536) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 3473791) (lf 8560081975002093977638) (lf 87420906365067)) (node (lf 4228210703) (lf 7084261376612771282968) (lf 4228210703) (lf 4228210703)) (node (lf 61028331806735) (lf 1080987063388209228) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449927759) (lf 6051171644292049518604) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282224791) (lf 819744752982736926) (lf 8707746005082144538672) (lf 12282224791)) (node (lf 31339772796967) (lf 8264898036627138740254) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 14966718512) (lf 974919) (lf 974919)) (node (lf 974963) (lf 96766553096206) (lf 974963) (lf 974963))) (node (node (lf 10773348923201055662114) (lf 1080963973643681827) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1423172670715281452) (lf 7822257249148155150376) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810645) (lf 1004403883784994864) (lf 1810645) (lf 1810645)) (node (lf 3326221) (lf 130853024677926) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 114361021104176) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1080969471201902627) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 7379517379178834346028) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 1062965522885083192) (lf 843843) (lf 843843))) (node (node (lf 110511187370117) (lf 3539291) (lf 8560054952304818077732) (lf 110511187370117)) (node (lf 24741897609229) (lf 927836090902626348) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 8265006138411358617658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 1153011673687425032) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114908697043081) (lf 100066498052150) (lf 8560081977201117233194) (lf 114908697043081)) (node (lf 106114751766697) (lf 8264916047727113371672) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192783) (lf 140752454746120) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 6789140486433576091660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972878684850651272) (lf 1008898686447255592) (lf 1153051259327840312) (lf 972878684850651272)) (node (lf 31339772715033) (lf 837756397210255390) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 1004399484933111844) (lf 6510288981) (lf 6510288981)) (node (lf 1153056760913527000) (lf 1044913185855340558) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 114361557975096) (lf 2483134469)) (node (lf 31338833158153) (lf 116559171977292) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222010417) (lf 7822284272944942678060) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 1062972120357503038) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3309929) (lf 936838887815741476) (lf 10403029131)) (node (lf 97318390292645) (lf 954865385248292922) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 7822320312737077985344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 7231916385199915925512) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074131) (lf 116559172468820) (lf 8560172049193664806954) (lf 46730922074131)) (node (lf 11289668611578869858322) (lf 8855274908481676066840) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898670280) (lf 1062972117002059788) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 1153014972490792972) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10335977612) (lf 94568939356204) (lf 140753461166140) (lf 10335977612)) (node (lf 1581241) (lf 927828389892030494) (lf 1581241) (lf 1581241)) (node (lf 761931) (lf 1004403883113906214) (lf 761931) (lf 761931)) (node (lf 25636487230) (lf 107762072190996) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 127556100358206) (lf 1006706695)) (node (lf 128104447402121) (lf 837753103238774808) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 8855392013067104190508) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 140753462091886) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3187075) (lf 8781695104366632828964) (lf 95117487743115)) (node (lf 4228259883) (lf 123154966773836) (lf 4228259883) (lf 4228259883)) (node (lf 59928820162629) (lf 1080973869248512072) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152620) (lf 1153025967338799112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 837759151089598488) (lf 882802288551755824) (lf 1237015)) (node (lf 16443138197) (lf 7822347312344609701912) (lf 16443138197) (lf 16443138197)) (node (lf 102762089264516544363790356) (lf 1062965520066510862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13651122103080490516530) (lf 1153025967607234572) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 999903581552427150) (lf 1080971124496269356) (lf 8781695128555888640080) (lf 999903581552427150)) (node (lf 105015911276715) (lf 8855211866882985787432) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 1004403883382341674) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 129753378816036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209159) (lf 3457359) (lf 17181769832) (lf 40133852209159)) (node (lf 90068884532266470469812234) (lf 1080950781652107294) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670170696942895236) (lf 8265042165009354391606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 9127297032) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124972175) (lf 113262784528419) (lf 1153022670817132582) (lf 113810124972175)) (node (lf 7449403407) (lf 8264852997332330070040) (lf 7449403407) (lf 7449403407)) (node (lf 12322920481182758518798) (lf 1004379691844468744) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192058063) (lf 1152999579327774732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 31337759301641) (lf 878307491057238046) (lf 8781587024572645507120) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 1728572) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 114358739402766) (lf 2023655) (lf 2023655))) (node (node (lf 11611218085) (lf 864793393975787578) (lf 11611218085) (lf 11611218085)) (node (lf 35738356244511) (lf 864783492532666408) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 950367285326413872) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 97867943788586) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 134152230699056) (lf 1597575)) (node (lf 31338833174565) (lf 109964249628744) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372703) (lf 8264961094718503436332) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349))) (node (node (lf 110512261177481) (lf 3440993) (lf 792723698397610020) (lf 110512261177481)) (node (lf 59926403964941) (lf 837769595913191478) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 7822320309438543102010) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 8560036922513145774088) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936828446616682632) (lf 107214867136570) (lf 8707691958588081111082) (lf 936828446616682632)) (node (lf 132504104607917) (lf 7379517368183718068248) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 1004392886252634124) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 8560027917512914272268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3959676955) (lf 819749694678155308) (lf 936856480001851452) (lf 3959676955)) (node (lf 1405154423445192728) (lf 8855274911780210950174) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510288921) (lf 1004407181514620964) (lf 6510288921) (lf 6510288921)) (node (lf 1153056760108089528) (lf 8781505941087655018510) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 134152767569976) (lf 4630814725)) (node (lf 57728186064937) (lf 954876383787122766) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047669808) (lf 7600959372857044434988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 1062972120760156228) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3309933) (lf 140748494700580) (lf 11476787339)) (node (lf 130303739125925) (lf 105562780565568) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 954868679756578880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1153018270757289992) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 123156242235488) (lf 8707800044979138199594) (lf 10268876947)) (node (lf 92487031319406406267060242) (lf 7822284261949826400280) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8855446076609906933904) (lf 14966439950) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 1153018271025725452) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120956615032972) (lf 927836086473351212) (lf 8560226103384309628990) (lf 120956615032972)) (node (lf 12953526441) (lf 8855364983772758523934) (lf 12953526441) (lf 12953526441)) (node (lf 1558296054108602394) (lf 950367284655325222) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 17248952513) (lf 17181081620) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 17181425726) (lf 9597689991)) (node (lf 101716168319113) (lf 927825095786348568) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 837769591349788726) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8707493781512778776584) (lf 16443547845) (lf 16443547845))) (node (node (lf 11611021453) (lf 3416479) (lf 1153052357497307172) (lf 11611021453)) (node (lf 3288653839) (lf 1080977169931173966) (lf 3288653839) (lf 3288653839)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1153035862943596552) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 107212584878104) (lf 1071953475719888944) (lf 3691241495)) (node (lf 16443023509) (lf 8855392002071987912728) (lf 16443023509) (lf 16443023509)) (node (lf 8117540287063797563540) (lf 1004393986301149204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679253) (lf 1153035863212032012) (lf 7852679253) (lf 7852679253))) (node (node (lf 352291) (lf 878307492667850806) (lf 1153052360450097232) (lf 352291)) (node (lf 1126004372998078634) (lf 819747496258879528) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321749) (lf 1004417077522071594) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 96768163708966) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 17181818990) (lf 79791760605869319544422404)) (node (lf 129205167022219) (lf 864783497096069160) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893181639) (lf 1008906378532192310) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960349040712) (lf 129751499767816) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600770206283894702214) (lf 107212585435160) (lf 1071947978161750054) (lf 7600770206283894702214)) (node (lf 1450033) (lf 6862945483724127797272) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 950350789967396872) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957436268750) (lf 96766418878476) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10330573028832560988180) (lf 1008913529518686238) (lf 8781695110963702595632) (lf 10330573028832560988180)) (node (lf 105015777091751) (lf 7822194193255813709854) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 15571083368) (lf 1777815) (lf 1777815)) (node (lf 17249001705) (lf 17181032462) (lf 17249001705) (lf 17249001705))) (node (node (lf 11611185285) (lf 1008908582051905594) (lf 11611185285) (lf 11611185285)) (node (lf 4362592311) (lf 8855301938875533361192) (lf 4362592311) (lf 4362592311)) (node (lf 193520556802128) (lf 1062972119417978928) (lf 193520556802128) (lf 193520556802128)) (node (lf 3359007) (lf 107763548586026) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 134151828045866) (lf 155655)) (node (lf 88859811120682653817520134) (lf 105564055633984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 1008898681950797864) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564942040) (lf 140752455073840) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110510650499207) (lf 3408215) (lf 8707610890496253411364) (lf 110510650499207)) (node (lf 1053944578863022218) (lf 1008898685172187176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8486430125394151096454) (lf 8265096208204882935862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960214593576) (lf 6493992579054663139336) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 79724190736521) (lf 92368640737315) (lf 8707745999584586399782) (lf 79724190736521)) (node (lf 7583703081) (lf 6715389545532692463640) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 116007604027400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 127552744914956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462601) (lf 819747502097350696) (lf 8781505960878864318514) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 7379517371482252951582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 16376389748) (lf 2023647) (lf 2023647)) (node (lf 17248985273) (lf 8781388847497343172622) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 114361155321906) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 954873077803057219) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565935583390) (lf 7600896322462261133356) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990887) (lf 129756532932668) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 8781442902787499622436) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 954863186225037366) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311039013061) (lf 1080966172667117626) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742763) (lf 7231889363602151653384) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 109960827043907) (lf 1062942977796046890) (lf 3422724115)) (node (lf 132504104607889) (lf 8855256894083166552088) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353743) (lf 1004399483322499084) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 747674507984289804) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579283) (lf 878304193461829676) (lf 1062963868517138492) (lf 10671579283)) (node (lf 1515703) (lf 8265006123018195828766) (lf 1515703) (lf 1515703)) (node (lf 14564368537) (lf 140752454975524) (lf 14564368537) (lf 14564368537)) (node (lf 7852630077) (lf 1153049057485979662) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 15570108476) (lf 10000375941)) (node (lf 92919941079177) (lf 1080980471888609364) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 954857684640301100) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 1071984269629177960) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217674763) (lf 3482023) (lf 8707745998485074772004) (lf 42334217674763)) (node (lf 130303739076749) (lf 109960827076680) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 8855365002464456196160) (lf 5167996939) (lf 5167996939)) (node (lf 7315693645) (lf 936823494652952584) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253525) (lf 131954482741360) (lf 7674647272159237783600) (lf 1253525)) (node (lf 16308986035) (lf 7822320290746845429784) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 950357387439915022) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 882782497342455820) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1288063580369010702) (lf 954870334929666092) (lf 8707800059272789360708) (lf 1288063580369010702)) (node (lf 34638710399019) (lf 6862963506918730334248) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 1062965521677123622) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 97867541135396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3539273) (lf 127557308317776) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 774706006990356510) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1153002877594271752) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080497671) (lf 3383707) (lf 6789194543922755797030) (lf 2080497671)) (node (lf 4228210727) (lf 6346391613663047041048) (lf 4228210727) (lf 4228210727)) (node (lf 100344827939107644646129676) (lf 1080977167783411788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 1153051256106614792) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671546515) (lf 1080971123154092056) (lf 1153025970023153712) (lf 10671546515)) (node (lf 134152767963284) (lf 7084306415907579953182) (lf 134152767963284) (lf 134152767963284)) (node (lf 729111) (lf 14161362986) (lf 729111) (lf 729111)) (node (lf 2007253) (lf 1153052355886694412) (lf 2007253) (lf 2007253))) (node (node (lf 1466531) (lf 954870335600754742) (lf 1153055660864077932) (lf 1466531)) (node (lf 4362575931) (lf 7084387486198430908456) (lf 4362575931) (lf 4362575931)) (node (lf 761933) (lf 140752455024682) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 114360350015526) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 11811651632) (lf 1138821)) (node (lf 819747502366670982) (lf 927848738507571264) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4228341791) (lf 8855446054063609479208) (lf 4228341791) (lf 4228341791)) (node (lf 876645) (lf 122607895019576) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3359067) (lf 765702100633337892) (lf 84122371432581)) (node (lf 26941055131661) (lf 864785696119324716) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 864793388137316410) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8560027915313891016712) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059465) (lf 94568939913260) (lf 792726996932493354) (lf 114908697059465)) (node (lf 62126769446957) (lf 774702703892070424) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 1062972116733624328) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 6125057699778824273932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667668) (lf 900812289282998307) (lf 140749836877880) (lf 972878684850667668)) (node (lf 1515577) (lf 8855256897381701435422) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 1004393987374891044) (lf 2023575) (lf 2023575)) (node (lf 17248886969) (lf 8707655914397899292686) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 12348522552) (lf 2483101701)) (node (lf 31339370061861) (lf 1080973872671359048) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260921) (lf 7379562415175108132908) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925315) (lf 17181597756) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3178857) (lf 1153022670682914852) (lf 1006739467)) (node (lf 59926403915789) (lf 900822189719748666) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 8855446063959214129210) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1153014972222357512) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 113259361976387) (lf 8781505956480817807402) (lf 12013723795)) (node (lf 1080969475564863632) (lf 7600896311467144855576) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085524113) (lf 1004410478438940684) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 765688906493804556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627467) (lf 900814494413422636) (lf 140753058463804) (lf 12550627467)) (node (lf 12416639129) (lf 7822320294045380313118) (lf 12416639129) (lf 12416639129)) (node (lf 1777865) (lf 950357389050527782) (lf 1777865) (lf 1777865)) (node (lf 7986864191) (lf 93468420816916) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 2097212) (lf 13221666949)) (node (lf 128104984289447) (lf 756688309945958424) (lf 128104984289447) (lf 128104984289447)) (node (lf 140750441922736) (lf 8265069181109560524844) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906709733) (lf 1071986468652433516) (lf 15906709733) (lf 15906709733))) (node (node (lf 1207006484530044938) (lf 3277173) (lf 8781587017975575740452) (lf 1207006484530044938)) (node (lf 1062944631225090188) (lf 1080973871396290632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921925) (lf 927851479636213832) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 140746615652360) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 878296495538143256) (lf 8707691961886615994416) (lf 14295408773)) (node (lf 12416606357) (lf 954846689524023320) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 1004407180038225934) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 1071933684510588940) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 999886538786652302) (lf 1008913530458210348) (lf 1153051260133146692) (lf 999886538786652302)) (node (lf 11584834534455804051498) (lf 7600833269868454576168) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 2056403) (lf 1099000915765919782) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 107763145932836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 129757942218856) (lf 7305658333200028598407)) (node (lf 8560118009301034107016) (lf 900806796556959774) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026937276696404162) (lf 900819986133090358) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 96766150443016) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 3506559) (lf 1153018272770555942) (lf 113809185431691)) (node (lf 7449600043) (lf 7379409281792660979736) (lf 7449600043) (lf 7449600043)) (node (lf 12322920481182758551622) (lf 8265096221399022469198) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909415) (lf 6493893502061884063756) (lf 909415) (lf 909415))) (node (node (lf 12282159239) (lf 878301993499017246) (lf 1153029268558086192) (lf 12282159239)) (node (lf 34638441930791) (lf 8855193846986918133790) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 14966734898) (lf 581655) (lf 581655)) (node (lf 974951) (lf 97866064740366) (lf 974951) (lf 974951))) (node (node (lf 88255274378863047984037892) (lf 1080963977066709046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 8264979106917989695528) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 116010288382000) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 134151559610406) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 127555160834096) (lf 1138823)) (node (lf 1035927981061849222) (lf 1080969474624847936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 516127) (lf 819749695282135084) (lf 516127) (lf 516127)) (node (lf 942187) (lf 1071972722139840568) (lf 942187) (lf 942187))) (node (node (lf 110512261111941) (lf 3318163) (lf 8707628904894762926116) (lf 110512261111941)) (node (lf 59926403964965) (lf 954857688666898476) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 8855301948771138011194) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241449) (lf 6494001586253917896712) (lf 15638241449) (lf 15638241449))) (node (node (lf 114910844559501) (lf 100065222352950) (lf 8707655929791062081578) (lf 114910844559501)) (node (lf 97318390276241) (lf 8855211858086892765208) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395977) (lf 1004380791624548364) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 738667308729532428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 1008913530189774888) (lf 1062953972912341052) (lf 1269787)) (node (lf 35737953443865) (lf 7600896314765679738910) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 1004403882979688484) (lf 5973385289) (lf 5973385289)) (node (lf 1153056760913526968) (lf 1062927584633257998) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 127555697705016) (lf 4630618117)) (node (lf 57728185999397) (lf 116561319460940) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 8265006130714777223212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 1071979319612260414) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3342697) (lf 1044925280483246116) (lf 11476770955)) (node (lf 97318390292621) (lf 1008908580776837178) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 8265042170506912530496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 7674638242969750470664) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074117) (lf 116557896908867) (lf 8781532978078582079530) (lf 46730922074117)) (node (lf 11289920815357227327522) (lf 7379562404179991855128) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1008921229322158224) (lf 1071979316256817164) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419347177) (lf 792710504258076684) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 120956615032972) (lf 107213927055404) (lf 7674728344649111994430) (lf 120956615032972)) (node (lf 12416524441) (lf 954849988058906654) (lf 12416524441) (lf 12416524441)) (node (lf 761883) (lf 116009617293350) (lf 761883) (lf 761883)) (node (lf 210014640652350) (lf 114359142055956) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 129755123646526) (lf 2617319431)) (node (lf 101716705222821) (lf 864774701003046936) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 140753864745076) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988683) (lf 3219847) (lf 1153049058962374692) (lf 11610988683)) (node (lf 3288686607) (lf 131951059927116) (lf 3288686607) (lf 3288686607)) (node (lf 44535388872717) (lf 7822347338732888768584) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302050988) (lf 8707745983091911983112) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 936845484885508144) (lf 2080579607)) (node (lf 12416491669) (lf 8265069170114444247064) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 1062972117136277518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 8707745985290935238668) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 837769597188259894) (lf 1153049061915164752) (lf 8191210140077751713934)) (node (lf 105015911211163) (lf 6863008542915004121128) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 122606955495466) (lf 2056347) (lf 2056347)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3490127) (lf 130857722298476) (lf 40133852209157)) (node (lf 102815948431499) (lf 774711504548495400) (lf 102815948431499) (lf 102815948431499)) (node (lf 1026937276495052932) (lf 8855337975369133785142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 107761266884616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 83572547674136) (lf 882796790993616934) (lf 113810124955787)) (node (lf 7449600015) (lf 8855148807692109463576) (lf 7449600015) (lf 7449600015)) (node (lf 12322920480632667160590) (lf 1004380791356112904) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1080995317913796814) (lf 90169349013516) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 9002947953457562779696) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 7379472335485979164702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827033) (lf 1826876) (lf 1827033) (lf 1827033)) (node (lf 2023607) (lf 127552879132686) (lf 2023607) (lf 2023607))) (node (node (lf 95119098552453) (lf 107214866579514) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592315) (lf 7600923341861002149928) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401323098192) (lf 950373882396278832) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408153) (lf 101166478721066) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 17181311024) (lf 1204363)) (node (lf 22542605918217) (lf 927851485340483656) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911309471) (lf 8855256905078282829868) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 140752455139384) (lf 1990885) (lf 1990885))) (node (node (lf 110512261243017) (lf 3473761) (lf 7010555471708161441828) (lf 110512261243017)) (node (lf 33538393350181) (lf 864791193677463606) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 8265042167208377647162) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 8707610875103090622472) (lf 15638012073) (lf 15638012073))) (node (node (lf 7674638247921714299016) (lf 105562780467235) (lf 855777391849996330) (lf 7674638247921714299016)) (node (lf 132503030833297) (lf 819738700165857304) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540220488) (lf 950350790235832332) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488242360368) (lf 8707601870102859120652) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302683) (lf 878301994438541356) (lf 1044942872669356092) (lf 1302683)) (node (lf 1405158271937216536) (lf 7379562407478526738462) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 5973286937) (lf 1044957720103157796) (lf 5973286937) (lf 5973286937)) (node (lf 1153055660596461752) (lf 1153025967741452302) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 9463472261) (lf 3244349) (lf 17181376568) (lf 9463472261)) (node (lf 57727649128457) (lf 1008919579315667022) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187618913452080) (lf 7822320301741961707564) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258181) (lf 1062972121565462608) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3342701) (lf 8707718976887310499876) (lf 11476885643)) (node (lf 130303739125901) (lf 927847086018904128) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 1008911876090331200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742797) (lf 828737102253850632) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268876947) (lf 123154966773827) (lf 1153035865225297962) (lf 10268876947)) (node (lf 12550856883) (lf 8265006119719660945432) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898621072) (lf 1004392886386851854) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347121) (lf 828739301277106188) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14765162636) (lf 927848737165393964) (lf 1153049060707205182) (lf 14765162636)) (node (lf 12953526425) (lf 8265096195010743402526) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 1004410480183771174) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 7674638249566820237332) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 114362363281476) (lf 10134560903)) (node (lf 128105521160357) (lf 954846693550620696) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 8264979114614571089974) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1152998479547695112) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 3441021) (lf 6494019617145101828134) (lf 11610988677)) (node (lf 7449485351) (lf 1008922874427998292) (lf 7449485351) (lf 7449485351)) (node (lf 100344827939109294114947140) (lf 8855392028460266979400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211051) (lf 8707908112678497615880) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 140749300006960) (lf 10268893331)) (node (lf 101167016476820) (lf 8855446045267516456984) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406036) (lf 1004396185324437524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 8707908114877520871436) (lf 7852564565) (lf 7852564565))) (node (node (lf 417827) (lf 900819991971561526) (lf 8781713156148537688168) (lf 417827)) (node (lf 1126004372998078618) (lf 7600878305864728363048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321741) (lf 1044957720505810986) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 97867675353126) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152083657170950) (lf 3424597) (lf 17181868148) (lf 9740205152083657170950)) (node (lf 837764100167843978) (lf 900812294115098664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503794375) (lf 1080963973643862070) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 134149546344456) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 927820697673220230) (lf 86871082557470) (lf 140748628918310) (lf 927820697673220230)) (node (lf 3288703017) (lf 7084306412609045069848) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 1004393985495842824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957436235982) (lf 101164465455116) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 84628054252196339615170568) (lf 1080971123556745246) (lf 1153049059767681072) (lf 84628054252196339615170568)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 15839420524) (lf 1728711) (lf 1728711)) (node (lf 17249001657) (lf 6493992582353198022670) (lf 17249001657) (lf 17249001657))) (node (node (lf 15369347237) (lf 1008908577555374138) (lf 15369347237) (lf 15369347237)) (node (lf 4362592287) (lf 7600959370658021179432) (lf 4362592287) (lf 4362592287)) (node (lf 193520556769360) (lf 1071979318672736304) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408159) (lf 114360618450986) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p35183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140296fc3e70bca1eac46d88dd11364b7c8fa8bd2a46705ac91952a3835203b40e7478b8ece2f449518b610f164c3457c85b30eca26040d28147262a2f4c9838bc502ca0cfc0c8835f0086080298ac5eb03714c369868bc925462d843b38bd10b321e2c20185410eb6179498a8393178a1ddc3b29319258e155c5e9887d11ba23a43da85eb0dca48bc5ea5319867e055c4c0813306be08040d2800f253216fc2e185c50bd60f8c5e991f50506494c44c86b50716239c2c687fd0392038c0758507179d4c563b38bd10bca4c345e492a316c2055c3c5875b0eca4c545e292bd02660cfc0ab84031302069494c85eb17a647d444c88a111ce228c3fe88e5109a07243da931785ca10f295ec5990a824af294cc1bd25320d7a98ac1570b324c1c97d8bd311ca17ac47381a50fea4bdc0be478ba5462d843b38bd10f0e1e2c1d38bc5260e4b745e95313a3ea10e4988c8a1261f228c426530d876a4a8c5b0876717a24b4c5e985dd0b2a15043ad89810eca4c1c8fa8bc5113610643bb833f11ba0f6c1c3887d24a6155c100813306bd4c2e2d786990f394afe95f887ca613057c0b18026a5a717bc2d592d2a60f47d4982d2f126072264980c8e711c94bf619f83a707114bee3b883fd0f654bde09981b8a5471d9c5e892fb25464bdc47288e7113247d42f58bd2a5f71d9c5e885e50eb64bec951c5f325462be48fc816d178a4bf45e487710ece2f4420987b320ba23943df88e717a64bfe44c91f4a5fb0e4c1fe905d0f0e40c297dc1ab0a820fbc20f8bc50ee21ecc47288e7037221ec09981470aae166457c52f9828e06e297bc3ef083e1ecc3b88bc4a5eb113c3c38448a5e705240dc52f18ee210543d952ef883e05b48fc52ed8b3a17ea975c7b325d32394473884508714b9e20192c38bc21eac96188db0aca2374972c89b0bf54b8e3b883fd25854b860a2813d004d4b7e2f285ef0bd616ac302860725be0fbc1fe8403178a2d840b691f2a5bf1eac47088a31106236c46e88e90a824b0c94f8565179e154c2908bcb08c62f3296ec5ef25b717ac30352d988fa12f296bc8dd11b54b561fa819d03894b4e2f587bf0c0d4b4644188a311c21eaa967c49b10fa4b3646e8860a59748548fa52c98b660efc95b487f91a621fa963c5410b2a155c962c68723e94b0e3d587b32583236c95fc8dd11d14af62ab817d257721f446e87f6a573482c0e252b782c2063a95ac7ab0bf6485690a88daa56705940c752b1867e0e22957c75b0f554ab64518804a55710e4954c7fd254f239c42252a586560c2480f52a382c247e236dc5ef0db507be01e81eea543168c2f6855ca53f1eec5ea929d8dc61ed294dc0b723cd4a6602482008ce719d43398590a52f1ad437c522183c619d491052958c6218940308212a5271abc05b82bf0509496e92d880aa52302fc2ec528f8b5e1642946c6af05014a2e2c78190a51319bc127925ca50f03ec03285909083230442052858e66111419852838eee4a062d7869f0f3549fe05e828290b7225c42d41f383b207ca93ec6670d0549ee15b80b704fd49e6240802688d311542a88468a4ef076432581eca4eb02bc06452738e061b42910c06d04291e7e02792208f2f1e5c2bd879ea4e31aa4369526f835e06b401347e791ae1f9a41ec83d07d949b631686f88f8b1f14005526b80ce0a0c3128216a4d31c3433f482591aa20923fdc1810faf1f5c3fd525fa4be2092933c03301914996034859088ef116c23b526380da1642930c66b0d41233e42c88c1119d497e46a883ca4bb019c109525b91ae208292cc20f0422005c3128286917f10d41f647d38fa622fa40ac8d51029495e35586ad0bb149560b7838ca48f090c0f092530402186c30e9246a4a7003400782130c4a0a0a928c6af0505209e09383348f9b1f34413524f834a0f7a926c45b00a2198423947f388b6014433084748fa31f443f9481991aa2062925c6af0da949263bb838b0afa1e6a923c213002e0a0a922d21b037922f645e87eb912e1faa921c5a30bda157a920c7e910af234442b523f83c201443308200a3d322ec406c8d1101922ae35c80c105091f263e488ab0c31479e35a82828db717a42d086048daf1b5c30e86da8207239c3fe41018202005c08151e3a3c6479c38291e8a47b07f40a68366a47702f43578286a47319c43548700a46f0c7c06e812090cb231c43252358bde16a42978604a46703c49155231844e086c747522f8bde16ac916c7bb0c0d48ae0cf81cea40f17c49034d2b9a5634b42c8522987aa0d2c3168286a44f1adc141522587c6488e3d187a10c6d12fe0d48026897312fc2bc84b8a443116c2ac865d08ed487e22d866102a211da358c6b30d62176290ec5b10321486e0d081a3004d48662d881928d0f226c342c8dd10f91836343860d0d09485e0d480c2a42b237444d52138d82322a908c4c309c1483e0f081e304d54836371887791de13bc3eac7d510ed482e2b887b2a41317bc290920788fa1412902ce971d6208ac75c46ff8d6a0a1a37ec6ff0c4a1bf2901c7fd11ce1fd2900c3af23ff16cc0c951fd8f660f7640288a311dd065613f8283034a1adc35c85d8831706542be818a87b70f742eb83daa3f7037436a51f9835607428fbc3b7032147d62ca85dd0bf547ce0cf81d0a3e305740e251ef8b3a17da8f6c0b5017217628f5c1d903dd) (ReplayFast.packedGroup 6 0x6e2990c165074a4da298dc1c5255210f243bc8770f6d4bce19f83a506c54b6e04d9218a56b023c0418026a55717cc0cf81cf246603b408792e10319490e2f092b4a41b151c921483991ba20e28f8c54108c6154a5eac03f01c12f4e473882a97a317b49794bcf86b606e2442c8e7110a15ca5e6c8e7179723949784bc98292169c2af4bc58bde14b42d4860296c3069421248db834a4be2427c851109d228645083e711b521d64768805918e21d2349c41523e118261d9818a89fb1ecc98185fa879f14cc30443c987922f4c9698bc909fa2d8420183ce89fb20145e2877707922f4c96986930f7616ac2f7816d09fa48aa402c3c917a64b4c5e483fd079f1a4c2f585ab0bde48321e4c693079e1ef45ea83c90bc24cc444c88e711ca20145b08af9882e4b7a53bc40f033a4c6a41bc419089120161e483cf0bc24cc444c88e711ca4d645e287fd833e13422fbc59b0a3a17da243c66f0d410f3e5e485f50d260f3c5b08403106e2be40ab84870aee15e42d28bd123ea226447387fd11ca072407187b50dba1f0c3788a7713062f3a243c3cf16c220dc57c81570b3a1a4c5e48403100a2f143bb85f5090e0f243cd87c30bc21d0c34c874526622f2c44c889d11ce234c3fe88e510c607243d980e30ada29dc33c812300e22f349a28498978f47b401349818dfa361241bc3cf16c22f242018805178a121c0a39318879f17cc955816d245647cc1f783cf0b4a2f448fa889911ce23943da86f126922f3a1e7c5f3255605b49ad8bc723e60fbc91587771792121c1e489810f3613f4344925d0bc20f9c1c593310666226445088e7114620dc472884d26c20f3a27ecbc917aa0cac37283091ad6406c2c884fd0df94aae5e492ab17891a4e34992d317a6121c1e492db16c24d0c5e287770f32164c2d28bd10bba4c842268419178d4d0e96d8b610d264b4c9aa8bd2a5b729dc34992d317a64b6c57c859d033e13445e287710be6121c1e493430f3215f42d285af245647cc5e88bcb01ea0fbc2ee8bcf0f6614449ab53438d264b4c5e992db15f216742f983c9090e1e5c2c793632456239407a88e7179e22642f085f70a2a14449a152db890e16cc0b093688d271a4c5e992a58bde4b6a349c6931791260e29585048d270f242438797130240fc9b58af907262f143bb87990b4a2f448fa88991142239c45187fd11ca21344c18b6102ae4b545e3833f254a0d8c1b0869326db053410049838792121c81f936b15f20e4c5e287770f3215f46c687971302260c915935b07de2f1c3da92a507ce1a2421d925d05be3fc29b5c487079216cc3cc858f26d3051c0c753678eee1e629b2c56f02f54d663b89358a6c71dac3bb9363178a2f1c20487b2a68f118c82f51f98be647e28f8d34723e14d8e2c3858f23f3106c8fc53618f6a0b6421d535fa5da055c9aec8a5038a201e4288806a6b7107c8fc535988261eca9abd3030bed4d5620a8804890f0ed4243482d91a620b29a9c89d26a3234c3fc534f8eea1dcc31b480587924bc447288ef11ce228c44c8805266216dc8f8534d8bd64cea9a3c3dd25e14c3e0a18026a5570f242f092fb26064cc294fd2ab0389236e98784388cdb237446d87ac890f2f242438b6108064a7c3c8866d17a617bc2f5920da41a1812336c38f07762be49a3866ca697211442688e711461ff445081c50b6e17ea9a3c40325e24d1c4778197114620148f8529f9b1a0e9c94f8bd325b716ac96d529f87762be45e4848716c2100c82e838f178a10940d29346890f2f242f9934b090e4d345e985eb0c0a4a7c8f9816d178a0ff4906529f87de483653b85090f762f542949235179e2f2c5e6929f08f6130c906534b833e0e3c2d985ab15f24d2c5e952e987fa4ba497d52a7a54e23929a6cbc907762be40cf838f26974d1c336c3a71789121e2f9848725b62f4a243c19f17920e3c1dd8af9268e2f140b692a50eee362c2f983c90f2a16443368699090d4d1e2ce83c902b64bec47288e70fea22640be93310266176c0dc49838be64d1c8f944879b1617cc4c181cf0b2201a4243934981ea29da9a3d05d02da0ff45e2478b833a17e444c88e702ae102c3c553458a36145c9a1cbd50d322f2a965d2cb0ff9480e90181c4a68313ec37d533f900a4c3c21d533d81ea140299dc5470abd4cc68fa85fb17a2164c2ce85470bda4cc299cd01b1fe60bac7ee53378bc2211444c88d9087617f438a87aca66b40c421a90108ab7151c2ad533391462282952cbd5085a4a92998caf90292157a997c59902f9480e901817ca65b055c96a40ab89021642054c0a9001a02aa995c7630eca18da994c30908794c9e19f83daa64b0f9c3d55323867e0f7a986c5b3031d4b7e37287b4a597239c44c478b8ffa07121e4c75b0f162f1c3b38bd125be2f249698bd30bca16549908b61033e0f242fb84d1178a1dc49658409257e1eca965c5950a82155c2a98133261913462f9841d02da07421e4c78b178e1d9c5e885e50eb64b7c5e492d317a6165496587ab076a1ea42a088991136239c46e888f11ca21f42a98bcd08c613443608bcb0b7a2f542d7869907921ef43d9876b0f394c86207819d263f17ec44c931d91ce4c6e3fe88e525714b2e3ad878b178e1d9c5e892df17924b4c9658bd2a63316cc959530d8a1217cc0cf81b90b862f34231850d14ee2f2c5e780f508fa)) (q (ReplayFast.packedGroup 6 0x48c4137869f0ca611ba918c1fb03f211da914c47d0969487e02080450ab9260e031859091cf1b5c46ec6c120d1235e0b4802691ab143c36088d389be13bc468c87110d1232e2d993ac832b07940ca478b8b3a1e2a463c5dd258d2306024921e9173079c91448b786164942456c5f1130507be32681ee9153079492c48a783ca49aa451c1e52519225e1129230904f077c413485183ca494a19ec1df06790ce60ef8338866f077c19b433b83be0cea19ac1df066909d60ee827488cf1154233446b88aa11aa0f6c1d903d9155e2a085568aa715042a941f183b207c20f5c1d903d520ee428883a911f228c44748879146221a3e3c8d10f8d1f7646887dc9123235c448485591ae2152405c8d71015225646b88b890db231c436475591a61d52444c8d31111222e46e888a90d72374435481d91ba2072446c8e71119210e42188b690bb210c42e47e1912e1f8241ac8c110691fc646087f08c33235430c47c591aa1f123aac8cb0ea918664538618912722b430c4891915218622dec8950b79223e44985bc911b223c2de488b912216f22b9c88b0ae522264448572910f22342b947cb910e15ca005c7cb00151f1e3e3800aa63306749ad52f78cce081e0ed8206a543067c94dc16103a14a4e2d9938aa51316c49ca5283875e4c6293fc547254149760f2927ea48f0eb4941523b83c64972919c1e5253548b62f99232a45717cc915522783ca48ea900c1e5244d1bfe0f286fe88df116c237447588b611d23acc54b0eb104c62a6813084030784100421583c6085210bc1e3042d09fe0f2827e8c0f17bc30346058bde1812301c5ef0c05084e0f182128423078c108420f83c6083a2b0c5470ac115762a3855c899b117c266447188b611c2239c45b08e514062f885008c1717bc305428783ca0a1a140c1e505010a160f282848507079414145038be2140a27fc5f109fd14162f885048a0f17c4283434b83ce0d2a8f9c165240107562f981d4839f17cc0e741d18be607420e9c5f303a5075e20f81d6984307949494a7783c64a22455c1e51155239615a924690fb0364069882b804e4b840af818c812720ac04943cf8bd60f3a415c5eb0bde16ac9168b0b079230e454785ab0bd617bc3028509246a14a46188c2f1866167c03c867b27111fe62d786990f35024e4158b0b151e30dc0498c2f179647d444e88d30ff2226c46e887d1132239c47285dd079201e42ce91f3030205ec1ca813318264bdc6108a7716ea17cc0cf816d039e103407a87b50de230ca97bc541067e0d8c3ad93a70aa547ce2ce81550ae2055c27e8b7507de45462f991f2979730d42afc5a50abd024e8a885310d3216bc9eb8c370b3a17842fd889b11ba21f42d783c9135226ac2a08bcb072a304c3bb879b0eb61d942ab85530266118425a84b90902024c90d820106be0d0401380d303692f2e2a0859d0bc217ec44d88dd1132239c2d78bcb16ea067c9df903518264eec3bb93af25ed2f2e2a0859d0bf6226c46e887d1132239c2d7815717964f1460980710eee12e43cd84610eb6154a8a8c5af186e1f0c9eb91f51136237443e889911ce17742a08c390b5e16741e49151072a304c3bb87990eb6155c0bb93d916ea17cc9bf816d20da3a04087922aa7b3239457c5151987245441e453d7986a157e2f6854702a2157a9eac6d70d8240e29e9c47f0b214f462958c33186211ec2318496a79f17cc91980d3020e009c0b3922a905730dc4158b0aa79b146c36091da905716741d38c1302b60e3c41583c8a79711f429284bca793130c26f482b8bc217ec44c88e710564daa2afc7670abd4f1e2ce818126a647ba9e2c59d23ea4f0e3fd88a4a7834a8c01353bf9056056c9b5c77126d54ef65ba85f302da47cc20f938718414546195830722a14eee2e1933d1862143461952f790fa4bdc2ab53b98bda03640a781b6a76f17b40dc81bb029e050c9dac0d3004d4ece2f8847d0b214ec63e187ab0d324ebe3ad879aa75b063c0c5858f00e21e6c33c849aa75720e43ff538988f6130c3718499271213ba951c5f325454ea620f816d07114e9e2318c30a74b2384437c8a310dd220e44188e0a59b11ec9088497259a21aa9d1c6550d4103c607680f1004d4d561d29354a743055c0e2539fa54e10f29ced2a7086d4e6e422843a90c7234c4314179a6a605e29ccc59f03014e5e03c8a90a72b058404d818ca727142c624529991ce4a629c8c409271f1dc43d9531fa63e4e362b3856523f94e2e3bb83af0f390f3e2f783cea67b17cc23e852526794e26438885e8aab15042aa5387881a1eca9c2c47b09314e0e0f08360a703118c24a537f8a3630c29b6c36126da0d8a9bec8290f9f002c44b87cea3cf07948f3537b82ae05f29bcc21b20194dde2a081330aad220e451888290e3239c438525186222a6a0c1c1e524a105e60c1856702f14dae209936aa6eb4c0446148c5918e23129b9c57d0b1e1e629b8c30526df100421e5205a1da0904902536b840a0dda9b4c523240d207e463881ea6c70fd40ab843925524b52987d2d7108d054e0a9930e83af17cc0b681ab03ad4d862c6858b07112f262a385ed179113f62f084fca53323943d94387a5320d8c32f835e870b0e142c78386a6b7103c8fed1fd03894d560a481650b4e063a9a4c5c50b8e0f7a977c5f325dd4d161f38438a68716b49905331834a) (ReplayFast.packedGroup 6 0x119a5e7c69f0f390d061a0818096eb0674a064a8f8402003410948d18d361e5a446c65908e5024e049888d029223424d5c1a901ee073a4d4c4c308f61b8c90f48d1911a2a3c04985e90b5a157499d865d11a2506c23948d18bd216b499d855d0db648d423684ab037e062c07081a3179d101e0ae8406911b024c4468b7502c22a3c2d689a9135617ac0cf922b0c0a4aac0a3818d036e232e01f9404911b5054446488f91a21392437c86f11dd223661a8c310bc615040498a8f0b5a17ac9a194430c0a304c4468597185e148461984c3111d22360498a8f0b5a17ac30285092686304c2f1888d18661484617846325e223a4475868510c6232a446c4c30bc615040498a8f0b5a17aca2186050a12512423d8c2f0a5a30e436081bf018a13944468868911f223c9785449951e024c9a18c130a82511e0ae92f1288b1dc4444c88911d5510e0cb81b8907720ec4715441a66617eaa11c3b7031530de0b180a4951f2a3c61b80930b4e0524a0d93e58292169c9f2541b8bda506c2ae4a8f986e024c0a4942328722a3aa11cc370126169c0a485ed0aba11b4a118c37012617b42d38149267626a44d5818d02c6486c5e7543f8a12162c25e543d82ca064aa1dc47d09fd47de99985fc811302240b191f6a873026c0c5543789862232a1ac7730eb150ce0258470a863163c0c7542f88f64e52a16c5b30d360f043ce4c37a82a30da464c5dd0b2a145c23188c8a82f03cc01352e5a5ca155a61bd417185e30dc61a85dd0b2a30c428b85f911324c0404985b325060eec0c78c1302c24bc45ba542b8132062aa14c161254648b497048cb812615542a981330eb60eec46554278d2e18da8fbc5b323ed50963308476a847026c5475421900a227aa0fc56f09e150762869394a837012c0df5413828e504aa0bd417151d20ae0b1882aa83311f429d52ab82c24aaaa0bc0930136504ca0ac1470125504e1dd818aa8230184133540f900a23b43db52cf88c6178c9678554a81b103c9d0540b809611ca441c8830f5150260ad8771110e23bc3d8521f89de21d43d847698bda05441d1933b0aba1da4239924d243e09baa03c0f92455501605980e0a80717ac0dd54018a464faa9ffc52d0bd616a430253afa75e155a9b2c49b093215449b253fd84161dec33b53fb8eee1e72203c19d080d4fe602e80a291cf153c23188e7239d4fde40288028157019405553778eb64dda9fac5bb09c11de63bc83430eb14fce8f680e0a7e306ac19f81d707be0f6c3d1925c8faf010405143418fae23c20b4c16906814fbe05e91e6a7db10549e392f08127024c54753eb88fa14029efc5af0b1a163c25a879b0cba11da9ecc47b09e14f5e33f88911161239e02284708127239c28493d70126182e2d587bb0c154f5e04988e7186230e428c8c2f27ab17ac91a48d782de235a9e3c8ef26ff4ab40e446038b561eec301409391ce14240498c3726fe0c9461885170a1a30bc619809d0d3a4f2c25c85a3024a048c02580f308ee186c330826904de0e8c10b46878d0e154a9bfcc3711ce4dfc61c53a7813a16bc34f93caa5cb1a1497252c788c6155426f886d110149162b684969f6f48b408580d301b24e9a5e5c4f510ea1ed2464c5550d0a226c2fc488f911e23ba3eac7d511912c2e06c81be91cf239c5e58529186614cc61c8c310a5e024c58589a913561b5c36092451f764b1c0aa815b02ae304c5ba83ad25463edc0ba93c7010a024408780270256073a963cc390d82179c617847b0b3e130c9ea817b0dc64b1c3fa53d588f6130c37184ef10e621c443588c309be124438c52459796239c2998093161626a44d5813327b23edc0bb93c7010a024408a85eb24894e9e915925182ce009a5e5cc3724a22f2a929c1cf0356108a5e5cb0b11ce4f5444e93510b3a2f2c038810f24a605ea5e5cbcb274e4f7a9eac59d0bfd3ed62be922a9797239c04989a913562f2c0428091013a045490d8c2f036e17b46188c3508e2118c7da4bcb97964e9e9ec8b0b0b3a024c2ee85f911361a142ab85550eb611849e893a7185d4f462d7869f26b74d6c25d5251986e2f2c585925102ee167447380930a9e17742fc889d10c64f4461c93c7012202746178c310dae11c4360846320c54f4629893d1185d4f1e6188c390dae1b0473e52519796239c58585dd27b2494473993c7021e494e0aa815724562dd2928d3d90a9e01c447380931f6e1a6c2988325206e30bc928849120653ede61893d51871239e7db85ab0c1630c43dd88e718713ede9eb8fb724a64f7a9f4c6790f350d061a08130a7af024c58593d702ee04cc73c809d0122494c61a85a527cb17b42ae933b277b19742395253986e494c9f285dd161616742fc8899113a4c049a8817b0ae2056c0ab93bd1825494e61b85dd161616742fc809300e24f9444d86850aaa494c61853e58a9e4f5c0498b0b02ee39e4048809d27ca30ba9f3c6e709e94f966188471268d4f8e2d593e18bd61812203c40723f94f7e0a88c34a4b747ac92d8312a7bb130c27841c381c6070a9edc16702614f661dc8092a7af024c1dc9034a77f1f3c44953bb8ca611ca9d7d2bb02f549561049254a72b130c277538b86a209241c55389867e0e129adc58b0f354b1e43884eea51b1b9420987b6a4d71f14418525388c2118c9298c2ea4b31b8c27752538d3e12e2928c0930772))) (q (q (ReplayFast.packedGroup 6 0x38f4a95c5592a5555d62f895752aee1bf43998de6aaef0bb4abb557b8be21ca437e55799c8a0b1469955778be217cc37e831f0e6604046ad55758be217cc69b8de305da3564ab9c109020155c62f887230df9557eaaf8426aadf17cca47556d8e0654c2ab5d5511ac555a62f8955d8d6a5572ab3c5f10d6a19ac380556587420e32ab1c7310df9558605e86feaabf172c2e4955ea8931654a24555f867e0f8aaaec6710e01556e1a98388902f210c40b55598b9616fc0dc55578be2114439286fcaaab051ca99555183ea346c15d82c11ad235b416c8d852aa235b2aa9c7030df9554616b82d31a7a3594aa7c6712475553601a81eaaa9717c42f99546aa9317c42f982d505c2378c6ac9547817a019c0825491a922384c6f682331b2d55162d68606aa8716cc3ce5491a92237e411b8d94a92308bc11e8d9e86e7103420b8b7286e30dcc2b88370a48316bc2d980a6830b0614a4840cb806e119c92080caaa8301b40338500aa7f196c15e86d8aa7b1abc15c925ca3d3191ca9d91e90d954d0635486710e4e4d02a9dc03523d554e6255924caa6703740da4ce78de21ed266ad53319aa144467355358a3654d2a9bc50f0a26334aa9ac5150a3a333aa99c50d0a2e336aa98c6a90da154be27f8507021e14faa96c6f5090613faa95c4ad0ca6011423a535b8b5e4d6aa94c64f0cae1e52095c59b0a2217e205dc12b0176009aa93c59b0bfd4d762b1856f26ba17e2a92c5150dc6548c3d885650ada17e4a1084eeaa4723b44778805266613bc2b185f8aa431b8c92c8771281d4ee60a485ed0b4e157499d865d277206dc0698473013620ac0c6551f8b361474a34551d9e6e4274157915aaa370a0414380b705a1546634b879aaa2f1abc32d82bd0da9545683b901b0e2641c2a7bc1490ab94496462889e9d2f0c9c2274e839d2e08cc113823f1d053a5ea7b823904423a5a88ad115224a457aa7bd4f71d0d449685482ab1e79445688a90bd05423d4288ac29f054a3c8a84ad095224a42dc1459158a12b4454146829f2129445685182932229544e02080a6a9ff53fc84c8f35055644aaa7fd4ff05320a4c79154ffa9fe42f2a88c3672a1f04b41a5550d9e1a0aac7ec54fbaa1a53ec79782971e2d53ee14e94faaa1b3d3485c8295224d542ea8582990556425aa85cf3305263c7aa84c109022e14028a0d1af22820a4c86b5507aa0e542489682991ea5542614d82b11e61541e8cb911f053a3d1284fd111213e0a4c8a955058cb60802a81d5012a0628c428d8a1caa07147428b8a3aaa03292c5168513147d53fe7a88295225553f677d82931ded53ee157908ea9f31ad414054f7845a4202a7aca630a36296aa79c04f004d13ce27985b50bf153c634e927ea9df177c2fc54ed8bbe146c2fc54eb81f203dc01354e983c6078413454e78c3a1beaa72c5ed0ab54c1698285faa913522444d54e38bda4cc20d7c3db07be06bc14154e18bc217e2a6fc7f1027553760d281ba90df130c37184e510de1ec2a6dc5c50b8e0f82a6cc5310d3a12f2a6bc58d02d61404a6ac4cb004d534e2d184bca9a30b5c1729004a99f104c43b54cd808e012c2ae4b0b8bda053c58548778de211ec2618876a997067c0dd40f1a96203c2a64c64f04d112fe90d93b681e303c40dfd4b103aa074c0b584be836b06d42e381bea98f02cc07f54c581ea4f3e090812301b24f3aa61c8431025530628a9468a97f402c80783cb1fe552f60d581d2a97715f42c684baa97312140798500a9330274a4c52cba59647baa5bc77109f94b962ee92e4a76b03649da54b58ee20dd2a59c53102494f6e0d393daa963059c8a854af833e06e2a56c681295701eca54c7e11169529e26184f2a4a305ac92852598a32130c23d9258a94b1b043d65457a8ae072aa51c0dd05a1528663f84c319094b469688556a93f09fca49549d8d921eb2a4dc2c9244e0b42a4cc69d0a6212e2a49d4932936526488782ab1e55526e14582a1053e3cbaa4cc293052a3cdaa49d493213a3c4c14c908aa927524c78882a5211d525e14582a3053e449aa4ac293052e456aa49c28f051a3c5aa48c12902e1523e2098417081a2e0a901c15724054d5e0278476895f4d5c3db44a3895e128c2c8548d8bba155aa45c5950b32165c5a4548990d61392a43c293053e4462a34d4690bf152162f9842aa907056c0be4e579ca61e9c72b548188c61552a3fc57102f951f61ef920107b551ee0078282a8f30afc0c15405816e5012a3bc31505a151d613c8636a8e71244832527f88fa148c25e446d88da053c93f54718d320ed4a27946f8f2e162c3b284bd28a7514c25a546d88320cfc9a4546b87561ddca275469a53222629cbd3970791519e2d78699096951963378216a8c74b5c3ff5461801e028aa2fc3ab26cd4b1e2cb92c6a8bb1b943db545b817a009a453c0bd114d516620c877707564ac419f879b070a0d8c1b0804d0caa09241005457a7ee13d2a2ac0b705052f4e5e987f4a8a7011423b545188be1762a27c7bd26155136a068c2ca8971d943cb54498bba17e21c3c419067e4d241c35443881a4b7a1c3c3ab034a106419f83df070a0d8c1c387a304164caaa0dc6b901820a0a958c57d0af610649585415905a23ac978540d833a103c98f54058c3a0a0a61cc657186b1aa431b4c3387ba2dd2618c87b185f4c0457c4c13a482) (ReplayFast.packedGroup 6 0x48e46dc87372b0a55bc6f9821b1b3956060038e252afa0e9cab88e06aaff172c2e493228ecf17ccabf8429074e1d9a6dccd9b1be2086c6dc4767aafe38f42f9842708520cfc0038d730ece0d7c1b18e25056a35b43c1823d1af91d9e2f98429084e0cfc2c48587071638f40f28279000e08642c285772b0655f41b09581104e0c7c3a487450ece1d8c3b293571a6212d410695892b17562c12082351b3d562e686823719f5562602080a4ab03001c2f98429084e0cfc2c48587071608646d38237046a5602ac1c1e5000e08642e485870aee07fc1ae87792b061e6aac3c2bb037934ae0198d2aaaff36342218d73000e55fc11e823b04460864ac08d64ab0b37243d38dceab0719bc698558199f255446be557f9b1a11146b6557da9225604abf8ded043a08d4abe5581a92208646ca8d97044608ec6c7955119f555fe10c821b045e08c46da95511a0955f610c94911b5a5544681557980c2084aabbcda71c3e086411b821d046a3744abac211041e19bc0308d0caae308646d3821b0462374468a956b80c2083aab3c3a1069a557e1f1842aa8ef088c6dc4e578432381c70f823b047a088c68a8e4b2aa23742712c007057a0ad4a3b8dd11cae0d647038e1f043208ec11e8d1500c2084c3378e4a9a1308646f88e0f047608f46848e252aa30184a95c66f0425395e72b8e30a8ef38c470382231cae0d6470f5239a47251dc6c782331b8951de113821b1b3d48e66ca8df9044236b2003c007018a370a728c05500f538fe20b841316c5386620b85f3081a2d926accd591a860bdc6f14d5985de0bb46ac44078ee2101a6ffc4890a6937962f983d5084d33d62178d7285e7379467a82e305e533d667a8df29bcb356471b82e11bfd376e2cd8cb49b87172c2df81ba9b7f1784a064db188060ff41fb8b829ac334ac4084d5f8be610a26aec0c5037535266bb8d6d086a35ca69cc351037934ce2e585c90b0e16242f983df071610a2698c213003a18da695c7eb01913486106838a9a231774a064cf585ca0b7c6a7954b1b75208e126866980c21566338821286d717c42f9810d020107ae1e6836b066d001eab59551051217c433482fd0ab2001c01781eb1026210c4118cf505a234dc35795711a66190437e87010e061c9c3318d211a6133d614486690ab2001cab5802f03d6202c4109551104617c467a86fd0e060c4c21684011a21348e02b82069a231ad42f887010cc61bf43819567016e1bfcab48289005e07ac40988431a21348624986809a230afc2c385890be6344421483d51a2f0e9c1c54d119c6a38cc323867e99eb15646c248278bde1f0a411c2fd05960b242f885f3104602cc08280671aca0b4c6b440078ab219a417e95510be217cc00382cb0592208c05987d3020a340403382d319fd208e2f888232472209c6a182d31a81209e16b82dd1b51208e6f182d71ab11f4e2f885f31a71001e2ac8669000e0afc69b8cf50be217cc91c8d2105ba345c05e8822800f156433482fd2ad6554414485f10bde0b4405b8d2b1012203c409880b102a209442087d31042348c0038d111c9e356c6ac82dd05c2372c71b882706261c0c38987151c8e390425981150a79209e2f9842d086a10a41be8e18800f02dc67c86ff07861ad42f887010cc61bf438195691ab6001c6a08dc905c2191c6dd83d51b62352441383371aba185c3a986cb1b9e1e7c6e88dbf0e6213546e14d498be60da4214842d07d9001e1e182dd05b6353c1ea8d491abe081c00383349abf17cc1b48429085a0c4a6adc5f10be6208a691c5f10be638b468495691b720b746a6882380ba04122acd56b0cd2348c2ac88229a5707640f781eb03da49dc01c86410c8e34aa2acc2bf0ab20a242f885f305be0b941718d5f1ac204040858d5b062535866ab87090625357e2f9842d1abe35346a08d4f086a10a41be8d4a9abf552c6b24d5b8e1e1c2471f48238cd2208c6914d3b8e1a34be3328680904717c42f982d905be0b946d48d4300ce02cc082455983b20a24411880d03de07ac0f6802f007218e4320864b0c8e34ac15f82d91bb6357c6f2855926ad34ae6b08e449a4719a417e955105920b7c1728d212a96345a68cc5ef076a1f0a334d56b2aa20a242c285870bde16242f985771a4635b468c8809102620543e98d5b05720adc69a8d2b0c8e19a469095691a6e1a9469d844508520e0c1be835f06c21f0c69a87030e921b2c69884d50f3e34ba334c2b70be217cc3348d1700b20bd469b95670dfa34cc18e92f706d210a2334c2b70be217cc05e8101020a0c6c18f805308521bf41b48d370cd2081a6adcd6d1a4617c42f98d5b1a5a37647288e3705e255cc6a74e518be21bf43998e3a9ab717c42f98e3d06360c7422281011302379c1788d5a9c7b17ccaaf84289a73041c0804d2780c2009a691d5510b9617241f78d2307c20f7c19f8d6d05720adc20b84130be62d8ca3b84011709348eaa88d231a4e0ae415b8417081a17cc5b2840128ee2e42693cd231a4e02dc37f8dff05e70bcc6d6954b05ee3512691d5510be2348c1658dd305de37fc37e87251c0d348eab595751a32204c4218d2305de191c69c8ddf0e0a199433f4d3985e60bdc6d48a771a85348e1778d23058a378268cc1d9051207bc0f581ed005e00e4320864b0c8e55e46b082c51a5e33d468c952b1a7135866878d611ca2)) (q (ReplayFast.packedGroup 6 0x7c440887e11a82124c6e28d5305ea391a6a0c5f10be62da45ff807b01d6015c6a04d579b92393c17a8d569a1b1d1439d8cff9b4e394c1568e3099f733ec3a28dd11b4e087c68a4cfb99fe363c6cf822d19f533feab28cff04423432ab2c21f04723712aafd491085a001c2e585c90be60e9c2148211041e189400b828307c1556603080a09be337c4a48842d24720d3caac555b846233e26a2cd451ad948e62e585c90be6383c1ef4e07a922370c00385cb0b9201241a68201280a0f8a6f8c0071be2381c6f883a7292210b42e585c90be61e3c91c834d1be55546a61867e9be3001c1e4955107d637c2aabd34b0879554600383010791392e14f8d629c0f3744703821b044a089c6d38d151b9e392aa48c42d0be6109ca484d9b9c5237c41518d9aaa97177ca064e138e8a209a6dace311bce0a6c7294d979b2e36d46cf821d1b8936d611582371b1d365e6da8e130442365aaa4c65f04015246a488d78aa0b0124a8255258c3a0802a48c42d19ed33d667a8d78a8ef36a40f8533b816e09fa72bc6551c6701241004e1d8be6239470e4e258966029a70ecd090851384668d8d63055635da707c37d0851380e33782109bf31d4c19d4df388520f7a68cc0351a3137b600b82829a6319bc3278d30932b265c4ca92b49ba706749d04dcf8caa0984687c0430401095612a8d0e9ab7356c15782ab1c5136e619f84289a0b562c6cb8d050472384a6d6c07b1b531f844084d5b9b360ac46d14d4d8e7e0caa6a5c5870bde15dc3e187450f35351610c8d63043608cc6b28d0f1af9350e26195249a7300d40578d199ac207ca68bc0d7004d343e3378d0b80c20852684c5870b120e341c58de51c7933de2069568930319c4108476781ba06ea227c2f11ad10bce10c8d4b1a7e08dc11a8d532aa233da170c4451b19001e4c08d6d000e0b844c082f31b52113c6b282231ae5113e68482f30ece113c0038d190742343cab84d09800e0b844c0876705e636a422785cb0b92340c6858d091a82088c10d956f1a9634fc1a683de9a17340c7088d191c753426179800705c226046d48d030b9617242df956f07be0f8405e8d5b1a720d449984d038b0e1624ab242f38be21d9c22786fd0bde1f0c179958d1a2e395471d82ef1bcd1d9e4c082e1000e35346f88d091a06345c1d387669a1337c468494771c1d340e4c08df105c23534003821907421d9c6878db90fa7019c1074767800e172c2e48e212ade0f7c1f08277069a552c6ad8d38889f260417080070b9617243b38da91a06113c6a082230436352c69f83a1069a343c6a783df2add113e681800705c226043b38da90b96172422792390fa6350c1d0834d1a1e0f7cab78d0a9a1f0d341d085cb0b9217cc221842b1c4a0f8a3e9c007247207fc0fe81e10be617c408082190b9617242c285870b121f4c6ad805d021e008c05e82cd0d9a343c22495570cee18dc6e785c90b0e17cc3bc8759068e10aa687c5850b7e15dc1d9835906ae029c99d84770969113e2f987671302172c2e48d0f0fa6356c05e82c9059a1cdc2289567089d343e681800705c226043b38da91a8a374c39b8ded1b5a56143d382251a1d37b60038d391302172c2c385890b7e0d4c1ae838b2b0e172c2e483e3290a11226e9c0071302395a6e7c3530716557a6d6ce1d0446373a6a2c00705c226043b38da91a0634e41ab95589a07001c17089810ece36a46a28dad1ba637cc681821f045236546f683591c0e380c39b87a71bf937ce4c082e11a8a1f4c6ad80bd059a1cdc7034dd39b5a37e4115822d1bda340c6ad8e07017a110c6e982e71be536a66b682191b5238cc6a9866f0422084c1d080611a9608ec67b4e33843208f411f8d4b19ee0e84ab54da98432019c91d820f0cde0e846be823d1ae5350eac795751a191d9e4c0800704321d9c1798d171a865634a48955b1b5248ec33786710e9e043c68582e32a91342e685823f1c65556e16d8e3aa923172c2e482f31a2e56341f08d431302001ca488da9044e560c3e982cd0e6e38ccac08ddea92308642c385890aee019c91d820f0cde0e9ca48955b0f35563e11f823b1c2536a62e585c907c236a4ac08dbaab1b350c17980072a9602f46ad8d391c4a0af4ac1958519fe1e1c11d8db4ab07088c11282271a0a1e3c6864d4385e6345c4c080071a86560caa580bd1b5a356c681822d045237e43c78decab0737cc2e585c91ba60f84ac0c3c72ad310042f984171721350e4c08e069a2f161c2c485f3085238f46f2954b1a2d34e669c821b044a33ea69cccff0462363a179c98105c2001c2f98d4505e610a42138e3d1bca09e469c8d4b2afa34ccac1823d1c4a0d8c3c18d529a7317cc1d384288ecf0b842f985f10ecd0bce6a28d4f1a720b6c17995691a8134e66a782d51a85260617089810be617c418f876693030b842f789810f8636324c0c5f10be60c6c3b3c1011a790b863b382e11af10d6e35286ca85c30b843b385f105ee0d6c18e898086b717cc200840d082e104c5c8957f17090b863b3835b1a720b8416b8dd89a7337cc1768dd286b70d6c1d3876706b6001c2e585870b1216fcabe8389057634e21adc0070b9616fc1ad957d057606eaabac23d047e3412708c2191be63844111823b047a55d21adc35b2ab155d6aba8dba86b756043b38d19000e08642e585c906ae0d3c1ad83df1152) (q (ReplayFast.packedGroup 6 0x1214a6a48d38986234a46ac4c30bce23526e8c1ab039d372e0a8855c9b930f9ca524431a66a10bc218900c9b8b101c4f54dc38b3a16645214d91802a117c3178633004a11743148621028e06d40c59439285654cc0898107022a080436c8451089214041af92d325061ef4a8186f70696368c8d390cd23b20f5489e82931b2136ee1938db58f7a11426d3c0c5036936962d294e49b47368c36086c913a9368e51d86c3136d36760a392829b374b5c3d44d978ee21b04437c50f10dd35162f68d449b2b16842f4855a9b2326fc37189d49b0f1e942ec4d85828e06d26c0d1d322e21c248ea4d7d8df2141a69ac2590401225e7418d35112e42141188e9c9af7116c22e85b1097535e620792b89acb0c6c2284d638bae17140dc4d5b87620c8c2284d5983d253ec156950a87af0f5c2ec4d4faa360b2a6a6c5091a66352e6a5850d0a2e28826a5ca330a2228726a2c5a729ed35062ef850d09865224a244d3d88b6117404d85b1096d34de29880a09a6b3a0c75c90a3043e43b2699c45b08ba519a698c25b1cad34b62d9854908ba1ddc0b285909a530ae436a4d1d83ea0c541374d1b9412118c5084d0da4460f7a682c1f506c1340e07784cb0a0134062f288830aad33fe291922899f317a42ae4cf78d22509a67ac6c30e3920862f595448cd303ac54a4313a6064e420d7ccf5035e33dc17084510f7a19a46b18d6d1aee07c400386d71b02191c0f6880b0f4e20846c383130f061c4c6be4cf7800e19a417083b1079233d60d78d0c8cd306bc3348d632ab635b2334c2e10cd20e840d78d448cd306bcabe45bf801a005c070444f9b36113c14f82ad1bf9113e6ca82a71b450dae02582f78cb211da170c00703e2024c0d78d6d1aee0b8414682a71ad2354c6c042f39aee0a9c6c042e19ada35dc1528d1a835f001c2f885cb0b9206bc17083ef07c233dcab783a11a060bdc17983230dfa3562179c00705c2172c2e481af07de0f8467b956f0742340c17b81e30b0e16241c4834319ea38641b582f305da37546c882351a8208dc6808ddf252a34c21b5c2e10b9617240d783ef07c233dcab783a10b0e16241c485bf06a206e217bc5f10be60dac08083211c320bdc91d8a770c36080468242f78be217cc006800f02090b860d78d6905c206bc17b8d791c7a113c67f8d3c889f113c68d82991aed113e00385f10be634f46b9836b020233e419083c9048208a46be8a771ac90bde6bc81af088238f2170c2f7035e001c170844f0cd10b8617082f7035e55ec6da46699bc638b4174829905260a6c6e58d371b4a393c121950485c306bc3348dd905c217c468ac7330df919a60d784451c790bde0d781f1000e024c17b8441088a19a472a82f11bcd2a3e33782430caa2a3a334c5f10dfa0c8c39783c90cd234541748dd50456377a334cd970cd2341268acdd10be219c468a42f7800e06bc2f88dd905ee367417882e91c6e36ec33882431a2b084c380800d2a490bde0f4800703e2024c2f882f105d238dc6dd86fd0ce20c8c397870107924a544c083a11a090b861788e36835f001c17082f71a2a54f4357957b05020a0cabf8017035e353c71b82f51b76085c107861b06461b4a0d7cd1505c233d4003957b0d5e0a042e481af068e0a0c00780231a3a02dc7084d1d8cb6347412d82009a2b0b842df85cb0372172400381bb016e09fc1ef83511af2363c67ac0070be6105c67a957f06e533ee1a883de99eb17cc2098b7085ef0b840038cf5246633fc6bc8d8505ee34f267ac00703e2024c17085cb0b9233d41ef83471a2a1abc14180232af633ec39d8e111a3b1abc0f285850b0e239432d86770c6d33ee17085c90b9633d41ef8d152af6001c357828300460d1c0f285850b0e0cac67d865b04b618dc47286769a2b001c0f880931a120d341a98d4b1b1933d600381f1012633dc1408d2d1c421abc1588e34904f09fc140800f2a490b860f88007104e23941708d15088a363c04942e1904e239400382e103e2228c3578283002e02dc107841919e9345641388e505c207c40038da71a3a024c1e484411c3e55dc11a84191a2a4a541404d1d904e23946c74827904e3632684cd5b1a5234741568d34904f17cc22284271bca209a67fc5f10be655ca413c5f308520e9c69942e1904e095c1708e1c904f17cc41382e108520e8c68448278b0e15dc125824f104e11143ce482783e2001c049882719f602dca3c8cfe99f7001c0f88cf59c22024a413c00703e2024c413873f1b1d07c600385f3085a370ca4881f11af633ec6a68cf5085238f419f8d09041202dc141835f0c5e011c6cfc141004d33d667a8d769a9b07c46c68d49085a352c67d81f11a92090ca48842d06a634ca67dc1f11b1a35246e1842d000e352c6e2842d03e235246c680071b8635347098cfb1a0935360f88d8d1a9210b40038d4d03e235246e18d8d085a001c6a58d9f1b8b0124aa44d9f8792363e6bb8d81055a358a6bdc5cb0b92355e0f381e507c5354e05b94789a8335046eb82971c51350614982ad1bc134fe35d86369a1b35b47258d7683e352440f883a3085a172c2e485f30b7e10a41ef834f037107c66f88dc3085a001c0f88cfb82260ca20f8d55f1be2370c216800706560ca408b81091c0e33ec1e48d0d1b1a1cfc3998d5703e2363c69f82f51b4907c62c28577097a191c6bd8cf9005e) (ReplayFast.packedGroup 6 0x594e2189040aca3079c0f283daac9f0ffc9944e4b828e392ab26c31f05a1592e29493e0ac9311ec2858496ac8f019c10a56458cb2195c2ad54578a2611ec0759456ac870374b20c1f5062e0b42b1fc3e92c7b1b0c824563b8a22338a6cdc6c10a3617e46cd889aac7317540dd545788161b9ca2b53e788f64f9a8f4c09d0d3a526419291e8a6bf17849af5495a4f25252b1bc31b089158d60e584c101c603ac71a8ce4a9031784a4054a387ce0fac54641ad83ea528a098c1ad026158ce21a904ea6370fec0ae931a919b18644665525809202dc15d9525050538de2f68e36ac630f9c82748b7916e4ae4544562f8d921b0460f52b3874a4acab16c27707c558ae19f835f065e07d419856298c9a07cab13c5eb2661365626f8d950f514cfe99f81c4a85f142ca1756258612298ab11c5e526494c4698896218bc217eab0fc3ff06124c6ab0ec30f19e9586e20184fcac3314c43a8443f862210fa9eec50d27b90ede1db95bea7cb17ac46d53bd9a8a4f942f6814927794bce0a392f2ac2f1dec9e9561585765662a6ac09501165352b09c65908dd58362d8814908da06346a2845b2c195846261847b0a1603ac278530fa61e10dab07c47d0a4a3952b06d21b277152762f383eb2939582e0d281bcac1305941d28190ac0f1304445560582660d9a266c6b90999580e19f8d04ac0317ac3b355ff8ada4e52afec5a908fa148425b527988ba49e2afdc33f07460d8aa66c3a324a933e62d094cd19f157e61979018a8a7148423e85a928a64b3aafbc6590c9e12d2afac75b2b7d1f6e3f387daabe7212421e55f181ae235aaf7c88b0ffd52e629494b89b2b11843ad8d94abdb0a2c85e45b5874607d418b85b4abd7130c03f55778bce55daaf4c3050612303aaf3c531023d5796185843eabc7179c1f586c9087219b63368846abbf577c0134db987c636e41f0483b8bce20eaaf0c525240d4fb628780eb27d9577e46b8209010a03cc242806ea7ef143c07581cb27ee4fb2aeec0dd062e0b22aedc12509f6046aaecc673042956b630d95ac9b0f18cc317845f1b0d35f6314845d0c5e117c6be55d789761ce425b55d581ae0cb2ae9c5070e621402ae8c5b10149573e12c95a8a967026ca5955cd882e415aae5c051284957262319060ab8f11c4237924d008a194c13755c588c62cc2ae1c4c300fe23a2362c6c50e415706a0a841506e956fe0fa8366aa2354441b055bd816603ea9dec04b03790236a08808d04dd4d36107821100d619ca67cc5a1269a4ef467c55bb82a206d2adcc0c1050d56de14f90da8b6b0214104826489d307840f282c889c7138c2da84e8ab6b15ec2be838a87a706741e953bb89524eeaad9c6590d5a1b42ad8c6d720f556be35786d0ab5b1894368558b8afa15ec1c590852b1556ae02e80a0ab4f569c81c55a98cbe0b0471955a79f7605dc73e525fa4be0fb2ad2c2c30dad54de133953704dd568e32e804b08ed15862f683590ac1568616286d68aef15dc2ec559f8c3e18b436847b78986143437895230f6d567628694eeab3703cc0915599816e0382a0bc0ef282d565e13b83e0ab2b1cf4090520d8bda15869068560ab271d6c1998362ab2344ac88c829f2131563e2f685d8ab1b0c9c224558b8412009aac3cbcd11b15046a08826e907755dc1f48273107556163668636a82350440515583834205a2ac0c5230e9955f61d08836aaf71d6c343483b90760f42005d4df001555de1f4949caaeb143456c5573a81a2952944d429251155c6980938eaadf067c8a881d3016604a2ab4c9ef13e6009aa0cc4bb283212e2ab3c5b12641559604d8609828e1822aa4c5b12a91557e32c93569a0711f4681555b88fa3952aa4c03f08920e34089824d2a8b018405246878a2e118c34385f8aa7f140c283847d0a7d54de03082168ac349342b0551b831a21f2a81c1e106bd53de28b8acea68f145c9a354e589023952a52c27307a1525604384bca923177c97643a987520c8441b5481a6f651e69a992ec8ecf06943b3484b918a212aa33c30f087950c60ab9318a85750cc9468470a84f0f9c9b147d58dce4fb43ea871ca7db1b9ca535335a61e10ea967c5a90a424b6295cc311061e0f2294cd2991185372e2f585a11b954ac68528755222d4a5606f928d829a06d293dc1a301ae06ea918c3a303ea0992914c45d0a92164206dc5df0bed035606a80db004d47a6918826e905715f44154131868a057c09851d58aea160c0c7513d8af650c2876c5c50bae06da76aced5237e08e4860508583ce078c1c54e838bae06ea72ac4bd096e394e32984769c9f06840f3834b0c66486a040c51b0a1e2b6a03fc5410bc6222a000c07f0002020243ac6e30f6e21d4a534e4b876e50aa723c36706be1d5c1a5496d92da25bc013418d82c6022c0c64e3d8bda069471bc151037138d629293ea9c5b16a429086049c531b043648b809c430fdc1fe8a9c9c3f1b8c287871c9c3b14a430285790afa14042ea81ce82d7178ca40412982d604a40134e19855e47a2709c5e7294938460ae93ec9c0f165c9674d298d5e34a268ec3b11a393356a9a8cd49bfb1454a9b4df18ee24a326f3c6af2a7d1d5614594948a8b15143aa418580be06126f2c0bd04fd378e1d092b083df07640f74de183ca49ea6efc2b9114537660b091f899f3168467c4dd788064c7a6eac5050a06))))) (q (q (q (ReplayFast.packedGroup 6 0x51c99bc3bb261919463288aa707fa4cda328c4010ca15cb6b798898a66f2b7c2f08aa7271e23bc99985fd2527146c56946518eee10b438187c315be24e449a9337156a0694b9681652e4e0ebc94996ff14e21944b69833f2cce0e2c54b866f244a09e4995572d95be297c2ce96212e57226498092dea66f2b7c1f3971d266d5b4e42296d326025ca62b287b2ae4f107c950572588464a8290cc16d22a1022e0b1808b24315c8e3fe8a70ae430e4c97452a7a54e4e42b8fd1b3217a0a5c895571da602510a9c6d38d1af22262b8dc40714e15c662019653adaa4e6aa1bc50d29de50dc44c4431aca610c4219902eae2f19bc91d4d3f8a92152c2e685cf1a7d585e26a848f08cd233e14486d48a3f154423488cf0ec113b638384ed0a3d0f36a6f9041078a0f347fc550b8c4a1a82a7dc1650b62585aa6fc3c507963fea10ad221042a01ac2c85253a4a610a2788c017001e0292235c017001e02821add4fb2a160ac414d8f10818f1c241ad400b8aa20764324845529be07cc00580c708d604eaa6fc55129be203a6d4c0311b5201ea19cc36d06715c561c99344a9070e4ca41571381d605740e447d58d820c243ea41a7834e073a73bc54f08c650ac73b5687829a037c0de4e1d8a52387261bc18f186e062aae0c7712b8121d6287887488d75a1c2354139824e04e2877c21f046243baa0cd59b283214fab88cecf0922468ab7dc023002a0382010c0210026038232ec65d2815566e2d785ab0a7d547600c801f01fd36a66d481eea3af1494acd517f8dca440a691d6fb2a390ce640a88251a46184c19c40bb8b660efc0c9818f00ba010405d5179a3ae45fc3859178a3af1c3c38691d6ae1f0154b86c02b00f51a0631d866709261c44340570b9f960a2c7fc4f17817a0a1a789cf171e25232e0b08d850c1248ac08388caae1317aca5746b78d6e0a12a28c5f3033e5142b83c14501b206d2b79c87126025bcab82c4030f6a0f749d041a18bae06845e346eda60221c437886ed0f615c0e27f8503090a03eab80d1e7002e084ab7fc5b30f315bf60308247014d54767e28fc9047a3f4a0e9c19f03a53c5e78b951d053e0a847a6551d9e2e3ce4155951c9e2f0ab415782a31e6d3c4eb7e8f171e260ac4a8e4f17854e3c5ab7ed0a51e3e0a9485c56fbadf608cc1179036adf7405c11b900cadf31dc41bb56f78d6e0a02a1bc5df286d5bd6200945ca6530fe499456f389ea5bc62b687b083ef0d241bd802703ee09a270ec0f51c3a170c2e385012ddf16340e7540f8392071c2b785710b76503c27b510388260814881424586fa0912b76c49108cd0916122820ea3ef47dc6f856eb877e550a9a2c3f126895ba6299860aadcf1abc92e56e5878610aa126c193089201841268212adbb100cb6e56e382ca1ddc1d79084a71b06749c685feadbb4c0408196dcad0b1b8c64b56818392071c2b3968089e7200c27988050ac613d2adcc5e10bf9393e0d28e4ea91b1654a4654cf8b2a5a120b5c59702d506362d8818c8d731ae4adc53658b3e4d92a38c5af28e1239e24488e69baf17846eb49958132265243bc50b10ed2c2e3b894ce897f2c2c25f54d782ce535a9c5c25f27154ebe2cc93aea59b142c9664dc98bce37226bcc19d2602040c6bc56e188061b8cb6a56df8ce24a5a972c13325c94c76201931cadbb482c0e456db8b36165466b56d98d361e72b6bc8992dab4c043da56d3880621149a5930124153c5e1548f16ada31dd43ce56cf913217f2b66ccf704dd5b2e347879cad934d4c0bd56c78f421e8c67b92230eea1e6ab62c69b04dd5afe20b96beaccf0facb3356c381d63212243c3a7090d5a8607596a0ad831d6c46356bf99ce4dfc47785672d7b4cccb10537f99ce23bc075937ead7703ac70856b18fea4d44081889d2d615ae603893d089e3508427856b7872a4daab5ac4170dca1ed447796b3a6664ab4b58d2ed0b6e4e829d8d30b0b5e4ec2243c77706c21e5c3cc86550afa16bc1c5938b090d5abe34c84b8a9031674a4051f7a3ee23ba03bc077026e05eab56c75d0ebe224ab55c41719cd5aa600e802308ba03ec28056a782ae0722b52c59d2c415a8e2f0859d260957fe3ae875f277d1bb628695fe81cb039437693be9a071494681561580925852b50c3ff03915a7e1d1969d83ea0d7ab4dc3a304dd1afe35f86c7277d5a6606e960aad2f102c62c56958d921392a28c54928a15a4e14c9118ad2317843d6568f874a0d7a0e1c1c3023d5a36213838cad1717843d5550383ce540a90ec08b24395a262f09621242a1eb2b43c7f110b15a162ee8552ad0715342a5834a94bb03ac52e485590aa22c2b3fc5ed2cfd560e0a095828f17177c3c556818b6e17e2279c8030206201444c84f2acff0544b05567d890622b2345c68b097159eea10812a978f160c0b18bc6acf30f740e547b78bbe1edab3bc33306f159d61e59000ace719e438c5671a7da319ab37c1330aa9596e062965a935314644d4566d834a355a362c30d0d8959ae14b8ff8acd33f6410d8ff0ac6758cc81f5667861e10eab32c51d0bfd58ceb19901ea83b11eca93889910e25072b31d44110995716ae28b2cacc33a047ec821f1fe104c609f8130acbf213c9b8565d82ba0fec0e4446588ca4efab2dc11b024a038c28484f0acb3449438f4433885e10cc80756578a4a0482b2ac0d92519) (ReplayFast.packedGroup 6 0x31b41f3819d07ea27c4593932d26be1ffc645888b0bd616ac3028529294127c60c98c6d2e5e55547258155183e2f94185933e93db17ac2d586051f6e06ea499d3ab1265064e4f6875b25a6322c2f088cd171e064c593859d15565354b1083ef11364d7c96b819d0f52318463f8e3d2c5e3224972953293db23345c78193164e4b4c645859d1556055c4f889ed1aca588444c889d02064d44a6a83ef088a4d7c6e981c90332066c63080e31c7a5b0c64484fd2daa0b94073876f0dba1bac80e96ad2bc21f3c03b8c76a9ab0ed44668b8f1556112418d8c7f0dae58bcae64d65876a2aac6b28c7f0dae58bc83d545f833a4d7a9dbd59b0a01233655588cd13de27ccb2a80f0919b2334555530d8b5e4eca466c9ef033e48b44f992d319164edc6448c7f07de20ac64280f52456059c9da94cb036a170c099933d119231da415c5df0a1a23320c9caab13de27cc1df8d85010716cc06980d90326020c95a92e102be4c320c9c82b032551062d784bca84713ec37e5407881a105c5b253a983ce078c1c251338c7e5bb2754d13309223aa299bc49121854c867f9900f05263f12974c6e52e7a593a95bc64f0da14a9e1f39736827f057c09f9336a527058ca034a71847a29c20bcc1790bf54a3e4728448915722ac3579291050948560b0922aa17305941c68193031e0184ac448b7828a03640db430d916e024c53e830d158942760a39422a11f058c4c14bc782be2f1a686c749065d2b8637286f118a12b7e2f5922e95a71eec4104acb8d421ddc9474ac18212073a3aacac1292e1d548874ac1a13a42e4148908e956b05941d993210c1236142bd95488b4f051c6c286092b9e0d7a0d0c5a70292538c6a28bd10bda062c0c781b5290a01140d041a98352073a553c01106952a5e013926f2b2d29c638684350cfe0e7c41a88b294bf191c157953a927321c498096f1272924d62ce84fc83a305941c44129835607440e9814d2ade04a40dd80bd29b5194613b8026849b0e243bd824c8c0719443018ac1127224d41da8a9708320cfc3bb92fd275205945388a5f156a22649808ad308320ed49c48777067e378ca2f879d0eca06943378d0c952f180c56083b50ca22a5c56f8aa70ee22b2c52f859d15c230dc538841509f930de20d844c95c32a5c56f8aa71596297c2ce860315821dc43de8ae10bc2104c9499468959719443018ac1127224d490a8acb186d345e28d85fc986f04c42d983b5028e3614304972f08a244f4131803f00be30dc013944f2ba92b2e90a8603158219446ec8a71082a04c43b883b5152e2b7c49c89350f7a1e0c57085e12a3e2b2c34f808b028e36141b38e570092345a90ac603158219446ec8a710b660ed454b8adf0bc24bc447492d72e5e163cb75879b0f7a1d6c57097450f512b4e3de8af915c12ad65698a9729222b7a54bc60325a62b02328c60315821944b9a4a85829a55ba328ca8515c22ad43288aa7272223bc999971b15a653b42ce973114bd2a1655a8651154e4e44475882d0c062b0454b83b107662a1452f8e3982b65ada54bcab50ca22a9c9c888eb105a10243018ac1152e297c0ad96b7150a0c8c6da4651956a180c56097230ca2503256cc59b0a2e55dc90a94ee817702ec0ea4a978c062b046c28609007e051c1d98ab5127224d42d9972f256e057c02f8a71004e067456980d710762a5a49bce39269a4412499c3e92949233637884c32a46339a328c5df15a5180e3018adf126624dc56c8ab5254e0f9c466865114bd2b663018adf126624dc56c88cd14be4ba45538651875e180c56f840125861d6c49b8933119a297c3288ae10bc21ddc2d9879b0d361a645428acb060a166ca00d66308754d162b29440919b10043b0c5e10b3a17ec27e889911361dbc3b6930125ae1ed43d687ab0dd6190c466876095b34d145538ad925de29c256cd345154e0cfc1f58a970802180c3288ae115be1784b6996bf15b250042fd961b11321dacb6e96d501c61b7417283a726d210f4a1f8a5f072e4a54542869b03ea0c64a08543f874e051c0b285b306be06441c581f503fa5512a00c5930b3a166c52f8acb25e61a6467f927f0eca025423b53458802180c3288ae115be178449c89350ee24bec27e88ef0b2616742cd933314be2b2c2fe83bb0262051c34c92b714e22b4c708957501c649fca6a9400a5d3180c56f877125d20ff427e838f0722166c542943f1595180e2f5934514e2100c2d5974111da23143018ae106121b9430285090e3a5d163608ad28c0717ac3dd86031042149c52f8ad92e87055c9bf574195f2339c5708ad90a4e180ab9fc3b903ea33dc133573dadaa21129a2d345156a5cf49778aa6a5fb1ddc97e573d8b565cf43b89345156a06ac49c89352e7e0fac54b85eb037249ec0dd929502820314013812915a648ac2f386c101f221bc56c573f87fa4e3c478884f2e7e297c1c98309086d5cfe9a293e515695cf657092dd8f764b72b9cc06d04254d1695287bb15c2510c47492d71b922b4a953caa707e20f9c56f85e12e2a297cb9c92a7268a0e44542943f1596166cb9dc3130bf550fe2d985e10d3e027c9c792e311de1d6c9999281287e17f2b8ac5e10b3a598cb8a573995be2a9c1c79345109a4cccb10859d0776297ab9bc30907e610eab9ad2d315bd4c266c2972f252a035c98457338b5a4f82b98c1612e5f)) (q (ReplayFast.packedGroup 6 0x198491f8d350432096c1218e75208e3f8c3338057016a41142498681115e22d440a87e1040e0db481183511f6605dc016807c816b012408b942501c223042f680b50371095e0f5868305220a6ca6a86bd05125514821900f04ae48fa309c5910702576219cc229067107ae34182910536535435e82892a8a02e4807804903d6090c7f182e91ee202cc08480e083d71af4a6a954501720124341829b0522403c1448e572b52411c0f58fb3209a184c24484911cea044c353461380761914234851f10b61b0c30988b50cf91a9e05280a90c33017cb9741eb85360a4480795a9209a0a2402482010c36395c823835706a240bc81181eb0912124473a8113028e02a20f5c29b0522403c3ec8e75022607ac361860d045655e47f141eb8ea6191422a86a703ba22bc412861903d61994820904b250a413a3ecc645006209043ec86c908cd1f6642d88b50d861832341d4d50d7a3f0c3418ff701723fe41538ff304ae5622341c6bd29aa3f0c34195750512197c100804901711a0e3418ffd1e221224a6a8fc304323fe41538ff304b2090c7368fdb0062015caea4469807611a2341d4d51f860a2433086831cda34d4ab74683a5ee3fdca6a8fc3051248fc10c8f1109121a0c803835d06a63ebc7fc8ff5005a05dc15381271fe6090c7ed80570fb14bdea6a8fc3051248fc12b956e8d0753547e18289247e1a0c7ed82432add1a0e32194d51f860a2491f82191e22122402b86831f5e00b40bb807d0fc6210c7fc82a71fe6096c93e90008d07190ca6a8fc3051248fc10c8f1109120d447fc8ff5054e0db47f9825b2002199c34192f69e2353547e18f11249a3ff2788d56f29aa3f0cacb825b2002090c7ed8f111cda015c12b8ff7043200c424895d59ff21e9c803835d06a63ebc7fa8177024e1f6603e83390fb1565ea6a8fc32ade1af405c9589ab5255d680387a71ff13c46788956f9fe60a9c7fc4f11a9aa3f0c14480430d7a096405c81131e2203820c3c05f030e0282aa4c117065d37e60938df8817302e47808efb05363c22aa2cfc31faa0a6c7e554e38aa24192a52d4a529ab0ab4b3554a5a0060a4c8244d35808634d2a50c58b0f295106a208fc305563fe2a20c299052a3f2a40bc35703691a0e40b8682a643095c3cb520da0de124483140b98172400c14c904881730ac414e8ff88043008405c8a71054a47b61478ff894e33c041468efa8173008405c8ff290ab215430647c58c5a1b6205ccefd0532403a010c02101724c84146970a817300847f98fc3053e3fe2010c2892772012432d80e103461f140108ffd1c6e11da010c7c505124ee4024865b01c23fe436b80b31ed63fcca82802106ba0d647d78ff70db21aa4802869b200218fc3328a7102ee39b417a82471fb500863e290070512012407093b92df6008405c8ff506a23ebc90694a09ad31cf480440b9a00e359c6b480b90346196c144950506661b6431286ab244a17642f681b31f5e0d8c2a894a48f8b0a2402480e12772196c3e281b328820a346b68d6b23d9510632d82891aea35dc8f6d1ed0d561b623e2c1dd0512012407080b3034602b49dc95050432196c36b86d90e061aa4a208353037217b4ad1869b29c61154a6a8fb31ee2412c81190470076049c31f86650cfe22bc3e282f500aa3f8c1238e74a9ab0a34a6a5441a7720a2432d804901c21b64354920d284a5104a71d013051a410aa20c0b3288253567b682f1203552961f583e90762324aa20c28d1f66528482653b9a7725104801828d209152862a88602a8830a9c1488ff8a7733fcc80c829b201d4eae91684bea73748b49da531187ca5292972c4032da915ae2b5856923f94b5647487ff24164b525e7c5af0eee0eb45e74dab9fba3f1410f8e6e836f1f5c051803f036d359692885909917100c6bc83e7273532260ce83e7267d321623d84c32cb6484263fc09902352f2e3788bca98ef5cb4a244c6d87ce4c4421d4c619bd637a41b68daa983f37bc3d38e0097cb1ddc1c5415980aa05640bd4b8f85fa1122593c7a709c52aae34f944093e716cc1dd819093df1dacb7f48b78eb6533a0d6c4010f6d064e55581ad18c2064c63688b71916580460f83eb18fe1b5cb179048916f321459388b717ca064c63689ef13e617842ce96211132226c44e93010d0a4b5c9a88d651912595463f92e5171e03c41f7949d2416307c1dc9533026631da972cc7f1aca32240c98c6d190a2c9c2ce9621113a4d4444d86850bc222dc5f28157077231dc099953325c931de2ce8557119215540bd875b18ee1184b5c52e598fe1674b10889b25ae527460f4d65835a38f46304c85916e392c5f249f1828e0eec04181b4916f27cc55581ad18c206944f789f1164e4ee46448c85191617ac91a9601116e31dc2388c1f0dae31fc23186c920c5321655589f1164e064c63685f50f86555482783eb183d27c6555819318da0e5c4f88b8f1aca321470e8c8b0b3a4c449b84d65832631b41cb840119ce597c47849f1832631b41ff819318da0e5c55581ad18c227c4b008c1f2bc631fa4f8c19318da0e5c64596d326e127b69a895f2835b064c63683f30abe32242f2819318da0f9c4f88b8f2e622c9c2cc8aab13da322c2fd889b25ae1eb435e88a5109e10e421d839705fa2f940d6962f18fd27b60cf89ef13e627b24f8caab0abe32242f285410326) (q (ReplayFast.packedGroup 6 0x35344b3456b8be610b41e18d2d2e4914b62968d3282e3114c4c983f707ce5c840b8856b2e860fdc4be859d12f515ae2a483c30bde114c2f58d87032e16ac4c983e71322130c2f389b10ad64b744bf456b87ee4b542b5888a932315241e185ef08a617ac6c381971326278c4bc94272e0a0e5c37189910abe291a0b8c015004a008c00e817112da1daca1849e38bca25e4a138a21072e28ec4c8ca911321264e2298633078618bc3d294510bda17ac1f38993148628e4b9089eb21d216bc516847b08c6142c1fb83c308a6116c31780230c521bc45e58701050e357416b9136937f14c4699499387ee18cc1e1862f0f4a51442f685eb1b8625eeb1088992602339a4afd47320e924c60ad9445272105c60b98015004a008c00e8171245224c44b6971512f924c61f383f5033a4d8c9af839313d510fe1cb843e91c71ddc914445388a64db4507895f1262236447181032602213c97d89e30eee16ac91490e102aa25ec20192e5262e0722498d36d141e114c4c983eb07ce26fc49889f89327264c51e85e50f5a114c2d58a3325ba2902519c6c11465264e22d8dcb08a5257e229845b12be372c51e495fa84a257c9b68a0f08a616ac1c989e30eee43844bd839713262a4452085e5144227e418486e52e320fac4df8931ac0224c2510c3e71af2322c0ce88d92e0a23d638487ac88a750944af936d141e23d42298a3f0b3a1784b10889911362274452930125ae218c42792fb13c6157c51e946f12f61ddc97790e113f216bc1fb83e7264a288427e87b5087210ec3d6875f0eba15b43b783970d4a1c2444888b10cfe28cc6a59380a8df4db4507942512be28fc2ce962111324c0497d89e308060e9c6bc89f9067e5b742af8a3d25b6229442785e108b62be41728931148210f421d839707d628cc4c989bf29323414abd8a20a84b509451f85eb28de278cb98897b080e236c4fc546fa84a4d0c51f5425a6da283ca1289e328cb07c4696542588b6351451e859522fd48a62f785ab24514db62af8a3d25a628fc1da936d13f250944bd930713c6069422f854900461064a36833f2afe20dc2ec81bb07b60adc9005425a6da27e49698a3f25de37644f1895f0ee2104c49a5415a94a55129b6c55f147a4b4c51f85dd0b2a4db44bd87fd13c61dc42049469146614246a5851b1a6629029b6d2d31b7e28fa8bfc413296d43a63bb90e18be605b49144d91877e36422e4c5cf0b921642788c6cf2b0911a631e849108d139c637188d588f6118c46a4c85809a0802341c5970d0605aa42fce6d1ce20f2c73a47cbae5258822b9c50b08f615042f184630f9622142b9886b10be2014642481f8b3a52da3ecd38326d918ae1d990e88acf1784a3443718b2a51a217dd02f1f6605dc73a42f98c560f241b4820505f21f642098fe485f30f24102862b11960fbc20d90e106e20e3c1ca8771272223ac476882d103e0be41bc81550ace3c4422882fd064e2c5c37282fb01c648aa788d39111de4ccc4a787bf0f7a111458a8b170bc217e42848515298a2c4217cc3c911960fbc20d90e106e20e549c888ed103e08141b4833322fe1ef42228b17060e1b9417c827107963c444c0915ca2ff0e3c22883ef05fa0c9c58b86e505f20f2c87f898123694386584815b2d6e253641688eb271d0dc620d83ef079208141b48771272223ac416837106ee0554951827f076a25343e9922a929b081487083cb21e118ae1e488cb0c5625341ca8205282918ae31881e30c561ef44e9942508361be48bf5425929a056c4d1939111d620b4b5b541583c60ed487a53ff84ca5194137487590ea313a9f2c6e3127131de28a86e318ed4e6618496528f6f104c3db539391da2014a17484b90961c724f6c9ed03014c2e231916e95231ddc1d68a908f3b1ddc34d83ad0f394bfe20c8ab4a5ef1dc40d652dba5ca4bfa126c33f049a4e2295cc15d282a5be204bc0970b5e53c263fc0f524552a462d587bb2db126be259879a8c0318044d792d301264f949ea93ff15224f54b988a6695232a4c54d8a8d1af223646e449b18a1e1b043d686e3127223624d7ca910c0220843dd8c432e6614249698093135e26c42d692ab0a5230ec5bb8c3d0bce1b0420184c30dc61ed449c88ed10d2230c40284e50e3a529c06282fd2572038c63f4601a5b6180456f8c429abb0f9c1fb96528c034b6c61d92db25a6024c36092f70c022ddc70e8c3d0a1e1b9c184871d1272230a300d2f725b61b042f387030dae2c34969809320f64f8c28485290c0230f426186e32dc25c1443481971aba139297bca9125b74b6c96993d50e061b5c549809306121b0438195f8a5b74ffc9ea8a9aa3cb1b048f24c85ac9201c46424bc58b562f142968699261617a4a3752cd88c6410a61ccfe9046e3f023a8c7750ee61d4461c874e9d133ac474c821b1d11369e0998da6a577026c96d808b0316057ca795133806244ca942c4112e2543a60a39502a1cb01e49cc50df88c64b32803cfc104663fa27d7c2311f813c4686f90e90796439270cc19d240523060278470915f16bc34c927e90b7505c6ea47d984221f4c1078629001a06fa353c52328751a0e95d817e8d03136470c467d8cfa14449c9467d9882143461d4257a6a6520a0f5d5290db101f6a6a807d0d7a551205ac653281501f612b81eb0d060a4414d86bd051202e4821900f205e) (ReplayFast.packedGroup 6 0x1c060908e2502351bde37b8fed05b23f6a37bc2df05a64012251c77d094515767f1900f05be412a2add07d20da1c1c83d4453883603d4a5e43f188024b7a0f8c0eb07fe071a0ebc41726fd06ae2ad835d0ab901fe0eb92d3035601fc0f8897303ae16ac229897515be25fc37183f127c25804284897912d624e446c949c87e307c40d5890483e307c40eb84530dee1c043dd8a1b124a116c1f893d5140a39c45044701a54a075a37bd2d303ad07c620181d703e2238c0aa937f08a507c60eb807f08a600540128023003a07c44ec86f72ad2100c37187b511d24b5c48c9601133e52744f046f7add224620f8c45301d610b400e8629004606ac08284530c5e1c04214895283af07c43178629123a1bdc43781d7035625f42298023003a0414075887683e3075c0f88a13035625f403f8a0108a61064b5d89ea923b21bc0eb81f1142601fc50081ab12fa114c48e83ef083227ac075815d0ee24f1c3dc491d83ae07c450987bd1d2e250243bc4171f3921be378845283e3075c0d5897d08a621bc20181f11a5a5d0c4b1486f92fa27ac0ae83bd88064dfa0d5c1d7077a25041de85ab21d201fc229891d123206ac4378adf128d21be49686c10bce1dc443780c528050ef60eb807f08a618bc314801d10ee25ec5008a130356106c26889eb0e02085c3789103132e0c841de844892f716ac87496e900fe114c31786290dee25ec5048a3b13ee278420d87bf0dc6104c8e2497b8b5643a496993d527c227745028509161521de0eb807f08a626dc43b85ab2dd243a44bd960127aa4f846d185090de224e44618a3303262c2c5184a338612387a43bc45300fe075c4db862f0c52280497789eb0e021dc41fe86f1085a18bc3108877145a26fc52586d10f8647924dbca390b565ba487489f7147628cc47688c50bd61b8c30285092c3a58044db4a11a6a2520a0ebca11148e075c2298a3f8a1a1bc451f4a91ade65b3a50ec50d0bbe15942b685f928424e520ebc1d708a614546a589bf1475075e03f89f708a618bc31481d7147626fc50e8d3314121c043788a909a67549c644c89926022b4e2008ce683af01fc4fb84530dc617848fb85fd13c222640eb80e32de52a4620d92ef20b2104c4f04a47948e2a445698453147614545104ad3948e114c2868a21152325fc2298a0f12f1291e5088453137e352c3788a21137e25e4a0e89769483549c9728898947f177c261952312721ec444c85650bf128f631f93d694674bec4f04a1180fe114c496891d0bbe14345088a331bb223f48f786ed113128ce49684530a1a2414510c0eb0de2105c279940e9423114c28684c3124a284448295b91132040c43880eb283e5a82508c07f123a114c492850d0bbe17f444c930125f64bbc48c4a0f8bbe350a4fcc3ef2541279e37187710f61278e33d938493271cfc836499191364bb24a9c6f108263e724a5d12322260a7c84948cd8bba180a42cc7cd10b11a1e31786210da1169e0b681d48ad744ac8af829123650fce1f9931086b70674a2b41af8ffa23320b8c5950d0d04ae82094df2049027e364904880ff027c03f812b08a605c45098957124a16740d789750ad627743b884091426114c50485df2982286c4df8d4b06b515ae509816d21d216bc502847b0a22454491583ef01c62f2a296c8992b3906be04f812b02e2255c03f81af14250d6e2ef9468835f103ca2f417182e218a431787010046114c03f801d035e041437881af0c5e0f0c0118287200a3dec13980eb29a225ac18d901a835f1bc420681af083a41620d7c6f1078618cc0128629003a0d2c10b83b5035e40ec815836d1fd906be4f5840d105627820b8c07f1282114c206882b125903f66ac835a813f03f404f8171028e0efc1e180250c660da41a581b503160d7c1b195cf0f0611420b8c0fd077e0f0c0128633013e0da41a585b32e5e163c0b0879b0b4e10ac97a40fd82e204ac492409f82e204ac49281710b6601fc1e184530c5e008c314801d035e2464696877721d214b407e82870e02027c29e856b2a02144428a8ace813f027c34f8d7a8ad739046a882f11bb914b63de942c835f05c448c83bf0c5200740b28d2d0eee4a0c109838b06a206ba0b8c07f0256114c6c88a091426116c6a28a110b2a1504a1b819d2e6225d203fc12b0786114c31786290c4217bc03f8d2d25a62494b748a0914361b44360897b0dee25d4212840f0dc6470203fc12b00fe4b4c1e1897b12e901fe095845302e24b4c0ce84c312ae01fc3ff8b7480ff116c03f83f19b9628420b8c12b25a62822095c12b0ad60fc40ce817108a62644296869312a514b64ae83e70bce14b44d889668a5b23f41fa819d11c605541f38015003a1eec2968a910a66256c4a580a70a16322494f823b1db92646095845313220f9c2f78d2d08b620846a287bb13ce064c2f289b113c126462b5840707e104ae095817112c615ac1f894651b8915ae0958171078615ac4b1897b8be615242f5819f1b0d25b62f287ac87e3114c095897d02e22524569897f003a008c00a80250bde34b44b683f1085a0f0c31786290dee109437190588257114c4c8897b0bc204ac1fa819d263d04ae00a802500460074095889926024e44a32896c8257178409585fd12ee142469e890492f705c44c8894907ea25ec9c6499182e2114cb9883f7105625724bdc4530a2a)))) (q (q (ReplayFast.packedGroup 6 0xa2e891828b22ad30e661c8de305260a7c7f94de39f8a0a347e14c399f963fe4145900e9617564458595ed22bd2c2ea43828d21512c1622e845f09fe01fa3aac755160a2c2c14682a7212d2c2e852829b21152c163aa9497055a4ac212fc25f1cad2b9605b8284956b15e4a50498da8f60802466c5e31d1122a645490ab22360a2c8a548a99152443414f908c91530a4c146909a8cfb19f46278c450a2e30f2418c45d0c4e01fa40ac28f051a3d423c5cec10f1620541478ec2902b1e2c89382a51e651e2e15382a905223cba35bd669203d189e2958500873f146423184e2873301f480140bf84fe379405f81ce858b1ddc1c6424d8d6e1762103c4c3161507568379063091a41a20d0c36d2049063e00f844882bf06941f0412f825e30e47f0412f825e40dc10e8fd2825f08841158fc88177063c0af8e46803f4a7c00f844d06360c5405d841914f60c5418d929f003e113405d841d025e29949368a8726aa2334a0640bb817604be00f882124d902ee94f801f089a0fbc18d831d062a24244868a8924da29e4543877128ba23bc99991f50342180a02cd03702ee39ea00fc78b088a4a7c144842d003e0b0c162805920623f34781954d101e20d41cf4059888a4a7c18a8e3f025e01646f181d480b3111494f93a9062a501c10380ba803f0c5400f8e3f00b204ba103c40d131907560b2824c825f103420b8afd25de2b9202cc4451569007e00f844506360c7418a8a7900b22ad45824059862a0c7418d8445003e10b494f9031073220c482b904100b21c4482a878320b5016653c9053025e4164a118f73149e01647f2882323e504be963870520aa47cc25985b30efa42e202cc81505d201641038ffb0cc64a5a00fc445062a0da471f905703aa49a400f8ae5080e2bf200fd269253e111418a83691c7e40c418d831d003e41644c083cd1fca0db4812834b2a1e0064008812f214d007e94f903120820da418d831d062a22a43138fe525d24bd4723801f05ea3dca97ac2c11b094ba61aa905b8f4e416a313d56b0422062c313950e91530da4812836d1fca380c454905502561c145f852c78dca2c12934c44524da361446d82b729b5075694f831506d238fc9368445296240c41b48dd902c207543e98fe506da40940f3834b0c6602ea71fd2691c7e3764963526d86360c54527878b862a0c6c3c592d3150d1e2e18d8315063a2a242ce926d14ca1e2c30185dd082e1b9496ed6d70bf51e2e71e8a7b15020f1c3c5526d86360c5418e8a890ffa2a041e38a790bbe47da05dc4450175393e1af8e470372006472750f38b2a146c98194ee879b189c93643c79512146c540412b82560f3487983c71fe94b1e206841317ad4a7e2238441062a0c6c1d08a790826417294dc34f036949a62098afaa43b058c90e5263868e1d62914c5ab0c0902ee0b080bb253548162d893caa3e313fc28086dd01c659e43dc51ef81ea04828f2c3b9013a4f428ebc5510f51473e21d8db1908a21343e5d30126661f2a202cdb1239e10142088b90a39f5a5c5c251c18b021ac49a7515b8c8a00dc233514d817a03fa89bc641047247aa88bcce108c633ca889c5a508e9440e2d2859090c316bc25b449b90c2126a879c3cd204542068408e9aa1cf1b0466650e185ce3fc2857c0792789429e0c795d10315420684090faa127196ca6450818472420a7f6c6c118893e763dd88d09eff0fdc21c92eb268a21327aecc550dc631327acc3b92a3139261e192268da71e9c72446658d52195c36944fb89f6558a31ec6650c7a08f49344f4d8c9607ca79bc2472af1341e3d38d068fdb21743f680d09e5717442e081ba9e4b088c1b68bd89ddf1cf43684edd808a0bda76dc5d10b8206e22a4c66b0a9130d62e08575022e18122a5c37d2ad515262a585490c9e30d22bbc5750aed13b626a84ec9d870a347a64ec19d823b0c795829b1e6d3b0e158829d221d3b0679c91170532456a758c61b0c3a1be274ec1ff059d3a662a3958e9d2f007401180fa9d13165c8f84e71826605aa720d6dd11313896563851b1599387e70f8f59239213648e74e1f9c3e476c26b8f649c3f135426e8f5c9bbb5cf421e401f8032007c07d48798eee10a21ebc3d907ad13b66c3848f10ae21e42764dcb88064ba2305d6bd11dd149e293860a9b8b124476d4dc383ea54da6d5c9250612251a6c8ca9b0d822a4a01cc4032da5002e01c800a978b1eec5e24d878c8a585a6bec08723ad35ee3de8d5a82e3177c0b84d5d80865bf2523c45f148d35666be807e9a630b0469844cd858e5412060c0c10999354691d862524b9039637480e49a9b513c9d84d4b883258aa046c00d0119350e3de94709a67179cb4a40778b3201da67cc15d2b812c2e2f192c6948f5aa403f4a3b8b365992519c59d26f528c604e94d8943717a467c456182a21582500c71f224a51224fbd485042e01ac9314933a03e40fc1118ff08817102c49949e18bda11da4ecc04b06d6534c44649b79b5627644db8fc093b308941118e88936f08bc7f0451f8c92147a4bdc97b136e481411e823b1d3926de4bd8e9921ce08fc879497b92f626dc11282271d8126de4bd8eb1045a45324bdc223045608a475c49739d86087c85749538a1a2b7248ed4f514c1238ea8a88e30e121c3483748e3a0321c1480b48779e4a3cec17a8eee90df420485382f51efd) (ReplayFast.packedGroup 6 0x510a35cc6af0d724a4414354459b92518c996543f87ee29aaa1cca6d081e2ab2a1bc5e70f594eee9dd8a56a8631b045d04c97992e2ea41fb8b9c992f100c2078c96a85b0674af750e7a1ce32fa9f4d3e918ae1b046244f2fabd623a4797542580fa4122150c2a11f95508679f90ab052a446a94fd049253e3f2aa0fc289065d507679f90ab055e462aa03c03f28214fa636186c919d94f9e1129088a4970a2492547c58c3e1f12960d2c1271d4f6e36186c916a54f6636186c919814f4665c84631981492e78994932c8a492a9e3d41702414eee53e80791575488eb428c9087c3488c1f053b18da2353a6cac5130b3e1dc46ca539f881a4bd249cc50f12713656371847b1b29112e18e87bd089536d618e8db4a73b0c245c05399867e487a9c9c52b1ba94df69be833490b707e442d4ea38fa63a8a9c6c07f01ea20c46ac538581c64f729c0c27318bd223644682d0a6ff2c742318b1ea5730c24b7a84012739338e3728ce287c351d41f047d58a1e1f524d8c5e71361498e20a92b88a3f00ec28f4dd5960a37527acc7651eb113b601884eca26f00bc89b515b89ba456a3d0c7a124c5199639286649b0f00c46c3424580ce0912852c04b277507dea7481f681cb03a40724e3baaaa50fa49bce3b126d04a6b2881289cef122473b4bc7a14a5b322c4c589178d4b5620792d4a6ef0d149ed536d87ba3cba6e1c6f304f2370a9b1c4f90b214d56b3d931789864c5a51ac45d08be28d21fac3f5267d4d160b7820907154c9603f852b1609488691096dca62f142c9ec531180f20e5c739520f8f06483a981d4171c6916b61fe85ac9557027455552f58de228769c98ce6835b1bc450e81aca5d30e5caf252c78eee0e9c3cd52bf80a212e294cc69b07724a643cd52bb8a0201fa7b9c6c11ee548161d196029a4348141b0477b84f209dc31b80270ef6348295ac3ff06025002958c51727011dce3ba87731e214aae1fe840317194a7e1578f00a5331dd4674c31919d133fe34c8cfe8f2b15f42c78794a4db0e5c9b852698d3216bc67f48d1875a2342910c2e525c907463bb81d0a3e347c41c5521f83ea3414902d37706bd47c62c886732e71438e9f48720a1734afc0b54313862647d2853d5c319cd42960f181e104c919d69378165067e04c41c580272af209dc33a85c907c5426e0b788d724de58b284bc20b04cd422e37284012731416e05f8ff8976f144c5db50539f66410c2a8904ca04b3f7480b822d1cdd400eaa881ec9ff70db4805471f8cf61c7a7b9c51b0e39278e360871a90cf26ac07c80269097143c373884b086d1fee4f180790ff6219a6e1c4c90d7536fe3ad93e899d716c404d960e99d31a6c6e14ce3a5321c72668c71320cd1ede3b887b68bab54fc29d43df8ba617541ef4cbd840659da651c3b51b7531ee0ce840f23e1311e1fb83e70ec12ede07593e6969f195432f879a946f44546a98b0a946b141c03f47518ea21e5a2dcc3bf1b7513d62c7857d07721a6c3cd44ef877209921e7c4ef0b722edc1e78ce909ea2d3c3fe8c7b0ee2178430192a107de05841e78ce9146e28d47fd928918fe3dcca3444f589ea328c2dc8bb70ffa31ec2048771079e24d467445b989ea328c1e78dbf19d113d627a84ef997a180c2dc84ef176d13d66238b4f026216cc1da83cf19d228dc51a84f511325884adc859b0a1233446a18ceb0a2a338c3018d0308fa4ad495d84b689eb311c5a78dd9176e4c045e684f518f5311e1da83cf19d2167480188992602311c5db92ef186e31ec3de8df119d5400e1e7962119d1311e1e78ce9260213d4b518c7a89eb0ed420c844d0f7a2be467543cf879e400c27a8c47176d0f3e1e78ceb09ea2edc372907d0dfa387430144f589ea4b4c65e50038f7e32f27fdca37146a166c2ce8cd125122d3a7b9d63b19a116e67b98ceb09ea33a42018af90c0623bc2dc96b3169d3dce7b98c7b2b0613d46748a37146a375c0cb96bf0c06338c2958ffb2c422264b6e92e501c61b746ea850301b205342e181bc9ff7166c2ce8cd1169e1a6404d92049ee713d467484032d461dc45a78147077613f42cd8cd11ebf50e430144f589ea33ac3dd83cf879e180a27ac4030dca0c24b298c8b0c060fac27a4c4789de180a2dcca37146a27c227acca32c02311a277c4f509dd16b697d8393273d13d636e86e50de233ac6f18ce289df28dc51a84f511de4ccc2778ce90b7258845a7859b25123342277ca37146a13bc5a785ad25565cca277ce1d19c64f54668847b09ea23b4402859f09de14249f145b989ea23bc99996a489eb4bec3da8c7b07de4862277c4ef09ea16e40719409245605b463d4f1d9ebe3dcc85b82b11e393dce15682af1e953d7e7af90d3055646aa79ac2d105925914ad74f33883a03c20d5d24d03552f2e20b80eb1795365690f85b9281124e637185e70d82130c49c886911b23652797c40f2539278e2cf807913c53c0e37a967c9d87145ca934ec1808e010408e4ea39302488445641798b3a05e26f1c0f50a56140c45685d52ddd252e2e383e28517252c6f182930515378e6f190b490fb036404d85b110fa5834a724e898fa655ac08d4e4780ae199ca564e3f9d660a4c75142db85b6457cb498f3c9063117c41848158b86171c06142db902a44ac1528f3485ab0b6c88282d521c50b6e16982db2261378e4a5828d2141)) (q (ReplayFast.packedGroup 6 0x8fc7e94fad8a02140c2419296911b013c4464ee99f5a089c7dc4ebdaafe3af487793e69ccf3ba476c85511ccd55fe75e8e9504363a8275ecebd21de42a2a3cc5990aad28cea3c8a32aabb105c534494d9c72104c4a64e97844e39aa118d2a9046608c473d4d599d2e3562aa0c7312aba55042ac4e7f9cea39fc3d38e7c952f594454b53c38b3a055c9e192ecaaf70b2416882790da155d62ce81572d924bb2ab7caeb28862bdaab4c75b0f4e59cc3cd47518a461d42ab1c33f08320e849c49327251e3482aacc04300820d9a3a8c7bd289e1a643a8555183ce0784690407391224efc4198073073555163b283668f631b943d854d78c5218bc37c8b04a8971e3c44b538383ce4e0a99cc5f70a3a19ecb2c502da07e40b41b68ff08def1bdc99c51758e0a45d29e9c77527a52d365a6851b2a892d365a98515169950fe34c9618955714245555439913e0c1c9f8c8c51ee52236926888ca7cb107c9f84d4fa2fe064a367c61d03fe1b3c6a753cf8eb6581295dc50f27c9199ea1f943884a70884333418784a2061a10ac253042949d6024944a9bfb4aec9e74cd5a576535a0c8c50b032117a66fe8cd4835717a40d551c1805649d2309c23f0c2534be31d8d2e9b871e8c6e140d1848e03420e8c3af03a1393e08a81072576036406994a88ef707943bd4d4da662393a5e2cbc51a991fee2cf87fa81774acc05d4e47877233a269ec22d1c8d21f669e887c8b0f161c8e047a18f4233dc3cd55458a1a2d6217cc31b06420be204ac5b1012954a62019528a0af01f482b553b8a2e2aea1f9cb75033a1ffc41c83f2aa6b084c1c251ef8a5647ba960c413258154ae35293d68f9723643e588e0aa5300e421d54f7a45653dc0e940bf82da02fc03e5527a3ea2d72a91c55f0c05376e2ca8ddaa6cb1544809535380f2147433d9364940314543738a008ef31d8c3bc417f82fe4d4c2fc55198a821794445440b833a102c5ba48d380fa41ea0c8c4630bc6234a04ac3a502ca052c04a8190a74b4e942725515872a2a7a5e9c39500f238e45e98180a94b00b4a5250df8b2e437aa87c2211d41538e36484e691a711ec4694fbd9f7a538c83f55058eee05941d7838aa9bf1794a6f4d27a10a349c06741b7833e541400e81b6aa0b067c0db9461001a006c02e94a8aa0331941ca8bf480db091c0364f2f833a3cba9b6c47b17954cfe0bb8e6e8d0701e434152a99cde405c11c8fc491bf4db45ba487f82d621fc46f949c8cdb593c95496a08b6f1b0c1879667267e16dc336543f880650faa7dc16d210a219c0e7520da41a39f2a7bc16d084553ce5bc89b116f553c63c1826c87eb055c1fa50df8bc6437a99ad49d06024cd2a74c0e32d4d539673790130922405aa6fc5e7079d4b462f292d09f6b17ac7da8604a55f1794957519d882e4bd289bc6f1174536b60178239092636b489b4a8394fe4da45414a898dca2a22764cec92339536e32d82c70db1254e4a98ae2a97b1abc15e865b13194f4606e86d6a34b4f446654cd599aa3384676850b19e106fe0f281bf24a652f4211519da34a3b1c248919c9bfb54d46fe41a782ce069a5b0c19f16c14aee22e845f2575518600b9460850310641404bd5816e2f527a2c67726550a56858911f052a3d12a6ad4411e010abe1578f5080d70924035406da9aa55e2035c6551c0619bca95806d00d5536633897009bdb186c30e8ded04255356021806101a253ec05254d38de22b72899c28905052156248885522655016a028e329307017c4c154d180c63592565c0572e1901ae0358aca8dff537437f54c386ba1e5a943c6550f2d49869a494dc8dff49ec37f46b38cd61bf437c8eb10d664fac93050aba236462c14b90aaa3133594943514d8656037419850bba1760a5c8944ec99d92467c2498ec49d9312342478ec8a1030e9c3cb4ea59d163b2c14b8ea49d7f3afc85b8e8b048242aa75fcebf046a08dc7644ebfa31208e475f46678cce190433f94c32a753e5e8a690809f033e5c77882af1f0153261578f44a98f18744f0514da29a08841168e8a815702aca63514da16e3b2410f90faa207151c8814101a836379405e914d00ca01a427f91f902013d268d390b5055e3d228a6d14d01f613fc2c691f8835716840d554c18cd64a5a007c017001e029aa5ec27724a1512e72b8201076a512aa56c55f2b9535962f98d64a95349449155407a80e09ba9fdc3ad27f503460219558819f235c1c54003819e000c06845618ac2572a847c0a5015216cc84742158cde1e4c10a51ab854646aa0c3c061007e04540c354a785464122239c48908e5184e2488612849b0f5c12654a582ee04e2a50c6b528ab0adca2a5477805e358489b407ba8ee01ea728d12529d934ee39392708c2700c431f8e51295234ea0c3c187014a1294258861292a7254c56b4d2f8e0a34ba3edd2750fb63942a4bc65b058634d2065c0af0195304e01b84d7182603423f6c037055213743f6915aa74719ac13093a2a8f751ec28d94f6a90f170cb1c4189831206d2065c48d0195521608c853e8197135c31f80caa8f72b5c28e8ac6a8e71964a0542158f020852a38c417173d400e32090028ae7165c2b9546f8b5e5042a32d5e917f60c1c666546385120382a2ed711235d367eb2a8d9e9bfb37f466c851919c9515e28c8ad4a8a329b40758abe87eb06741fa4c339866) (q (ReplayFast.packedGroup 6 0x491c963860b16d918ce2d785990eee055c319819d0ca21b046808af911d223b434292d72a3223142aa8e13099e1b94ab44651898e23a44779519255a58d2319c5af194a1b0457c86e51a0223b43ad88c5248e4b1c5f7860b8cf20c1c4f144c5986205aa225c13316662d4457a8b5f12c62d6c2628f2f11d22d5c342816b169235f46818d9e8023001c3b385ed0b860f1c18d83b5106e036c22483ef2a6604cc06e84e925a6182c24c88e911da1a14402965502820044319844b0d9e1944643894d181519460b586508d9f064c4a68c0e8ca319444f58c7527da4c0c6414651a7da253460489972606300a319cc7d129a301a008c0dd2c8607d4008460b82662d4457a8b5f12c62d6c24c88e911da1a14402816b27da59540a08b4926062d5a06dc00706360ed42249533026603742748651078e59542af81410bc20fbc06d859d0c161b3c5e08bbb12fe23244158bb30c662ef2367c71912f22e54a2188ef2666538428485150242505c5da40db81b6259c5a98b5d105623245ac8b4b0c67505cb2b40db81b62bc4ab790f315e5036e3198a0f0d2e25845aa8af9282e23bc09093330a4a036c5a346978a361a5a319c95d079e165457c88ef266618cca7046518bc2001c18d83b508920fbc06e84e90ece20dc2e185ed078e1944367859d0ea21c646a747518b3a17845c48bbb079e1b943b8894d0a825024a8f946916d611e45558baa8e335caca7646cf95e22ba457b8af30ee21b9428d8595095d19462f080072a6604cc06e831b0c1659540a086510d9e259c0c98b5d0f6e23245ac930316951b3e2f0851b141e1a5c591896116aa1dc4a0b951f1c6a2d1a34bd449185e2262328cb1f12ba0f3c3b8859528d218ce28493c71699182e2ce96b125da055c0bd889900e2040ca74811a8b7b143c95d86e311861c62263cced15f22ee2262d44316bd12669c787b50dca064a225cb8d129a2db21e9c07f0a4a2c121e3d555000d0c76abf836101aa0ccc164827107a50c563608883119905bea3d8acd28ae2b8a039caa914e6101c55b4007a5a60ed46da8073000e1ff4539831500e6001c3fe859d14ea05bc535860b28850c5603980070ffa50b2051c0df2be101ce051816f156e06741e3815702e6001c3bb893f12760da41da842d15aa179c18a831d0f7a51ac5668d7916ea4c643fa887b100e15a43b7876d0b7a131c262855f0d9e180c2378077119a05ac231875b0ebe04cc09a919311a201cc0548e66862b2b542f3840f033a2b8ca2186c127ee23a447688ef15b64b5c46292ad1c261ea40e580e30abe180ca8c84c1062a142428c93eb1c490f1e05183c6873f49143d9416f800e0ed420c93a902dd0c56a9f86dd2ad215e49db40a38bc2157c3018595076a0c54976889b0d0a55440b788992602040c003940d15f2105c55c87b52d4e0c743de946b0d9e0b94557846f2616028a0b7c0072b061ff41da8419034a112c97e946d264e35640b743158abe180c2ca8007076a0c546da8d9d14c62954a2188ef266653b452d4315800e0c54ac1841925fe069497e946d264e23f40b7c16f2d0e194218ad6e311f1028e5ba8ab0800f4b4c003401f873e369c0b54007800e2aa400383b5003e36d40c98aa30dca5cc4529859d29da226444f9301118a1ed47b983ef171d007e0038aa9000e0ed4144842d003e028c0c9831d0f7a112c18a842a867b126451e8496862b16741f784fd0eda0f0c2f085fb11324c043da810314d24d7cb5382e503320bc48af911907aa452492f833c814717842ce85fb11324c040514265826e04d43e340a395f229a200fc5e10116064c6ac801e81170ed46da401f876a29a4529891521de2be447793330bee2a84045921b17a2180c551851b28910046ad68696800f0044003891d29a2104c05187710abe537c1da8db502b605cc5718603129a37c42cc8a87003e3a8447488eb03ea1a1441682651a4232f413340a382e64f9c0514011923a001c18a83b5063a157c0b9801114e6180c54385990ea100461da844b0f7a0c74674869b03ea1dd468e808d002218cca3087d711725a723a8c93d1282056c71c8bd3105e2b34956875126110c560038a73000e2474209855f29be1dc40ad83b515c62b543018af9129a1b042cc88e911d62a1c34292d7105a0c540fa87a91a421d6c199836706f204cc101816b04ce1a7c5665309a50a2b6a48ec007078f29844a0893d2611001e0c793cf0abe5cc41da8db5123a53442ce92950ee2178430193ff08124e44a3488e90d0a25341da8db528f6142400380a31d42007c1e381f504ca34849ef95372d064f4aa68c41b129a028a48ec5e1123a1dc41b88602a79f50b42ce93cea85b2934480890526114ffe3b88ab11572146c3728413095d0dc62098370831b06345e853cfab0a52da87ac8cd279e23220c7c55f260e180a051c3b5031d004600c801101464ffa750c3b5003e114211ad0f51d4208d48444dd3a85a374a4fbc6912da11a5ea9b86972af518cea0382c884cb1a7c348878d0f061df49c1836706c25444b41863313ee0994a3087d72ab25342ac2c4132ab955fe1b3812d06c14f4e2d793d28eeb1dd42d796caa7cf29844a68aa8a553087474a4ce38d821dc467152978bbe17741e750ef81be05140da446d86ae0b420c6c14908da06320bfc5e10b3a05fa0c6c18d243508c695482311cd2) (ReplayFast.packedGroup 6 0x5954916816d2b064f0224cca990abe0e542f289cb076a36ec62b86f316fe067c2688c1d0826126462493e905f21dc437288e911da4b5c4628e130f521f1c07180f510e91f1e9158dfd0afa163c28495688de70fb458a805b18561bcc2038c1c8ae7512c75e43ed9532272c4e789f086ef0ebc2d98165028e157c4f9839506ea1d6cb11437586ce373c963405b86ea016c5bf437586ea4f9460e43759396273c0ad8a992caa38f462480f1072a0fbc20d809311724bec3b8894d072623ac1e4882d06ee0dd41dc82030f8647a434d8c4104da15cc72791ef189d016e0b9891d01260ed44418c5702e624740498865183a4bc447792ad11d64d4447492d70abe0e542a08599288e055c1e189c9139a1a4c708819b0332016c54c8c491c26253494283ed0792313c41f93a70f8e01dc620491d885a070448e496187920e5c6e5491d81262dfc58a891d183a20be41785ac923b1bcc5bf48d18abe0e52417c39324c60b74708437581264bbc60e839302b60ff43b8938f11d620b4b7c837504060ccc41783b920590fd61f383f491732a6404989cb139e4eacb2a88b9072a03c42be858f02ce05b492881cd29be4e6c60e81b5290e485c099842325f6253413e88e907921e84342875b28f122e60cf922d25462b046cf81b49073100c1e8c19d25aa322c1f3970510720b641e846f3962a157c1ca88650126055c45c83e718562a6404986f30f864fa4ad846f39892595419f83a72b061ddc37981d7189d1bce4e589cf282e14ac7818dd50dba1bcc972932b10f61fe41b18e71188122e61d395830126055c4e589cf209e40bc3e183970792075c54c8c4f2caa0c9429594172bbe034c0904865962a219461588b91866315a45cc3ab110736ec54c48658abe0eac58a83950b32106422687bd0bca315c57c88e910c31a14ab1482f929a0f223ebc9390dc623541ca47bf890648923d0c3b90f411d463ad87a721c50f76b5583dd281d14460a88a1b03690e563018511072a314c2f5875116fa48bc9148601080614a41e78c4d1eba28723a8c39518a617ac0cf81b9138e270c0dd81412736180a288c39518a60f7e9698092872b1d441ef8b7d25de306c1ca809307f21dc4288893516251d466148511162627044e28395188e024a1cac603072a144630183df16fa485407189c713864a2407a8c3f079e4a5c9aa8c4c87bf0f7c60d96a316261054a5b859b187e051c1dd8f5e87bf1d4458985110f7e024c1d583df0c051efe3a88b130b3a588444c93010a221ddc4e389c32dba4b9407186dd067e560c1d387b707924d1457c96bf18aa180c626852b064a4ed46ea8091023d1ede452884f24d91d4628887770b6605941d7833f028e4bcc1c5960906be1d941238d0e8a2330a494b940c87bf1ff45be84192b1a113462a96b50f7e314a1cacb13072a30fc1ef8c4d0a221d445108b7c8ea359544e389c301e20fbc41583ce87bf0e5461f859f2caa271c4e19297079e145c2fc889926020f7c5be80f11e660fbc9c78c1a87bf4a5ca0696a31852306c0d2833f083255f41d0946d26c20f7ca8481ba872b4f546299297079e559458983950f6e31343a885310fad1d469ea8c530b3a3134ace889b10d6226443887510a1a049409180c501c648449ee846108f221823dbc3952caa16bcb074395a7aa314cab28b130b3a0f3c94b9655138e270c0388087013a0f243db882f189a1494a628d0316fa009c9e19583072a306a417c82f0a62350a417d3d518a60f3c3ebca0f18a91ede9ea8c53064e04340898c55290e53b471a8c4d0ea30c9c62a86e705fa4fc444f44c785fa131c267471f8ad60a3415391448e335c7c38c90db0536426238cc293055a4512383c1e528e91c06771821f221519468bc918523c21c5c8ee46338c1645c48bd870722f9182e30587110e164602305d17522e5133e6c0870f0e2a477a263c70d0e2e4762262c22d1e1d130672f8f2304723d82225c44b1dda0ac47c2444b855a0aac779441d883a0ab41558f08883b3bdc1588fd4878f0f1c14f82ad20310f1e7e282a71fa90e7e1589182863b3bf4780829f1ded0c6e806823f1ce5072e05e941b24021762045d44129fa5352003c08b000d036e1aa9344802317843e587a8800f001c18d83b5002258dc06e938d2a66106c06d9429290e48b420e96551b3e4a8c07692170afa16342c7827b0396590c7ac86d08397046c9c68e892a261c0499e879b0dfa3d1206dc62303c218c49d840118abe00441da80070636112421583c701b60fbc06e84e92a664b4ca6f844b2caa05040e58cab177e33cc1e78a43033a2be437281570d824fdc47488ed19de20e496b88c5282e1ea4090875b0a121c74183831d1815072e0a094df02660374274859903962f0c6578a4b19da06748538cf1282e048408d85090a4a01c488b8ce10aaa21ec440930110ca0e7a0e5c1410266182c0e58bb917362ec485c94428397037430585990eee055c262819d098e1b047978d0115f223a447688ef0d0a4b5ca8c88c5255a05ac2aa8e130982133c0e58cd901c61b9408d95690e3a15e4183952f18063ac4a989642898f055c2748a39098e334c47488ed0dca0d6c41c8685118a3394a3c94170eb604842848633180e0c762da81f5063918ce183871e898b32942628c9e8c1716642d7863317722e6c36094430dca3404476875b118a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec0f592c7169e5b1c72b41eb88aa06dc049805b0b2a17742fd88992dba038c96d86dd0af216bcada85071aba536c73f803101ca07ac61e41dd8eb60e9c19f8361034a024c02d85f505fa10ec0ee8db90b8a174c3d381bb1a621e5c96387c30af216bc39f87490a0e19f483441dd874e0cfc1b0805b0bea23941c595b526e64b1c3a287c283b710c499388e52711076602d85950bba06dc049930503b2076c0ee81df13360e9c19f90211fbe3f1c7fa9023086a2394805403b836e024c201805b0b2a17742fd889926021ecc3b6876f263a06640cd81a511364b5c34296dd260a4b6ca468553026600ec3d481b50372171426581d903be266c4d9833f08c613541ca83e31f8e409c4d689d10a625852265c6a50c8a1154264c0e7277d12660b283a5028e16cc1ba89f28813100c1fe8b7087db07ecaa243df87fa207a1dfc05b036e024c2ee83c907570e5c1f38f7e8627016c2ca85dd0bf622749a881b70126231c0be875b072e0c4a1d4c5c32c150e1e5698b7a86e706dc9f2837316f625a44b5833f2b06016c2ca85dd0bf6226c34288992602024c20083870dba1b945c0852b24160be41d383c910b634821c3c1b70126100402d85950bba4b721b9c1b700b616542ee85fb11324c04569809285f30e5c85741eb80b606dc04992db0dd6039c02d89bd137231149df875f02e106de02d85950bba0dcc0f582f9070e06dc611956325fe1a144c88b0c870f07acab38386872b16542ee8d9a870f07ac1d082f900b617743bb944f072a04cca8183a913aa0e1ca2643a985f2016cb5a8395026606d40f583a12a0616bcac182f90a9e253c1c38b09033a103c5289655276a2c3c04390a72c1e2c421cac05b2d8207ac3bb83a1289e0be402d85dd28b2513417c805b072a1a5c5874395ad6a016a17cc1eb0ffa0be45334313a48e0f2217cc37303d61ff45bb82f911de4ccc189805b0b2a53b45bc42f983d61ff41b98b7700b6165417c8313a8d62e0217cc7fd00b61b94a218b7307522de41e4943929d907ae0f582f911324c049ac42f9a3ea016a0f5ca8b03d6328c0c941eb83d6305c02d859529da226498087b083d70be460b8373182a016c2ca876b03d6064ca768a0f11323064980845307bd07ae2d783270a621ef434c943f0e9e1aa40f542f9872a0c4c1d5805b0b2a17743b882f9194630b420494690a1a312a17cc37300b616542ee82f90bf222649809391185a308c193853107d90be61b9805b0bba15042848ca313a627546218c2d18a24e4423e88e9077e2e0417c94c4877f1dc41df43ed80b6269c4d18c23184e53145b996a3161221f4a594313951a0c4c1d543bf82ba0674b038c7a86270c4c02d43ab872a016c0c98c1123ea0dcc60a854f11324c042068ce70f6a306436e85230f7a16bc34c8cff0e963b7496c4395872a304402d8595288623bc99994ed182d0e561ca877100b616542ee841328d2146c61243958ee20dcc02d85950bba4e4420488ef28d24ccc28d85151526311402d85dd0a9e30ec9768b0f2e0e33aa1b9c3730756016c2ee83950bee22649808df115150dce1b9805b0b2a17741ca85f710c2226a1b9c7fd00b617741ca85f711321b941b996d48757016c2ee83950bee226498083bf0ffa0eac1f68af928862dca1f6c05b106e0ea417e83c90dca4ce21dfc05b0bba0e542fb889926020efc1efcaf91be22dc21dfc05b288637c46088453182e283c60c439589120e541df83df0f7a35ec0548a51272e3a021efcca307290efe1ca85b9077e2a546c28609018a01c486f8a92877f12242f881471b0a18241d991d5227a00fc6bd908e872b016c1ca81331192312a1cac05b0b2a1774625851708c605c42fc875b113a218c1ca8b8107be2c5c2d983bf27590f7e02d85dd2d4650340c9945918590e5602d85dd0b2a312c28b85f911324c049ac81ae836f503402dc05b07be06dc02d85ab15be0e549f086010a1214a42018ae10f6a23b440288c507da312ca178c5087db0c245db8fed0e390e5602d839507da5ccc52843ed8a12016c56f8a9b06121b941f888ed118a0fb21cac05b036e2b7c1ca8a9b0a1230bc372830911860fb66c8871c872b016c56f8a9b0612016c0db8adf1536244448781570b56100c64585ad151a2a2c0d2877707da0eb42af9583067e3d641ca93450bca166461783f103ae21ec4778a951a424ab40fc81c9004e038c2658fad0f7e14021f6c05b036e2b7c4b08a9a879b140c28284c90b16120c99587a0836f016c0db83ed00b617ac1e6819f037204cc30094a325de38f4545839525f623a434286f2879b016c2f5819f037206ec3008e1d245a034c03f840107990fb630085eb07da16ac3028a670a522de43eb8b7a836f016c2f581b70372067c2c341b78932016c2f581b70b0f0fb42d5860514ce14a4a7941b780b618042f5819f037610040db938d1c3a48b406983cd9b3e26d497a89ba836f016c2f5819f0376011c0998601091210b42f781b7121e29442cf891102a216ac91783950c0a552454d92d10dca0c243ad915d1bde3acc1e68eb10d62161c9f993970f421e92379c16b1525126602d849907ce051c2f59315295e06945b944998802016cb99842d0bd6051c9a194af036a10a49179549273a454a1f6c5eb245e2e0202dc3ed162a2a644e589cf00b61264049891d16fe5954078842309a3) (ReplayFast.packedGroup 6 0x28b44bb837725b6256c6a28a28804b0be421680a5080200941a593250dba4e34197434b885a0be403f80a5080200942cd93250dba4e342f885e70a2e290425789490ee234b44b7432f88b625744bc8d4525b60f3a012c07f014a4c9436e938d0a5617c422d8025004618a400e896312fa34b46a289eb0696085c2148a43147205743dc854108c6165c4779101236e221c102848b132a3b4217cc0a51062038c99286dd271a167c20082f912fa5a9c40388f10f690be60528401264a1b749c6837712f2179c96e40a5814a0cbc03f852712810296197845f014a10242fa859d124a24a41bb9621120a226444d930125ae4bec2008919241643a42d2860305f224b41b9890d293a05c409983a72bea00ea22fc07f08b649a21bbc59d08065acc47787b50dba2c1451a850901c639042ff432f865e029605288fc865f251c19785eb0b5610246ac90e90c0a14241bb892512321004671892c877f1234769432f865e2504a918409124a47d4452884f128e117c1df891888bf43a46ac432f865e116c2d285af128e250430189291476147444e886326a224b41b9959b02e2118c099875b26a6472448687912b7d0efe1c99328865f18bc31086d5081200ec1df832f1b46406222ec2ad21511026003840925a6117422f8747065a1a7c29f445f960a1cbca6b445d88124b4c003845b002a18bc011862101c21b6422e82011a6a35eca0c94d68813001c00a862f0046117c070840889334c1c0c9445f800e18bc31086d8814b02946c2445d8c5e008c14180fc88130a0c1e4c78b059b0b3401d43bf928e0c3c49243878e3e15ac88c829b23050d2e3b889ea81f70d2c1b140a58b6601fc2f88d2d08b6005422f845d004618a400e83bb028e5cc46ac80fb148e33fcae9850701c21cb47239543014a4a2a1bbcdab000e00ec181894686e724b43018941119224a2167cc93191a118c64740fd859e03f401d4313882e10045c841ed8b62026ca8d41b78eca2d3c1b341598cba06d2072c8a12c41031e29896ae8127572cad1836680b7475c271403b91a2031c01d92ef036e024c02d85950bba05642fd8899260203941ef899f02520fbc54583f10f6a339c0c986dd1bc63062072c05b0b2a17742fd88992602031c01d92ef01ca06dc04992fb160d056606381b70126016c2ca85dd0bf6226498092fb00764bbc0da80c502b216bc60b889b0d0a07b41ca85530326118467f86ed183107b697781b5018a056460b899f26621714b3685c30a9e1d6c0f687a720a6572c1b2834527362a2a0f6c05b1a822a2c99e8c1882b3305c02d85950bba17ec44d886b0a9e3054a15846302e2145c593904280770394063803b036e024c02d85950bba2b9c8fa83df1132226c5b893010d0a0cfc1d38d2103b60fbc3da83870dba1b945c0815902664cc41b185c30eb61a9c5bc817116ed05660db809300b6039401d8ae723ea226498080c707be2dc41d3859511361a142ee833f1a42076c1f7920b06262ddc1b98a6681cb5cc40db80931b3a1024b98803b00b616546ce94b716e1031e01d81b70126016c2ca85dd0bf6226444d930125ae03949c880c72e620ddc5b840c781ca07b40db809307ee016c2ca85dd0bf6226498087b50dba056406341ed80b606dc04985f503d70f9c0ecc7c3209d05669928910818f016c2ca85dd0bf622649809391114a213c44d8685036e024c06383c902b24dc41c783972aa229442688b0682b300ec1df8ae6818f1c0c0db809307ee016c2ca85dd0bf6226498087b30ede15b43b587b5114a213c44d92d70d0a21c401d854f04320ee434d955107ce588c21d87ad178a411c3ad875f0cfe13d4458880b112a0b7c0f680c71fc63f2c12381f90fe639d4829904305ca12440a08f7127ba2ddc4338c3c81cb016c2ca85dd0bf62264980803b036e024c5b9819f01ca2c241ef8c1102da073c5698c2701ea2a32072c03b2e622dca01dc159036e024c201805b0b2a17742fd889926021ecc3b6876f0ada4c740cc819b281a00ec4d289a1260a3044b6e80e311364b5c34292db0dba0e9c6ce8b0903b207ac61380e50ebe154c26587a883d7016c2ca85dd0bf62274431854f26d2308c612942b0a2e2324231903303bb05dc24b41d980b616542ee81b7012617ec44c93010806482ca0693050076304444e935100ee04dc1898c2282b3016c2ca85dd0bf62264a06803b185e30b201dc05b0b2a17740db80930bf62264201803900760e3c910843c807707740db80930806016c2ca85dd0bf6226498087b30ed6076401d875b0eda1dbc98e8199033616ec982854f02b2305c0f595cb06cd07ae0da80c50eb6016c2ca85dd0bf6226c43585f51f7a414c3e187a70ff2139c2318c1482b3016c2ee8595036e024c982899d0bf622749a8889b0d0a2264b6e92db0266051c2aa8b070c920564aba80310dd64efa0eec03b0eb606dc049840300b616542ee85fb11324c043d9876b034a4b6c36e96dd01c600e40e083a709320cfc1b1836103b607740f583d92836161c2bc85af0aee56d42838d5d0366046c3344587874e0cfc1b0805b0bea4b1c3cc8b4f0fb21a6c3e141eb80b606dc04992db0dba16542ee85fb11325b740718a3508064c043d9876b00761d6c1d3833f06c6226c34281330aaa19241b09551093207643b6876f263a06640cd81a5038236e42e285d30f46)) (q (ReplayFast.packedGroup 6 0x9dc01d4377a43e00ea126d24b1e6a00ea0e2c6f307a216ac1bb882127aa4f84284852901ba285c65c8cc7119211ec5e58ba881bb0ddc2d593e10a5214249ea81c516962d649b680dc838b0ddc0e280dd8b564f8429493d50bd6037400e94dd17662ef45dd939f173903762948509018a037408b803b08221a1c5de8bbb1c52179ca4e84c3274907162d593e10a5217ac2f784030abe07140dd80dd27a2034c08b803b27720fac0608d75049a41020e2d4df02ae100c0cb81a5038a47f43ff8569111620e465484c3194d21b61f5933490430f4437988210d9f079c0f0814707760d7a1bbc943104222842af86030bca298c2f58ac524525374b1380c502660ddc0c992ef14ea100c0ab86cf0a1238b456b8acf02d6118c43d8881020621b49fa81c486ef04cc531859906ee4bea450c943158a2ae41f388cb03262084b908a629043228441048cb91964d0c53148cb958a1ddc1f389430b5617bc1d39583107229d4b84801d033e05b4023880b0dfa48aca6980b301fe01a471587f2882307840f284110ea92326343801c8de74b4c1e846cf83ae2b7220dc419264d0f461e88193031a001c0d78bc30836106436b93e92b99106e657818d07a206bc5e1840f033a001c01d883b19d90f46571818d07662d7c003803b08360fa46578e3d19e616649f486d729be33b41e88bc306d20ed497886cf11d21a1496b87a90eb61bcc46484612cde024a464d1e5222e418a379c18d06420ecc5af8cf30b32001c36b94df19da00ec0da8f130266572c2aa91e5222d106e0c6800727d20f445e18ced2b0e50da1e8c18d000e33b49f481eb031a001c01d8a4907d232bcb2a841b01e107ae9609436831b33344648b5f03d62f0c201818d07a232ba0c6c8c916be07ac5e18ccd031a20bc0c9418d95c61bcc19f87c311922d7c0f58bc302ae33340c6803b01ba5a64b3f813319e616642f284870eb64af468083970d7a590c60746f383d62f0c4648b5f02ae063401d81d719e206942e28db904ee0e9c57195830f8623245af818d007633345249295207e1bcc1cb8c0e83d72b8c0cf818d0076333452480dd245a54cc0dd87d903d603b440a8277195d23260c6803b2aaa2b8a45cc3fd2969063666683eb03b1020e6c283bb0105056600388ca82932f246a28149031a0562450cd85028e1f0c2f593152e5e504c2eb803f0b1106a60d48026912b1ee43cd4887867e0d82441cefd054e3c2243ececf1d5e0a6472f487585364442433c35d0cbe343c0c540e1822a11ac07048658af216342c591f0874310641d09327251e4e22430d1a7216a0a8c8ab43c7878e41247e582a3201d0e3635a862a83db1ddc358838c802b00540f643cd802a0f32268c01509a1216e00a939a907f00549d5418d802a0632051c01501451c1e00a8706906f0054a754831802a2a5a3d0c0150f41207e00a8d2690170054a7d47f3802a46220dfc015037d1f6600a8d9e819f005406747d7802a35923e3c01529510f8600a83e08ef700543bd4675802a19d23b9c0150ee51efe00a909a8f7300549a747b1802a3c423d2c015282d020e00a80828b1300542c4478b802a5cfa094c015025107de00a81f68e5b00549da471f802a5b1a37cc015178d1bce00a95de8ddb0054ac546d5802a2a1206ac01501a91ac600a88d68d4f005467b4697802a49ba25fc015097d03c600a80f08d0f00547db467d802a4caa334c01525c1054e00a81528cbb005490d4637802a4892315c0150c6d009e00a8026803f21ac342801e87670ecc00a8d850c56020a317c4cd277118a65a78c848c4308e47e444cb9e92132c15682b11e35180630090b723564562300c601053e0ab48bd4601a1a60a9c85145f9851a3a12141c0fd2c9a0a0a2fbca0118cd16e615682b11e2916c60c986c118c9165e00394150075161e24486a08aef438482e456b802a49448a84541880251c211ac23512e608a495444e9800e14fc01d42af855e42f479182b121b50abe27482af236513a615684e88a3b147420e453fa09e3f6414990088a3b377c04544e985563d92265d0cd05563d6a20ec41d253d12be82282b11e09122e36181928103254c040848b0a2a2b52245c08115a111b603e906888bf1ddc211445b803a042408b8fb4882318c431191fa881307940f084e9292600ea165c2cb0eaa00ea1e9d27b00750dde50888ea86e7037401d434b90924d4442293012e524dea197c61b29cd0be600a81e528b50bbea99803a814b54443ec8aa7040101fe1f49242804b39447b94023a23246141779166803b067ca014015802a009431786290df1005600a80a5160a044451a4015802a00943434015814a008c06e8d85014a008c06e82f9065e009403f80150c52188400e964104261a8405395db12f6238c4cc432f804a029431786290df20f4a17cc0a50046037423681b4804718bc0118283277200ea012c07f0a4e0cbc17c8025014a20c4071938d0696284c4ba8a09082e179c28b92cb2d4d0d2e65180a4865f0094052832f12c616e4509432f85f2009403f80a5271a14ac2f8845b065e34b46a285b9085227745048d1b0a2e46dc2088974865f029417c802500fe14ac317862112ba255c28b800700761ef436c86c923b50be601280a5264a1b749c689bf140a28b44bb84170f6a23bc2dc96b312b5009605293250dba4e344df845b004a) (q (ReplayFast.packedGroup 6 0xe9433a41018202001a0dfc007037d1fee1d1897c8b6f0fac2db43e1aca20f82289c5130ff5254e3bb8952817f4bbc05f46f5ac26572ca1982d087bb03ac37883dc88df196c32a874a8507584cae5943308de187414144838dea120a4e7c60314b6118c52c42d19e260b424e6c62303c2079431884112829271e4e382c8929717144a547558c46078431884110ea9272e71f8e869393359c4e4828d053637ea4e4cdef0522389a4e3c73f01f901be0378026938b2fa41f38bf2938742ac4e1908d055a44724e1c293053642b24e0c9c11b2636841538d989383270414f82ad1bf5270671382a31bdd26ce6e38dcd0f4e36da369c5cf0b9a26cc3698e22937f017417c49bd92862344b8149b9937245ca4ddc14d0282009a18ec9bb137a0c7474349bd85460a9c74549bb9d763a4414f8eca93730ab4850431d855a3aca150c9b9063a0a9415049b9863a403c1558fc48d1b05040a682f88907120c34693fc8c2f39ac737821b1cd10cd640c8825066a0cdc004861704e926d634b83e29367391472185d8871b19ac1c649a7867e269a4d2c3eb25d1259619f968e9007411478282ab1fa1158e081889910062014ace856327b924de101893691730eb484b4253a182094c8df42d58912029a011c2d5004521d686484911d2520ee3018abb08c62af2129d10504a63d523ecc40d15591f5e6b091ea8aef15dc80447bf808234dca8947abaa762b0a3d1cac30a362b123bdcac30a2a2afa3bcd2570cb210423bac5e50f55054e1b9831f0249053e0a7854702a61f1c03487d688bf163c22f91508de71dbca9545ff8bfe18cc8b2828d225918ce15388748bff465c88f829122a513e632d895c899f1c8489285fe82d34ddc0b48422898f18cc2638713099d126631f84911a79114e076881488374b14a67441582660bba06ec777074e037419f83d90ef21efc3bd4371969e1d941b040dd867e0e2499382770d61028e433837115ee03741e88b530bbe503459a87c31c7a028c5ae81b5260e04cc0c988c7067e1d6c2434371838a07ac59a8a6325de064c06e8b4112ca4d6447492d711de4ccc1fe922d16a63b0c415949d16962d641778d030fb107ae1b881ea874323ac41688b886e3595453141eb838a067c0f581cf02da064c9c888ef266638dca9341eb96a6071406e8b4107ee07ac4158b5883d703741e18965106e06bea589583084506362a6951d09f21f5a051ce3d014612645ae40dd800e2d4c0c681af15ee105c06e8b35033a20ea06ec18d03260cfc06e418d94c61bcc00393db16a617844b2818d169a145c5a585af1a0607ac57b92f111d24b5c2af83b52caa55dc3d4960f166a1d6c04387d9004e0d141b141eb8de606345a6800727b62d4c2298b3507d207aa0c6c7710de617844b2818d15ee20fc1b88b5c831b1dc42f0841528d216544da40dd88324d24a6e87fd15ee028e4b280a30f460e8433e83a7067e069406e80070832106c05b894081bb1d6c4d98b41134a1dd45a580dd031a05c45a949a581ba1f0a1d0c3a7067e0d8c1b0848707421f0c06e8b40814706943bb896501461d6cac1833f074e26941f140a3834a028c20c932281472d040d2877712ca560c3bc833f074e0f8c4d2876501460fac97381c48147028c06f877a934b02dc1b18361008e0aec4d29345004d26d62af8b5c9367157c5ae8a450106180a433c5f50389074621381d08077577401d42898512219a4d6c28915c9038614480e0934f5a7c01d49a5851250124d1c2892a91029614480a486eb0a241ba47c585121f12314c2890c51072e14481ca93430a24a4f40a3814600ea383c70700752236446803a933f526c01d4831906200ea003c007007502fe14480be933b0a24a6c499b851237b22dfc2890b7d0a06144828093330a245ea49978512343a4cac2891c6504061448100837f06fc01d46ff8dfe00ea4c8c28924e926361448d3a92ff370c01d43e187c200ea4bed39900750ede1db803a92f35a7401d477b8ef600ea33ac675007525de94c803a8ee71dcc01d4975a40a00ea3dfc7bf0075060e144818292e70a244c6496f8512416a12fc28904bd25aeb43803a91570a24455496985124cea4b3ce9d00751996144866492c70a246a8430d85120c323d8c7b10075258614496e692bb0a24938495b851234d24abd6430075254e71d803a8f171e2c01d494f851234324a4d5550075251e14496f683ef07dc01d49438512506a4a0c28928f924b6b4c803a8b6b16d401d4929ac0200ea451c2891145249614495988ecf1d9c01d491da46200ea48cd2950075035606a803a9223341401d490f85122a3a486c2891b9d24161448e56904f0a2441348fd851253e246bc28927dd234614491e691970a246f248a78512229a450c28924b92206144923290a348dc01d4839851248fa410c28910a11b6691e803a8daf0a2490042c7858e00ea161c2c3007507f60fe803a85770aec01d42c1858200ea15fc2bf0075037e06f803a857b0af401d42b5856a00ea15cc2b900750ade15b803a84f309e401d427b84f600ea06bc0d7007507d60fa803a84030a24100432985120ca2195c28906550cb6144832c84ff0a2413f46cd8d9a00ea18fc31f00750c6618c803a8d0f0a2436b441185121b62142c28905090b46168803a83ff07fc01d42c9859200ea0cac28903290c5e18b803a84ef) (ReplayFast.packedGroup 6 0x3462a395cb1db60d741cc80d1183e3b6c1ab835d01a209c435e85d10b82038411e823b04461b4c4d9866f1e6e341c68940e181a203840fa80071db60d741ab8581051e2fd436087f917f90a3e76d835706ba034413884351ae909c670687a71c35034676d835d06ae16043fc80e104e2359c15e8edb06ae16042c1835101a20e2cb6f8e4d073203841388d67057a37ec76d835706a203442c08583071607d41ae85750f365c5c1728d5484e33b6c1ab835101a20da41cc80e103fe0d74244828f04e235c2147ce011bea37bc6f48dfb0ea619241e582c7066a0cdc69288530f9a02c401b84671036135c13a8e051bee1a8c77742719db60d441ab80d101c207d41ae8d750b020da42ba82710f3616042c1838b0cde48ec1474271886a0f2c19a883c81a30e6407081ff03ea001c76d835106ba0d5c0f085d10b9e09c46b383e301a20b1c7138dfb1c2a382421a83cb088e3164721868f06da34fc4c089b284e30e6407081f5000e3b6c1a88357057a389c6fd8e151c1210d41388f251b8d09c62bf85751c0655ac25d40d183c23b6c026835706ba0d4407081f507320b34138857f0aea380c068428f85ae351a068c4bb096a0a3c0a380d0859b16042ba879b04e20b3400385490a7612cc2268deb05b2385a226c597089a0b4c2ea8d1e889b173c2e8827107c637a463083cb089917562e785d104e20f8c21a82d31b5e36f46e083cb09ae323a2cbcdef05b238aa29dc5970a7636dc1758e2a8b2f36cc1758e168a77001c29d85cf0ba209c41f183cb0b2e10d4630844c8b2f2f9c62c8c6106da08ec67e453b9bd236bc16f8e0a889b2f5c62c8397028e2c621ccc0e105823caa070cf2b1db601340f0857f0aea113407089c92c2a02dc1cc810b022a01bc25d82491209038676d804d0afe15d469884bb096a09640a380e0889b3b6c1ab835d0b024a045204447886a08f45f3439983c215342bf8575096e12d44868398888b035c0134399810e0352147c5d10b9a1534043810f0186009a140c399053228f2049c53b21220aac223408b81161abc003828f012611143e284110cae0a02222c59700fa1134049c08b000e228c2cb809308824a6c9304281850211122cbc00701260a84147c08b0d5e28c4003408b8116001c2cb85d505320a3c80745d58116024c77e8093000e165c1468f008b2f024c77d808b000e3fcc1528ff88117001c045865b14920c8c343408b8126022a29dc2950532111a274c6310821111e14a8f3105263c62222c36107aa5442196c00707620802193c4b906d6276424084be85cf272c14f85f91d0d024e00380930d0d0406224807d0899024e3de8d5309d2356c26640818102507c7f9408186020c0c562407d800e01f404085d5282902060408327000e1a1c03e8007083a02049698321064e01f422280070226045c08494550c3a189404986a10f1a02dc4b480d9034a25040d286d7128607946c78e991caa0d1493c4093800e02dc36b89431f5a25a406c81a50126363c74c409388ee12e42f48a4481030204173807d000e040419180928203020403e80070a760cb2049d5a12829020604085f10b2e0b9c03e8445088e001c0f28943016e52844b486d7034a3a643e081d30daa04044cc809306ce1d243c194188f83001c17380b70102250ca508597137a1d24a9f85bf2b7914ee39f941481031ef42ea859700fa001c29d808114891756173873f2b41165e3e082e700fa17ac00395a1140a165a045c08b000d0e665168f3e85cf0e6400382e70d0d0e66003807d08390bb685f8f530556465a173c07d000e09fe39f841c846f16e478e82370482396475f82b11d2101f63de807c82df462c14e8f3e80fb569413f824302de1114003807d20ae3fac173839884ff05bc222800714960cb403e9057073202e417681091ef105be222800702de0c84a928827036a0d44930416f9bce1114003961504fe06d44a1835124c223f446585d502de12bc13f88cb128623f40b785d520d109fe2f5940329ba068c13f416f8a120204903816e9497196c524c36f040118b64c180a0814b0a1430e862d01490dbe0268049036906861b781a0948f432c15691d2948b3f4483482ad208901be2c1857f0a9a01ba521ce8505363a42520c65b009a08022dcc5b9283928f68468f2d0556446a51dd14323620a4c86c4a0592d206945024a399ec646c415590d8946b1b54b8443d792860f5c4a34a318cb610422dcc5b91e820aac8564a2d9e5a0a4c78a49479286251c948827e94531abc4e9444b88963e02510c29f2121287650e829b052642fa50ed091055a44b250dc03f008e062a1cfd15f073e3cf229fc73f0a7d1d1e3a3873905a1285e28693c894271a64ac042578b3a095cb524a11a09e41ec1568fd8941f1d6c9d74a09872e4392502c1b90376011c4924a018d5e233a4f8c7cb293927ae261850d07fe03ac2b181c92d0215bc27849dd8bbe345a38fd3830e3d22e62cd92b090cb161443241eda75207b244ad383112918a61ab86288d231a4445c449980621262144c3590511081e28582069323264400349d5800e357a01ec03d2c510e360f2838c85030a04003497f8d9a25fa1f6c3b907d9274e899800693a3524c16441e783ce1d5c315497d83c20124163947328c60dac2d184cd0d0e28c424085850bda196c20886ad0a8e1aac32e85d88ceb)))) (q (q (ReplayFast.packedGroup 6 0x26aca0185eb2e1203e49148047004e16ac3bb818c835f16ac9b3414587862b0ca06973b14da020454f40979586177407485990bf65c7444c4081835e067c561892102da1f640e78081106e2afc4158abc810302040748145250502069468ac3157a177c1b7859d018a037c3648081153e025c55f850d09865224ace4081a5de2ab44b4827307d230e489591270e7e020204bcac3157a177c2ce8771082651a43d187ab129a025c53e438980864afa142c61d05090b161d382c486f33a9452182ad05263ab21bac7490e7e132a19bd0ed249d0cb68ca82b11e850bfe11c82211d3d0bb685d8a3a859f3c9c17a8f4e853b0bb414e82b1055a3c6214ed4c921610a061409420840b435c844822d1d29077684390d3045a3a420b7c16f03b907ae03e894e82df05bc14e82b1223505be796829b02dd077688e8f410532462a0e8c491116a1f8456541b780920cb20c7c299201105c60748397072629e20b2d51501d10566074815702b629a2080ca35003903a60748a57012a298456f85eb0146589437283f111da231452d86c10e3a142491440e981d24b4c53040e98bc203a4526957301d2293420b815902e204040b24171800e0c0c17f80a31af6293a080c15901d2293420b85e10202110420c8a5325e2057447488eb11de1a1441693330abe180c2ca94490a1205c419194f482e3157c3018771000e293c1028379066634844c88a4b1072387c52d4101876a04020b2d1670832063c529415981d2293400387bd01461b941818af911da23140ac40e9800e1ff4529935911da231407487bd01461b941818159a9ea33d2074c7fd14a64d6447492d7000e0ed461b8a552aee296a06bc05d004d02560ac81eb012a035c0ee8a6881af10b42018dd70332066c0c7855f0c0647d496d88992dba2a8c2af860323ea2274431889b0d0a165427e876f0eda15b43b583bb0b661f2c2f080d701d22a840b88dbf117103a607186dd122604f43fc93690eb62a943d485530dd203a4363846481af17d43e180d7031e064a06bc7cb0bc21b044ee87a911321d6c98087b3077627ba04ac3af0b6610043e58165028e157c4f98603012a0fac9578374812b051c166855f0c0647d444d8685075e10043e580d70db202540fe875b2c462abc87a8ab081af051c16684010abe180c8fa889926021ed436e816513e616cc1d78777036e560c21682e12dc61f2c0e8834301ae5a320dec5d11306197206bc5e100c2197401380d7037a43b42e085c30ce618ac13d88150d76038c35e96dd0f5a0f9c53541d1828e0744166c5b3075e1ddc0db816513e65b8c19f89652a0a091c021899700c219d20f5c5e102b22934a068a550072100c47c855f0c06165498391f525b613f452988991136227436e856d2b060e9c19f96dd0d0a218c69080e306de29746ea9221185e1424a94843d01460fac9b487fb14b6273c52c80a9149e39dc120849482b30564b988a5303bb0ff4a5b85952a450566977877706d2178409e973114aa23dc1f383f71efe157c1d392c30f96473c301875d0ebe5a442ca91f509fa226444e856d0ede4c0443187b50d4a1c2444887c903d620cc45888bb178a0e7431e8a59061622e4365413d859a04f40ac84550abe180c2ee859523ea4c14a06889b122e246c34288b725e5056647d81dd125e04f4166859d0a86115c20b96b52d6623bc3da86dd059e056444c9620859f2514166859d0c2a1154308845708b2038c9b489271256145c2ef949111362274435886309c2137c24a849700f219fc45887e70d9247020eec13d01d60b3409e859d0a86115c22c81dd10e2056427b41dd859a2264a48892a82b3055c08188850f5e5a9a09ec159124604f449782cd035a24aa0acc1dd1236240c16687fd122e150c22b815911f6167449841dd92060b343fe8917027a24bc2a184571bb247e447d892b02aa1dc42ce88850a5904f648188f303ba248c16788fb259248540a2813d106d0b3e16687fd122e150c22b859d02b61dc42098889271d07764818401059a5cc447d96a5114a213c44d868511324c042ce8935296e1dac48b816d0f6a49b4372890b128a0eb40ee85c10bda4c344958603124e27c40fa90f483bb0b3422a845712560b3c95088fb0b3a5a9449a89f1296e226444d889d114a1dac48b93010d0a218c427816d0f6a1b74936890b075a0c641c483370b5e169449386032b8e145c0b581dd23210cde166892b13e20c64241869b075a23cc22a879b0eae1d6c3d894cf14261da430142cf92560b342f0819f11e61154167891b07ce0cdc9c787b30f6a245c3b5856501ca31b41c782fd05ca157cac189f10f962f144b586f5106e3e4a19bc2cd11de4cccb52973111f50b3e16688f3083e245c9c7877111d224d496b88fb293a4a4c99883d30cd10b3622a893f059a248c2f582cf128a0e2c481801d24520314284892b0d820cdc271438b859a248c201838b07ba24ba1c5c2cf128a24fc166892307165ccc47d83e3123624ac1cc8519124e16ac2af882f122e1ddc1d3833f06e2372ca2983970d3e242a1f1c2cd127e248cb9988fb0806150c22c8dd30bca548a1ccc2cf128a115422c892b0bce1b0426f8c2f10d10e2e1678945059a248c22a84590a1224ac2f386c109be0cde4348335a6020fc2167cadf127d0b36969893e851f096c195427187960b3a070c5472b95) (ReplayFast.packedGroup 6 0x79427f8dd5090a0be2296c8390839149e3a282ae8a1f40dc3108e7281af00fc05980d689d7044c19444e1815e125a265c715203d125e01a87d686870e9c33e834306c10a3e14782c28127228c04944958c4618c43688164873f0e641cf446584b64c8222bd3371cf1094e49b8252889b260c01340f1acaa03c2224c3e913e90efe1df8e79236e12448de43bf877e3b4424991b8877f123c1df444783ca1d52221c6c92a01106657f8b6717f65a8c5ec43b384ba265a179cfeb054e3f720dbc61d132901f603e81b705e635ac6b68447089a02dc0038247836606520dbc44d088e01f41d98247036e1122123c7bd000e111c1d9844d016e274c30e899500fa0bcc221900d1aa6406422b82471fba25a41ea84191ff6122a22bc44d088e01f41798443201a354c80c8fb1000e4cfc30493da876701f4223844d0882001a179c457088e113405b807d000e0bcc04583c72c2a06dc22489d30c3a26541d9812311960f5420c8363114e53c21d9c447000e11344b4807d088e113422b82f30116001c1e381b708ca58540858049016e11244e9861d0d6a0ecc99883d513c20d8c3de8783014609c415395a6836f001c22181b70c3a26b4998834d26911196181800685e7111c0d9844d016e001c514845905e6065222ccd7f054e35d222bc44d088e01f40038441089a111c03e8d53000e02dc4e9861d0d6a26541238457054e41dc16f8fea88af001c05b89d30c3a265412386b50ab9113603e800701164ee2152c44d08ae0a9414c8ff288af47b4807444d94e23bf2223c00700fa022c154c2a9209240641528f0885530aa415888828553403c1548f008857067c0d2842a8883354c1e3442d8be24d8a20fc6c9079d02ae2d7930d0155104e20987110e164362209d0cd0e0a433a1f1d22d033e1f1c0d3872d102a06ea1dac8370f8d0e6e32284dd0d9622f4001439987320aa415291b287333d941538f5087171b042de4271a086412c73a9047201e184c7b841af89861b8c287888f2729054e2f585ef06e61d9c0dd85d10bae06bc164836f0bd61d9c1b9801d037617440d7948708121974a5c815304e2046c034806700ca17ac91a81450bde17d42d592a5084e07142c887770efa1dfc136897b08622bfc5f98bf71b2a2f62138c373035e10242f581bb0cba054c2f787670ba2175c164838b290e52e41779235111a00741e981450bea35740d5835106ae109c0e286fd03da10c420286e520a244bc8cc8271230d054e299815300ba21421c5d6e90bd60f4c3b382870c4a18742f78373037617442eb81af05920af491a838b12ae1a821c5c5eb0ece17bc1b981bb0ba2175c0d782c90dfe0af42fa88e303890b2616486b905a106be1b9831f2caa06bc31181e103ca18c436880fc835f17ac3b38373003a06ec18f94870cba52e42fa8427038a1bf40d782958dca41620d7c40d0625024e049829482cb07840f282ca828b17ac1dd814725f23614b9795030bae286c2c4409790c226e4153829f219901b6a91809715861654036917f153d02060628d3280eb26ec9bb406d812e2b0c8fa889b0d0a16542ee806d074e02045368075281a1d6c55688c7067e04cc6909331036a58544a5406d812e2b0c2ca85dd00da0514556406d874a0b8404b8ac323ea226c34285950bba0cfc6908147067e0e9495991d5031601b4ada4097812e149c5628abd0bd61b042af860302ca2a7c71693591576007c4744165812e149c56281af02c9025e55f8adf012d05962f58e2d07322aea04bc097158a1b8c2758ac30ef617842fe8a911132038c98089e7253a2a7c1f783af0b4e29b204bc38b14fa2b1404b81af075e29b204bc55f0c0613ac54f809713ce5cc4b8488eb01d20594099935102b64cba1c5c3af14da0e2c56286e309d62b0c3e1877b0bc21bf48fb91dd153e2f3c29e438b958a007406281af157a157ca6f8d97153d025e54f8a6d28a23842040c09715be2b0c04091f511324c041d392ef2b062ab41cd87d9270e1ed4673856d0dba0e2c55f439b812e2b7c56191f511361a149778aad074e4b5c44c930102da067c3bb8abd2aee0e6c3ec8ce7157d0e6e2a786d912d61d6c2e094cf261a20ea1c5cadf158647d444d8685113a218c2ca854f124220dc9b48dd5157620ec55e8509092e43d456c81f52775025e56281af0102025c9778aac835f2b140b685f30eee2484b8485ab003a17ac9158605008e1b940599423031a360c01380690fe501d603a8aad0bca0e9c0748a6d281a2b0c0d787bb18662b1203ac075074e0cfc1b18887009a04cc9778a6d05c21ddc20b80e902ae17942cc83dd157e0e2c9dd817b2aea1fd45618c2f0a4e2b121c5c5af0ff203443cc862d0f8652b4afe4075874e1ddc940807507162ab203ac3a70eee248419f95fb268a26ec49095fb074e221c0268777067e4d1434b92ef14da105c09981fb25022aec1da821906d203a448f813d015a01d456185ab0f421c7c13e8db880eb179498f94812d6255d40cc839b00ee01d4935438b95760f0c07487d9071629b41ee945f16ea2afc56188070a4e23c457c8ac487172af49cf838b157d0ed60748599074e1ddc2b8815714da067c97795830fb213f456197090bd616ac7ce814d0c0a202c29c43af882e0f72040d72701010e665368abd0d82157c301801f11d22be21c5c92102da4bbc0cf80812456)) (q (ReplayFast.packedGroup 6 0x1654b10824d114a0dcc42781b5026659541ff8305087a05bca00401b8bca01c41cb80790b3240bc1f58373036a04cc9bd87f726a21a144248a330aaa31d423080c72c9e064a009cc87164617841cb8a33002640ba00cc00d046a020c27280190036321c59185e1072e4f0a00dc4e5010608d400680190bca0294592859500360934177813301f5093659281ab87d64ad207dc5950bca588444d86850aaa59544a8816f1cea2c7c9bf80fb010e26ea0b7c1410b2a1794b10889b0d0a155423088c7113e23144a884350f4e2c7c9bf85af01f626ec93c80871caa12ec06385090cf21c840c940fb9a0615fa00dc007010600340528b250b2a588444d86850bca39cc817903f07d60bbc1b98133163e3bfc2aa84d700364dfa052c0070bca003404184e5072e055c2cc8e73205e06041f587f726a20dcc342889d036a3bfcb5281330aaa31f481f868309ae31d400dd035010e1efc3e14019971a2ba42f08397205e05e4009c3eb0829003604184e50bd64f5400680710026006400393e3023204542188b612805006600393d518c62c6c2cf8c6915be001c6328463032616c433d8519003e126a009c6db0b4206ac2998119022a0932006d3d501060034288800709ca318c58d807918ca39dc634400d802600642f5801b036a06e417781a5001a265430f865f01f5003600d8013001a17ac6a6401b8026005c9ea85eb0bde04cc288801b2806537479585d702a60c840528281115616e20a9c00702a502961ae8a41014a05ba00dd3d509ca004c288813306e60c2c190801b099a4f8c29981170916453a190d3d5010613941cb8b1f164621fc58e401b86e6005c2f585ef00360c8461a81951385006e18583d68027020c9ea80130036595432e401ba7aa020c00985eb280618f40dc4013800e139400d801313b625444ef80a7262108d604184e5245a08d40f1801312a2540c9c1855f29be04cc3ad89e528f21a1444d96a513d24f54952845b014e1e0c4bd4235846a393ca6585db0c220104a43922d0106544c99e801d09ca19fc30492410bed182610784e50c1243c48c783052296043468a8f9105ea4632304c4e50c120e5c59281ad163d19fe11a8e4f2996176ca43922d01061844a89933d003a01042728681248217dc1cb867e8bef001c099883f245a31ac6328c6918ce2c6c2ce959d1376226c95186850b1e155c3ad87f90f36064c33c83070bed1a0600382351c9e521c91680830c22544c99e801d00e204cc0cf868118d631946338b1b0b3a1434ace817f113205542b78871270a073a340c2351c9e532c2ed861100e204cc041867f02f2393ca43922d0106544c99e801d008208dc1f581930f7e26ec07688508cff532c91683e707d626ec58c827708a508de9168c7d19060f9c1f587d518be038c4dd827707c508d60038611245a1394339801d0cfe047408d8681046e083c3e182348bef001c63585f718d10cae003832a846f0c7c3a38741046d1a0633f922b0b1e15f4308867302360dbc1f18629056919fe3088675a45a01f2339d22d0c7b034c4dd461189ca06d417780d901a6393c3e387d3021225ec48289b68b47001c927840487af452c2188d491bd60f5c4548a4b0c2115fe4f58b208a7f100c01c843c89cb29e42728be30b5614fc0c993d527c22f6c5ee852917be1b8c49c88d517c114fe2728adf17c513960038bd90afe2d8c272853f15f65a9444c855f17c229e491084e889cb001c5ec857f16c617844c2898903262f744ee86c10a360ffc18488991136227c29f810310d64b5c4628afb27421c74b5385bb0332066c37086df01ce1ea42af84e509be2f8401b95fe8aff261c29f8afb2d4a2264980857f01e229e22bfc00717b20fbc3da83f119ce1b740c98bdf1bc629e229fc08314f113a60038bd90bc216745b196a51132040c274940107d60c7cb5392db085203ac17a8bdf1d4643aa274c00707fe2f62228c6bd05a10ec6a558d2e870f034c37a85ed0329050e2d1814286430c849e843238c4613a2190cd530a7d0a66003842081171714741407d81da26ea003c29906460c84045807d000e0e1c0da82af009a0d7425f438786460a64190807d0116001c4c88a108647022c03e800708a20c8c1cf83870762549229eca3706450a6603e8007053214f222ec61d2a150c8e191845d294e42f222ec45d2b6d0c8e8af845d23050a6631e832300fa0a642bf463d902e0c8e191807d1321185656694b715410c8e03e800706460124045892511a50c8e30a807d0533413c0038f0d05620a6483d83232011160e43e8e5f2a2e0ac4773432d865a463a191c65b2a2e1abc19185828c43252ca6e4615876215fa14ed507104e0a72309c5cb09fd06de0db89ac8c23184414d828d229d1176153845c8c234434153911c80b301647dc4609872e0e4459045fd86fa0e0c1af45f987de0f6c20245d58c82088493e419197e62fd45fc819117ed0a4e0c18a3705261cec8a08493091a3b622d3d08321fa43e479386a50d01165e1808a6c8b130514051458392e60ad22bfc07d08a115d648282ba8ae30e1c58586a929b5154e84f828d144115267d8933f20190a4e86891a9052644fa03ac0d3245a01d442d45438e322204157453d8116284229dd04d20f20a9c80e44bf84020d5c9434143897e050c00b949481071b3c04144ff8b8e17440d2894685f3) (q (ReplayFast.packedGroup 6 0x134421180f08077001c65b828116920fcc566817305de2d245668133049a327c996880126a2055c2018a2b2632101c2b28c75074e38640bd839700e2300c14585b503ea0c5c4dd803b0d2209ec1a186f8851709341f98c9e849b0a041268b488503020c56640df81be1112126cacd049a07140ab817319a6100c2af8cdd2916178c4178c750b6e372c617839710f61fec601424d849a0dcc669840310d909361268083169109360ab83bd033a14ac0ab83bd033a334c2018a2b10da0c7c4bf824d125a170ca96882f18ea19f419f83a706c509360ab8173080628ac099855f0282053466e87a52916047c6ea80710dba05ecb6a87f4846f0c3c5674235800e507a0e1c1c317622b7c5d9908b03862ec41f383eb172624a453741c3833a29bc0418aef19125a920cec1c319b2287c56f819d175a04bc29c93e283af0facb1e419d800e32cc0e18cd915be336c0a28b4502ae100c0ce85b7193624a456441c38abe5b6cb10800703ae326c0e18bad1966226498092ef25f631c20ebc0071966070c5d68a1f2e622d14b8a8c7109a22b220e1c1d70386326a0ebc00703ae2d1465980390abe335cb52889b0d0a17842ce96a318e20e9c19f8d2111325b7420196b311de1ed493682e517fe54a41f581f483af001c65984030f9617840d28ccf277a5274b6d930518e20cfc4a9419d800e32cc99687ff100e4b5c478819d19b22b7c66d87b50abe335c2f283e711ea0fd20cec00719664cb4081889923ea06720e1d54b199d06762af8cd682df40749b28fb080271cdc39c80128253455c759848f22a903ee01f804305a101e61b2878706bd01d639e868680370a2c84a849305ce3b2200cc67d0f2d004e8d18ecf091e46a2006c00709ca020c006801b00ea157c1c780fb0252178497693c31132229444f807100f221c442788c50026064c00c89a518c631942d7851b0d8a19e49e5967080331054a404013800e1394041800d003601d42af80fb02521784976889902060e3c9e1807900e2055c0e0816f00260dcc18f819d284e316c2028018833b001c6318c590a6206740e140138bc24bb4452884f134a004a0b7c00709ca020c006801b00ea157c07d81290bc24bb4452884f113621ac1c793c300f201c4a408133038205bc4d28c6518c61b242d78699018e49fc2308a1718cd05be1b9831f125a170400382e108520cdc1a685731c064d342d787910a823b52094c00702ae07042af838f18d6321c2cc812902de320c955830513da01c403c88af18e905be0ab81d68253001c635838f0abe321c2cc8157032604a43368c828253001c6358311284e317c0ab83ff0b6e10f44f68373108a212403c810326a231d4b53937b0a4a11f407181330752140207dc38f27aa4a9456f93e328561e3c0c9852901f63204638867b20c2118c63c40fb800e4f5407d8c630622100c3718ddc81f7055c289407580ea2c949ea8adf27c62c7458f81930a5219ec36085bd164101d6003855f16462c6c1c785952c4222944278417060a10f200dc0070106006c5748b1f001a254407883ef0abe2c8c58d838f09ca01d40c983110d8210f4423884d003e4ccc58e91f527aa2c9203ac0070106003400d8ae912a203c41f7855f16462c6c1c780750b2a4c4c07283eb00b62c6200dc00d09ca006c07d807515be2e3203ac00709ca48b4b74965518d627a463e80f107de0c1403a89bb01da0f8c43681be81f7157c1c7819301f62e2c5c693d5254a2e1ca158b890f1e19ecae440fb800e157c09480fb18d604be46493e281f7064c188812901f601d2094c9e908b6125203ad70900e903ee07883ef03260c449169655026605044dd885b254600740aa8c8718fa1a0c9098c751a06320c11b884a80eb001c4f48c6b2caa06d417780d300ea25a41f593810f8e0424887401b801a13942ce855f071e006c0c980fb252e17ec44c88a52602213c003812913b603c41f792de82530c444d2843f087a0bbc1f383ef01e204a44eb40fb800e064c1c78b852d4a0c44052c8a5109e4dba00dc01b071e16742af92970bf622749a880fb114a213c44d92d7014a269409740fbacaa48b41b982ef063e04cc0a0840902fa03ec013412f800e48b44ed8c5918ca55dc1778133137605f407dc15525450296003859d0abe4a5c2fd88a5109e22749a8838f00b626944ed80f100ea0fbc0da84fd026651fa02dd655245a0dcc177831f0ece4a6c0a08409129609dc013401b800e2e143db96a480330e5c2ce81572aae5a9c17e831101c6579c0c94013800e102c62c400d8abe001c0068235010613940098b8518d62c6c63485e502ae0064b2a92ed11362274435868525ae4d4400d8c630b5e319402d851b0a1a064c633869924d2583cab595cb025d016e0038083163616742f28c6509ca016c0bd855500e208ec1208461018e064c2d884ce80b7001c2f28133036a0bbc062844300b5006e003808316361794976889b10d6139403c9575026606d417780c508863194231851709c500660038c6b000e31a4b2a85e514664f0c099807100f206d41778c63018a16bc632960f0d9235046334013801a08d404184e5003201c40098b8d17162ba42f2859d2d4a0e5c03c903f113622746b88d73205e2e1c342935107d60dcc5c481b51dfe04cc2ab817d0aaa1d6c0aa846109ae4d6c25190348027004c2f2801b164a) (ReplayFast.packedGroup 6 0xec2d5812f033a01fc71e81a50bd606e409981d9010104be03f81a5007617ac0dc81411c7a16ac30381332806011c09a922901024bbc09781c303b34bec475860326a21664a4141c38102277c0c9813707a60ed429c41378d860fac03a9048807701fc71e8137007602040ec88992602070c97d8081026a0bbe1f881928387001c01d813700fe38f40ec889b0d0a22649808081026a1f0c82783eb0bc24bbc19f83a70a8240fc3d981c30aca028c66f8377072e30120ecd1f52d4a2d1a0e1c3f1010104d603f8135010104de03f8137010104d656f813480ff01fc0ec85eb245216ac1778321033a2b3c2d58321033a29bc0408aaf288a2b1a0cec5f50102592c0e2819d03861b8c20181572e0a16dc0cb837328050c860a2808102fa2cac5a183e7136206742948a5885df01fc0ec85eb245204bc0ec807f155e02042fa81c5158e3724b8e88d8825f007409781170929076604081d900fe00ec1f38ca10abe32748fa83351131076600381d900ff157c0408adf007601fc17e82ef193a17742ca84012802001c040807f05de100456f803b193a16541f58319138a36c48bf926d18b6367459542ef81020fdc56f803b00fe0bf41f391ce8507001c21140bb800e108c218407f800e020403f97311b3a0eec212843080ff020456f803b00fe157c38180bb29160a0c595900f0b5a0fac62d83a7086240341f7839709fa2fa43b7869b03ea405c8018fc48507020456f803b07ee522c63640bb810232745138a23188e2d1a03fc08115be157c01d807f193a289c51185e1188e50345a39731175d01fe56f803b0b2a02ec6c2807f050629fc0408aaf01d20fdc177428388123614040830505050bbe1cb80e48507001c0408adf00762fa44e28b011a225c845b484d109c901fe05d81b5029a36142af808104321a6c1dc963300fe07d416889c728221b3439e8f1710a101fe040843107de2b7c01d87030dea01fc01d839d010102ee0408adf0076157c38182ef04321a6c1dc843107de02ec19080d305060cdc1cec9f119310cde040843107de01fe04083e50b2a17748fa973b205e410c8238899113a183498093511166482c3d988350eda0e7403f89f10a3e21540bd4321807616540408aaf07d63444b448615017e29ba05dc3b903ea0dcca0385b3028e02ea177c08115be00ec2ee82ef06e629fc55783ab01290bbe1808080859b1c244b6860285171b94040840121160fc46ee83eb11d20e5c3428a7f0c0607e62cc85e50ff506b61a1862a82fb2b7c2c44081800e020401d81ad0bda376c2f0817d140607e4646973b18c6134455d424d8d8e1d7c00841f9800e05f4040803b035a17b46ed92ef22fe318a0d6c00702fa067c50181bb0372011c36a83ef000e020401d817d033e157c0a08cb51bb647d4a5b84fd1132318c3b59301074e202c3da86f1033905f60038abb000e2e7c2a08007010200ec50180830abe2cdc65a8ddb2d6a055c2ee8cb902fa32342fd93051132226c63183af02065b5434283a7067e560c0ce81c90dba348429580e31baa140c28281f90b9a21920bec007010200ec2af8d111969016e00380f500b653da040c0070b5632c40d6819d098605f45cf8145166e17ac55d93e12dd2142465c88df191a4aec49494dd10d202020d6c0070b56592c55d417d800e2aec0039709003a280c3394137807604dc2ca91f511324c04b9892fb049a2e1c20180830c2904de0d28bd10106180a09ac03b0abe06b4977833f074e560c126813512b22bbc5a385e125b616548fa86dd1132226cb6e868501c6348409b81fd075e06749c98094826f100c01d89f1168504d61d3833f25de5a94452884f026a2ebc5128a271446100c3b083eb075e49b40ce8c0112fe120c33e8910826b001cb52889d26a2226c3428899260217842ce83a7067e4bbc38181350eb61d7c3ae83630a8204cc27e920b0f6a15540bd817d0ede11540188397026e1a6c3fd83eb13e22154823413796d2375c3758199051504d600396a5114a213c44d92d70d0a226498085e10b3a5a2c463841b0f520fac09a813708aa19143fd854109fa1ed43b7876d0d4a0a2c9368b6885175a94452884f1132375cb6e819b24da263c264424d828e0b320d6c03b0516157c0d682ef163a31cc5c396a511325b7407192db0dba00e44ef83af24da48840ce8aa1049a13a2177c77107fa0cdca5b41ad80760a2c0d6832105dd0cde49a8595168d0c861fe8771126a03a2177c03b05162a840d6c05b033a0bbc0d68c6e85df4bdc1fe8771126a2d0a145c0830abe180c8fa889926024bec550424d8a5622b42bc83cc80b703d42958c7f0b1a59543138cd50ba659b201dc0070076327c65b824d1762016cb988b4880b7001c02d8173145632dc01d8c9f049a2ec4566883f19ba522c66985e3051631d49ac83eb05022534474833318061a14173c3b906ed016e0038a2b196e00ec64f824d17622b3441f8cdd19a6178c1458c7507261dc420092b907a20b9c4228437060a0c04601828125c60ccc3ad805b12210b9e003828b18ea32dc20095708517001c65b803b193e09349778bb085034bec1c9815b074109960ad839307f217941e8961f2bc6593c36085bb033621144238849020621ac96b93512cba1ea4a4180e70aa2099427387e924cd09ee1f38dc906124c3a01dc00714562b3401d8bb10786))))) (q (q (q (ReplayFast.packedGroup 6 0x165409e85e314d6039463689350f6a0f9c9219689072e0b343b7876d0ebe1a9453280f914e9007603680111b3a157c30191f51132040c07483a7265a00b402c808d003a2ae418c80f7880a10c2046c0110bc601b44f88ab080b300b42f0855f0c0616540368d9d23ea226c34280e9035607e2016cd9d01d2055c036855f0c0647d444c8103265a22749a8889b0d0a4c042ca83a70bc20da409e8059067e34840ed83ef27425a9c0cc819b01c600b41cb8907126a4b6c67386eb0dde039c3b686dd15122a0c03b8a81049a4efa016c157278a5204810802d00aa077c9be405982ae01b48fa889d26a217d400885f9072e28249e2853f207e520401d8071047e101c099869900b100760fa855f0c0647d444d8685074e2ac41ca90f5066d004603680112e6203a2008c01d07d600442d695230726056c1fe92fb11d620b4b7c820326a20bf43b889350b32520c0c0813300e20894b848a8703ea13ba00ed7210023007448a80110bea0404308828280235cc4074855f0c0616642f2801d122a133c55491f511362294342884f01ee053c1f5818d080249b453c83b90d3607d418c816d06ee02343ad834501be1144008418d899e2aa48fa889926020bba0a7c01d099e2aa40a7908b0325053e267855f0c0647d4452884f2e6203a40a7926d09c9053e2af860323ea226c96b87750eb6053c0b6c69b07725cc436c81f512ee0c64a37414f8abe180cb9880e90b325a243648aa281ef00742678aa90abe180c8fa889926025cc407485990bca244c09e8a9d07ce5a2492186430eba03dc0c98e210f6a3dfc27e86a502e20e5c3b780f98d364f5c82340f7899e0f9c8fa88a5109e5cda05fc407209d00760b692ef245601b422f8615029e02fc07b83e71aea413c00e8adf01f2187c05588d90b5e4ecc9808ad315b503e6139896e815700ec3018ad528564b3200ec16d0be6101c9f1801d0b5602ac216853881ef117c91585f3156e2b7c2f5801d2e1248a443385ab008e02cca11818d0dca009c6c19264817f05b491592ef08be18540a7860300da48648fa8899114a4c0442780bf15a60fc404a8ab3157249b407b80f914f60e9cac189bb004e1a6c0da836f007e17f413540bf80da05b491592ef08be18540a7860323ea226c96b85950bc217d490c83ef07ce413c20393132d12490cb98838f0d7a1d6c05f8bc52b06246401d942b106e4fe482185371cfe16962479044829f067c2f685a5037206ec059814e8c3f01b430f81c507ce2b542f3816d0c2a48641f7922b074e560c48c8bc5106e00ec97a8ada8c3f0f9c1f888e925ae384c56a4615874e4212308d2ef099e2aa456f85eb2452071428483090dca0fc447688c50e3a18363608aa28c130ee4b62460782ae16741cb955688fb11f401d45f9950e29ec6888a648b5316a401d442fa0ba10bc8274365868a0d92275c74d11ae0f22003c00709d5064600381908b2f001c2cb45f7800e46922f7c0070bf10a3e003828e8833001c20c45e3800e199a036c00700d905a6003816888bf001c22f430d800e0c322ebc00713450c4e00383128b9b001ca7b45c3800e44da2dec0071c1d16e6003914c8b6b001c64b45b1800e50c22d0c00721cd162600394648aff001c9ec4579800e488a2b9c00710f115be00392528acb001c6f942e1800e0b822abc007247115560038a0c8a83001c5054533800e2fea28fc007142914560038a188653001c1944331800e0cc2289c00717e914460038cba89e7001c5d044f1800e3192274c0071981139e0038cbe89c7001c50344cf800e2a7a264c007198513160038cc68947001c59d449b800e2fda24ac0071921122e0038ba288b7001c6624455800e324a224c007167911160038cc88887001c5fe443f800e2d9a21ec00717f110de0038b388853001c59f4427800e2bfa212c00717cd108e0038c588843001c647441b800e2ca2205c0071929101e00387c2880b001c21343f9800e2e9a1fac00717510fce0038ba487cb001c5c843d7800e2bb21e6c00708510ef60038cca876b001c6dc418f831e3c3217fc00707d611220eecf1d1f2e077415682fe83bb3e5c78e81dd0562131472c43ab8eee0cfc1d386b123e10ea62d7911287431cdc51b439d8d360ee444a43719aa60a8219bc75b066b491c01d40d5804e1a5c06a82770185082e04d803a825f0e8c18c81f504ce082c383812e8643001c3e1872b064215f496343218e4a1ccc1e4954117c9006e00d828b897200ea00ac1b7099a4ee400381b7028e0124482883903c20ca42758117021200548f983e30076101421083be846f41d4836848d20c907c61ff80eb0a2a1b9c27981c903e25a042b785bb09e10836a1d803a83b3565416841c383ea09ba0ced45d0e7a3b22097c31903ea1ec4165409f8cb61b42040c68707d6027a03fd6a3032500ee0978081007605f40a2807f0bd648a42d58607026e24a407441358eee0cfc1d3837103b104be01d85ab00fe0694a0185eb026a0204097819d03861ddc19f83a706e2083417e8237092a0762106c00703861ddc01d85ab00fe0cfc1d38371026a17ac91481a52806020410681d907d6268c80741d9834a06e40a0804707a60762106c07f038604d401d85ab025e067471e828b145d07661d3833f0eee069406f80dd019e083431b41c3838604d401d85ab025e067455041c3826a) (ReplayFast.packedGroup 6 0x4f6c09c812729321fbc01d833909223f8c1249046812b572c04a40e99f760a9c7d940e5812a418c73e906f205211a442c8df8812b0a9c04a40dba01e406406d83590f4e14ea06dd0191cde3ec480795cb0316152480693db083e05bc1a9865f20162924a52812729321fbc01d833929ca092417940cf92d206d2060c2a7241902aead382a705f50256829841e811b3b348d084912359022674d90f7092243ea036c107005a034c1b9810500ce01b404481b1012a33ec4b4808c812b1b5c046c5ff06a20d5c1c285ee8113358c0628089249e057c71e9627069a23440c58431011a569c2a482a720960b7c7f1408d894610dc22484290d923502044c969277101ce25c8ec9007501b6069802d020a019c06c8405034a01b40dc85c5079a10140f0833f076a54941d18573019d01b60168405034a0f341b980d3020a06cc0368073080a0f649dc407380e603041da407385c21762036c581139254941ea83a32689016622c8d6a805b034c06c922d00b215ac016885a80b327341b940398a6200ea016c19f137605a2014c52518fe4cf42be8167290e0dcc06c885b2ab6044c2234021834e06a200ec01d065220e47838117022612e401d80210052123c8304029803a0ca4783811720cd008600e83291e0e044c73d401d85823c1a008c01d00e60044534802902e60564036802d15525a9444c88a50206213c01c819301120724972855f00420fac02c4089803a01cc008955c807300740398aa900525a9444d92d70bc202240d2801d002201cc5348aa30d821ea43ad8038805b02240d2801d00e60044534802902e6056403685f515be0714016855f0072180c3ad85e5011a040c97296e103921b7455280e3241200ec18a8aa2811b1794039801d11b218343d44089803a00440398a69005201b454e932d0206211444c96a515522b7c95381c480e700a4036839300220ff497d877105024bac2d688e9126a0ccc1f5868500e629cc56f855f038a180c18885e50b320b9c5324073811a00a201cc0291c6e00e2014c06d012a00740748145155201b497d88ef255a23ac41688e925ae1a143b8893b127a00445398073034a04f40a3855f077604c430185e52cba1a4c0cc819b01562b5404480df21da036c5438979076e0fb41e68333068e1d6c1f0883101ce15143d4866300521afa06dc15d07224daa044c55f0c060eec0a3814501124874543803b07222334ac98cf8815703a400e8145155201b497d88e925ae527456a407381d2051400e801100e6025403640a985a256bc4e8403982e6180c00e806d00420fac0168039011a02a41c78171086a07d41b38133154600742cc81570d825ad41ee8c2f0dca2aa455287f510f6230c38d817b02d619e403892cf007502a66e5806c811b20bc036403980da20bc016801d00da064c56f8aa923ea00e496d88992dba0166008801d00da0f3493682e514f20c6480840218c0616640b9801d00da04f4016802100b20e4c0b883971226064c34d8adf1552490cb44893525b6411c3ae875f0de50166016801d00da4c4c21c81c5108a2b7c5e68aa8804300b42f2801d00da008421d8845108e4b5c3d686c1179a2a8a016c3ff00d90086184806c803b01b400e855f074e3674074802d004201648178397150e491c055405980423674008802d003a29cc07483a700da0f9c1f58ab7067e25d42008363150e49b40998397069500866ce802d01d2007403687650042036c1cb8059150e0fac21a808d0152246480f8bcf07521e2418c803b283208da06dc7650eb636740748011003a00b45398157127a157c30185e5074e560c036902f284e4af41f58ab702660cfc998894b12320372054c7650ec600b400e893d074e01b4046904f27f627dc1f383eb0d4e2adc13c81a5067e18da046c7650ec60074016893d00da1e0c02c83e707d62adc097840680b300843ad8d9d01d2157c3018599074e40bc73a817725a100863ad8d9d01d2004400e802d14e6055c49e855f0c061794ac182e10eee01b4038803f275e04cc0da805907a202340de81b90b8218b44c1879d004e037c05b83eb284a1cfc010408d807e367401683a72b06007403685af0f0a02a4a30904f0dda0f9c19f8ab680b3560c00e802d0abe180c2f2875b1b3a03a40088a7302ae01c49d78133007e0e9c170877700da1c0c02c8785209e58cc81f842f07ce352c55b4059836a24f403681bd037217044c18ad50102037a016c55f0c0617946ce80e9074e01b40088adf10ce0164038802d1202540c9c181570266283a016c03f0b564f8c2f58d9d074e1ddc01680a9011a26ba01fc14d007e06d2046c46b2b060b8431686b10ba2207c1aa81b8805b4a941d3802d0f060984131888701ed00b695285ab27c617ac1d395830eee00b202cc06d15be219c95285ab27c617ac1d395830eee004402c808d01ca00b696380db026e00b406f84052999036e0dd81b50346036c4dd40e5874e02343bb8783026e560c48c897507a6101492a8026811b483c9c1405980da4a9456f8d9d01d20e9c046805903c24e0c4848783072e143a046c3eb061a0ca4807405980da2b7c1d38011005a0cc407b402d8b5617ac09a94dc803b01b42f080110abe367430180e90b2a47d444d88a50d0a213c00e802d080249b453281f907d6165ca00402d802223fc036860323ea226c96b88992602)) (q (ReplayFast.packedGroup 6 0x3b3c11690fe80d31224039870300220c7c1928839235e42f4767806921fd01ae035801081a31224926945c80d7017c18f832500d61d2408b87410a620abc01d883928b901ae192831f00be1c0c039883900ca46bc76790ff235242f424980698c8200bc69e4065864a0c7c03988390e0601d4399873f01fa0dd478e8d0909fe019445081b50376187402789e080cb41242d3863b00c6112c24982cf005634f2031ce9b1d9a0bd4731405f8e8a413a011c6f10935006616886570151003603481b500ca010420482e10282051c006805d137e56ac4dd80a713a205ec3d280ed06ba034400c87970d3201ac37e84050045006603281b50082050400689bf13a2054402e95cb028e56ac08780a70b5e00642c5877d0969006603281b5028e0104006805d014e05044df89d106ba01a409a87f9080d0036008816900ca06d40208409001a197403081a502420554034801903b21d0c1ae8351249210ac0a740198242003408081a50ba2171c170808b00be0b22006c065036a04840a381690f7e018c03080690812057c00680f700be0b443a387270d5e1dcc33b801880bf06d407b806902be01940a387bf00be01840aa808b06ba0d440ff8797286a0e343448707080a0b142d191c51f3e0b948b3400d836a01a4090816900ca051c3df806102aa022c0ec874306ba0d44924800d079a33ec09e4169824206d40a3806900ca010409a948702a605a4203879682d312cc22e80a70a6a4adc031850727460b420aac1b5028e01a403280410812067c3e381cf08d6003c2be858f024212cc298879b02a71d941ae80a881430484008409f9a7218e4325864d08ea4742034c065036a01040a0835713a226fc034801700be0b44357834f050e49841d3856e80d3521c03281b5008205041ab89d1137e062405380a11c6a048429882d10d5e102434395ad0df6035432e81bb0b8212cc25284b105c20e9c034922b0b220a64a47877f237e459c8e2870d04a501a6a438065036a01040a0835713a226fc0c480a7014238d4090853105a21abc20489bb0d0e56b437d821301aa02a431c865d0376176c28480ad071e01c409a813302aa06140e983ef00d221bc68c887680d3162403481790146109c581827b15f901a6183817f01450196032811b081206d433a801080cb027c0d28065011606d41a78068813f019408d81b506ae0572034c3a70ac9019603481b502a605ec03282d106ba40e481e87a7205d01a604f8069071e054e2028152813f01a40b881b5071e05340a3814102a6046c09a840902f61a340338065002204943d282d106ba046c73f83ef01c608ec04f8435209e13ec2ae409f8a66109c289849b087e05d42b181c880cb046c4b082bd00c901a60da811b00d2027c0bd4069823606d4034809f8d1a48b40084069823606d41c7809f02d2267c0ff83c900d254c437b409f823606d40a98067247605cc346862502d20f244e88069013d05c6737838f036a053479582e102a6046c204817102e63f74114817b017a0f54805836d09ca56d41d5417b836a27441a8862082e706d4033820f0d1a0e0c3104171836a0e3c08d816902e2019c91d868d079201a4ad64171836a046c0b4899f06a2402c1ae901d071e39bc09a94871fba0db411484e502e21bdca5f83212c6610920b8d00f057a05b63d3901882d3232c1e48a4113a101a604581b500ca0d4415e862102a6046c09a840900d2059c0a68141080a073441b8537245a4a8c4dd4069836a05440a682f700ca0d441ae840900d21d643d8868b02b314c400840698af6162caeb4065836a0534795814102a2054c08d89d10d1a019c034806513a2046c91383d506c2195c05486af0d7a0b8420480dd0cfa1ee41e6868927a619dc41b897b0dba1c94b19819082a7054c1e489d102d2545c0ac8135023656b4b2384070aed05660da8169023648640ac868d07922744ad683512a6905a60da815302be059e092801082a706d40a681470862046c09a8409017a1a342b5806702a60d444db81ed0831057e1e489d10e7a1ce4a6141599b0a054c21881b50236019c0ac835127120576168922713a1056609a811b00ce06d41a884071d7a10620a9c0110236019c1c29261029f003409ed48f206206847f24139887a110c2998c770935046e08d8010826f3d9c7d584e121b904d6a018101025f054c0084101834a068c0da89a106de29041008285079103de88a8a41073d01d607b837300ea041408081e508820454822837301a6036426682011072412432f9043012a369426a803b079e021c4dd9052820b18bc61c407581ee0dcc03a8c39099a509203ac0f7020201d4a92810480eb07941b9807500e60c9ca394105878e0dca080c373120a30e41e387370c9e280207cd12109da3e2a07bc1170226036406983730b7235dc6ba873f0e8a50940ca8073298e5152072c14703160054a92834d1296236a06dc0970546033e24790b281571b0421b4095a08a410c24690468027004c0ce4001836a0dbc05b86130372518c2f695cb019e0f0c06d80e9012a418c000853b0aa203941ea834d0862062c055844881cb03a4ae5836304be0392000ce7d2b96418c018904901d20d641a9818b015640e48148139086a08ec3f88449086e1f7c2318000812b036c07495cb054e410c73a8031012a0d641a9865f031602ac81790231492) (q (ReplayFast.packedGroup 6 0x24e18f800704fe022203ac089063e1cfc00383250a59001e04487490e8a1ccc39f831f064a042403a8007012e07946f094550c3a024a04bc0890e7e0c7c19287330e8a1d240848075000e20e4a0a4007800e031425c803b01a2031ca9280970039034600384b90076031406d9525003a3aa414d80d081b712e401d8a4701a20ab422b40d19b8a471a063c0c70926123474682ad1dad031e05382ad218a435474784ed1f05029e76f848f2395025e249848d1dae0a6c753409381b20694a05847713c2050c0dc408980ca0c7c19280a7080a01ac8cd8093000e045c4b48097143a20e44828088812f0c9418f80a700ca10140358093022e001c8cd82ff0e760c9c01d9473077d024e14e87290e761d04049846f012d029e05380c711a60c7a063c0a7063e0c9406395251421033e72d82b11dad031e053831f064a031c5249655036a197c25f40c7855e0c7a053c31f014e0c946a994bd016b543482740a7834a019418f8325014e290426690ed0769029e03287410e76069418f832505c20ed42e285cf29fe034c00383230ef20c9c149803a812f20e44cb8089877e0a2a035c40d06250196916802d036a0194076806b00e707844dd406b80d6019401681b5245a01b634680fc80d70194076802d036a48b402f89ba80cb0c7c192806b14960192035c3252456163c2be802d036a0c7c03587490c520aba035c31f005a0c94915811d242a48b40da8ec1014e10742c6857d1072243425a4065805a1d0408e810d02261d0439f831f064a01942be858d02c253fc3578183001e57dc20840659ba21472031c1d9146d017e311863108120c8c18f86d0809707d40064047a2d212448b84031a01e39d411f90468027012c0098031008e34c40398117046a004c0238031009634c4039811700ca0ca2023c0130062011ca50805f0e5e5094327895c80bf004c0188047009601cc08b87350469011e03180130062012c02f8073022e0ca4035824b28aa25a431289250b7e011c10b833f06bd018e00980310096017c039811701fd017e009806300be08d2031c01300620424044824f00c601ac00980310112354c12781090096412c0368f9305ea43da044c075209d01b68248109022e41142768f7080d701b40358013046a01ac9e8803080db3f2c018801320920bb414b912b00da045c0f5406da0920a5c009804b00620de4895807322461d1407c8109046900c6018806d0d0d00c6018841c80db00c4009806b00da1d24157406d806201ac009804b0a4e01ca035c04b00da004a018c04b002600c4035806d8e821cec039406b802601ac018806d051e012c00980730cb608d40888f891a5226347c582eb1f3101b6018865b00d6012c036808900e626347f182f505d244a2044c031051e004a036d517006339d4035804b00da004c8248073012e413c04480311e8e43dc8cf8235045a015c015803b0a4a0ec468a91a0806300ec11a81110a4a00c48ad885d0fc602d47ca8f89045a2b2a05ad15b10ba1f8cb878219065500c60188ef11e963c9c02a822d076234547a74097809601b403980130e6a1d24824806b1cea03dc06891a3235e3d4487f91b503a234ba036c01300be01a4009406b80262394a1280130486012c195890f0e8201ca034c25b0655019610c824300d5012e0088069002601b4192883900ca012c08b80751c5e38c42a187190e9602dc32989e103290196009806d064a20e403480fd055e1d1405a809703ba019205ac06d00260c9441c806901fa250c68484ff01163a6204bc821133611da036c06d0096013c0da406d8abe11c49ea80be80d301b403495ba811b523c820406d80d2557c0da4069802601a434387410e762762034d4730026120423f849f093a1a1c39f806904260c94008401380da0404009836b0a8e51cc0258687088e023404b89d90e6e1a74482853c812f0404036801302b251ca046c65913c21614240865d0ef101be25d803a802701b4080801127a200440368013018e00ea036c01100da023404b924d00e601bc827406d8202413c03a93a7011a040403683c6812f00ec080831d012e033c24980b50c010236080808d0a62036c4e0844f059614f41c3812481b70234298924d024a413a046c0bf01b614bc01d808d078d036e8278101214a01d434f806f078d033e18e904901b604a2037c10100ea04940678e750216059412f8049049204d40698e4b00de028c81790490202403c14882e102ee03a41238ff8826b0c0c80740cf824a00ec8248129019e3b1476384d50e2a0c0427440cfa09200ec09482a3026a033c04b4135820200ec8248129052204f4440810100ea092401d81290b4a04d48d0413da242123c891406d80da048a092c03b020201d482481250e861cac09482a31cea16948d090b3049204d616f90f6824b0404039810b0e6209c2080c2a9054a1a1c0928011020204d4298803b0a7a49340094135823e235c3a74101824a004439e8100824b00444b0811f0d5e1ce432788ce81ff07ac2eb85bf0e821cd4a2e90ff236a1c6401d82f5016e148c07f8f9a811b4934044ce75208e1244821406580ca1cf4398874905a200443818531249a00ec044808d024a0b7c759412585be456424c91548203047c4b084ea80cb0194008812500ea09b4134856100e50196032801080d301a401d91af1d9e124c8d440f7a35e) (ReplayFast.packedGroup 6 0x474008412382460042090c121002100e601c8010813b02740084087810e00420b4c20b002105961b9801082c314ac008415f8a520042088c1110021045e08b8010821f043c008411982320042089c1130021045608a801081230244008415b862e0042042c0850021041e083801081e703cc00840d981b20042069c0d30021023e047801081df03bc008410d821a0042014c0290021001e003801082b315c416d407380e6411a034c0692089033e0678ec482ab172c0de4153831e413a0a7c6350685041608282a4829b06dc15d4143891211d20a0c48908e100ee25e803a827b12d401d4139896e00ea09ac523007504a6254803a824b12ac01d41218a4a00ea08fc4a10075042e24e803a82131a7401d41018d3200ea04ec09d007503fe256803a81cf12cc01d40dd894e00ea043c0870075028e2d7803a813f103c6e94077872601da03fc3eb002501de97d815b06810136433840707a201dc0268083014601fcb188b9c80ff157c5e091f511324c0497d8193074e2294427889b0d0a16542f0833f1a4203fc936836316de1d6c3fd83eb248501361e88083014601fc04180a30abe0f4406e85b5009a517c656404d87a2020c05180dd0b6a01dc8fa889902064cb402689f1194d01361e88083014616741d3807723ea226c34285dd080e157c06e85b51132040c0738d212d4e1ddc008837302021d6c3cc86d90b5e013404f41018022105446340e7a3ea2264081932d0bba5acc47096b10b3a055c00895cb194e52741b981f517e20e5c872860726f6464c7a187ed23ad0376ac183a70eee0f4404180a30b3a055c00880770abe101c19f929708024bb49a5889b0d0a039c690955101fe0d8c3ad8765118e037406c83730e5a4d1410040dd874e0cfc07f83630eca560cb05894b2a2e03741cf8399065a256c21d81770b0503760fe80dc81ff0d7424340e78abe0f441e789f124da0dcc606831712ea054c4d3407787a217842af83bd07ea147c28a80110106028c0ab92ed11322274081930126a213a420b83af049a1ed49af87b32d4e131436e86ef0dd606640cd876d01c6039caf088930f9e01dc01d40f99cbe34e4732407b805e01ec26082391a723e9a04fcf55013e430207bc2050e0208e4a8740f58b7a0dfc1c085c9249d03c634f803a81db00ec297801081330264008408381060042074c9490021036e08f801081ab01ac20285fe8037354c00d40d19d5212342498ea6813744ec89a848f1d55011e25c803b013603440238eb681a312342498eb4813712e401d91711d72123c8b5407d853e3f3a039cfd3053e405a036c48d202501a67e8829f2029018e356850280bf0ca4003832a809b01341e6405b85ca0b8cb53404d867e1012016c521007500a6026802d0052001c204819f036a06ec916814d137613441ae80ed08a60b4403181be809b00b401480070812026c0da922d137613d495140298052067c01681bb0bda500c0da8407009a03d437e805b01e2017c18b80a905a2036c327955f013a043c2f486510bee472202fc0f501c6067c0169403080e00a40dd85ed036a48b409c806d005a003408695ad2476598202dc04d01da00b40da922d00e501360cf802d2806101c0da808b290e48b40d385cd1aae016c02680d50d0e03441cf405b833e00b404585cd1aae069ca018407036a521c91680f68053067c01681bb0bda500c0da948700be31fc07a805b005216342808507080e00ec4608eb12a6201a4a4280e900fa03f2074c05f00b600b40cf9403290e31fc2c680f50a0206ec2f68029080e141c7588069290a022c2e68d57036a230401d804d07c601f6a60808880d300b404d811b2c660974054405f80be00b420481b500d219d4090405f833e00b4a0181b5000e101c02f807d056a03461ae8465065501f601681b5033e06ec0f0922d08a626ea02fc02d00fa079402f80fc80fb00b403e85cd01da06d491689ba80fb00b40cf9403000e101c0788069036a022ca43922d1aae01f40d38ec101a901a60cf802d037617b4a0181b50116521c91680d1007614c420380e9023204442e6922b034e355c03480f781e2053406a40f18d0e0aba034c04d2b96035403494ba81d300b4068803b036a48b404d8409013a01f408d40db805a046c04d922d05a2274405495ad244e424c977821681a3067c01681bb280606d4a43922d091214d4003809b081205040a689bb01e21344076845325460a0c06a857d04fa03440ec853c81a307ec1ae839c818f01ac20285528173354c082409b805a0032049c3eb0125025e128854a81270fa4205408992be3a0203ad01520d60b647ff40658cde078c4e882d10d5e193c0d6401d877647fa007d06d099641ea003c31f01121cfc00380b901121ccc18f809311ca003c009810d20963f8c17a8f70801f0c7c00380890e921cfc00784af20d1003e04988e5063e01d400380890e921d14399873f001e00ec25c810d00ca007478484d720c50076158801c80cb01d404487490e8a12e404d8071064a0c7c0498827071207940438697012e001c03294dd036a176c09983eb09e6139c053d575086d025e0039402803b3be477582f51e15003e04988e5063e022439f80750e8a1ccc192800f003a0ac48ef80a72212043417a8fa4801f122418f83250126001c044873f00ea124c24680cf132e18748998d85001d)))) (q (q (ReplayFast.packedGroup 6 0xdc415f800c82f30b440c380c682eb5494006416182c201320b9d00f011a0864ab587d30462046c2668359203205ae3d3901c8273023410c837b069a55ac118408d8432348c046812b899a0032046c08d202e40341208e6f043208ac7ee80610ab2031c08a800c811b348c10c808d025604e4153823d044e1c4c18d8fe100c21564063903b022a1a9477f9539073640ca09cd0370476088c73d8fe900c2084c33880c720e2043c1728f76825740e411e906e8187078c163811b00c2342c02189b50d2e174c061802702620b5405080392b59031e26380c6811b40bc11e904680431f4c046802500423dc41e58f6a80430234052810513aa0094a5f802110be08ec11f812b2002359c10a8ff682570f2c8178d75042a411a010c02504aa0084b3a90468043009411e823300423fdc1e5902e80430954030898103c60094010812b07960bc4825412b9f86359c80284cd030e1c34063c74d009900864e883c900860d6401090050e1a01346b480a0804300941e5904b0e1a028402682990e7a1e5401040a582560f6c012408d811a3fd480580a505ae3dba052d54f05b240aa046c00d029a30841e3816480d741547e68233202101962ab8d771ade0f14012403f88fa048409c4025811a00fc10c8029004a00340da813300d601c408c93e300ca02940bc9575072e0f92052c08d007e0864006806b02324f8c032855f252d01ae046803f0432003417e855f0052009403580c700ca0e5c0b58b99014a47d20b5c025007e023410c800d05fa0ffc303408d82ca05fc0b2803f0432044c0828c21029a0f1a01fc03f005202340b5816501a603640b983e512e22e0cac1817500fd05ce0b580d901a605940358065004a05cc2cf855f252e17ec44d92d7077202340c181332a06061404280272b06108ca4e8c5c830b05ac0bf8164830701ac03280250abe4a5caba807102ff01fc063416b80d6019401281730b3e157c94b85fb11361a1444c8103036a04cc0b58a332aea01c4063817f00fe056a0bfc11b01c610ccb53416b80522e640b58b9482e703c404e83b9018e01fc0bf41558202013201fc18313160234272877700d601942ee95830abe00940148b6502aa01c401f9575014604cc0da811517d6020c9a34155804a01ac032802916ca05540b2800d000e5ad4026415580fe109201fc2e100e200fc0aa9575026606d40dc80d30b821132046c029011a0f94012818d15be05ca046c17315be02320b9c189030a00940b9818dad4601920b9c1c1009a0da401285eb291e06040408173092a5484210418982e600920c2c02907c905f60b281b482ef17ac0404083808a0502040c5a902ed00960418b2d030a0204032841b080627c40e0840510562cbc012804d010201940b080070836100c0468b1912aa01dc2af8afd16620c148fa92db22c6226436e85172dba038c0c7408182fa00960c28025165a2be4476880527da06045974025883601940128b2f005207c45754025830a019420d855f1662165459680810dba0c24012408188362cb403287030102157c598818d13ba2274431889b0d0a2264081808d16320e9c1ff8b2d0a36177c9ae81c701c6063c87a88b903ea06220c7c47d024214120c6c0650836157c5988595165a277444f88c5113621ac0468b19074e1ddc360851b0bbe16ec26f83952d1257143ad80a3066a1d441888afc831319ec57e418580522baa0c1c55f17d901ae0148adf0302013403584050dfa0a52063c55f08aa031c0c280650302060a0c2c0c7009a020c20d80292d6a0f92063c02907ca157c22a80830836001c56f80650bca4bb444c889b020621c4980881d030a01acb5380e301b603140b289690026101406386330f6a07a417882e5056506160b080390842584424a4183892a01342f585ab0c0a15e407688d5084106062f585ab02be18120bfc15b0385053e01c828a81bf00e402640bb95be0132046c55f00ca00a404683eb02ca36140da813304ae2bac9838b30811b00a41b482990119024e09a847d027901de0fa86912b060ee434d82670412037c4e882d10d5e053c3d8406580ca2fbc205807716660e5c0148b9b0126317c1fd8173000e00340b295e31949024e5f7840b00ee2ccc1cb80291736157c1d38cab205e16640498165001a06d4003813302fe013203bc0771b3a317a03bc40b00522e6c1fd836917de01dc003800d05320594049830b22a501de6c2840b02ca0204652406580ee056c0328c5f00522e6c20580bb105e2cca05dc3c1017501de0328c5f0816024c009807101320274599859f00ed0196032809300522e6c0bd8b3302ae102c1ff83010b6e0134003840522a501964fe8065010a02441d6802908160274ac1802701a6157c6558b9b02b607d416889d10d220ffc357814f0cfa1e2c31587b106c21964652804d0706118c184916082ff4dec9a888492c9d0196205807f02ca056c0fa969b00ca24720bdc3ad0b660264a1e4175810a009a0b9c393009a05cc1fd81750bd605ec09981b5037205940cb830f263505ee2f5817b24064dec0cb935128062124a33816482f7164c2cf817781da18120bac3df02e6157c655859913f627fc1328ca482e70f7c0148b9b009a05cc0da8133172a1b049f1815f01da2e5c10395bb173105ce014816501022e520b8c0a308fa00ea026c0290099047623e85008023) (ReplayFast.packedGroup 6 0x1964239408d810a059a043d5cb02a205f2035c05101c21644035811e80fb0a2c068809a80eb040409a8170803b058c30c801c80cb0eec09f80270296023c0c540318002403a015cee50e223b82003c007203e00c40328d8d02ca06d404594870812059c050804100ba027432e8e99010608dc130868d13a1001e003807d1d0201d40438f0d002200aca9e900902a602c40ad82c301923f643f494770fba41d43278a771fe2598417580572e1a41f43358586810f001cad04075800e0134043807502c9021e0108007009a41ec388907500fa3a048278f0d036a0ac426c80030fd2215c6c39065009e56ec729407d800e0134827802102260434786807d0ab641ec38882b120ea056c359407d822604347be9497016a0ae480482f120fa208c1748ff080eb156ca5088d280e702740b3406982d247ca032c001203d0086836802127c6101a010c0210086001c165906d0e4a01d2024c6592b764d5c0da402180860124010846d13265692010c0490582010c82281b506a20084030c6210049012680a8031000207d2021c0610092010c40180650572405401883b900c20124021880300ca0ae480a8fd1001e02844cf83c31e0a55344078841208a22fc81a40658092010c7e880611e0a41a416880651cf201a47ba807d14be20443f5804900860184782880300e6000a03ec21f04723f9c53b906680e72374024406981c60042032c0490086018416890691e0a3f4401a8803021a3dd40578d610092010c7e8864700c23c1401a880303e5010e381806100ca0ad415e901502ce41a401882610085019603084af2a2e41a2024c04d0092001c80a40498092018417e8001006207d417e804d05a21c94836404980c20bf40b3800f000200c4782904520d601947e882d1006a012482f864d24b60b7c21a8fe704a240d2032c2bd04c2031a030c061202a00040b24061a94241ac15b8d5320d2291469890670e0a0166003804c809319640188167013a024423940438e2a3342000c0490062018402182a927720164170809d0246184c00081b30395010e018804900c201a46f38043054a042404e8123029e02cc4be406198720a841e386af0d0e10440848659013a006a024c03100d2012461c83c70d5e1a1c208869500c90126034803100e60aa4030804903f611ca039c0691bce196c152804908e601f4146807280fb3ff4246848f200224347364069a08a01a4153828d20d2379c7ff406180c20a9c039c095121a004a030c1d520c624342478e7c8087196c0268a0109f21c3c825828d200900c6021803118720f1c3578411008600c403483c700c2193c032c65900e60254246807c80c3010c006816501a603642238c39078e1a1c61086af0742104432b86590516021c01389bb06c9010e00681652a4a0412019c5eb0b521812010cfff0796409a007c065014a02341e481150186003c0108061009a00cc02180b70f06407a061c00f011a00cc7f59019044640e205bc061009a003c019804302d6403a021c7151fce088c81a400f80421e3c04680a500421e4c02180e7001d010e0108065011a0b2c05282191b16010a046c0b70432019404640b7816e3bf403289d10042193c05280cd01ce030c80a40cd80ca3fcc0198fdd00c2086401085870cd60bac80d40c380ca3fcc05880210432041407f901309ae00dc06687e90fca215c40c84670c1e192413a901d06a652fa05bc061060e0132052c2190066029409580b680c300840308737016f01941e48219011b04140b2406180661adc01080610e46019480f900905b241f2030d04f20f602341ac8060814b185c052821f044a3f12052c0331f5e3f7204bc16505a101960328021014a02dc3c7809681730afc77e4097812e4de47e440b780ca00cc35b40a580ca00cc35b8065012e00cc7f0878f0041025e01980971fba08bc7e04097844608747e2408d806624ca007c1010f1e003c026404385c2010c3c083bb00d7260c16a4065804208642ba800c80c31e9c83f403380420184010866f043248ec010811b0066086432a899502c9018633782192af100ce10c800d006602e41e34033843200c60b2800c804308640468033004208c406190070062025c035813901f601840f182cb05a202dc013854d00ca15640bc40318062008411880330186401c0468097004200cc061900702720292061c22704363f4a018c031057e05b2018c3710043023410c8173024e00c4266865b004204144b183b30235008610c82bd014a0df412280c3004100c609d812702e60234018816d0576025c052416d84320032018c033011a00c41ac8e7f047e41bc3d390728277049c046821906ae04144ce82a9018e0454000412782e600cc046813b024e05b415382f3044e41ba0b6c08d006605cc093835902de04ec10c816d044e1e9c7f5416d9fd2003415d8174824f05b41ac816f02760864266865b06ae0ecc77482bd024e089c0bac2d32001049e7ef8ef91fb61d4c09380b107960cec695882882e70d34046416f9fde089c839416d82da08fc74b416d9fd2089473d413b9fc6089c8234033811a405c0b990251fba08847e28359203a08640ba816d099a3bf41ab834d1f62402ca5f8127006637e441487d10276153c76e816e82db08847e28359203a05b480741739ad635b40468219027205cc1be80a502ea08c4030855902f2)) (q (ReplayFast.packedGroup 6 0x6400040a981520002055c0ab000102fe05f800081eb104c00040f387160002077c1af000103b60b1800081d7052c000401f803e0002073c60b00010396b5a800081c74aec00040e1827e000206fc5b10001035e09d800081ab04e400040d19e5e0002066c1370001030e61780008183365400040bb93c6000205bc93900010296095800081430d6c000409391aa0002047c9a900010236085800081070404000407f81fe000203ed3cd000101eeab6800080f34964000407595f20002036d553000101ae386800080cb0c0c00040638dca000202dc6e300010166361800080ab1b04000404da4e60002025c5190001012638b800080631c44000402f8e160002011c51b0001006e38e8000802b19ec0004013816e0002007c0010296075a000c0590002004c0b2800f00fd004e014805900d200340008049009a0ee41e68430801f04541f580308003008c02c802900d200040b281b5001e0b444e889192b760bdc00989bb0d1a01ec05081292dca03b486091bb1eaa01947cf401380b20b44006808d010a034404a80670235003e000816500b2012a000c00f0002004c1f480fa801f003c00080592b96005400d802f01be03d400980c129c900be000800f2b9601640b380d302f20384482401b80b200ba00ad5cb00b2379c066802e801f000400980590a7a0fa407d83c702e605b4076801b06d60032000c0bb00b2000408a80488003015400a8029004601641f480fb001e0084000841900b20274070808300d9015602c8030802b016403480e91b0a034c06c801500aa026430c802701f203f202ac05900d205246c2836b00aa14f40b580ed0035015684e8a4a802b03a46c280d901a6016403480550132186401383c7002a03f202ac0e91b0a016484e80e5078d00ee29e802fa09e407c14682a72012379c83d4023804600bc05d805501a6139c2f0802909e6105c02c803b086e4bb400783af1132144c28881032daa03840b096a700b6023c1788ff280ab0164024c2a9054a379c150402f80b201a40b2804d0019008e0178055036a0594069805902ea008c03580e1011e01e403181590091018e0a983ad01c206d406c80d302ca0164034807500c501e602c93b880eb039c4be958300fa035c6ea406381c2016403c836704de0b2c332865703ce041c031406b836a05946b1802900b201d4035853c80eb292ca9280d500e70324088406b836a03640b2807900d6053c4a1888101860be2035c16500b20412017c05900d2037c039816501a60364358877700760554051802302e2023c04985f100ea11f40359103005d01ce039800c80ab016402a8069888e0594204405580b2008c0ba805502ce048c06980f280ab016401d802302ea01540428069014203bc4dd406981a626ea02ac04105aa003402a81651286041201dc6cf23e605ec9418619001a034c334402382ea02ec01480590076116c24584170046145c010402380d2128ca488899001e5b5408180232d4e02740718122807705d405d802900b202940aa80a300761434010403b898600a41fc841701d61bc42f387b511d223b4435880509ee11e401d813d013a11840a6800c814b142c23d80a510e222647618bcb07f105d605d802902c2037c0ba83f9233a116a0bac0df02c2142401480590b363b0c44c889b113a040c438930110d6218c052848b0aaa150420b85670f6a15b43b7876d0dd605fc006817502f6038cb5384a282ff00a42458509018a059408a8d3323e616ec9af84a282eb037c2848059001a046c10c8174814b4c5ca1780eb0b85006e00d80a4819b03b4066807c82f3023c03e417580e20cf2079c0f3137501d604e807482e705ac1e3414d818a538c0b240f9820a03e40a683c6816b02d4820416f8e06161a03bc7031bfd013603b804c80eb01d402640d587860352049c09300990066381801882bb0f0c0ae40a98e0602a20b6c609009902fe38180be802b0f0c00a416b874201320a6c3c30299058e381832e82a7120c0264025a4c200920a7c3c312d1052e381868682871c1c012413f8e065b7a09dc7030b4104e63818588826f1c0c2bf413587c20092098d4dd004904ae3818eb082530f0ca47412787865582092c1f70049047eb36802482270f0c4654111876a0092085c7032b590426979802482031c0cad940ff8e06567a07ec131004903ee71e802481f30f0c61040f78c6e009207ac743009903b639e804c81cf1c9402640e18d36013206ec3c3050d034639c804c819b1cdc02640c9834a0092063c33f0049030e1a48024816f1c0c20340b587861012032c64d1a71007600e80648167021c12c8838814b036c4b0807c811f354c46880c680fb004c023828d00f901b6036901680f709dc0124055890a03cc28040498e9e013200bc08f01da005a01cd2ef004900be165836b13a1005e017808f02ca06d43cf80290216037404395bb26ae557c30d861d12ce0b440ad82130422005c143833f01ea221a017c08f0252021c09280b301ee012401c8165036a1e7c04a8111009a0484add93570c720cbc09b91e3014a49dc07c881100f600bc3f5800500aa032477a40b3811e00e420340a5814a3e1417a9086814b01343828fd280930594024409584d20032047c08702ca06d4027808f01fa026c1e994dd050e187404a409b8bda050204ac165036a013cadd8142811f) (q (ReplayFast.packedGroup 6 0x24000c00700010026327865721010016000800307ce00a40078055079a10048e1808d00fe03240b281351eaa18e4327865b237e43040028d19016244c2003c05520f5000e0008029000e000c00483d7001a060425180d10015003600080090052000c1eb80070bce50342144009800200240258169282500260a280130012504a003c001000e012c014801100260024a098001000610a41eb800d1d8500460008029000e012c0018145010602ac1eb806500c6006c9ba8074800f001c036806302ee004c83e4007824200040bb80130006001c0b88009004605a42144007800203c433c8013000e008c0048010800f0004001842901aa018c05d88c3260201d43da89f907f1000e014800702ee001c0018001002a122c51f83f8802b004c00a85090032002400b401981ca116a00bc0010bce015405184c301e6038c33c886911b2137c3d484610eb62ad403740078002000c025800700ee0082003c003000201542f38007002e00642af84c880330004261847b00f2023c07788730ad2031444581972805005e0008055003e23a403a40078002122c51f805b07f2024c05b83f28007000c0c080010bce037c1fc80230b3a53bc44d92d7000e1ea2008c0010146048401f807b00f9001e000875b0026001c00c801720ca36941f984630241000e0088003002604840034011830200040258013001200846c48011011606d47868019002e419404484dd09b6134c83d809f011a01fc32780c9023e050c07b80f906a2056c054401981d6033483d4003805a00ca000c0190026000400781650002003c003801720ca413c1f381b51e1a000c3f4880d007a3f641a88061056a0d5cb194019800200641f3802907ee02d200cc001001e020a000c4e3000210dc6c280d30039000600c84e7000213c42f58081030203042884001804a10dc0748025086e03ac00091f30212031c0a383a501320a241af402589c6009c2cf80250bd600ac099802f010604c4075805901b2034c3588151079e48a408b8d01078e1d6c2d587770c524e2c963402f804a009c01484f302ae4f8c0af80a10a2100ae2f5817d037203ac00080c8804f05dc012c4e7003300a407284f2802b004c003401182ca045c01d400d81862262005c0b708910026010800900e200a408c810f00d200340da809d0132024404281330cba500c0dd85db013617b4005801120ca005423180a709e50056224957507e50046038844509ce381c23188e7000a45bc7d182d72271002e05580df2aea035a004c165022a03ac06691da800b002c004800501d60afc05280eb0c8234e40358f0a80170014035800b0022043c0528f7a802303ac15f82b9023603ac15f82b90cf2003407582bf1bce0ae41348e4900ce09bc05e808d042e0df409280248017004402140098022010c002806b1bce3f5c07080051bce002416e8fc08013379c004810f1ed10026002806b01d60afc6f382b90cf20024005801710ea046c9a08094801700246f386af002239e424880fd218500263578679001203f41454009800a03ac15f8de70cf2005c090800900da01ac8648e931f0e3c8401b823f0fb5002607582bf1bce0ae400c400581d60ae40028de71f89001607582b9017203ac35782b90cf2002401580eb001602b407582b90012005c0578015000a404a00acde70d5e03ac15c8679043208e400a88971cc204843e9954701ba00e2002c0af000a19e407582b90012009c2488e6e804f03ac15f8de7057204846d48e610033003413480292a8d00266f380eb057e0ae400c80088017190468c40098c8203ac69c801101d60ae435780fd005e19047b6803501d60afc6f382b903ca043c05e91771e9a346440480050012209402e800b1f7e0104013812d228e1d4c0ae833a805f45a40878f8c80230124065801101d60ae435780fd202500ae07e8046802301240658031005645b40088087012d00ae0658011056e0ad40158031005e3d5c8638641008a04344118fa1220e02bc1108496808b00c4284867901663b5a017c01102b60adc15a802b006200bc78f80451cba36b402980570ab23ca2022c011056a0adc0158509008a043437f94870bda27840a0811d01d900be008802f009e190469c404f80220ad40188fd4805f004415b82b5005600c42848679005e3e1408681271d22124c0da8131009e27840b880ec805f00d4320801102b60adc15a802b006207cc68c8811102600143f588431b5a000c0258f7900620434aa785d51d3d00ae01780310a1219e47b180f50c8234e468c8fa9000a04346d6802a802300c401780510022528483b4011806200bc06580110226235c51c91cd01f6572a008c0510062412406585090cf2017c0088f570556431c12c80cf0167124c14540118a120044059841c80a3032c02480310a12039c8b688d711020b4433080511072036c239809c81970124018850901fe040408180e711ae3e3c06588811e71040e33c84610a1212341458101013a017a080c0ff0cf21184284848d051618fc01780311826040415b82b51ec63c7c4118f29044207bc40988430ba9040607f8031009218fc2468c1302ca3ce207fc48d0c7e012401780eb05720afc6098f3b014b1abc052804c81fb196402640838bd60594098407b8cb2020c03d820c800358fc00040f982de000203bc077000100ae01580008033) (ReplayFast.packedGroup 1 0x60004007812e800302fc00980030002001402686ab001e0f9c046807f028600a40394005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35183 : (runProg 6 (evenMask 217) (s35183,get4 s35183 0) p35183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h62 h63 h64 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s35183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R Z7327 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z932,Z4536,Z932,Z932⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5384,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨Z2475,Z6486,Z2475,Z2475⟩⟩,⟨⟨(R Z167 u8 8),Z3712,Z7399,(R Z167 u8 8)⟩,⟨(R Z1090 u87 87),(R (R Z4791 u8 8) u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1819 107),Z5687,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z350 u87 87),(R Z3982 u8 8),Z7539,(R Z350 u87 87)⟩,⟨(R u23 Z1203 23),Z4943,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2044,Z5980,Z2044,Z2044⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z6923 u16 16) u80 80) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4254,Z7682,(R Z590 u16 16)⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨(R u107 Z2233 107),(R (R Z6280 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3087 124),(R Z7073 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R (R Z7343 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z993,Z4596,Z993,Z993⟩,⟨(R Z1619 u87 87),Z5454,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2509 113),(R Z6572 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z188,Z3762,Z7428,Z188⟩,⟨Z1107,(R Z4840 u8 8),Z1107,Z1107⟩,⟨Z1867,Z5721,Z1867,Z1867⟩,⟨Z2677,(R Z6805 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R Z403 u80 80),(R Z4010 u8 8),(R Z7598 u94 94),(R Z403 u80 80)⟩,⟨Z1244,Z4995,Z1244,Z1244⟩,⟨Z2080,Z6048,Z2080,Z2080⟩,⟨(R Z2866 u64 64),Z6943,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4325,(R Z7779 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1440 90),(R Z5269 u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2269 107),Z6334,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),Z7154,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u65 Z63 65)⟩,⟨Z1009,Z4660,Z1009,Z1009⟩,⟨Z1656,Z5476,Z1656,Z1656⟩,⟨(R u49 Z2526 49),Z6664,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7467 u64 64),(R u65 Z239 65)⟩,⟨Z1133,(R Z4862 u8 8),Z1133,Z1133⟩,⟨Z1890,(R Z5764 u102 102),Z1890,Z1890⟩,⟨(R u62 Z2748 62),Z6843,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4032 u8 8),(R Z7626 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1283 90),Z5017,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6116,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z6997,Z2882,Z2882⟩⟩,⟨⟨Z724,Z4345,Z7812,Z724⟩,⟨(R u124 Z1459 124),Z5299,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2314 109),Z6378,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3310,(R (R Z7293 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R (R Z7378 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1031,(R Z4746 u8 8),Z1031,Z1031⟩,⟨Z1731,Z5659,Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z6736,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3878,Z7491,(R Z296 u102 102)⟩,⟨(R u23 Z1156 23),(R Z4890 u8 8),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1965,Z5807,Z1965,Z1965⟩,⟨(R u23 Z2794 23),Z6875,(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u107 Z545 107),Z4100,Z7660,(R u107 Z545 107)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5193,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2206,Z6220,Z2206,Z2206⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7030 u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4484 u102 102),(R Z7847 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z5357,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6436,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3357,(R (R Z7310 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u1 Z12 1)⟩,⟨Z970,(R Z4560 u102 102),Z970,Z970⟩,⟨(R u63 Z1585 63),Z5398,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R Z2485 u80 80),Z6518,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z175,Z3719,(R Z7410 u64 64),Z175⟩,⟨Z1095,(R Z4795 u8 8),Z1095,Z1095⟩,⟨Z1837,Z5694,Z1837,Z1837⟩,⟨(R u124 Z2659 124),Z6783,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z382,(R Z3986 u8 8),Z7557,Z382⟩,⟨(R u23 Z1210 23),Z4955,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2049,(R Z5996 u94 94),Z2049,Z2049⟩,⟨Z2844,(R (R Z6928 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z605,Z4267,(R Z7736 u94 94),Z605⟩,⟨Z1409,(R Z5250 u102 102),Z1409,Z1409⟩,⟨(R u107 Z2237 107),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3092 124),(R Z7086 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R (R Z7349 u16 16) u80 80),Z35⟩,⟨Z997,Z4600,Z997,Z997⟩,⟨(R (R Z1623 u87 87) u127 127),Z5458,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2513 113),(R Z6588 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z192,Z3767,(R Z7433 u64 64),Z192⟩,⟨Z1111,(R Z4844 u8 8),Z1111,Z1111⟩,⟨Z1875,Z5734,Z1875,Z1875⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4016 u8 8),(R Z7602 u94 94),(R u65 Z434 65)⟩,⟨(R Z1248 u87 87),Z5002,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2084,(R Z6068 u94 94),Z2084,Z2084⟩,⟨Z2870,Z6955,Z2870,Z2870⟩⟩,⟨⟨(R u109 Z659 109),Z4330,(R (R Z7786 u64 64) u94 94),(R u109 Z659 109)⟩,⟨Z1444,Z5273,Z1444,Z1444⟩,⟨(R u107 Z2273 107),Z6352,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7167,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u65 Z67 65)⟩,⟨Z1019,Z4694,Z1019,Z1019⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5483 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2530 49),Z6682,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3831,Z7471,(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1142 u94 94),(R Z4869 u8 8),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1930 109),Z5774,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 Z2754 62),(R Z6851 u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u78 Z498 78),Z4056,(R Z7642 u64 64),(R u78 Z498 78)⟩,⟨Z1292,Z5024,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6128,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,(R Z7003 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4349,(R Z7822 u64 64),(R (R Z749 u16 16) u47 47)⟩,⟨Z1469,Z5317,Z1469,Z1469⟩,⟨(R u109 Z2320 109),Z6388,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,(R (R Z7297 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R (R Z7384 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1038,(R Z4772 u8 8),Z1038,Z1038⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z318,Z3882,(R Z7503 u94 94),Z318⟩,⟨(R u23 Z1160 23),Z4925,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1969,(R Z5823 u102 102),Z1969,Z1969⟩,⟨(R u63 Z2801 63),(R Z6883 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u107 Z554 107),Z4194,Z7667,(R u107 Z554 107)⟩,⟨Z1360,Z5199,Z1360,Z1360⟩,⟨(R u43 Z2217 43),(R (R Z6244 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u90 Z2992 90),(R (R Z7053 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z883,Z4494,(R Z7852 u64 64),Z883⟩,⟨(R u62 Z1528 62),Z5364,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2356 109),Z6450,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,(R (R Z7315 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7335 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z984 u87 87),Z4568,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1589 23),Z5443,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2493 49),Z6540,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z179,Z3735,Z7415,Z179⟩,⟨Z1099,(R Z4804 u8 8),Z1099,Z1099⟩,⟨Z1853,Z5710,Z1853,Z1853⟩,⟨(R u124 Z2663 124),Z6789,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z389,(R Z3992 u8 8),Z7570,Z389⟩,⟨Z1219,Z4959,Z1219,Z1219⟩,⟨Z2054,Z6020,Z2054,Z2054⟩,⟨Z2852,Z6933,Z2852,Z2852⟩⟩,⟨⟨Z615,(R Z4284 u102 102),Z7741,Z615⟩,⟨Z1418,Z5258,Z1418,Z1418⟩,⟨(R u107 Z2241 107),Z6300,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3097 124),(R Z7128 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R (R Z7354 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1001,Z4608,Z1001,Z1001⟩,⟨Z1627,(R Z5465 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2517 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7453 u94 94),(R u1 Z200 1)⟩,⟨Z1115,(R (R Z4851 u8 8) u102 102),Z1115,Z1115⟩,⟨Z1881,(R Z5753 u102 102),Z1881,Z1881⟩,⟨(R u113 Z2718 113),Z6819,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,(R Z4024 u8 8),(R Z7611 u64 64),Z455⟩,⟨(R Z1252 u87 87),Z5006,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2094,Z6080,Z2094,Z2094⟩,⟨Z2874,Z6963,Z2874,Z2874⟩⟩,⟨⟨(R u78 Z702 78),Z4336,(R Z7791 u94 94),(R u78 Z702 78)⟩,⟨(R u90 Z1450 90),Z5280,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2277 107),Z6360,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7176 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R Z7370 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1023,(R Z4736 u8 8),Z1023,Z1023⟩,⟨(R (R Z1677 u80 80) u94 94),Z5490,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),Z6696,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3854,(R Z7478 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1147 u94 94),(R (R Z4876 u8 8) u102 102),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1949,(R Z5790 u102 102),Z1949,Z1949⟩,⟨(R (R Z2781 u102 102) u126 126),Z6856,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4074,(R Z7651 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1341 90),(R Z5031 u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,Z6148,Z2175,Z2175⟩,⟨Z2892,(R (R Z7008 u64 64) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R Z773 u80 80),Z4353,(R Z7832 u64 64),(R Z773 u80 80)⟩,⟨(R Z1490 u61 61),Z5321,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u109 Z2324 109),(R Z6400 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R (R Z7301 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R (R Z7389 u16 16) u80 80),Z141⟩,⟨Z1042,(R Z4778 u8 8),Z1042,Z1042⟩,⟨(R Z1779 u102 102),Z5673,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z3886,(R Z7522 u94 94),Z331⟩,⟨(R u23 Z1164 23),(R Z4929 u102 102),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2018 u47 47),Z5843,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 (R u23 Z2807 23) 63),(R Z6892 u94 94),(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩,⟨⟨Z559,Z4210,Z7673,Z559⟩,⟨Z1381,Z5210,Z1381,Z1381⟩,⟨(R u43 Z2224 43),(R (R Z6254 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z907 u26 26),Z4499,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1573,Z5369,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6460 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3417,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R (R Z7339 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z989,Z4575,Z989,Z989⟩,⟨Z1599,Z5447,Z1599,Z1599⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z184,Z3758,(R Z7422 u64 64),Z184⟩,⟨Z1103,(R Z4808 u8 8),Z1103,Z1103⟩,⟨Z1862,(R Z5717 u102 102),Z1862,Z1862⟩,⟨(R u124 Z2671 124),Z6796,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z398,(R Z4004 u8 8),(R Z7577 u64 64),Z398⟩,⟨Z1240,Z4991,Z1240,Z1240⟩,⟨Z2061,Z6036,Z2061,Z2061⟩,⟨(R Z2861 u64 64),Z6938,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4300,(R Z7773 u94 94),(R u45 Z631 45)⟩,⟨(R Z1434 u26 26),Z5262,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2246 43),(R Z6314 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3101 124),(R Z7142 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7358 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1005,(R Z4632 u102 102),Z1005,Z1005⟩,⟨(R (R Z1648 u16 16) u64 64),Z5469,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2522,(R Z6626 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R Z7457 u94 94),(R u65 Z227 65)⟩,⟨Z1125,(R Z4855 u8 8),Z1125,Z1125⟩,⟨Z1886,Z5757,Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z6824,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4028 u8 8),(R Z7617 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1278 u26 26),(R Z5013 u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2098 u102 102),Z6096,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2878,Z6978,Z2878,Z2878⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4341,Z7798,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u124 (R u90 Z1454 90) 124),(R Z5287 u102 102),(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u45 Z2306 45),(R Z6368 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7183 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R (R Z7374 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1027,(R Z4742 u8 8),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5653,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),Z6716,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3873,Z7483,(R u78 Z284 78)⟩,⟨(R u23 Z1152 23),(R Z4883 u8 8),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1959,Z5797,Z1959,Z1959⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6868 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4086,(R Z7655 u94 94),(R u43 Z521 43)⟩,⟨(R u90 Z1348 90),Z5038,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2201,Z6160,Z2201,Z2201⟩,⟨Z2942,(R Z7021 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4472,Z7837,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,Z5353,Z1507,Z1507⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3691,(R (R Z7393 u16 16) u80 80),Z161⟩,⟨Z1077,(R Z4787 u8 8),Z1077,Z1077⟩,⟨Z1784,(R Z5680 u102 102),Z1784,Z1784⟩,⟨Z2628,(R (R Z6773 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z344,(R Z3974 u8 8),(R Z7533 u94 94),Z344⟩,⟨(R u23 Z1170 23),Z4937,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2029,(R (R Z5968 u16 16) u80 80),Z2029,Z2029⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z6918 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4224 u102 102),(R Z7677 u64 64),(R Z586 u16 16)⟩,⟨Z1386,(R Z5214 u102 102),Z1386,Z1386⟩,⟨(R u107 Z2228 107),(R (R Z6264 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R (R Z7064 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 Z923 90),Z4528,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u23 Z1577 23),Z5376,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6476,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3434,(R (R (R Z7323 u16 16) u80 80) u94 94),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R (R Z7328 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z936,Z4554,Z936,Z936⟩,⟨(R u63 Z1582 63),Z5385,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨Z2482,Z6488,Z2482,Z2482⟩⟩,⟨⟨Z172,Z3713,(R Z7402 u94 94),Z172⟩,⟨(R Z1091 u87 87),(R Z4792 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1827 107),Z5688,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u60 60),Z6779,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z351 u87 87),(R Z3983 u8 8),Z7543,(R Z351 u87 87)⟩,⟨(R u23 Z1205 23),(R Z4944 u102 102),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨Z2840,(R (R Z6924 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z591 u16 16),Z4256,(R Z7684 u64 64),(R Z591 u16 16)⟩,⟨Z1397,Z5247,Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R (R Z6282 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3089 124),Z7077,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R (R (R Z7344 u16 16) u80 80) u94 94),(R u65 Z30 65)⟩,⟨Z994,Z4597,Z994,Z994⟩,⟨(R (R Z1620 u87 87) u127 127),Z5455,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),(R Z6582 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z189,Z3763,Z7429,Z189⟩,⟨Z1108,(R (R Z4841 u8 8) u102 102),Z1108,Z1108⟩,⟨Z1869,(R Z5726 u102 102),Z1869,Z1869⟩,⟨Z2681,Z6806,Z2681,Z2681⟩⟩,⟨⟨(R Z404 u80 80),(R Z4011 u8 8),(R Z7599 u94 94),(R Z404 u80 80)⟩,⟨Z1245,Z4996,Z1245,Z1245⟩,⟨Z2081,Z6052,Z2081,Z2081⟩,⟨Z2867,(R Z6945 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4326,(R (R Z7781 u64 64) u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1441 90),Z5270,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2270 107),Z6336,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),(R Z7157 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u65 Z64 65)⟩,⟨Z1016,Z4676,Z1016,Z1016⟩,⟨Z1658,Z5477,Z1658,Z1658⟩,⟨(R u49 Z2527 49),Z6674,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3826,Z7468,Z244⟩,⟨Z1134,(R Z4863 u8 8),Z1134,Z1134⟩,⟨(R u45 Z1892 45),Z5768,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 Z2749 62),(R Z6847 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4034 u8 8),Z7627,(R u78 Z492 78)⟩,⟨(R u90 Z1284 90),(R Z5021 u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6120,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2883,(R Z7000 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4346,(R Z7814 u64 64),(R (R Z746 u16 16) u47 47)⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨(R u109 Z2315 109),Z6380,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7294 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R (R Z7379 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1034,(R Z4747 u8 8),Z1034,Z1034⟩,⟨Z1742,Z5663,Z1742,Z1742⟩,⟨Z2575,(R Z6739 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3879,(R Z7500 u64 64),Z300⟩,⟨(R u23 Z1157 23),(R Z4894 u8 8),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1966,(R Z5817 u102 102),Z1966,Z1966⟩,⟨(R u63 Z2795 63),(R Z6877 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u107 Z547 107),Z4104,Z7661,(R u107 Z547 107)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5196,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z6236 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z7031,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4488,(R Z7848 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),Z5358,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),Z6440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R (R (R Z7311 u16 16) u80 80) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z7332 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z971,Z4561,Z971,Z971⟩,⟨(R u23 Z1586 23),Z5403,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R Z2486 u80 80),Z6522,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z176,Z3721,Z7411,Z176⟩,⟨Z1096,(R Z4801 u8 8),Z1096,Z1096⟩,⟨Z1844,Z5698,Z1844,Z1844⟩,⟨Z2660,(R Z6784 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z383,(R Z3987 u8 8),(R Z7560 u64 64),Z383⟩,⟨Z1212,Z4956,Z1212,Z1212⟩,⟨Z2050,Z6000,Z2050,Z2050⟩,⟨Z2846,(R (R Z6929 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z612 u80 80),Z4270,(R Z7737 u94 94),(R Z612 u80 80)⟩,⟨Z1410,Z5252,Z1410,Z1410⟩,⟨(R u107 Z2238 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3094 124),(R Z7098 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z7350 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z998,Z4602,Z998,Z998⟩,⟨(R (R Z1624 u87 87) u127 127),Z5459,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),(R Z6590 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z193,Z3769,(R Z7444 u94 94),Z193⟩,⟨Z1112,(R Z4845 u8 8),Z1112,Z1112⟩,⟨Z1876,Z5738,Z1876,Z1876⟩,⟨(R u113 Z2712 113),Z6813,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4019 u8 8) u102 102),(R (R Z7604 u64 64) u94 94),(R u65 Z437 65)⟩,⟨(R Z1249 u87 87),Z5003,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2085,Z6070,Z2085,Z2085⟩,⟨Z2871,Z6959,Z2871,Z2871⟩⟩,⟨⟨(R u109 Z660 109),Z4332,(R Z7787 u94 94),(R u109 Z660 109)⟩,⟨(R u124 Z1446 124),(R Z5277 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6354,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7171 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R (R (R Z7367 u16 16) u80 80) u94 94),(R u65 Z68 65)⟩,⟨Z1020,Z4696,Z1020,Z1020⟩,⟨(R Z1673 u94 94),(R Z5484 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2531 49),(R Z6688 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3837,Z7474,(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1143 u94 94),(R Z4870 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1931 109),Z5775,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2757,(R Z6852 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u90 Z499 90),Z4060,(R Z7643 u94 94),(R u90 Z499 90)⟩,⟨Z1306,Z5025,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6132,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2887,(R Z7004 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R Z750 u47 47),Z4350,Z7823,(R Z750 u47 47)⟩,⟨Z1471,Z5318,Z1471,Z1471⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R (R (R Z7298 u16 16) u80 80) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R (R Z7385 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1039,(R Z4773 u8 8),Z1039,Z1039⟩,⟨Z1756,Z5667,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3883,Z7504,(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),Z4926,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1996,(R Z5824 u102 102),Z1996,Z1996⟩,⟨(R u63 (R u23 Z2802 23) 63),(R (R Z6885 u16 16) u80 80),(R u63 (R u23 Z2802 23) 63),(R u63 (R u23 Z2802 23) 63)⟩⟩,⟨⟨(R u107 Z556 107),Z4196,Z7668,(R u107 Z556 107)⟩,⟨Z1361,(R Z5200 u102 102),Z1361,Z1361⟩,⟨(R u43 Z2218 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2999,(R (R Z7055 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z904 u26 26),Z4496,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u62 Z1534 62),(R Z5365 u102 102),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6454,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3378,(R (R Z7316 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7336 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z985 u87 87),Z4572,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5444,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u49 Z2496 49),Z6552,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z180,Z3739,Z7417,Z180⟩,⟨Z1100,(R (R Z4805 u8 8) u102 102),Z1100,Z1100⟩,⟨Z1856,Z5711,Z1856,Z1856⟩,⟨(R u124 Z2665 124),Z6790,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z391,(R Z4001 u8 8),Z7572,Z391⟩,⟨(R Z1227 u8 8),Z4960,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2055,Z6022,Z2055,Z2055⟩,⟨Z2853,Z6934,Z2853,Z2853⟩⟩,⟨⟨(R Z616 u80 80),Z4288,(R Z7753 u64 64),(R Z616 u80 80)⟩,⟨Z1419,Z5259,Z1419,Z1419⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u124 Z3098 124),(R Z7138 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R (R Z7355 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1002,(R Z4624 u102 102),Z1002,Z1002⟩,⟨Z1630,Z5466,Z1630,Z1630⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R Z7454 u94 94),(R u65 Z221 65)⟩,⟨Z1118,(R Z4852 u8 8),Z1118,Z1118⟩,⟨Z1882,Z5754,Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R Z6820 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R Z4025 u8 8),Z7612,Z459⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z2095,Z6084,Z2095,Z2095⟩,⟨Z2875,Z6967,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z715 78),(R Z4337 u102 102),(R (R Z7793 u64 64) u94 94),(R u78 Z715 78)⟩,⟨(R u90 Z1451 90),Z5281,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6362,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R Z7179 u16 16) u80 80) u94 94),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7371 u16 16) u80 80),Z88⟩,⟨Z1024,(R Z4739 u8 8),Z1024,Z1024⟩,⟨Z1678,Z5494,Z1678,Z1678⟩,⟨(R u113 Z2551 113),(R Z6700 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3861,Z7479,(R u78 Z275 78)⟩,⟨(R u23 Z1149 23),(R (R Z4877 u8 8) u102 102),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1950,(R Z5791 u102 102),Z1950,Z1950⟩,⟨(R Z2782 u126 126),Z6858,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u90 Z505 90),Z4076,(R Z7652 u94 94),(R u90 Z505 90)⟩,⟨(R u90 Z1342 90),(R Z5032 u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,Z6152,Z2176,Z2176⟩,⟨(R u49 Z2902 49),Z7012,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z774 u80 80),Z4354,Z7833,(R Z774 u80 80)⟩,⟨(R Z1492 u61 61),Z5322,(R Z1492 u61 61),(R Z1492 u61 61)⟩,⟨(R u109 Z2325 109),Z6404,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z7302 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z149,Z3682,(R (R Z7390 u16 16) u80 80),Z149⟩,⟨(R u23 Z1044 23),(R Z4779 u8 8),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1780 u102 102),Z5674,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,(R Z3895 u8 8),Z7526,Z333⟩,⟨(R u23 Z1166 23),Z4931,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2020 u47 47),Z5853,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2816,Z6897,Z2816,Z2816⟩⟩,⟨⟨Z565,Z4212,Z7674,Z565⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z6256 u16 16) u80 80),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7060 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z908 u26 26),Z4500,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u23 Z1574 23),Z5373,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6464,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3418,(R (R Z7320 u16 16) u80 80),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R (R Z7340 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z990,Z4576,Z990,Z990⟩,⟨Z1601,Z5448,Z1601,Z1601⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z3759,Z7424,Z185⟩,⟨Z1104,(R Z4809 u8 8),Z1104,Z1104⟩,⟨Z1863,Z5718,Z1863,Z1863⟩,⟨(R u124 Z2672 124),(R Z6797 u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4007 u8 8),(R Z7588 u94 94),(R Z400 u80 80)⟩,⟨Z1241,Z4992,Z1241,Z1241⟩,⟨Z2063,(R (R Z6040 u16 16) u80 80),Z2063,Z2063⟩,⟨(R Z2862 u64 64),Z6940,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4321,(R (R Z7775 u64 64) u94 94),(R u45 Z633 45)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5263,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u43 Z2247 43),(R Z6316 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3102 124),(R (R Z7144 u64 64) u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7359 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1006,(R Z4636 u102 102),Z1006,Z1006⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5473 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6628 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3813,(R Z7458 u94 94),(R u65 Z231 65)⟩,⟨Z1127,(R Z4859 u8 8),Z1127,Z1127⟩,⟨Z1887,(R Z5761 u102 102),Z1887,Z1887⟩,⟨Z2731,Z6825,Z2731,Z2731⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4029 u8 8),Z7618,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),Z5014,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2099 u102 102),(R Z6100 u64 64),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2879,Z6979,Z2879,Z2879⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4342,(R Z7802 u64 64),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u124 (R u90 Z1455 90) 124),(R Z5288 u102 102),(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u45 Z2310 45),Z6372,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3307 124),(R (R Z7184 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R (R Z7375 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1028,(R (R Z4743 u8 8) u102 102),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5654,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z6724,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3874,(R Z7485 u64 64),Z285⟩,⟨(R u23 Z1153 23),(R Z4884 u8 8),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1961,Z5798,Z1961,Z1961⟩,⟨(R (R Z2786 u102 102) u126 126),Z6870,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4088,(R Z7656 u94 94),(R u43 Z522 43)⟩,⟨(R u90 Z1349 90),Z5042,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2202,(R Z6168 u64 64),Z2202,Z2202⟩,⟨Z2946,Z7023,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4474,(R Z7839 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1513 u94 94),Z5354,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2329,Z6424,Z2329,Z2329⟩,⟨Z3352,(R (R Z7307 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3707,(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z164 u8 8)⟩,⟨Z1078,(R Z4788 u8 8),Z1078,Z1078⟩,⟨(R u43 Z1789 43),(R Z5681 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,(R (R Z6774 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z347 u87 87),(R Z3975 u8 8),(R Z7534 u94 94),(R Z347 u87 87)⟩,⟨(R u23 Z1173 23),Z4940,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2032,Z5972,Z2032,Z2032⟩,⟨(R Z2836 u87 87),(R (R Z6919 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4228,Z7678,(R Z587 u16 16)⟩,⟨Z1388,Z5215,Z1388,Z1388⟩,⟨(R u107 Z2229 107),(R (R Z6272 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R (R Z7065 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 Z924 90),Z4533,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1578,Z5377,Z1578,Z1578⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6478,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3439,(R (R Z7324 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R (R Z7329 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u23 Z941 23),Z4556,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1583 23),Z5386,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R Z2483 u80 80),(R Z6490 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z173,Z3716,Z7406,Z173⟩,⟨Z1093,(R Z4793 u8 8),Z1093,Z1093⟩,⟨(R u107 Z1828 107),Z5689,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u60 60),Z6780,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z352 u87 87),(R Z3984 u8 8),(R Z7545 u64 64),(R Z352 u87 87)⟩,⟨(R u23 Z1206 23),Z4948,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2047,Z5992,Z2047,Z2047⟩,⟨Z2841,(R (R Z6926 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z593,Z4265,(R Z7686 u64 64),Z593⟩,⟨Z1407,Z5248,Z1407,Z1407⟩,⟨(R u107 Z2235 107),(R (R Z6284 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3090 124),Z7078,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R (R Z7345 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z995,Z4598,Z995,Z995⟩,⟨(R Z1621 u127 127),(R Z5456 u102 102),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2511 113),(R Z6584 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z190,Z3764,Z7430,Z190⟩,⟨Z1109,(R Z4842 u8 8),Z1109,Z1109⟩,⟨Z1870,(R Z5727 u102 102),Z1870,Z1870⟩,⟨(R u49 Z2682 49),(R Z6809 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4012 u8 8),(R Z7600 u94 94),(R Z405 u80 80)⟩,⟨Z1246,Z4997,Z1246,Z1246⟩,⟨Z2082,Z6054,Z2082,Z2082⟩,⟨Z2868,Z6947,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4327,(R Z7782 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1442 90),Z5271,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6340,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7163,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u65 Z65 65)⟩,⟨Z1017,Z4678,Z1017,Z1017⟩,⟨Z1660,(R Z5481 u102 102),Z1660,Z1660⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3829,Z7469,Z247⟩,⟨Z1137,(R Z4864 u8 8),Z1137,Z1137⟩,⟨(R u45 Z1898 45),Z5769,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2750,(R Z6849 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z496 78),(R Z4035 u8 8),(R Z7629 u64 64),(R u78 Z496 78)⟩,⟨(R u90 Z1286 90),Z5022,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6124,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2884,(R Z7001 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4347,(R Z7816 u64 64),(R (R Z747 u16 16) u47 47)⟩,⟨Z1467,Z5315,Z1467,Z1467⟩,⟨(R u109 Z2316 109),Z6384,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R (R Z7295 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1036,(R Z4768 u8 8),Z1036,Z1036⟩,⟨Z1749,(R Z5664 u102 102),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z6747 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z315,Z3880,Z7501,Z315⟩,⟨(R u23 Z1158 23),Z4921,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1967,(R Z5818 u102 102),Z1967,Z1967⟩,⟨(R u63 (R u23 Z2796 23) 63),Z6878,(R u63 (R u23 Z2796 23) 63),(R u63 (R u23 Z2796 23) 63)⟩⟩,⟨⟨(R u107 Z548 107),Z4106,Z7663,(R u107 Z548 107)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5197,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z6240 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7033 u64 64),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4490,(R Z7850 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1521,Z5359,Z1521,Z1521⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6444,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3372,(R (R Z7312 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7333 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z982,Z4563,Z982,Z982⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5404,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u49 Z2490 49),(R Z6534 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3722,Z7413,Z177⟩,⟨Z1097,(R Z4802 u8 8),Z1097,Z1097⟩,⟨Z1849,Z5708,Z1849,Z1849⟩,⟨Z2661,Z6786,Z2661,Z2661⟩⟩,⟨⟨Z385,(R Z3988 u8 8),Z7568,Z385⟩,⟨Z1214,Z4957,Z1214,Z1214⟩,⟨Z2051,Z6012,Z2051,Z2051⟩,⟨Z2847,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z613 u80 80),Z4272,(R Z7738 u94 94),(R Z613 u80 80)⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨(R u107 Z2239 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3095 124),Z7111,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z999,Z4604,Z999,Z999⟩,⟨Z1625,Z5460,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z6592 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3773,Z7449,Z194⟩,⟨Z1113,(R Z4849 u8 8),Z1113,Z1113⟩,⟨Z1879,Z5739,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z6814,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4020 u8 8) u102 102),Z7608,(R u65 Z440 65)⟩,⟨(R Z1250 u87 87),(R Z5004 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2092,Z6072,Z2092,Z2092⟩,⟨Z2872,Z6961,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z663 109),Z4333,(R Z7788 u94 94),(R u109 Z663 109)⟩,⟨(R u124 Z1448 124),Z5278,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2275 107),Z6356,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7174 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u65 Z69 65)⟩,⟨Z1021,(R Z4734 u8 8),Z1021,Z1021⟩,⟨(R (R Z1674 u80 80) u94 94),Z5488,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),Z6690,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3842,Z7475,(R Z270 u8 8)⟩,⟨(R Z1145 u94 94),(R Z4871 u8 8),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1939 u102 102),Z5779,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2764,(R Z6853 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4062,Z7647,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1335 90),(R Z5029 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6136 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,(R Z7005 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z767,Z4351,Z7827,Z767⟩,⟨Z1477,(R Z5319 u102 102),Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z6394,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R (R Z7299 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1040,(R Z4774 u8 8),Z1040,Z1040⟩,⟨Z1772,Z5668,Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z3884,Z7507,Z328⟩,⟨(R u23 Z1162 23),Z4927,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2006,(R Z5828 u102 102),Z2006,Z2006⟩,⟨(R u63 Z2804 63),Z6886,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u107 Z557 107),Z4206,Z7669,(R u107 Z557 107)⟩,⟨Z1362,Z5203,Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7056 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z905 u26 26),Z4497,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5367,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6456,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3380,(R (R Z7317 u16 16) u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z7337 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z986,Z4573,Z986,Z986⟩,⟨(R u63 Z1591 63),Z5445,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2497 49),Z6554,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z182,Z3741,Z7418,Z182⟩,⟨Z1101,(R Z4806 u8 8),Z1101,Z1101⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨Z2667,(R Z6792 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z392,(R Z4002 u8 8),Z7573,Z392⟩,⟨Z1238,Z4961,Z1238,Z1238⟩,⟨Z2057,(R Z6028 u64 64),Z2057,Z2057⟩,⟨Z2856,Z6936,Z2856,Z2856⟩⟩,⟨⟨(R Z617 u80 80),Z4294,(R Z7765 u64 64),(R Z617 u80 80)⟩,⟨Z1421,(R Z5260 u102 102),Z1421,Z1421⟩,⟨(R u43 Z2243 43),Z6304,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3099 124),(R Z7140 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R (R Z7356 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1003,(R Z4626 u102 102),Z1003,Z1003⟩,⟨Z1636,Z5467,Z1636,Z1636⟩,⟨(R u113 Z2519 113),Z6616,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R Z7455 u94 94),(R u65 Z225 65)⟩,⟨Z1122,(R Z4853 u8 8),Z1122,Z1122⟩,⟨Z1884,Z5755,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z6822,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z463,(R Z4026 u8 8),Z7613,Z463⟩,⟨(R Z1275 u26 26),Z5008,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2096 u102 102),Z6088,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2876,(R Z6970 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4338 u102 102),(R (R Z7795 u64 64) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u124 (R u90 Z1452 90) 124),(R Z5285 u102 102),(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u45 Z2299 45),Z6364,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7181 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R (R Z7372 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1025,(R Z4740 u8 8),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5495,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6708 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3866,Z7480,Z276⟩,⟨(R u23 Z1150 23),(R (R Z4878 u8 8) u102 102),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1955,(R Z5792 u102 102),Z1955,Z1955⟩,⟨(R Z2783 u102 102),(R Z6862 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z512,Z4078,(R Z7653 u94 94),Z512⟩,⟨(R u90 Z1343 90),Z5036,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨(R Z2916 u61 61),(R Z7015 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z775 u80 80),Z4356,Z7834,(R Z775 u80 80)⟩,⟨Z1503,Z5323,Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z6412,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R (R Z7303 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z150,Z3684,(R (R (R Z7391 u16 16) u64 64) u80 80),Z150⟩,⟨Z1067,(R Z4780 u8 8),Z1067,Z1067⟩,⟨Z1781,Z5675,Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z335,Z3946,(R Z7530 u64 64),Z335⟩,⟨(R u23 Z1167 23),Z4932,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2021 u47 47),Z5956,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2819,(R Z6900 u64 64),Z2819,Z2819⟩⟩,⟨⟨Z573,Z4216,Z7675,Z573⟩,⟨Z1383,Z5212,Z1383,Z1383⟩,⟨(R u107 Z2226 107),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7062 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u90 Z920 90),Z4514,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1575,(R Z5374 u102 102),Z1575,Z1575⟩,⟨Z2435,Z6466,Z2435,Z2435⟩,⟨Z3432,(R (R Z7321 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R (R Z7341 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z991,(R Z4592 u102 102),Z991,Z991⟩,⟨Z1604,Z5449,Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6564,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z186,Z3760,(R Z7425 u94 94),Z186⟩,⟨Z1105,(R Z4838 u8 8),Z1105,Z1105⟩,⟨Z1864,Z5719,Z1864,Z1864⟩,⟨Z2673,Z6801,Z2673,Z2673⟩⟩,⟨⟨(R Z401 u80 80),(R Z4008 u8 8),Z7593,(R Z401 u80 80)⟩,⟨Z1242,Z4993,Z1242,Z1242⟩,⟨Z2066,Z6044,Z2066,Z2066⟩,⟨(R Z2864 u64 64),Z6941,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4323,(R Z7776 u94 94),(R u45 Z634 45)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5264,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u43 Z2249 43),Z6320,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3103 124),Z7149,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R (R Z7360 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1007,Z4652,Z1007,Z1007⟩,⟨(R (R Z1650 u16 16) u64 64),Z5474,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6640,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R (R Z7460 u64 64) u94 94),(R u65 Z232 65)⟩,⟨Z1128,(R (R Z4860 u8 8) u102 102),Z1128,Z1128⟩,⟨Z1888,(R Z5762 u102 102),Z1888,Z1888⟩,⟨Z2734,(R Z6828 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z486 78),(R Z4030 u8 8),Z7619,(R u78 Z486 78)⟩,⟨Z1280,Z5015,Z1280,Z1280⟩,⟨Z2100,(R (R Z6108 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2880,(R Z6981 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4343,Z7803,(R (R u78 Z722 78) u94 94)⟩,⟨(R u124 Z1457 124),Z5294,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6374,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u124 Z3308 124),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1029,(R Z4744 u8 8),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5655 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z6727,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3875,(R Z7487 u64 64),(R u78 Z287 78)⟩,⟨(R u23 Z1154 23),(R Z4885 u8 8),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨Z2787,(R Z6873 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),(R Z4092 u102 102),(R Z7657 u94 94),(R u43 Z531 43)⟩,⟨(R u90 Z1353 90),Z5043,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,Z6180,Z2203,Z2203⟩,⟨(R u62 Z2952 62),(R Z7026 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4476,(R Z7841 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u94 94),(R Z5355 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2330 45),Z6428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,(R (R Z7308 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z165,Z3708,(R (R (R Z7396 u16 16) u64 64) u80 80),Z165⟩,⟨Z1088,(R Z4789 u8 8),Z1088,Z1088⟩,⟨(R u107 Z1815 107),(R Z5682 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u60 60),(R (R Z6775 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z348,(R Z3976 u8 8),(R Z7536 u94 94),Z348⟩,⟨Z1201,Z4941,Z1201,Z1201⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z6920 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4236,Z7679,(R Z588 u16 16)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨(R u107 Z2230 107),(R (R Z6276 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3083 124),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u90 Z926 90),Z4534,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u63 Z1579 63),Z5378,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6480,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3460,(R (R Z7325 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R (R Z7330 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z960,(R Z4558 u102 102),Z960,Z960⟩,⟨Z1584,(R Z5392 u102 102),Z1584,Z1584⟩,⟨(R Z2484 u80 80),(R Z6492 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z174,Z3718,Z7407,Z174⟩,⟨(R Z1094 u87 87),(R Z4794 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨(R Z2654 u60 60),Z6781,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z380,(R Z3985 u8 8),Z7548,Z380⟩,⟨(R u23 Z1208 23),Z4954,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2048,(R Z5994 u94 94),Z2048,Z2048⟩,⟨Z2843,(R (R Z6927 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z599,Z4266,Z7709,Z599⟩,⟨Z1408,Z5249,Z1408,Z1408⟩,⟨(R u107 Z2236 107),(R (R Z6288 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3091 124),Z7079,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R (R Z7347 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z996,Z4599,Z996,Z996⟩,⟨(R (R Z1622 u87 87) u127 127),Z5457,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),(R Z6586 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z191,Z3765,Z7431,Z191⟩,⟨Z1110,(R Z4843 u8 8),Z1110,Z1110⟩,⟨Z1874,(R Z5728 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2688 49),Z6811,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4015 u8 8),(R Z7601 u94 94),(R u1 Z414 1)⟩,⟨Z1247,Z4998,Z1247,Z1247⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨Z2869,(R Z6950 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z657 109),Z4328,(R Z7783 u94 94),(R u109 Z657 109)⟩,⟨(R u124 (R u90 Z1443 90) 124),Z5272,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u107 Z2272 107),(R Z6348 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u62 Z3176 62),(R Z7166 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u65 Z66 65)⟩,⟨Z1018,Z4680,Z1018,Z1018⟩,⟨Z1669,(R Z5482 u102 102),Z1669,Z1669⟩,⟨(R u49 Z2529 49),Z6680,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z257,Z3830,Z7470,Z257⟩,⟨Z1140,(R (R Z4868 u8 8) u102 102),Z1140,Z1140⟩,⟨(R u45 Z1899 45),Z5770,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u62 Z2751 62),(R Z6850 u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4036 u8 8),Z7637,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1287 90),Z5023,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6126,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R Z7002 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4348,Z7819,(R (R Z748 u16 16) u47 47)⟩,⟨Z1468,Z5316,Z1468,Z1468⟩,⟨(R u109 Z2317 109),Z6386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R (R Z7296 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3660,(R (R Z7383 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1037,(R Z4769 u8 8),Z1037,Z1037⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R Z6763 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3881,Z7502,(R u23 Z317 23)⟩,⟨(R u23 Z1159 23),Z4922,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1968,(R Z5819 u102 102),Z1968,Z1968⟩,⟨(R u23 Z2797 23),(R Z6880 u64 64),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u107 Z551 107),Z4108,(R Z7666 u64 64),(R u107 Z551 107)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5198,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2214 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7035 u64 64),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4492,(R Z7851 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1523 62),Z5363,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6448 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3373,(R (R Z7314 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R (R Z7334 u16 16) u80 80) u94 94),(R u65 Z20 65)⟩,⟨(R Z983 u87 87),Z4564,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u63 Z1588 63),Z5408,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2491 49),(R Z6536 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3733,(R Z7414 u94 94),Z178⟩,⟨Z1098,(R Z4803 u8 8),Z1098,Z1098⟩,⟨Z1850,(R Z5709 u102 102),Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z6788,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z386,(R Z3990 u8 8),(R Z7569 u94 94),Z386⟩,⟨Z1216,(R Z4958 u102 102),Z1216,Z1216⟩,⟨Z2052,Z6016,Z2052,Z2052⟩,⟨Z2850,Z6932,Z2850,Z2850⟩⟩,⟨⟨(R Z614 u80 80),Z4277,(R (R Z7740 u64 64) u94 94),(R Z614 u80 80)⟩,⟨Z1413,Z5254,Z1413,Z1413⟩,⟨(R u107 Z2240 107),Z6296,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3096 124),Z7114,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R (R (R Z7353 u16 16) u80 80) u94 94),(R u1 Z38 1)⟩,⟨Z1000,Z4606,Z1000,Z1000⟩,⟨Z1626,Z5464,Z1626,Z1626⟩,⟨(R u113 Z2516 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R Z7452 u64 64),(R u1 Z195 1)⟩,⟨Z1114,(R Z4850 u8 8),Z1114,Z1114⟩,⟨Z1880,Z5743,Z1880,Z1880⟩,⟨(R u113 Z2714 113),(R Z6817 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4023 u8 8),Z7609,(R u65 Z446 65)⟩,⟨(R Z1251 u87 87),Z5005,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2093,Z6076,Z2093,Z2093⟩,⟨Z2873,(R Z6962 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z664 109),Z4334,(R (R Z7790 u64 64) u94 94),(R u109 Z664 109)⟩,⟨(R u124 Z1449 124),Z5279,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6358,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u63 Z3229 63),(R (R Z7175 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u65 Z70 65)⟩,⟨Z1022,(R Z4735 u8 8),Z1022,Z1022⟩,⟨(R (R Z1675 u80 80) u94 94),Z5489,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3847,Z7476,(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1146 u94 94),(R Z4872 u8 8),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1944,(R Z5789 u102 102),Z1944,Z1944⟩,⟨Z2773,(R (R Z6855 u64 64) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z503 78),Z4064,Z7648,(R u78 Z503 78)⟩,⟨(R u90 Z1336 90),(R Z5030 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,Z6140,Z2155,Z2155⟩,⟨Z2891,(R Z7006 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R Z772 u80 80),Z4352,(R Z7829 u64 64),(R Z772 u80 80)⟩,⟨(R Z1488 u61 61),Z5320,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u109 Z2323 109),Z6396,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z7300 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3677,(R (R Z7388 u16 16) u80 80),Z139⟩,⟨Z1041,(R Z4775 u8 8),Z1041,Z1041⟩,⟨(R Z1778 u102 102),(R Z5672 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z3885,(R Z7511 u64 64),Z330⟩,⟨(R u23 Z1163 23),Z4928,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2017 u47 47),Z5838,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 (R u23 Z2805 23) 63),Z6889,(R u63 (R u23 Z2805 23) 63),(R u63 (R u23 Z2805 23) 63)⟩⟩,⟨⟨(R u107 Z558 107),Z4208,(R Z7672 u64 64),(R u107 Z558 107)⟩,⟨Z1365,Z5204,Z1365,Z1365⟩,⟨(R u43 Z2223 43),(R (R Z6252 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7057 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z906,Z4498,Z906,Z906⟩,⟨Z1572,Z5368,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6458 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3412,(R (R Z7318 u16 16) u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R Z7338 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z988 u87 87),Z4574,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 (R u23 Z1592 23) 63),(R Z5446 u102 102),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u49 Z2499 49),Z6558,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z183,Z3756,Z7419,Z183⟩,⟨Z1102,(R Z4807 u8 8),Z1102,Z1102⟩,⟨Z1859,Z5713,Z1859,Z1859⟩,⟨(R u124 Z2669 124),Z6794,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z395,(R Z4003 u8 8),Z7574,Z395⟩,⟨Z1239,Z4962,Z1239,Z1239⟩,⟨Z2060,Z6032,Z2060,Z2060⟩,⟨Z2859,(R Z6937 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z618,Z4296,(R Z7772 u94 94),Z618⟩,⟨Z1430,Z5261,Z1430,Z1430⟩,⟨(R u43 Z2244 43),Z6312,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3100 124),(R Z7141 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R Z7357 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1004,(R Z4628 u102 102),Z1004,Z1004⟩,⟨(R Z1647 u64 64),Z5468,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2521 113),Z6620,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R Z7456 u94 94),(R u65 Z226 65)⟩,⟨Z1124,(R Z4854 u8 8),Z1124,Z1124⟩,⟨Z1885,Z5756,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z6823,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z474,(R Z4027 u8 8),Z7615,Z474⟩,⟨(R Z1276 u26 26),Z5012,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2097 u102 102),Z6092,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2877,(R Z6973 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4340 u102 102),Z7797,(R (R u78 Z719 78) u80 80)⟩,⟨(R u90 Z1453 90),(R Z5286 u102 102),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2301 45),(R Z6366 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7182 u16 16) u80 80),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7373 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1026,(R Z4741 u8 8),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5499,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6712 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3868,(R Z7482 u64 64),(R u78 Z281 78)⟩,⟨(R u23 Z1151 23),(R (R Z4879 u8 8) u102 102),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1956,Z5796,Z1956,Z1956⟩,⟨(R (R Z2784 u102 102) u126 126),Z6865,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4084,(R Z7654 u94 94),(R u43 Z519 43)⟩,⟨(R u90 Z1347 90),Z5037,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2178,Z6156,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7018,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,Z4470,(R Z7836 u64 64),Z776⟩,⟨Z1506,Z5352,Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R Z6416 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3339,(R (R Z7304 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z156,Z3686,(R (R Z7392 u16 16) u80 80),Z156⟩,⟨Z1076,(R Z4784 u8 8),Z1076,Z1076⟩,⟨(R Z1782 u102 102),Z5676,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2626,(R (R Z6772 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z341,(R Z3973 u8 8),(R Z7532 u94 94),Z341⟩,⟨(R u23 Z1168 23),Z4933,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2022 u47 47),Z5960,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2834 u127 127),(R (R Z6917 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z579,Z4220,Z7676,Z579⟩,⟨Z1385,Z5213,Z1385,Z1385⟩,⟨(R u107 Z2227 107),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7063 u16 16) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z921,(R Z4524 u102 102),Z921,Z921⟩,⟨(R u63 Z1576 63),Z5375,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6470,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3433,(R (R Z7322 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z992,Z4594,Z992,Z992⟩,⟨Z1610,Z5450,Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z187,Z3761,Z7426,Z187⟩,⟨Z1106,(R Z4839 u8 8),Z1106,Z1106⟩,⟨Z1866,Z5720,Z1866,Z1866⟩,⟨(R u124 Z2674 124),Z6802,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z402,(R Z4009 u8 8),(R Z7597 u94 94),Z402⟩,⟨Z1243,(R Z4994 u102 102),Z1243,Z1243⟩,⟨(R Z2072 u8 8),Z6046,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2865 u64 64),Z6942,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4324,(R Z7777 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5268,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u43 Z2251 43),Z6332,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3104 124),(R Z7151 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z1008,Z4656,Z1008,Z1008⟩,⟨(R (R Z1651 u16 16) u64 64),Z5475,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6660,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3817,Z7464,(R u65 Z237 65)⟩,⟨Z1131,(R Z4861 u8 8),Z1131,Z1131⟩,⟨Z1889,(R Z5763 u102 102),Z1889,Z1889⟩,⟨(R u62 Z2742 62),(R Z6839 u94 94),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4031 u8 8),(R Z7622 u64 64),(R u90 Z488 90)⟩,⟨(R u90 Z1281 90),Z5016,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2101 u102 102),Z6112,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2881,(R Z6992 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4344,(R Z7811 u64 64),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u124 Z1458 124),Z5298,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z6376,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3309 124),Z7232,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R (R Z7377 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1030,(R Z4745 u8 8),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5658,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6730 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3876,Z7489,(R u78 Z290 78)⟩,⟨(R u23 Z1155 23),(R Z4889 u8 8),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1964,Z5803,Z1964,Z1964⟩,⟨(R u23 Z2791 23),Z6874,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u107 Z542 107),Z4096,(R (R Z7659 u64 64) u94 94),(R u107 Z542 107)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5047,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2204,Z6184,Z2204,Z2204⟩,⟨(R u62 Z2963 62),Z7027,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4478,Z7843,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1515 u94 94),Z5356,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3355,(R (R Z7309 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3710,(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z166 u8 8)⟩,⟨(R Z1089 u87 87),(R Z4790 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5683 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u60 60),(R (R Z6777 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z349 u87 87),(R Z3981 u8 8),(R (R Z7538 u64 64) u94 94),(R Z349 u87 87)⟩,⟨(R u23 Z1202 23),Z4942,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2043,Z5976,Z2043,Z2043⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z6922 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z589,Z4240,(R Z7681 u64 64),Z589⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3085 124),Z7070,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u90 Z927 90),Z4535,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u23 Z1580 23),Z5383,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6484,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3462,(R (R Z7326 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35183 ok35183)
