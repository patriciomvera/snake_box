import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s23212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999922454822970) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 1062972117538930708) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728707) (lf 8560081977201117233194) (lf 1728707) (lf 1728707)) (lf 1153054011597586608)) (node (node (lf 9597722763) (lf 13690830894) (lf 9597722763) (lf 9597722763)) (node (lf 93696104703966975552176150) (lf 1071979319209607224) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728667) (lf 16980598971)) (node (node (lf 12282159251) (lf 900822191598796858) (lf 12282159251) (lf 12282159251)) (node (lf 4228341815) (lf 6493893502061884063756) (lf 4228341815) (lf 4228341815)) (lf 16443580645) (lf 3162407)) (node (node (lf 10846928735012479320070) (lf 8855365009061525962828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595131529) (lf 140747420958740) (lf 128106595131529) (lf 128106595131529)) (lf 68726792429645) (lf 3342703))) (node (node (node (lf 1335435) (lf 109961363914776) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 1004396186532397094) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 974871) (lf 8781695110963702595632) (lf 974871) (lf 974871)) (lf 13724936103172250566740)) (node (node (lf 13758734477) (lf 138550679928886) (lf 13758734477) (lf 13758734477)) (node (lf 1405158271937331224) (lf 1071986468652433516) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 16980353237) (lf 210014909153390)) (node (node (lf 101715631349897) (lf 1135009369000722478) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691389089) (lf 7231916387398939181068) (lf 106115691389089) (lf 106115691389089)) (lf 16577798375) (lf 3359031)) (node (node (lf 15637880999) (lf 1004399483054063624) (lf 15637880999) (lf 15637880999)) (node (lf 5167947789) (lf 855777398426681386) (lf 5167947789) (lf 5167947789)) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 13221568645) (lf 9150422813661565763608) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357227327522) (lf 950363986388828202) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002143725928598) (lf 1099008059235991612) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2023543)) (node (node (lf 3288440841) (lf 113263120072776) (lf 3288440841) (lf 3288440841)) (node (lf 1515673) (lf 6493893499862860808200) (lf 1515673) (lf 1515673)) (lf 876645) (lf 1157563659344150720)) (node (node (lf 14832377997) (lf 9298023804341949300790) (lf 14832377997) (lf 14832377997)) (node (lf 1663171) (lf 792721504877281294) (lf 1663171) (lf 1663171)) (lf 16175145191) (lf 3547567)) (node (node (lf 1044936280432230536) (lf 1004403881369075724) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 113813078204559) (lf 882806692772347960) (lf 113813078204559) (lf 113813078204559)) (lf 131957436268774) (lf 1409059))) (node (node (node (lf 7305658333200028598407) (lf 1409070) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443138213) (lf 122607358148656) (lf 16443138213) (lf 16443138213)) (lf 15101272217) (lf 13872496543862660726840)) (node (node (lf 10268876947) (lf 123159530176596) (lf 10268876947) (lf 10268876947)) (node (lf 855786745484361882) (lf 8781442887394336833544) (lf 855786745484361882) (lf 855786745484361882)) (lf 1925283) (lf 3375377)) (node (node (lf 1368227) (lf 7600977398250670227520) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 7010555459613533536270) (lf 13893181639) (lf 13893181639)) (lf 8255283307) (lf 3490145)) (node (node (lf 130304007577771) (lf 1004400582968360974) (lf 130304007577771) (lf 130304007577771)) (node (lf 794703) (lf 6272640672762163413028) (lf 794703) (lf 794703)) (lf 13577312605488510992432) (lf 13691805772)))) (node (node (node (node (lf 155655) (lf 1117002671837872200) (lf 155655) (lf 155655)) (node (lf 34637904994319) (lf 122607895838776) (lf 34637904994319) (lf 34637904994319)) (node (lf 64327135043605) (lf 8707908131370195288106) (lf 64327135043605) (lf 64327135043605)) (lf 16846332147)) (node (node (lf 10403045515) (lf 16107044910) (lf 10403045515) (lf 10403045515)) (node (lf 105015642841255) (lf 129757338239036) (lf 105015642841255) (lf 105015642841255)) (lf 9224371956932425629850) (lf 2072701)) (node (node (lf 31337759301653) (lf 918844286689706056) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565935583414) (lf 8781289767206029213708) (lf 105565935583414) (lf 105565935583414)) (lf 15906676933) (lf 3162411)) (node (node (lf 12282290311) (lf 8855446074954330406990) (lf 12282290311) (lf 12282290311)) (node (lf 8560262138234951729288) (lf 855774099891798052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627) (lf 3359091))) (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (node (lf 4362477615) (lf 1004407181648838694) (lf 4362477615) (lf 4362477615)) (node (lf 1777863) (lf 140749434224690) (lf 1777863) (lf 1777863)) (lf 16980549875)) (node (node (lf 9597698182) (lf 116560715481146) (lf 9597698182) (lf 9597698182)) (node (lf 1515703) (lf 6124949611188743929864) (lf 1515703) (lf 1515703)) (lf 2072797) (lf 141304224751857)) (node (node (lf 7969822186296669536392) (lf 1080973869248479278) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744801) (lf 1153018271025725452) (lf 141300197744801) (lf 141300197744801)) (lf 16577781927) (lf 3309881)) (node (node (lf 15637815461) (lf 1062972116733624328) (lf 15637815461) (lf 15637815461)) (node (lf 130305886871693) (lf 96767761154096) (lf 130305886871693) (lf 130305886871693)) (lf 8855504637150434525356) (lf 3416479))) (node (node (node (lf 11074183301) (lf 7527172385566955733016) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 1044951123436044330) (lf 12282388627) (lf 12282388627)) (node (lf 5973385241) (lf 8560172060188781084734) (lf 5973385241) (lf 5973385241)) (lf 974951)) (node (node (lf 1225005487863463944) (lf 136352864600136) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711622809) (lf 8781289765007005958152) (lf 16711622809) (lf 16711622809)) (lf 942187) (lf 3187075)) (node (node (lf 120956615032972) (lf 9150593966940080570422) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681079912863791333380) (lf 6493992582353198022670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803301) (lf 3293509)) (node (node (lf 10994736881380318601250) (lf 1004410478438940684) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 127554087092284) (lf 999912930287337614) (lf 999912930287337614)) (lf 131407344877774) (lf 1597486))) (node (node (node (lf 10268778631) (lf 13423181896) (lf 10268778631) (lf 10268778631)) (node (lf 16443187349) (lf 1004410480854859824) (lf 16443187349) (lf 16443187349)) (lf 1007709) (lf 9445854497302812360920)) (node (node (lf 1253525) (lf 131956428636256) (lf 1253525) (lf 1253525)) (node (lf 1126002723126591642) (lf 140746615652360) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1876069) (lf 3326229)) (node (node (lf 160531180961796) (lf 8855446067257749012544) (lf 160531180961796) (lf 160531180961796)) (node (lf 13893165191) (lf 8781442890692871716878) (lf 13893165191) (lf 13893165191)) (lf 16846266603) (lf 3228003)) (node (node (lf 97318390243469) (lf 1004410478573158414) (lf 97318390243469) (lf 97318390243469)) (node (lf 630857) (lf 1062939679261163556) (lf 630857) (lf 630857)) (lf 141303419363561) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 1117015865977405536) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 17181696160) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974708232082422267924) (lf 855780690384879664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9224480056519836713138)) (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 1044957721847988286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820749) (lf 14020088513050138345532)) (node (node (lf 10330573028832560988180) (lf 1008922876307046484) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 6493992581253686394892) (lf 1581121) (lf 1581121)) (lf 15369543845) (lf 3457327)) (node (node (lf 1035927981061849222) (lf 9298240000213807661152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 792724804620124198) (lf 15772262603) (lf 15772262603)) (lf 130307900154029) (lf 3277173))) (node (node (node (lf 2483134469) (lf 954857689203769368) (lf 2483134469) (lf 2483134469)) (node (lf 1369155863667154990) (lf 1071979318001647654) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 2023635) (lf 1062953972912341052) (lf 2023635) (lf 2023635)) (lf 16980582645)) (node (node (lf 13825597574) (lf 138550948364346) (lf 13825597574) (lf 13825597574)) (node (lf 106115288719513) (lf 8559919828922833928200) (lf 106115288719513) (lf 106115288719513)) (lf 193520556802136) (lf 141304224686273)) (node (node (lf 1269899) (lf 1117004865827602478) (lf 1269899) (lf 1269899)) (node (lf 141300197630113) (lf 8707908114877520871436) (lf 141300197630113) (lf 141300197630113)) (lf 66528037642313) (lf 3277117)) (node (node (lf 12416589961) (lf 1004384090159480844) (lf 12416589961) (lf 12416589961)) (node (lf 1062970472097464516) (lf 1062946279820984368) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1957999) (lf 3383707))) (node (node (node (lf 2617319431) (lf 9298059816646293913624) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 1071972721200316458) (lf 16308920467) (lf 16308920467)) (lf 5973286937) (lf 16712130743)) (node (node (lf 12013723795) (lf 123158993305676) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399003) (lf 8781388844198808289288) (lf 34638710399003) (lf 34638710399003)) (lf 1990885) (lf 3547567)) (node (node (lf 15101075617) (lf 9150485882748046737466) (lf 15101075617) (lf 15101075617)) (node (lf 125907840344261) (lf 8560036925811680657422) (lf 125907840344261) (lf 125907840344261)) (lf 15638241481) (lf 3490133)) (node (node (lf 129205167038635) (lf 1099000914021089292) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302231113) (lf 1044939577892864062) (lf 5302231113) (lf 5302231113)) (lf 62129856946225) (lf 13087719478))) (node (node (node (lf 110511187370117) (lf 15033794656) (lf 110511187370117) (lf 110511187370117)) (node (lf 134152768077972) (lf 1099000916437008432) (lf 134152768077972) (lf 134152768077972)) (lf 1810635) (lf 9445854497302006923448)) (node (node (lf 14295441557) (lf 138554572243056) (lf 14295441557) (lf 14295441557)) (node (lf 1423205656265465914) (lf 1153029265873731592) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7047258149) (lf 3490073)) (node (node (lf 1417381) (lf 8265069196502723313736) (lf 1417381) (lf 1417381)) (node (lf 57729259986953) (lf 140747018305550) (lf 57729259986953) (lf 57729259986953)) (lf 16040943819) (lf 3309929)) (node (node (lf 792728653582860428) (lf 140752454795278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7584096329) (lf 6494019617145101828134) (lf 7584096329) (lf 7584096329)) (lf 132507057856689) (lf 16644595832)))) (node (node (node (node (lf 1204359) (lf 10200924184) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 122606552842276) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406036) (lf 1153025970023153712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306045013)) (node (node (lf 11610988683) (lf 116560447045686) (lf 11610988683) (lf 11610988683)) (node (lf 35737953558553) (lf 1099000917779185732) (lf 35737953558553) (lf 35737953558553)) (lf 15101305037) (lf 1153060609606975708)) (node (node (lf 88520954912905) (lf 900819985864507438) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222010417) (lf 8781397853597086302220) (lf 35738222010417) (lf 35738222010417)) (lf 7047274535) (lf 3162419)) (node (node (lf 12416589991) (lf 1004384089891045384) (lf 12416589991) (lf 12416589991)) (node (lf 8634004080183119200394) (lf 140748629737510) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104396091597) (lf 3408249))) (node (node (node (lf 4630814725) (lf 900803493190025240) (lf 4630814725) (lf 4630814725)) (node (lf 16174817457) (lf 950357389318963242) (lf 16174817457) (lf 16174817457)) (node (lf 1826967) (lf 1062977062656868412) (lf 1826967) (lf 1826967)) (lf 16980549861)) (node (node (lf 122893) (lf 123158187999296) (lf 122893) (lf 122893)) (node (lf 136901614297241) (lf 720654014831771656) (lf 136901614297241) (lf 136901614297241)) (lf 1013431976714764448) (lf 141303956119745)) (node (node (lf 10805797013) (lf 1135030259721961518) (lf 10805797013) (lf 10805797013)) (node (lf 1153027619828400288) (lf 1153051256375050252) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 13282196226605860044872) (lf 3408193)) (node (node (lf 828759099600830600) (lf 950352989259120652) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854107422429315212) (lf 855781796473192498) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 110620845065368920025317422) (lf 3506559))) (node (node (node (lf 11208302727) (lf 8855392002071987912728) (lf 11208302727) (lf 11208302727)) (node (lf 12416606373) (lf 140751649718314) (lf 12416606373) (lf 12416606373)) (lf 16711885013) (lf 2039929)) (node (node (lf 10182981044251920580612) (lf 123159127523406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001528610995) (lf 6494019600652427411464) (lf 138001528610995) (lf 138001528610995)) (lf 1990887) (lf 3178765)) (node (node (lf 319523) (lf 9298113878533520130106) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 8560054940210190172174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712016073) (lf 3318163)) (node (node (lf 1053936882281627786) (lf 1004393985898496014) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510207049) (lf 140753058922600) (lf 6510207049) (lf 6510207049)) (lf 7584194665) (lf 13087752250))) (node (node (node (lf 1138699) (lf 12214255662) (lf 1138699) (lf 1138699)) (node (lf 34638441930803) (lf 1004410480989077554) (lf 34638441930803) (lf 34638441930803)) (lf 2056415) (lf 8389615675)) (node (node (lf 3691192343) (lf 900819992575541302) (lf 3691192343) (lf 3691192343)) (node (lf 4362592315) (lf 1153051256106614792) (lf 4362592315) (lf 4362592315)) (lf 7852564549) (lf 3227941)) (node (node (lf 11611185285) (lf 9150666034429723279432) (lf 11611185285) (lf 11611185285)) (node (lf 7047159881) (lf 8781713106670514438158) (lf 7047159881) (lf 7047159881)) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 1062944631225090188) (lf 1004399483859370004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 140748628918310) (lf 1728595) (lf 1728595)) (lf 9445818464107210014896) (lf 123158389948512))))) (node (node (node (node (node (lf 90117) (lf 918841539252813888) (lf 90117) (lf 90117)) (node (lf 34637904994343) (lf 122606553661476) (lf 34637904994343) (lf 34637904994343)) (node (lf 1990867) (lf 8781442906086034505770) (lf 1990867) (lf 1990867)) (lf 7852679219)) (node (node (lf 10403029131) (lf 13825065006) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 116011227922492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056395) (lf 16846315707)) (node (node (lf 12282159239) (lf 954865387127341114) (lf 12282159239) (lf 12282159239)) (node (lf 4228341807) (lf 7010402336126691033100) (lf 4228341807) (lf 4228341807)) (lf 15638241477) (lf 3211559)) (node (node (lf 10847144912193109418018) (lf 8855446073854818779212) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1044953874296258756) (lf 792723705108496420) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 13429788193594314408036) (lf 3375473))) (node (node (node (lf 1597579) (lf 112160387203096) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 1004399485067329574) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419557378146326) (lf 8781713125362212110384) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 139104933028083)) (node (node (lf 918828891447050372) (lf 105565599039546) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405189058732695606) (lf 1099008066416705644) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1810645) (lf 210014909153342)) (node (node (lf 6789122479188201341064) (lf 927847081589604398) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197744825) (lf 8560081960708442816524) (lf 141300197744825) (lf 141300197744825)) (lf 15638257831) (lf 3424567)) (node (node (lf 15637733513) (lf 1004403881100640264) (lf 15637733513) (lf 15637733513)) (node (lf 7315496973) (lf 1071950180540858410) (lf 7315496973) (lf 7315496973)) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 10000375941) (lf 9297996766251510611992) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158002606098) (lf 1004407181917274154) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288981) (lf 140753326932028) (lf 6510288981) (lf 6510288981)) (lf 8121147507)) (node (node (lf 106505) (lf 116561655005256) (lf 106505) (lf 106505)) (node (lf 2039993) (lf 7010402333927667777544) (lf 2039993) (lf 2039993)) (lf 942181) (lf 1157563658807279808)) (node (node (lf 87971266199692) (lf 9150485880549023481910) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 882793497424855054) (lf 1613893) (lf 1613893)) (lf 136904835915977) (lf 3178821)) (node (node (lf 1044936280432214152) (lf 122604942229516) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 131405532717199) (lf 140749837697080) (lf 131405532717199) (lf 131405532717199)) (lf 1080995317913796814) (lf 1409187))) (node (node (node (lf 1122313) (lf 12215222326) (lf 1122313) (lf 1122313)) (node (lf 16443138197) (lf 950363986791481392) (lf 16443138197) (lf 16443138197)) (lf 16711885001) (lf 141303956283625)) (node (node (lf 1220755) (lf 131955623329876) (lf 1220755) (lf 1220755)) (node (lf 1126004372998078634) (lf 1153018270757289992) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1990851) (lf 3457297)) (node (node (lf 1400995) (lf 8265060184905422045248) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 7231916388498450808846) (lf 15503794375) (lf 15503794375)) (lf 7315742763) (lf 3514795)) (node (node (lf 95119232770189) (lf 1004403881503293454) (lf 95119232770189) (lf 95119232770189)) (node (lf 925775) (lf 6567788577942053109796) (lf 925775) (lf 925775)) (lf 132507192107241) (lf 13826023502)))) (node (node (node (node (lf 155659) (lf 1008918477656555596) (lf 155659) (lf 155659)) (node (lf 61027123601455) (lf 14966587452) (lf 61027123601455) (lf 61027123601455)) (node (lf 102762974726248130400632900) (lf 8781695107665167712298) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662515)) (node (node (lf 11476787339) (lf 16643981358) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 130856849883196) (lf 105015642742935) (lf 105015642742935)) (lf 6510321749) (lf 68727329366077)) (node (node (lf 31337759285257) (lf 1080973873275338824) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886466746) (lf 1152999579327774732) (lf 12886466746) (lf 12886466746)) (lf 15906676901) (lf 3195179)) (node (node (lf 15503646887) (lf 9298167932724164952142) (lf 15503646887) (lf 15503646887)) (node (lf 1044953874296258696) (lf 1044925284241702948) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507057873101) (lf 3391859))) (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446959) (lf 1004410480183771174) (lf 62126769446959) (lf 62126769446959)) (node (lf 2023641) (lf 855785088431390776) (lf 2023641) (lf 2023641)) (lf 16443662549)) (node (node (lf 113259295359110) (lf 123157785346106) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639129) (lf 6272523563778688778248) (lf 12416639129) (lf 12416639129)) (lf 1843423) (lf 141304224751841)) (node (node (lf 7969822190145161576584) (lf 1117002666804314158) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288670369) (lf 1062926485121630220) (lf 106115288670369) (lf 106115288670369)) (lf 15503777959) (lf 3178813)) (node (node (lf 12416491657) (lf 1071979315988381704) (lf 12416491657) (lf 12416491657)) (node (lf 130306960629957) (lf 855780696961564720) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368015970476) (lf 3441021))) (node (node (node (lf 13221666949) (lf 7822320290746845429784) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 1044957720505810986) (lf 16308953267) (lf 16308953267)) (node (lf 8120967257) (lf 8781713156148537688168) (lf 8120967257) (lf 8120967257)) (lf 974903)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 792721504474628104) (lf 1531963) (lf 1531963)) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 120957017686156) (lf 9298167919530025418806) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926681115941660810297348) (lf 8560027918612425900046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789388489) (lf 3342661)) (node (node (lf 10994736874783047434250) (lf 1044957718492545036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 129753110380604) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1974385) (lf 12214255651))) (node (node (node (lf 110511187370119) (lf 13691617356) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443023509) (lf 1062972119417978928) (lf 16443023509) (lf 16443023509)) (lf 12765696388744587329562) (lf 9445854497302812360888)) (node (node (lf 14295441557) (lf 136354475212896) (lf 14295441557) (lf 14295441557)) (node (lf 9224227823600260169882) (lf 7231979435594699227144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315726437) (lf 3375385)) (node (node (lf 160535408844834) (lf 7600977402648716738632) (lf 160535408844834) (lf 160535408844834)) (node (lf 1646665) (lf 8781478919489890746382) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 3178857)) (node (node (lf 130304007577765) (lf 1044957718626762766) (lf 130304007577765) (lf 130304007577765)) (node (lf 7584096333) (lf 140748494700580) (lf 7584096333) (lf 7584096333)) (lf 132507192074417) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 1117024662070427760) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 950352990869733412) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 1062946276330930224) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 7453250302387237781643) (lf 109963377180726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076626847213796245654) (lf 1071979319612260414) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369941) (lf 141304224719085)) (node (node (lf 10330573028832560988168) (lf 1080980470345105492) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356260921) (lf 8781388846397831544844) (lf 35738356260921) (lf 35738356260921)) (lf 9003074085041038983332) (lf 3178801)) (node (node (lf 11879637157) (lf 9298276029010826690656) (lf 11879637157) (lf 11879637157)) (node (lf 15772278987) (lf 91270203015206) (lf 15772278987) (lf 15772278987)) (lf 139104396091621) (lf 3309941))) (node (node (node (lf 4630618117) (lf 1008900884732313624) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 1099000915765919782) (lf 12953460909) (lf 12953460909)) (node (lf 1728663) (lf 140750239547452) (lf 1728663) (lf 1728663)) (lf 16712114405)) (node (node (lf 113259295359110) (lf 109964048269376) (lf 113259295359110) (lf 113259295359110)) (node (lf 136902151184567) (lf 8707493781512778776584) (lf 136902151184567) (lf 136902151184567)) (lf 141302345474209) (lf 141304224555201)) (node (node (lf 1532059) (lf 1117005965339246638) (lf 1532059) (lf 1532059)) (node (lf 869299194036617376) (lf 8781695091172493295628) (lf 869299194036617376) (lf 869299194036617376)) (lf 13282196226605860044900) (lf 3326269)) (node (node (lf 15637881009) (lf 122606285062156) (lf 15637881009) (lf 15637881009)) (node (lf 990904631520952460) (lf 1071953479075741744) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584211023) (lf 3408255))) (node (node (node (lf 2617368583) (lf 8265060162915189489688) (lf 2617368583) (lf 2617368583)) (node (lf 133603213631667) (lf 1071979318270083114) (lf 133603213631667) (lf 133603213631667)) (lf 8120901657) (lf 16577880247)) (node (node (lf 7748434236364146507923) (lf 131955086458956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 1153011673687425032) (lf 33539064487979) (lf 33539064487979)) (lf 1876163) (lf 3178761)) (node (node (lf 123708011454617) (lf 9150503897146556252218) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 8707610878401625505806) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803273) (lf 3359063)) (node (node (lf 129204227498123) (lf 140752454778892) (lf 129204227498123) (lf 129204227498123)) (node (lf 6510207053) (lf 1062953976402378814) (lf 6510207053) (lf 6510207053)) (lf 7584211049) (lf 12482723875))) (node (node (node (lf 13490004101) (lf 16107536496) (lf 13490004101) (lf 13490004101)) (node (lf 134152365310100) (lf 140751649767472) (lf 134152365310100) (lf 134152365310100)) (lf 2056413) (lf 9445854496202495295672)) (node (node (lf 1220741) (lf 138555109113976) (lf 1220741) (lf 1220741)) (node (lf 173731159187514) (lf 8781695088973470040072) (lf 173731159187514) (lf 173731159187514)) (lf 7852630117) (lf 3522841)) (node (node (lf 15369347237) (lf 8855365006862502707272) (lf 15369347237) (lf 15369347237)) (node (lf 7047028805) (lf 1153025967741452302) (lf 7047028805) (lf 7047028805)) (lf 16040943787) (lf 3342697)) (node (node (lf 1062946280693907620) (lf 1004393986301149204) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 794697) (lf 8707655927592038826022) (lf 794697) (lf 794697)) (lf 141303419347121) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (node (lf 61027123585063) (lf 1004407181514620964) (lf 61027123585063) (lf 61027123585063)) (node (lf 9003002017000365523092) (lf 8781532981377116962864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329300565)) (node (node (lf 13758472331) (lf 123157516910646) (lf 13758472331) (lf 13758472331)) (node (lf 66524816023607) (lf 1062977070374420584) (lf 66524816023607) (lf 66524816023607)) (lf 16980386013) (lf 1153060609606910172)) (node (node (lf 119307817394325) (lf 900822184887795758) (lf 119307817394325) (lf 119307817394325)) (node (lf 1441187619047702584) (lf 8560054939110678544396) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 3195187)) (node (node (lf 11879637129) (lf 1004393985495842824) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 792727003643379754) (lf 1679437) (lf 1679437)) (lf 139104396091565) (lf 3424633))) (node (node (node (lf 9463472261) (lf 927825091356901400) (lf 9463472261) (lf 9463472261)) (node (lf 131954281685164) (lf 950360687853895722) (lf 131954281685164) (lf 131954281685164)) (node (lf 2023623) (lf 1071984262045827132) (lf 2023623) (lf 2023623)) (lf 16980549845)) (node (node (lf 3288457225) (lf 131954281152576) (lf 3288457225) (lf 3288457225)) (node (lf 1581241) (lf 6051171642093026263048) (lf 1581241) (lf 1581241)) (lf 9445746397716005191840) (lf 141303419248833)) (node (node (lf 10805797005) (lf 1135043453861691438) (lf 10805797005) (lf 10805797005)) (node (lf 565315) (lf 8781316789903305113614) (lf 565315) (lf 565315)) (lf 13282196226605860028488) (lf 3440961)) (node (node (lf 1044936280432230564) (lf 1004396184787566604) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1062970472097415308) (lf 140749435043890) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192090831) (lf 3539327))) (node (node (node (lf 13355786375) (lf 9150539907251877609496) (lf 13355786375) (lf 13355786375)) (node (lf 12416606357) (lf 140752455024682) (lf 12416606357) (lf 12416606357)) (lf 14564368537) (lf 66528306077753)) (node (node (lf 1243039678052057092) (lf 131955220676686) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015911211163) (lf 8781415865796572561416) (lf 105015911211163) (lf 105015911211163)) (lf 1892547) (lf 3195149)) (node (node (lf 352291) (lf 9298276008120105762874) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 8707628892800135020558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150666052579048063176) (lf 3375457)) (node (node (lf 1053944578863022218) (lf 950352989393338382) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948873) (lf 1071986464424575084) (lf 7583948873) (lf 7583948873)) (lf 62129722695729) (lf 13087801408))) (node (node (node (lf 1006739467) (lf 12482723886) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 1071979318806954034) (lf 31339772796967) (lf 31339772796967)) (lf 1826971) (lf 1007675)) (node (node (lf 10268893331) (lf 927841590339813430) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211759) (lf 6051171644292049518604) (lf 35738356211759) (lf 35738356211759)) (lf 7852564517) (lf 3260709)) (node (node (lf 15369347237) (lf 9298239987019668127816) (lf 15369347237) (lf 15369347237)) (node (lf 7047028745) (lf 9003083042754686468110) (lf 7047028745) (lf 7047028745)) (lf 1941613) (lf 3260781)) (node (node (lf 1062946280693858444) (lf 1004407180440879124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 696403) (lf 8707908129171172032550) (lf 696403) (lf 696403)) (lf 1085498367919587504) (lf 123158389325870))))) (node (node (node (node (node (lf 155653) (lf 1080971125838446656) (lf 155653) (lf 155653)) (node (lf 26941189316623) (lf 116009886548010) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 1062942977796046890) (lf 1728659) (lf 1728659)) (lf 111830139851395719213236274)) (node (node (lf 11476770955) (lf 14227767342) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 122608297689148) (lf 135802102669491) (lf 135802102669491)) (lf 1663131) (lf 16846250171)) (node (node (lf 819738705199775878) (lf 1008908582655885370) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228309039) (lf 8559928838321111941132) (lf 4228309039) (lf 4228309039)) (lf 15638241445) (lf 3227943)) (node (node (lf 10847144907794593103878) (lf 9150593979034708475980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972888033719779464) (lf 828752502127525924) (lf 972888033719779464) (lf 972888033719779464)) (lf 13429734148749317144652) (lf 3457393))) (node (node (node (lf 1597587) (lf 113259898847256) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 1004400584578973734) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1777875) (lf 1153052358302613552) (lf 1777875) (lf 1777875)) (lf 16712114419)) (node (node (lf 1171471) (lf 109963645616186) (lf 1171471) (lf 1171471)) (node (lf 1405189058732695576) (lf 5239505895649074839560) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 16980353229) (lf 210014909087806)) (node (node (lf 7969714099905612644488) (lf 918844280247222318) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691323553) (lf 8707655913298387664908) (lf 106115691323553) (lf 106115691323553)) (lf 16040911047) (lf 3227961)) (node (node (lf 12416589989) (lf 122604673794056) (lf 12416589989) (lf 12416589989)) (node (lf 59928551661581) (lf 140748898172970) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167116) (lf 3375485))) (node (node (node (lf 11074117765) (lf 7822284261949826400280) (lf 11074117765) (lf 11074117765)) (node (lf 11289920815357025861650) (lf 950367284923760682) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973385289) (lf 140753461166140) (lf 5973385289) (lf 5973385289)) (lf 991351)) (node (node (lf 401421) (lf 123158724870216) (lf 401421) (lf 401421)) (node (lf 16711622809) (lf 8559928836122088685576) (lf 16711622809) (lf 16711622809)) (lf 876647) (lf 1157561459784024256)) (node (node (lf 120957017735316) (lf 8265060179407863906358) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412161093) (lf 1071944681774759950) (lf 46734412161093) (lf 46734412161093)) (lf 16712016103) (lf 3195205)) (node (node (lf 1400875) (lf 950363984375562252) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 104464342564924) (lf 131405532684431) (lf 131405532684431)) (lf 131957436268750) (lf 1409091))) (node (node (node (lf 4899151881) (lf 12483657786) (lf 4899151881) (lf 4899151881)) (node (lf 12416491669) (lf 1004407182319927344) (lf 12416491669) (lf 12416491669)) (lf 14564270233) (lf 141303956283577)) (node (node (lf 14295408787) (lf 136353669906516) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078618) (lf 855758700152324104) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1990819) (lf 3277077)) (node (node (lf 1466531) (lf 8265069192104676802624) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 8560081961807954444302) (lf 13490512007) (lf 13490512007)) (lf 7449960491) (lf 3539297)) (node (node (lf 130303739125925) (lf 122605076447246) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510190665) (lf 6567806592340562624548) (lf 6510190665) (lf 6510190665)) (lf 141303419363565) (lf 14228676692)))) (node (node (node (node (lf 1106053) (lf 1117004870861127756) (lf 1106053) (lf 1106053)) (node (lf 61026184060943) (lf 122608298491966) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762089264516544363790356) (lf 8781713122063677227050) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 13624270987) (lf 16912449582) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 17181597756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321741) (lf 14020088513050675347548)) (node (node (lf 10330428896601853558792) (lf 1008918478260535372) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12886466742) (lf 855771899526365196) (lf 12886466742) (lf 12886466742)) (lf 16443547845) (lf 3244331)) (node (node (lf 15503515783) (lf 9150593983432754987092) (lf 15503515783) (lf 15503515783)) (node (lf 1044953874296242312) (lf 140748495519780) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057873069) (lf 3506547))) (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (node (lf 7583703087) (lf 1044957720237375526) (lf 7583703087) (lf 7583703087)) (node (lf 1777815) (lf 1062950674377441336) (lf 1777815) (lf 1777815)) (lf 139104933028069)) (node (node (lf 113259295359110) (lf 131953878499386) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622839) (lf 6493884492663606050824) (lf 16711622839) (lf 16711622839)) (lf 1827023) (lf 141304224751809)) (node (node (lf 7969822190145161560200) (lf 927853678659469358) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197695665) (lf 140746884087820) (lf 141300197695665) (lf 141300197695665)) (lf 9076870068535266164902) (lf 3195197)) (node (node (lf 15637880997) (lf 1099000913752653832) (lf 15637880997) (lf 15637880997)) (node (lf 130305886822541) (lf 882802294725836848) (lf 130305886822541) (lf 130305886822541)) (lf 9298226494919463764140) (lf 3506557))) (node (node (node (lf 13221798021) (lf 8855337958876459368472) (lf 13221798021) (lf 13221798021)) (node (lf 12550824083) (lf 1062965521945559082) (lf 12550824083) (lf 12550824083)) (node (lf 6510288921) (lf 9003083092232709718120) (lf 6510288921) (lf 6510288921)) (lf 16712130803)) (node (node (lf 3422724115) (lf 113263388508236) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399027) (lf 87970057519112) (lf 34638710399027) (lf 34638710399027)) (lf 1892581) (lf 3318163)) (node (node (lf 12953329817) (lf 7822320309438543102010) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115943859833552900) (lf 8781388847497343172622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16175145189) (lf 3391829)) (node (node (lf 10994736881380117200906) (lf 1062972117002059788) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 17181179964) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856946281) (lf 12215148598))) (node (node (node (lf 13490004103) (lf 13825835086) (lf 13490004103) (lf 13490004103)) (node (lf 101167016476820) (lf 1071972721602969648) (lf 101167016476820) (lf 101167016476820)) (lf 1827037) (lf 9445854497302812229816)) (node (node (lf 10268876933) (lf 138553498501216) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311931) (lf 8560145008904202862600) (lf 68723839311931) (lf 68723839311931)) (lf 7852597349) (lf 3408153)) (node (node (lf 1315106069256880132) (lf 8265060189303468556360) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259987013) (lf 1062927584633257998) (lf 57729259987013) (lf 57729259987013)) (lf 15906726059) (lf 3211625)) (node (node (lf 130304007577741) (lf 1062972117136277518) (lf 130304007577741) (lf 130304007577741)) (node (lf 794701) (lf 8781695104366632828964) (lf 794701) (lf 794701)) (lf 141303419363505) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 1135043458626453624) (lf 1597573) (lf 1597573)) (node (lf 34637770743823) (lf 1004396186398179364) (lf 34637770743823) (lf 34637770743823)) (node (lf 9003002018649834406084) (lf 140749300006960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867109)) (node (node (lf 1155085) (lf 112162400469046) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 140752455188542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 9445872513900345131228)) (node (node (lf 10330573028832560971784) (lf 1080987067414872160) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356260913) (lf 1153011673955860492) (lf 35738356260913) (lf 35738356260913)) (lf 1892455) (lf 3211569)) (node (node (lf 11208532105) (lf 1004379691844468744) (lf 11208532105) (lf 11208532105)) (node (lf 13893197963) (lf 882796797167697958) (lf 13893197963) (lf 13893197963)) (lf 132507057823949) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1080958478770372632) (lf 2483200005) (lf 2483200005)) (node (lf 16174686381) (lf 950356289807319082) (lf 16174686381) (lf 16174686381)) (node (lf 1827015) (lf 1062957271447273532) (lf 1827015) (lf 1827015)) (lf 16712114389)) (node (node (lf 1006739465) (lf 112163071557696) (lf 1006739465) (lf 1006739465)) (node (lf 12416639129) (lf 8781280757807751200776) (lf 12416639129) (lf 12416639129)) (lf 141302345441441) (lf 141303956250849)) (node (node (lf 12550627475) (lf 1008922871206674478) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119024) (lf 1153049057351761932) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13282160193960349040712) (lf 3350935)) (node (node (lf 15637815433) (lf 1004392886252634124) (lf 15637815433) (lf 15637815433)) (node (lf 1062962225558880396) (lf 140749300826160) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584210991) (lf 3441023))) (node (node (node (lf 9597689991) (lf 9150503878454858579992) (lf 9597689991) (lf 9597689991)) (node (lf 133603213598867) (lf 1098994318964588586) (lf 133603213598867) (lf 133603213598867)) (lf 15101272277) (lf 16577781943)) (node (node (lf 1220629) (lf 136353133035596) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 6272640657369000624136) (lf 34638576115755) (lf 34638576115755)) (lf 1876131) (lf 3293449)) (node (node (lf 123158188531864) (lf 9150512904345811009594) (lf 123158188531864) (lf 123158188531864)) (node (lf 8412670172896167502018) (lf 8781397854696597929998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712081641) (lf 3424599)) (node (node (lf 837764100167843978) (lf 122606285078542) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7583948877) (lf 1071961175657136190) (lf 7583948877) (lf 7583948877)) (lf 62129856913457) (lf 12483584058))) (node (node (node (lf 13490135177) (lf 16644407416) (lf 13490135177) (lf 13490135177)) (node (lf 134152767963284) (lf 140752455073840) (lf 134152767963284) (lf 134152767963284)) (lf 1810587) (lf 2056315)) (node (node (lf 1745045) (lf 100067101294638) (lf 1745045) (lf 1745045)) (node (lf 1564735) (lf 1153049057083326472) (lf 1564735) (lf 1564735)) (lf 7315693637) (lf 3178789)) (node (node (lf 1351813) (lf 9150512912042392404040) (lf 1351813) (lf 1351813)) (node (lf 4899512329) (lf 8707908115977032499214) (lf 4899512329) (lf 4899512329)) (lf 16846250155) (lf 3178861)) (node (node (lf 8707655931444491223180) (lf 950352989795991572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 925769) (lf 8781442903887011250214) (lf 925769) (lf 925769)) (lf 141303419314353) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 140752454975524) (lf 61026049777679) (lf 61026049777679)) (node (lf 974937) (lf 1153029268558086192) (lf 974937) (lf 974937)) (lf 13724936103172250681444)) (node (node (lf 11610988677) (lf 131953610063926) (lf 11610988677) (lf 11610988677)) (node (lf 66524279136281) (lf 1071984269629177960) (lf 66524279136281) (lf 66524279136281)) (lf 1843421) (lf 1139548161054703836)) (node (node (lf 101715094446217) (lf 918836583665713198) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702576) (lf 8781415867995595816972) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927719) (lf 3227955)) (node (node (lf 15637815463) (lf 950352988990685192) (lf 15637815463) (lf 15637815463)) (node (lf 59928551710789) (lf 801734202898137130) (lf 59928551710789) (lf 59928551710789)) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 10000343173) (lf 7379535382582227583000) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1004403883382341674) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 140753058463804) (lf 1630359) (lf 1630359)) (lf 16443547861)) (node (node (lf 122889) (lf 138551351017536) (lf 122889) (lf 122889)) (node (lf 12953526425) (lf 6124958618387998687240) (lf 12953526425) (lf 12953526425)) (lf 1153045214564941984) (lf 1157563659344281824)) (node (node (lf 10805747853) (lf 7084387493895012302902) (lf 10805747853) (lf 10805747853)) (node (lf 1614019) (lf 747685508603494414) (lf 1614019) (lf 1614019)) (lf 136905372803303) (lf 3506497)) (node (node (lf 1044931881714614408) (lf 1004399483322499084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449731087) (lf 101165807665208) (lf 7449731087) (lf 7449731087)) (lf 132507192058063) (lf 13087473688))) (node (node (node (lf 10134610055) (lf 8855446045267516456984) (lf 10134610055) (lf 10134610055)) (node (lf 16443187379) (lf 1004400585250062384) (lf 16443187379) (lf 16443187379)) (lf 15101272265) (lf 13872496543863466164312)) (node (node (lf 1243039678253408260) (lf 136353267253326) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 138001528610987) (lf 1153014972222357512) (lf 138001528610987) (lf 138001528610987)) (lf 1990891) (lf 3244301)) (node (node (lf 417827) (lf 8855337980866691924032) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 8781415869095107444750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 3408225)) (node (node (lf 97318390292645) (lf 1004396184921784334) (lf 97318390292645) (lf 97318390292645)) (node (lf 647241) (lf 1099008062188847212) (lf 647241) (lf 647241)) (lf 7584194609) (lf 13423370312))) (node (node (node (lf 2885787659) (lf 12885426222) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930791) (lf 122607895019576) (lf 34638441930791) (lf 34638441930791)) (lf 1728715) (lf 16980599027)) (node (node (lf 10268893319) (lf 1080963977670688822) (lf 10268893319) (lf 10268893319)) (node (lf 4362592311) (lf 6124958620587021942796) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3309861)) (node (node (lf 1368103) (lf 9298276015816687157320) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1153052356020912142) (lf 110514274869385) (lf 110514274869385)) (lf 68726792478797) (lf 3342701)) (node (node (lf 26941189349415) (lf 1004410478975811604) (lf 26941189349415) (lf 26941189349415)) (node (lf 942163) (lf 8781695105466144456742) (lf 942163) (lf 942163)) (lf 1153054011731837104) (lf 136352529055790))))) (node (node (node (node (node (lf 90119) (lf 1116999922857476160) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 122607358967856) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 140748897353770) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 13624254603) (lf 15033172014) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091751) (lf 122608700391484) (lf 105015777091751) (lf 105015777091751)) (lf 2056347) (lf 1135045111048913082)) (node (node (lf 1253401) (lf 1116994973712973882) (lf 1253401) (lf 1253401)) (node (lf 106115691405495) (lf 8707502790911056789516) (lf 106115691405495) (lf 106115691405495)) (lf 16443613413) (lf 3326247)) (node (node (lf 10847144912192639614982) (lf 9298167931624653324364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044945627757707400) (lf 90170691387428) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13429788193594314358860) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 116558433779736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 122606687060006) (lf 1450033) (lf 1450033)) (node (lf 1827033) (lf 1062947375842558002) (lf 1827033) (lf 1827033)) (lf 139104664576213)) (node (node (lf 5301985295) (lf 112162668904506) (lf 5301985295) (lf 5301985295)) (node (lf 12953526455) (lf 6051162634893771505672) (lf 12953526455) (lf 12953526455)) (lf 1810637) (lf 210014640652350)) (node (node (lf 7969822190145161576596) (lf 954873077803057198) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 141300197744817) (lf 8781442889593360089100) (lf 141300197744817) (lf 141300197744817)) (lf 16040911015) (lf 3277113)) (node (node (lf 11879620745) (lf 1004407179635572744) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871749) (lf 828759099197292592) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007368016167084) (lf 3391869))) (node (node (node (lf 13221601413) (lf 9298023787849274884120) (lf 13221601413) (lf 13221601413)) (node (lf 12550856883) (lf 1004410480452206634) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 140753863868476) (lf 8120901717) (lf 8120901717)) (lf 8121147447)) (node (node (lf 401417) (lf 131954818023496) (lf 401417) (lf 401417)) (node (lf 16711688377) (lf 8707502788712033533960) (lf 16711688377) (lf 16711688377)) (lf 942183) (lf 9482761497348356702400)) (node (node (lf 120957017735308) (lf 9150503894947532996662) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042086981) (lf 140748226936846) (lf 55531042086981) (lf 55531042086981)) (lf 15638257865) (lf 3227973)) (node (node (lf 10994520702000933650442) (lf 1004407179904008204) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998051014) (lf 107762877497404) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 131957436235982) (lf 1597612))) (node (node (node (lf 9740205143286557491204) (lf 12886310976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443187365) (lf 950367285326413872) (lf 16443187365) (lf 16443187365)) (lf 16711884953) (lf 141303956185273)) (node (node (lf 10268876933) (lf 138552693194836) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998013082) (lf 1062924286098374664) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8929278100447367282850) (lf 3293461)) (node (node (lf 1351717) (lf 8855392024062220468288) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 8707655914397899292686) (lf 15503843527) (lf 15503843527)) (lf 16040960235) (lf 3195235)) (node (node (lf 130303739125901) (lf 1004407180038225934) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583932489) (lf 8781442902787499622436) (lf 7583932489) (lf 7583932489)) (lf 132507192107185) (lf 15033720928)))) (node (node (node (node (lf 1138821) (lf 1117005968225271886) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 130856850292846) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632852) (lf 8707691961886615994416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315699)) (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 17181696060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389402717) (lf 14020088513050675216444)) (node (node (lf 10330573011789929414664) (lf 1080976072298594380) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819316918) (lf 140748226920460) (lf 12819316918) (lf 12819316918)) (lf 16443547813) (lf 3309867)) (node (node (lf 127005875298439) (lf 9298167936022699835476) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893214411) (lf 765703206855852070) (lf 13893214411) (lf 13893214411)) (lf 139104127639725) (lf 3178869))) (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (node (lf 7583834161) (lf 1062972118746890278) (lf 7583834161) (lf 7583834161)) (node (lf 1728711) (lf 140749836877880) (lf 1728711) (lf 1728711)) (lf 139104933028053)) (node (node (lf 13825597578) (lf 136351925076026) (lf 13825597578) (lf 13825597578)) (node (lf 12953526455) (lf 7010393326728413020168) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 141304224686305)) (node (node (lf 1269907) (lf 1008918473160097838) (lf 1269907) (lf 1269907)) (node (lf 141300197695649) (lf 1153025967607234572) (lf 141300197695649) (lf 141300197695649)) (lf 1908841) (lf 3244349)) (node (node (lf 15637717129) (lf 1004380791624548364) (lf 15637717129) (lf 15637717129)) (node (lf 130306960629901) (lf 1044931881311469616) (lf 130306960629901) (lf 130306960629901)) (lf 9298240007367613317292) (lf 3359103))) (node (node (node (lf 1105927) (lf 9150485864056349065240) (lf 1105927) (lf 1105927)) (node (lf 16308986035) (lf 1062972119015325738) (lf 16308986035) (lf 16308986035)) (lf 8120901705) (lf 16712130791)) (node (node (lf 12013707411) (lf 116561923440716) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 140748226887688) (lf 34638710399019) (lf 34638710399019)) (lf 1925349) (lf 3350935)) (node (node (lf 15100813465) (lf 8855337977568157040698) (lf 15100813465) (lf 15100813465)) (node (lf 117111747322053) (lf 6494001589552452780046) (lf 117111747322053) (lf 117111747322053)) (lf 16712016101) (lf 3424597)) (node (node (lf 102815948431499) (lf 1071979316256817164) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 882809991307231294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211053) (lf 12214362166))) (node (node (node (lf 10268778629) (lf 14228488276) (lf 10268778629) (lf 10268778629)) (node (lf 134152768077988) (lf 1071979318672736304) (lf 134152768077988) (lf 134152768077988)) (lf 1810643) (lf 9187586568371679461560)) (node (node (lf 117108257235077) (lf 136355548954736) (lf 117108257235077) (lf 117108257235077)) (node (lf 173727132655674) (lf 1153025967338799112) (lf 173727132655674) (lf 173727132655674)) (lf 7047258181) (lf 3424537)) (node (node (lf 1315106069256880132) (lf 8855355999663247949896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 40136939708425) (lf 1071934784022216718) (lf 40136939708425) (lf 40136939708425)) (lf 16846282987) (lf 3228009)) (node (node (lf 130303739076749) (lf 1071979316391034894) (lf 130303739076749) (lf 130303739076749)) (node (lf 925773) (lf 8781713118765142343716) (lf 925773) (lf 925773)) (lf 141303419347177) (lf 16644333688)))) (node (node (node (node (lf 1138823) (lf 11543969816) (lf 1138823) (lf 1138823)) (node (lf 61027123585067) (lf 1004399484933111844) (lf 61027123585067) (lf 61027123585067)) (node (lf 8117540287063797563540) (lf 8781505959779352690736) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 1207006482449645572) (lf 113261912113206) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1515577) (lf 1062972120760156228) (lf 1515577) (lf 1515577)) (lf 15101305045) (lf 1153060609606975724)) (node (node (lf 88520954929289) (lf 1117015864433901664) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356228145) (lf 8560036924712169029644) (lf 35738356228145) (lf 35738356228145)) (lf 7449944167) (lf 3244337)) (node (node (lf 15637733541) (lf 1004380791356112904) (lf 15637733541) (lf 15637733541)) (node (lf 15772246155) (lf 1071947981517602854) (lf 15772246155) (lf 15772246155)) (lf 132507057823917) (lf 3375481))) (node (node (node (lf 4630683653) (lf 1116987275789402136) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607917) (lf 1004399485335765034) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023647) (lf 140750642249788) (lf 2023647) (lf 2023647)) (lf 139104664461525)) (node (node (lf 3288457229) (lf 113262583201856) (lf 3288457229) (lf 3288457229)) (node (lf 16711622839) (lf 1152998479547695112) (lf 16711622839) (lf 16711622839)) (lf 1153045214564942040) (lf 141303956250817)) (node (node (lf 12550627467) (lf 1117015860944044078) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 8781713105571002810380) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13282196222757368004680) (lf 3375425)) (node (node (lf 15637880969) (lf 1004393985764278284) (lf 15637880969) (lf 15637880969)) (node (lf 1062970472097464460) (lf 97867272781874) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7449731119) (lf 3473791))) (node (node (node (lf 10134560903) (lf 8265096191712208519192) (lf 10134560903) (lf 10134560903)) (node (lf 8929061901273685835922) (lf 1099000916034355242) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14564368585) (lf 1117028513516142774)) (node (node (lf 1243006692703223812) (lf 138552156323916) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911276715) (lf 8781397851398063046664) (lf 105015911276715) (lf 105015911276715)) (lf 1925351) (lf 3326217)) (node (node (lf 303139) (lf 9150539925943575281722) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 6494019603950962294798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175145161) (lf 3391835)) (node (node (lf 1053944578930204834) (lf 1004392886386851854) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 647245) (lf 140750643003460) (lf 647245) (lf 647245)) (lf 7584210993) (lf 12482797626))) (node (node (node (lf 900803497552822404) (lf 16912842876) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1499191) (lf 950363986925699122) (lf 1499191) (lf 1499191)) (lf 1827019) (lf 1024123)) (node (node (lf 14295408773) (lf 837769597792239670) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244527) (lf 8781713103371979554824) (lf 35738356244527) (lf 35738356244527)) (lf 7315693605) (lf 3195173)) (node (node (lf 1876133) (lf 8855392028460266979400) (lf 1876133) (lf 1876133)) (node (lf 57729259970569) (lf 8781695092272004923406) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187) (lf 3195245)) (node (node (lf 1062946280693907596) (lf 1004396185324437524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 925793) (lf 1062940778772791334) (lf 925793) (lf 925793)) (lf 1153054011731837160) (lf 123156846370912)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 61027123585039) (lf 950352991003951142) (lf 61027123585039) (lf 61027123585039)) (node (lf 729111) (lf 8707908134668730171440) (lf 729111) (lf 729111)) (lf 13724936101522781798484)) (node (node (lf 13758472325) (lf 136351656640566) (lf 13758472325) (lf 13758472325)) (node (lf 66524816023577) (lf 1099005867393450088) (lf 66524816023577) (lf 66524816023577)) (lf 14832804045) (lf 1153060609204256988)) (node (node (lf 119307280490633) (lf 1116994970222805038) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047669808) (lf 1153014972490792972) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040927463) (lf 3326259)) (node (node (lf 12416508041) (lf 1004396184519131144) (lf 12416508041) (lf 12416508041)) (node (lf 7315497029) (lf 93469226270762) (lf 7315497029) (lf 7315497029)) (lf 139104127590573) (lf 3506553))) (node (node (node (lf 11074084997) (lf 7527109335172172431384) (lf 11074084997) (lf 11074084997)) (node (lf 11289668611578869858322) (lf 116009885728810) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023575) (lf 1071986461069115452) (lf 2023575) (lf 2023575)) (lf 9298276040563618513108)) (node (node (lf 401423) (lf 112163608428616) (lf 401423) (lf 401423)) (node (lf 16711688377) (lf 6272532570977943535624) (lf 16711688377) (lf 16711688377)) (lf 843877) (lf 1157563659344281792)) (node (node (lf 14832378005) (lf 7527109351664846848054) (lf 14832378005) (lf 14832378005)) (node (lf 1630403) (lf 765699907113009166) (lf 1630403) (lf 1630403)) (lf 132506789404873) (lf 3522881)) (node (node (lf 1044936279761125512) (lf 1004400582834143244) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 131405532717255) (lf 855785095008075832) (lf 131405532717255) (lf 131405532717255)) (lf 1080995317913796814) (lf 1008913529116033048))) (node (node (node (lf 11208351879) (lf 9150593950447406153752) (lf 11208351879) (lf 11208351879)) (node (lf 12013838485) (lf 1004403883784994864) (lf 12013838485) (lf 12013838485)) (lf 16711950553) (lf 13872496543863466033208)) (node (node (lf 10268876947) (lf 138552290541646) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 8707655911099364409352) (lf 138001260109995) (lf 138001260109995)) (lf 1925315) (lf 3293453)) (node (node (lf 1351843) (lf 9150485886046581620800) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 6567833601843698991118) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3440993)) (node (node (lf 97318390292621) (lf 1004399483456716814) (lf 97318390292621) (lf 97318390292621)) (node (lf 7584096335) (lf 140753327358060) (lf 7584096335) (lf 7584096335)) (lf 7584161841) (lf 13691543628))) (node (node (node (lf 2885804043) (lf 13422362670) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 1004407182856798264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056403) (lf 16980599019)) (node (node (lf 12282175639) (lf 1116992774689718326) (lf 12282175639) (lf 12282175639)) (node (lf 4362592303) (lf 6272532573176966791180) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3326245)) (node (node (lf 56628540203047) (lf 8265069198701746569292) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 1062930883168141332) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930637) (lf 3285391)) (node (node (lf 26941189349391) (lf 1044957719029415956) (lf 26941189349391) (lf 26941189349391)) (node (lf 1745107) (lf 8781713119864653971494) (lf 1745107) (lf 1745107)) (lf 1153054011731804336) (lf 918836589504331834))))))
set_option maxRecDepth 524288 in
private def p23212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x360668487389ae3114c6c040f79ae2197a072c0f701c934b63408d2c9abf0ffc2518d5e9aab123c33b8d549b0702bc4ef474d89261d326c0c1110de2197a147c7a90f310a36146843f051d1d3633b864507f6111c30b874c9aff03ac07f845b024d35f6239847505c935ee1fd8617081d35e631d84189a8b11846a24d77818e044a6a2c0ff055635126bac64505f234426b9cbbf06391d8e322867b0d451d4612382ab04e11d36207874d0ea21ea43b187990f661eb432e86a10b9a1a326b8c53b0f3135be3228d029adb112c635c48f18d5326e1ff8c9a9ad70fec1a2840a9ad300ec05147218f621c826b3c7990cbd344e2518d129acb04cc6ad4d639a361e5a3a9c7b10ea6108a64cc3ff193135861ff8d5f81d6116c20c47418956117425b473f8e821cfa6aec0e91ab712a40a24d598c76128434c4d578c8e19ec1808d558d46354e68e84b09aa31acc24d84ba9a9f0c1c1994d4d880612226a5c083004d35260ea8a0e8d2b14f434a8d478cfa1a626a2c0e9024d1a562a4869509cd350e032810e8d2b162433f86948e471e743914d418ebe1bbe3ce86ee9a7f193c32684e69a7b12745cd40e581ca009a687c4a90d021a6267bc2fd1a1e345a5dfccf70f5d2e6e1ff8418882b0d3c20a4b9197662e6c1098b9097572efc18c8baa9a770ffc20a47618ec61d8269cc0eb083134de156866c9a6b0a6418f4d338c4a18cc2734d31848e0b82697c67905da1a3a696c24705c934ae23381269a5316d43524d2788ce33fa692c14f093a0512376c44907f61bb2691c7610ec61cf2690c4630aa619c2680cd010e99347e07d80fd004d1ae6255845f0d7134763ad8d1b8f621eba68cc247055a0a4268bc64b05fa1a8a68ac0e90289344e07581448d73054435c4d118d46343e3d787b10e6e0c6a686c75d0961037e07380df004d33f62558cfc9a170d841c54d098f521e9a35cc49d0d7212ea3a7c79d0e9d341e1fd8443081e34166368c529a0719dc1cb86a30f4e34063d487b28ddb103c088874d0f521bb267ec45f19f931ae34784b118d61e9a67fc0ff024d18b6311862d09cd33f624d86ab097533ee32f8cf98ec21d8c3cf4cf78f621cda1cbc6770d1d04de09b8397091116be25585ae82db00e40b64cf5893e0d3c20b4cf3853e114c0894c5f872a317a678c52b0a521102677c5730b811bc63cf87630de133b627f85a899d7010c0134cdd84fa147466e408f811e122266cc5270bce17023d0c56703f11c2e2b2821900fe072a380c0530422055c3808185097e13140b58cd919c91c060ab87010e061e843d186f50e1605ac2608ce499d309dc1864ce78152017422047318efe1cc2672c07f0422072a671c6e50efe1bea670c65119bf118c2ac866e99bb055c10d818299b7022c0ec4cd98e121bd23a4c7590e910ebe38286f487530ea41d7848899af14842734ccf8b9a333a66ac33b08120d2a666c1ff00fe3332669c16509ae13740c8801904ad31462b28c5099a3055c27d816a999f157c2c14ccd82ae071a665c5cb0b49332622b8440998f00c40b4c15702d131ce018816f82ae13c40b74673809631ca335c66b085619ca3b7c7950edd331609b8135004d1b6e3d186da99871c3436580b0998313742e04cbf826a0b9265ec5170baa14ca65dc57509110d7619e83ad06b90d3619d84f908120d323c9c45708310e9e1d583a709111c663d087188de7044c368c6d10de5187e30f80db0d9a1e4a65cc71d0f2a1c3234bc69708e61a7a65bc33d06b91e463bf87908efb0c6417746cf8d9e1df2382c7a10e011b2e3658704996b172c2e04cb38b4a32c62b4856b091132be2b385c0995b139c013818f09ce009c32a8cab82060a52654c7030e571e8c38546c98e321b2439582ee994f15b40ec4ca5819a08fa651c13305c93286384872a993f0cf4026851106b11b9e19e804d0a220d6a366c6cd0dcd1c263d087088e371c0c1ddc7a30e350ed61dd84710769327663781488dbf1d6436f4c9b88ae326625184188e8f1b743ca8746992f01f404b4c958ef21be63ca86f89303017c054497389ee00d40b747698d961da426545af892e115425c45ab8b56133c2d740b182b6014c1088184815f02bc00b80b092d726044b5896f07ae25ca4b5c3ef07c625aa4c0c3f507d20f744c04c9380a214640c24c9182f203cc13a4c8f81221222646c60b0a0218fa645c15105760ce2644c427084a02240468488990f022c2b681da990b149c2b385c899070c7c640c79b0f3a1cea632c4ab18c931862568c6094d315cc2e14a6794d2299c22049c5938a271c2204c7f85ae095c26e81da98fb15d40ec4c7b861a286a63cc5710b7d31de1748c758d0a1a0c273438d86c60d940c84387871a10a41c34c73867a104c286835c8ae315c42b7848898e311940944c6f825e04c40134c6d8eba14ee3d4874c8a7314ec25f853898d71ea43ae4c6982be05840df40f1858203c40944c6788421a8a632c38f0791318e2558c6186c20f3262fc36109560f2262ec4ab093212da2e3c6810d3917161c783b085c715cc0ed41d58b8e135c2e2412b8572119c095412d83aa076409985750aee1222091c12d085a048a170c2e3090e0b8262dc58f0b3e139a62cc0750711315e229829d0cbd31562e985cf1871314e221848b0961020e0418087091131460ad8217059e0722627c15702d9) (q (ReplayFast.packedGroup 6 0x1d6c3ae875f1a3614ec68487670d42103c346865f0cba035427a855f0212145c727875310ca0db416685350eaa132a727c86702660c1c153824705ca09c413686831c9b143c31f4e4b902e21c471e88331c6621bc43b887510c6122c07c878709160fec629875b0eba1d7c68d88751a121d9c30b8c6d0c8a19dc35083970ea6197428d82ef09de0db429a876f0e5d391e1578e469a0f341c67c8c529c7b38f44388e4987e621a2723c239066938f64338e331c7a0acc32888731c8b1adc6904e3d906621c443b88630c9638f46aa4e3390ce05447194e4389521ab420f4e41860634a271fc6770c961a8c71ec30510c138ee2bb809103b138e6351830310c134b60998d2c9c6f04cc1838d2c9c6b141c2b384e69c670fdc4384e31801e129c04d8c9c9c5f184c6704e2d8da2044a715cd8b10c524463af86ef0eb61c8407c8111022603540318271038208f40be8280906720cc418844d122120ce2248443106538a6627874b0dfd389e2aa866a9c4b14241ac4e238f561a32710c0550159387e3b4872e9c3b1d842584e1b8582048a70ccdf10291385e1b083c69c2b01a407e8dfa9c27011c1ab451386ae144a708c485076d383e286835a9c1b119c2aa82c90ce13436686840e9c170d6c28483b69c0f12a47034e0980be0642703cd8d1ab538162538e0398de0512700c64b1b5537fe2a784e69bfb184c6874dfb88ce0b240944c8d84da323413a4df981d20b140914df780b206ea6fac6af097937ce07b840e9be3011c1ac4def893a37b622e84b89bd709a40a24de9895e05526f3c483077137960c586550a59378e32886709bc3010403b456b82661a042b54ddf80aa01da6eec7b501f2108a2b5c69b0d321224283856b0b51329e3098ca69bb719dc3504dd988ae03d467a4dd78a1a1a5a6eac653049618426e9c0830145374622a8d788f3711543cd4dcf89ce37361c985bb078d1dce2af84eb0a6a16143b9876c9b9719dc32286a08de336f43788d889b5300f403b46d18da21eea080c1011b5137266de86f118ad371e01d80a3002e01da6e2c6450d45364e3098d928ae315c41e183989b130a746c44dc386c20f226e0c4571af136fe33b868c9b7b03e414e81129b7719146aa44cb89961db26dcc04106ad169e28385a69b6f0e44244478d82061e326dac45f0d6a12da6d9c45f0d5612da6d8ccb70a12143434e4c6d8916185c6298c6d0815343629d8d0c9b5f05f40de4dad8c8a36ae33b86a29b5309240694d678a1a0d623ccc38f078d1bb622486170926103c376853b0842359a1b7c64708920fec30b849318ae1e5c3cc87530a760dbc2054d9b8a4e06426abc41b193e09d2655c1891955341e30b8c5699cb091c1464ccf8b6a0c143534ca58ab20e1a63fc50306a905de0bb8175196d25ce328866e8f630d841c147a9807a010420b47a382061e7602d84408f37125c25b47958c2615ec346478d8202009a3c5c6891b351a563548694825b058c09647898916341a3c3c44b1aad1e060b28c7e82db13f40b6477f89d6333a3bbc15919c905760ae8ca48693055c4b940f188b603c20c0c1590301090e0ae824284830574120424582ba091211fc15d047d06160ac8184830705640c141cb82b6072a0e3c15b038d07360ad81cc8393056c0e4433b86760d221a5c33b069510461fd841082d7055c0b5440f87f6103a205c3fb08151c963ca872489971e8c26547458f461d12396c7a30e591bde3d186f68ee71e8c3bb46e38f0e1b8a211c79d08451d9e3ce879a8eab1ea43aa446b8f5211aa3abc7b10ead1cd639a87808eb31cd43b9474b8e6a1d2a36ac7590da91c9e3bf87268dcb1dfc37246058f1a18123abc7890c091d563c5860489971d9c265446b8eae11aa211c7550845369e28c818782b2061a20ac457093e105262bc64718ad35160a78d449a4f0ae46934d51895635421a6c03706991c2e0ad870a99b7058c66d4ce1856e3382643c163190d0e360b0838c98fb058c63e42e382c60b8a1aac33d06a90d6e19e835a8c23100c30840d3880a034a0c8c161032112f625584bc897712ac25d44b9895612e225bc4ab096d106e1ff841a882f0ffc20b439986820e621abc33d06ad0d6619e8358879312b41e441db82c6076a0ebc16303ad07660b181d8879712b41e543c7895a0f1a1e6c4ad07990f3e25683ce84af059412b412b81fe04aa6ccc45d1b31369622e8c5c9b47123c2584695895218c434a866a8833116425183ff01ea18d420c4da1889a1a7c62946f3871e0eda34fc6f30ec919a635484a90c6219a434c869f1b21367e6b1865e9b3b03e41414d7989460ffc07a8d788d3f164c31c869e9b3719dc361868f0aa6184c3374d998956126425c4d9781fe04a26cacbbf063d364e06a8b9a91fb34dc47e4d918cfe19f42734d8f88ea3636243869c8b13164c2c44d878936361a2c4c58909cd35d633d8d748f5f1ec43d786a28e3b1e5438e4d378ca218c469b4d8b8cf60c0432586a29b13191c3304d3988b634e2206c3fb081934e631d8d38994f0fec06a840e883f1a043188698822b058c653410d822a107c0864d878d5e1d026c2c7210e6d10561ff841499eb0ffc67a47858f0e1e125f8c42d087e19b2334c64f0a7a19a25a7cbf1169e08645fa479387fe128431d87929a730ffc2508d388f4f0bfc43047118f0e1c42147c28f0f4d) (ReplayFast.packedGroup 6 0x5c425689bd049207cc51b89bb0dea1c1438489a114de1c2c4ef80810166017c0278a230426280a4d0c4ad190a288c3808d82849307244de807f02e2079c53584f702d61bd438c8a6513f2268453a8a1911461f6c124830c93f30c44186830b04ee0b2c16b8a5d02ba27e409e8a0693430b2c4d0424984ee092250cc329140d26861858897940e0ca453a4249855202140b1843708720b2c16b8a5d052609b411f81890086032c01341c980fe05c423d847905ea072416582e705ca091c12489bd03ce29ac27b816b0df61cc444b887914c20bf41774897860a12b444b85b705fe29bc4488ef91dd60aec0dd424983c2077c12483051cce0bfc448424990f20bf44d041c982e2072412481e103be286443d82ff1cce228a50cc30305f22686733887c8493072403f89bd14c2079c53584f702d61bd437d87050e4e02140b181db05c6135c26f8a6f1432288c12481891ce9092617a84370872064413b82a90522297c12483130542009c01d80431342042c4fc4a19895a147410d8185009e014c05989de839301fc0b884ad039226f453081f3146e26ec37a870918a229bc0ea85e514e926ee0ab8435086e10e4213816d02d23344533803514e20eb433989f8839301fc25681c9143a1bd437f87050e121b3c3ac89bb1432314438580af13c9286627b84ab1432292c2e685170efe14cc344865914b61b0451ec2370d7928660d9819d147a337451049bb943231444dd81ed149d28760ab816d02d205ac016803509e213ec27b8a1d140207b44e48995136228544e84a01935228045518a97142b104c76341c980fe28540e484ad046a075250eca9b03da272a50cca8903da270a10ac0af13e1072625689cf14a62a7454581ed09e20b3c550816b0ac61bd438481c9042a02bc4f74a1580fe28544e78a53151607b41678aa10ac613dc0b586f50e123ae40ce8a30942b12b42f581d4940714740c249b5895a178c0ea41c79dde0c2a03fc171136a01fc50a84ad1dca286405781c713ae3bbc1858a1b059e085443d407f895601fc0aa8a02838f11ec23c8c7b061a0b9c73a407f940628641888a15095a02bc4eb807f143a285c77f81ff05960bbc65081c6943b0cc450e4eff895a02bc4eb8a1703fe21ec1678a1b06522872772c0e9029a3b9277ec59109cd3bde0588ca90e1526d60b889b503be285c25680bf1ded3bae2568eea9df70b040aa4eeb8ae63baa77cc4ad0ae6147c2e44ef7815e275a77ac08b05c53bce05789ae9de326bc0458e209ddf11ec23c824705d13bb632584431aa93bae29385c89dd312b40574ee78eb21c1a772c47b08da0512771c4ad1dc3172c0ea4edf895a022c76ec05f01653b6e23084ba9db30c0c4324ed784de104c1364ed5805a313a66dc56d03c2336a64acc950b093b4e0188c4e9da312fc26285849d9f05340a14ecd8b6e1a92765c46102a6049a69dc5670b4918be22c84a10c5e34ea764c5bd06ce0f1a763c3810a0601041ad4ec5829e37ba720c67b1c813b0e25380a10291075e0eb81db010a07ea2a7c54f0cdd3b06020850307020d62350c6450d413afe07584169baf14246eb4ebd84ea3aee06782569d73083c0e44eb7811202a275ac14d09953ace15d823306693ac637c8c4e9aa3054c6a84eaf80d2009a704c5271c113ab61c181b707093aae22584b09b27155c6854d7182c2057c0de40498092013420b45c3899e170a67ac7670dde364a20ac457082a33d430980d51ae13aa62518e7c9d4f114c0884ea58266051a6c9c45318ae364c0884d718c8e35c2751cc5b0d353a8633b86a18cbe358c3504e9f872a009a74ec45719e93a6e22b838a9d33034c013414b8086011c20b4143828611d40a54e978cf21a3a74ac08101593a4e6278e918a6a3a3e3ac86fe9b5f018c6d74e8d8c963552686c48b1a193a2e325827e99f733ec2584e898b461a6a743c6d50ee13a162cd869a9d0716dc5a240f78c2e03da740c499097939fe2bf86790d2103de07b840a9cfb04cc0a24e638c8e398a73dc6f90db939e60f88c8703f539de2cd81fa9ceb39d443c8303111d39d6182830110f5215e22588569ce7166c0f94e71809632da737c4690961215e223845310ad2636245840e90b7216c226898c8ff314043fc415b82b605b2736c0f9022139ae3228e629b3f19dc6cf86a298fb0b9463e82e09cd3079c08a4e67846607ea732c1d109cd398e2238e618c2e124c6f94d7181f235c272fc45d097539766b18d8a9cb719ac21d8633071639663e083829caf18e434b4e558d9e1612729c307048e35f2159c2b30ca239121d8c4a50b320ec2723c3071c8d394630b865e9c7b118c2a983829c73148c0c84e33801e01da485c08b004d2426036802691fb0c1c19a47f989fe1a5a3fbc2cd05e1132e433815109951a5623884b6899738cc433869509951e1e33d83030d451a563c3869510e221bc71b887510ca191433d8c530eb6346c71c46958d2a1e1c48486ad04ee0fcc485846311f91e1e3c388708d2b1fdc48a87f9057e1a523c3c81710de122c71e8e5110ea218c3c388649ca321d443188730d62314c687875f1c9f184c3b38c569c9702140ec4e3d90e624263568631057e389a3e2c3ed07e624223e0c041196d1d561a08488899720cc7198e3d1c96205c438886f10ee1f043e2887507f6122c30b8c6d0c8a19dc6298d6d1aaa))) (q (ReplayFast.packedGroup 6 0x33744ec80c10346265a4d3ca65134e022c05b89e6934f12b405b89e7018202ac02a89a6934b02dc4f749a3895a3b7c71081b8933f277c4f589ef0baa08c24cdc3af1375198e3318a610626297a4cac2d7061526261898a08839307244c4421f936a3bac0dd41c98392082c10f41c9839229924c4c9ef1526082453745d18052025438b85d092e30bf417c888e8e2f11ec23681490c3b12ac2fcc0e902a91746014846d08f602540a344359416281c18c8a08864f11ec23c843708720b94149830c857f063c14942898602228a124c0511405087e10f821b13be3b7c51141c9841a081c4f38edf145100a60e480c7005101fe0288186805300a40e4822700fe05c412481f305123ba425682bf190a0c9c4ee81fd13b10c9e0ff820514410afe52981ff13dd0a261938a53151626ac77489ef0e0228c40d18a9d09e205ac37a86f70e121c5466682cb05a60b3c53d8a9305120c2418882be864f12b44da8327149610d405789ea886b26d42568701190a28b2193c4ad064e267c77489970e0232144cd4327895a02bc278816b0dee1c544c482bf8bbe08c2124c029039201fc12481e7139e26544da89cb09e205ac37a8705057e0c9c77589b6864f12b428c8185009e014c4d7808b01650afe2568c85136e0814778424980520724113807f02e207ec04282bf0dea1bec37f86f70e0a1c6439886cf0e2a092419385d113562a8421a89ef040a08245188a930c3a17741048a93040a28c411384ad014e22dc50781a3065217e446d461d86220c6418682871501174604284ad1dd617444cd8205015e265a2e8c2e3059615cc25685c90a2a07542e58eeb086a17444ec8a2f041213dc51482d7144a18740ae824113e61324301858514660e6c339839f1455187613b830d06220bba2e8c2cb040a080c4f382d713c217440c38009047d174613b827b061a0aec4f14435895a3882193c4ad151626947758a27040a38844f24249849208c477185dd154109262568311086a09245448a8b150a13dc2b98eeb0b920c340b58a270a2a09dc37a870503050926188843708720c64124830b061a0b5c1938eeb05520a4a193c4ab15020c9c5074435862212ac18a8663086a2692014c4ad015e00a221ac71714150c9e1558154849312ac50689a70e2e29fa014c17100fe0724124861d0052079c0638435095617442eb832704620c444d18319057e1bd438289bb12e10afe0ab816d02d205ac668803509e213dc15f49a39512279427b89bb13430ebc0b54989931202fc4f24989862212ac18c80bf12e327544f18717824205522e8c9a5135217441188311062a0c644d389a30e270aa4186432782e201fc0e482490c3a00a40f380c7086a175c11881c9017e0c9a331c315062e29f2193c9e5062a0c9a21ac08502c6089c23d846d040e083410583271dd2265c4f689e513b2279c01d84f700b205ac37d873113e20bbc16581d70616137c194802701c60512193c3111dd227944ec89e706320c3414389e2842b12b410a402980fe0724124822702e207cc01486f50dfa1c143848749064e10d2274c565039510d6274803909fa10d4331833b0bae198c25684ab07ba0fcc4c4859d12fd198e25684ab07da0f5c1f48970886b13a41b5833b0bae10d42138383095a12ac1f683d70aae2622274c7130aca291a193c029008e0eb4284835906d6031c4cc8326805305a4014816a864f1c5c2848047075a0d64274856506ba1bd437d87090dca072c001832701ea198a274c0c709d1266627885d50a2e3a440b547f78baa145c29a4717895a0804103820d1442277402f8e948e2712b452382010e16072c4f48079000e280c76e8a2a864f011c1d6835d06b2101c2748201064d13a64cf838114950c9e0e5800b01b500a627d84f109fa130c26084e90052000c002802d006a0c9c10081cb0e1a1c743898a8713fa2a641318a7905a60912389c3ad06b2198c3398a9f1d8226b2331c999070227fa30ec1570e2e1c4c37c870902da05a40b58003005a00d427484c109e213ec27b82bf03ce0c9c10081ca864f291c4fb8a57075a104c73842bf94022a6a124c1c9044e01fc0b881fb138607c433182490b9639dc15f87170df205a4193816a857f12ac11889d306220c6436089c113660b140aa4249938610d421b84ab0872109c30e816b04921bdc38a89d3057e0c4418a83190d8a27144e082ad0f230b5c18442bf8bae0afa331c207041a26dc76f89ae8c3b12ac27884fb139627444e986630d261af2193c4fb13a213c44e584fd139200b401a8995142a26c215fc4ad057e08c2124c16b0df61bfc39887910eb209244e942bf841a3bca124c9bf138612ac12489d104de180c15f86890c3a1964362831106461fdc4e342bf89561af415f86c2849312ac34986bd0cb2198c65e89ca839301fc0b88435086e12ac21c84270392092450e86f50dfe1c1436789a103c2077c4e689c509ee26f44db8eeb139e157c4e98327061a0a24143826d04de27e436186310d8927e64e6847708da172c2c283b7073e19cc4e449bd83be12b477489af00a626ec4e78ef903aa272c11b8ce91b4d26ee029821d1405268603f8249143a1bd438481c9095a268452189bb15261c2c05789e6937712b40ea85ed1529268603f8a1d0dea1c2425681c7046e0c9419380af1a92296c38589f0838f071c186424980fe) (q (ReplayFast.packedGroup 6 0x2a5a5d3c08501452a8e0e782e69543141c31f4a9f853a191c3b3872318ae09fc309823d04e12a761908bcc953707cc33f81d69533128c2444a978312009a545ca8b03852a5611b8334952716342734a91931205c4545cdf700ed04060978100951322c43c3888c839304cc1238d7d03920b82543c133048e35f4170826d02922a160428045014525a615a81288247048c1f689688247048c474814d07ca2894463446b8a1239c2092c0e902490e76684853b092a111c30b840b073a11aa092c45b1462344c0928c6e8247048c4154a818c8a33ea091c8e902461a2432c86bd0c8a114c6aa82f51d6621ca53fcd1b1b5928ae5158b9a873b0e743464a2b88ae355a21ac0590321048e09183ed1321048e0918434936b057c13641239456053415887ed0fd603a46ae8ecf024604bc09889b494570534254839b01d2289c6ae82bd1d9e048c0978131145510d6474848d1056114c258875b0ebe346c3b386ef086a22b43228a7e886b10d471b889c886b1a0409984a901f20a7462b8ea70c260354687869d1aca0524194843494ff1e1c4444a7d94be380a52ece1314ba0d5a53dc2ff1b2a36b253cc22b0c8a16d417f89c294eb360418e4a71801a003c0544a6b88ba342a533c31f1b0a09fa484c45d06c20e0c1c580411211299617c8d9513f12986229829f0cc10a3e147868c944b03a45124a5f813a2976079814294b704c404c814694af0aa40b881b894a70cfc2008440944726fc22d8d671445293e12680fb01a5024e09883950125292e0b281610525291e243814694870d940304a3787160e14519c503196d28c607489bf0946116c511850d06b2052c0a14a2f826204bc07482c1024628ae01d8a2a945b04bc0b2825709c631ba235c3fb092211aa515c0a3145305c43e8c27504da182c12b47cd8f9a1f44013412581fa01ac0924a2782663452512c0751c35288e0758c9894330be41768a189443356c0718ceb028d28762518133143703d40a24a198c8a124430b8d02942f12541a280f6942b184c508c49d08aa03d45cd4a0f8c8a3a82506c4531b911bc622986f08ae311c42b8498985762622144c2fd0511282e3258cce941313c40b5485b90ae216a503c44318d9280e2298d888eaf114c6de43fd87fa1d5a302c3fd0c09104e2868412940319dc68b416d89523a920abc15702d9187622a861c93ff053c21b49fd88c235424fdc49b1b6527e633d82f91b8927de15880ff1d9527ce1e683cb06d23a7a4f8c3ff199127be2448571811a15c24f6c27504da182c31f49eb867a128c07a841693d30bb473f431597560c4c18a8ba693cf1ab44f2c6310d2d278e35b833893c310ac14949df8952051a4eec0e91a4d26fe25189be93b30cf44df49d7895a27024eac0e90285274e2e083ce93a3121c0a249cf890e1a6a4e6c23906710b6e16d84889397075c0f949c588ca0cf419f855718b127062548341080204cc340848887630cf41a083b0937f116c75f49ab867a0cfc71e49a788b2128c20b4995938e0ba24c4c1710466070a38bc29f1d4d198e0b8826e8c3b125c20b441388260d6a2b7c5451bfd11b628f856f09cd10de24e8eda884f34746c5435d88a639746c44327808e14241ae41d98bda07520e3c1c70052219a0e3c02906221c5c4df846d1396109c1938437061a071c1238995031202140ec826d09be010c0718026886f26245054435938e0b9a193c46d084e284421a831103520c9c4d58437134d0c9e2368427086a064c4df831104c20c9a213c9c10c3a137c4df802908f611e421381d905d1109e23684270cc626fc18889b2938311b421386630e2e0c4404281c68c3b26fc4e5846d062218744e289c0939711ec23c89c982ca058c17449c7810a39a2213c9bf08da0c4438b861d084e10e425581550252069c136824702ca2714014847b08f20c34173808503b2137c4e0415982b2324a30fc6030c3d271623d8439049a034a236c9bf05820aa4188847b08f212ac236830d05ca096c0aa814493870c7c5df86a6937f0c4418589be93831c5c18884ab0872109c30e8155025226d601d8eae886f10dc25584270be61a4c4da49bf862226fc43c8a84937f26fc4e08989931228324e0c9bf0622270450649bf862212ac77d89be93830aa44d149bf862210dc2558439084e198c0aa861d020e04a44df89a303360a524dfc663086e10e40cd81b5052a2a440d389fb143609d413680350c16095c27880cb189e338c06b46638cc626fa4d7c9af189d26fe5428a65063229fa143c287061926f63018244936f096c4d4c30d05c91c5e38b89a8936b19bc36249b3848e0c3238bc3110e2d26c617c88a6935f1b5437e49ad89ae16a24d5c47908da1a744d349a988f611b40a349a7886e12ac21386c10d8617d433749a5813a026401349a392e20a244b88890933f130c1214995886e10e414a8293132a071a43cc21510f2265e181887c912f096417248799146085617f82148ba3157c2c2421f85fa21e210ac2f910f5072613681e3029100a60e485d1005202540b88233057607c44cf821f042a0ca44ea421f816e225a0e4c5d1005202540b88e6704660aec0f8821f133e265c0e48a17016e275a4cbc9a514dd07260148cc70dee1c5437a870502e2174411980951cce07c415d821f133e072418889a70172265a4cfc08b1345265e4f189df133e) (ReplayFast.packedGroup 6 0x1aac69b466d8d3219ac33685211b21044607c829d022133de14c8cf69a23191414f8d108cd3117c3344f198c6613fc3354cc39e320c5478e8bbc990b330c3bb4b9b990a106c5cd83ad08ae37c2281c50306b52e7e1cf837506750b565d08bc5059a0b545cf4ba1859a0b4c5d0499b9336313a7c4c6070c1a09ca7bcc27b1ef13e1e0c28007039539b614c8e6c9f0b03cc04e81489f07053c2d74ea981d605347544f81819a035a7bfcae906ee30da7bec023002a028a009c0210026028a1e7c393079d3dee0f9869d0b8e19fc0ed4f798e0a1c6403f84c704853ba6253838f1dd13dde275851906f6176429a49958116076a3d7c133132a05b2210c4210f5d35fe229829f0cbd0ac60a682b11afd1526327864d09ce18b42a44f75893a12da7b9c3c707960da40544f7188ce19b27b7c053040a06127b6c64b05053dae2548f698d021a6a4e1c5b705fe08a44e142458eb6346c4fc87650e7e1c843af829f0c8a03e417e82830d4e0c7c1038244897712740a884ba9ecf0ddc19d4f6585ae0b8a5edc5b317b53936165830e84e339341384d6d8c2e35b254ac6b1152931f6099809b014231f2525c0ff0ca20ae45254cf5803600840544a2d826628b22b8c4850ae12636221898c98e3110c63840918aee02424f4c29d19e915ae254856a86df03e41b74415853a10523ccc49513d1162e1c78681139216643cc858b0d3a14347954f63811626027b0c0e91d4d3d7e2ce83b89ebb03a47adc46701fe0ae40948651048e09b47acc19505253d5e2ce83b69eab04cc7614f538aaa19c23d7c7af0e6d3d4615b866e9e9f150c33846918cee1a427a6c7611b453d2e1b383c88f173484231878a8f331a142dd87989e8b0074011833f01520f222a4c5490cd53bce2268da28f3312b41c78ef30f311cd62258734950f0b045434db1808e36c22a5c54b1e893d26542826c9e8f0aa40e14f458a7e139a7a1c5a303f11d5620087549c9b3934136497b87ee25ea7a0c425080a009c03489689e7f3cd40a449b582ca26d279ec63b1b1931c6245840a950f01d463841c983922a1a2e2c557070516561c783ca8b1712b41c78ec90b8a16542c58d4c9e4f0e3c7934f3b85ea3aca79cc33103853cde0b881f29e6b129c79a4d8d894e168c6c68ec29e6b121409d83b89e6714d419d8f318e8a1db2396c72d0e053c962518f248203038c0804d7d854e35f2797c4a7014216840fd851107713cb61c78e169dcb168c7724f2b895a3b246a64f2989060eda6a6c4e718ea3532793c4a7069e3a7409e83b29e4b03d47534c99894e102c207834301aa32641d94d838c7603d46ac8697090e360a6a5c43301fa352a791c36708813c2e2848cb6949f04cc4e447978f2e2f0a3cfc4f702d5104e02584128f2f3c2c5da47358f2e293c3cf47078e6a1c1a790c4171ace2e6a70ece1d0e7904d607081349e3f112c39b873d149f346c3b08a4e9e3b0c4c18b8ba89e37039464d4a438312290a78cc31517893c5e0b2816305c1375e6eb8cb69e2b03a47674f138f6a1d9c32e4f119b5a340468a4f0f890a051a786c055004d39462238e50942f113c50b4f0b86322f32527ce6f1b8904d609a8a4e9c17382c1d94a0994120ebc6d34f098926185c6974f0785da2f32513c4a7144d3c160b889ca9e0702840a14f01845e0c7267fc2ab19fd3bfe0e782e89df7091c136817104750e6604183989df3112c6d14d1589263452779c42f09113bc62498d2e94eb0bb433c8a750d1d348e6918da29ddf04cc775c4a70142051a774c59d1dcb02841db4edf88c212e276ec461093a053c25c4ebd868a3af2765c2c11b653afe24e814f144d3af62238491081536164df8a23094603ac6c2475181d21d425d3c1e3174d1ea63d4812886ab14241aa4eb989523a9e09981489d4303ac4b4c0ff12d1320e641865e9d3f091c3314a7b845229ea74ac0d5029139760998e5c9d2311741b083849cff1abc7424e718d0204cc1238994950b05c45424e6982e2219a72ec0f51cb932ae1548caa9cbb12740a4861d88aa052c30e4e5986c2117472c8a6a9c7b142427f838299e70914647c73b063d315e04c878c8e37166c2e3412d991e04b238bc17104d909fe323829b0cbd091614f87670dde1c8c5018c570e2e33cc13f82830c060334122871b02b118f607a863c99d711cc6754e2184ea141c4f64e1b8c2e1a3a4d9c2e913660b9a64cc485029118f631e8c988b3f18dc2cf869c9c330b8c0488131091133ae243814894a71334675455b89a6136c2ad47a38262120407f8a4b14a61e8c06f49d389b60cfc26f834113a537ce2238df29c2702046ff4e0383c216aa6ffc055015137de15d82330671372615d8dbc9b7f375c1aa4dbd82a21acc19c4db382e209d26c4cebd04dd361602381489b07128c20d8c9b190a38626c0ca8b00da070a6bec4a301ea28aa69ec0f50c3b115469e8d670c3935ee07a8142812302440ed4d5782be058c0f84d51885610b41494d498df205aa68ac4471af5344e0b88e6699f715b42d24ceb89ae1692674c6bb19c708dc19c4bdd8afe2f72668c1ef0b55333e26784dd0c7d33260f585aa886b06ec21a81c2997b077c5d34ca18a1a011c65b4c7b98f62a8253fca7f0f4a36fa649c1ed0b5532162838509083531ee26884dd0b4931b61b2838a98b30c0c4424c518a5e018c4c44bab839e)))) (q (q (ReplayFast.packedGroup 6 0x12ac05588011382138c26989eb0c7e20543f184df0046136c00e88070ffa02b42e480a70b6e08a45b78b7d16f62da435f868b0be62de2055c3d501560f4c409855b0b8a1f8c25483df102205443598e5f07b50f7e1ea80ab07a6204c1ef87e287a702ac1ea87e30ab612ec40883d3076220322adc0ab07aa156c2dfc62f1021156e3f183d5015612ec40985c502a2156c6cc83da8ab70f5405588130b8a054440a87e309be136c269880d0b4a15fc2df8bda897717140a8849d01560f543f186bb0e823a045dc880881672cf459f8213168902ae2e287e3015602cc25d855a8a631aec76d40b3815617143f18531016637242adc3e10fd102ce3de87f50f92191405585c50fc6137c01184db003a0c0c05985c90b6e029c7c78b7d0d761fa2298c5c5046e1f1a055c3d50b8a27144f587e309be138c26d84d30fda1f9405587f50c7e185c4e187dd0ab614c42df85b31899270e0a88d99138502ae3f683d50b8a27140a8849d0fc60054011801d13fa1acc3de8e5f0fba156c29880ab00ee019456280a70f9127163f483f70fd9270e3f087ed09be138c26989eb0fea18fc2d287e50c2e2f723fdc62f0fd117162e28fce8f7f08bc18f45c58c5e3f843ed89c51ebe17143df829f0fc619144e187fa938b27147af4fe187aa1fc27efc67b05f216cc7e64fcf9f9e1fb21edc3db10113f3e1f187e29ebf1f741ee87e297730f444064ba19a3627e24f5c45513d52016253833d068202847af45c5867a0cfc22e85c487ab18bc1ea4803978a2e845dc43d58fd21f8c1eb83d50fc6200c62e86b907c62012401c6b910050f5631787e907aa3b743de462f87c21f8a1eac7e30c5e0bb433c8cf71fbe0f5433c82f90fd211347f08da287ab1f8c7e783d51ea61fb27e7c62f1f9e1f8a7efc015004a008c00e87cc9f9f1f847e78c5d88be1ad462e4fcf8fda16cc1178fce8c5f1fd417c867b0fc60cf431787e51fbe1fa46298fe18eb6346c76687c89fbf0f8c3f689e50cd13f7605a8ae89fb712ac24e81330ea93f661a28af09faf0a7c3228e509dbf12ac4e04d0d88963432755c6bb066d38e61828e8c88f311fc23c8440939f11d44e74a938b2e2a4a6fec49b096d37d624e84bc9a3b19ec6e28d1d1d5536ae17a8dba9a23368c20e8daa99e70bd474642bd857a3f0a647c1b91c72070a115c22b1f9927ee33d8d108de303e4032845105321bae64781128cd31bc46fe887710c627ec0a88867029e205c03280f908a20a6408986ef0e7619a4439822f05fa0c7a334c14f102e019414c845101f2044c3758d1b0f8e1f0c3578cf30cd221d2679ca0d0c26343c6c5886493f721dc67989fb10e933ce3788cf31b0f053c40b4cf38de237f443b815110c6361c433822f053a03e432382fd14f2299467946f190ee1bc424d8ede8de321dc6fe88171f960dac67e849b00ca21d443186f11bea3f227d1c29f045e29926acc6291ab137f66fe8d45102d37f643088771f460bfc7eb84530c8a0a7c53c88730d5e08a45328c831bfa21927ebc8771a6e21d27d1c877020e126c43386b31f46132c25e4f538ca20adc7a94a79853e29e26cfc22905fe367a213c42718a53f563298253052112ee23086bb09753d4e22f86b51ea53f4e1768d749fa308a44304fcf8cee0bb417c8fcd9ae61a927e5cdef10d1396e22f87410aa6348424b8e5a9a8711446a14fc990e621d429888689b0f21cc6c388689f8f05840af81ba8f8314343e04671876e02047b9453d8c9e14f43384fc58c9e19343008e350bfd3d9e0178f669f8703a44da4d419a8239b22d4c5670bce16a2044c0891f833dcc0574fbf879217227dec10b0056019a36bc7050ee21b5c03f8537053a019a7ddc7590a69335601b8cd49ef303347bc478f8e0a1e3a4dec0cd1379326e0238359193632da676c5f119d93ee60208e249d0f14dc74380668cff0dac03b40838b5616a4254867f0105187e2048037019a187a7b4c59b1ed127a607c89e89447288c1ab4fb788ba1a5470b4fb5853e2992742c6b11d093ece075845b02513ec633d86a49e3f08a414d8d9f9e3e0c7a691c2ed1a460c726c1c4470c2e19146cf4d598cfa375220dc4a90c7603d420d8d591b061a5c1d68cea9a1b185c6864f878ab23e1a7d7c4a10911358603781288c6b18d46b04fad8ece3942647c6ef191d3eae09e81fa9f531afc4ff4f8788c60e2a146c16502c20a327b3c4ef1ecd131e26381868eef14742b282131f0d02c63828709016213143bb4fa78c8a1a9a6b7cc45180e084c5fc4d2b8926185c6b740e181f603846954fa583260cca76cced910c13e8e359879a9f4318c4713c2c31c4d3e7e176890685d705940b182ea9463053c5184f9d845a21f23a3c747012d169e66785a69f37185c4544d4b81f6352a7ccc13305ba04b27cbc4511cd9315622f84b89877315461d85d9187d1ebe3d78d649caf38a419d4aa3804e331455145938b26395a7cac5bb1c2d0d2e01584ed06ee10241a58f310a6d0016002823e9f2700b403f83af875e313a7c8c4f71da53e3e2268d549e9b073c01347af8d5a1a047b58d0f04c61eba3d6cf4d0f593a0635d8e809a5319dc69449e58b361aa44f24dbb889636ea20fc6ab0936107a6dbcdb709cd34663288d189a3f053478a8f8d14be026468f4f8d81d234ae1628d2a9f17112c6a989f89e3b1aa420f4d3788be) (q (ReplayFast.packedGroup 6 0xbd40528a21003a0dac1b0802307360e3c7938f2d16de16c42f68155047604fc7c3830b061a12d40508ea70cb2338403189c11bfe066c0d382cb026609dc3d883b701aa184c03c87a1048e0d0c2bd89b30a2a19d408d82250516178400280c904461b82145c6a50f6614ec2088449105508963c182239a361a92002c2230a6e1dac3b6828b0e321bdc36d816b012e00145f142238982130c27882250e06088c04b8001030e2f8c5f0824119720732111c6dd0db21c743848222844b0eec3958223848207345f2411b8d4a1edc37187110f0a032444288e3044a088c2f0828b0a6e13040e6870d0e1e1b2c36f811a85171dac3b687050db6046e6d38001012d008e057801d06c228840468089095a0c9408d815514d612d41c18b7b00aa384c0d881a7078617b475b830b1d4e2d1471e846b07fe2cf200ec01d004602bc1c78a21011a0c9409f85f30bda19c209fc23b1dca1afa011c0af071e28840468089064a290c01184b518ba0c2c186823b1eaa028415b83b3082619ba011c32506160c940aa8a43144202345dc82b9149603fc011868113c21b0c09e85f30fc5008e099832502aa02bc1c78a71095a2a64389896c803b0c941868a21011a007405782f5173e04cc2fc828b1cba10b42f985ed0d5e04fc24182dd1d923dcc01180210102035463a8ba310ee21d4788886e827f0234099842d0bda28840578325027e26cc1e382351c7510b604683250d7e0aa43408b96804729c40118f72851729c40a78ddf011a12d404483250d6a290c11d82b718d219bc216828b17b510b6192823b02662e5c510801d015e0b7416c847913c20a4c1b3813d032610b463a45f9811a0c940aa85f90d82119c15c80e901fe288459f45f994e20c945cf81330d0217e45488eb88bf30c942fc4bdb82e206fa4c0c081130128860468325093a12a4361832508ea11cc238808d015e17b47b9808b14412ee6192830c92df0fcc1fb896e974705ec0fc4a9987fe2a625cfc32506152e5e192823b14e226cc0b88cdb197a2d125c7c4451ad52d16192823b03f23d8c5a24b7b9c2e342c1ca8dfe96df119403a8d0a968b0c9411d808903f227040df496d894e382a389c081027a04ec0a0858b091117061f783f712d910b628381f8811b0c94057822705ea0294185830d0e26046c0aa849d096e10a4215842d048e0a4c0be8981011a32241e386750d0a16c429385c1046a218411287110f6e1a924f0ca7105b2278208dc325061a0c2c123811a827f12b421783c10911046e192830b061a1c4c08d813f01fe03a459fca710252008c6ff411b827e03fc538842b023627861498023130104fe09980ff08e604fc174808b138226044f081288e270c943894755863e2efc35241399b2a3e9a044c325027217d40ce8089093a0c2c18684b7085610b412381b3052502260578325027217c42f5875514e202242388483090a0c2c0aa8f61152332f44d94089864a055409c85eb015e3dcc04080891ec20c2a044c0af027217ac7b9808b064a02242398a2193660c2a3aac38f1ee6020425383b682730c941858b3f027204fc19281b30476067405784ad061a2d140b1808b05ba0b5c0e880a90eaa01741498a9114412d165a28b3f015e2dbc5bd4b7d885e0f1a5bdc139027e04f41928b7b08fe26ca5bdc325035208ec0fc84ff095a12241e387db1ee60d9c0108c7496df0c9409c848313652a460d98a90968b2cfc09e8325035208ec28f87a18b8233bc3d04b3f864a06cc18588090619008e00b80210046020464e4b3d891232cc340830a953f1bdc0168168952314043314a2f8aca084c5174a438ca20c32517c2491952072a16dc2dd05b528863298cd693fb0dcc31749eb893a36d24ebc6171d79274e0b88434901b203400ec023003a02a24e2c9d70049270e2f88c92876312941d840f7892603da317c0390c5d044622981109383022c6ff49ab82a233a230fc4f90c3d217635a8e5a902b13d45cf47dd80461f72409c3931f29204627c8cd48fb70d043ed47cd82061f32406c9d3004915c623e85708f1739143c54809860e3bea403c0f9153d20061198a908ffb0a3465647a3827628ba23dc47b0f451fee2b98e188fdb12a4510458b88023d021d8c3b10b151f8e2398f288fc300346c040f7888e03da3eec0211c611f6e7a280248fb303d479e47cd80da290a3e4c49b1cfd187624b861c8f7b042c03346b3894e128c65b462f89fa395a2e2c047064e0eb474d8e248b7f13dc62745b790ba0fbc429455b89ee3b52106c55b17fe08345a9455b840e08145bc44e397e6308c10e8b6689bf137c5cb8201171d137e10381fd1745136e47088ed0c2e23aa269c2ff1a5112ee0b88c8c87bf126c3408e7e815b185c50740ab8c8e03e43a940258ff602ac3ec80251dbe1fd2012c9eb015a12ec3ed80ab0fb21f8c3f28617088e1a24271865909a618fc7ed8675004a0f7c3504025802a0094011801d05360a7c3e687510f7912ee25580ab0fb202b44f5849d02a227043f28e7d0fea111c06a8f110c8a1d3417a8e610fda0a5c75540ad81561f643fd87e3015a12ec1f187ec897726ac3ee8c5d0fc21ad419e8015003a27fc3de807700ca2bc41a28e5d0fc90f7e2db87c887b708a41eac2fb1a690f4e3ad8d1b140102b62df83d302a21f8c26f802309b600743fe80ad0b92029c74143d38b7e) (ReplayFast.packedGroup 6 0x28fc00e8a3b0576296423f846f0156294404a8a5501761a2434e86690bca1b1205dca5910ee1afc34585e51499025651f83ff003a28ec04a8a490576219c05584f102d61bfc3ac86cf0df61b9437a8719090211fc201842f084a184c05d88770c7e0bb4286826904ba291475689f514720ba401c89010192241a05dc61314b21a243498a4d0bb6160c26285610a6a14cc1bc86a08157025452484f1147e007451d82bb10ce05ac37f87590d9e1bec37286f50e3229642ea8517133214cc15482c10156184c134825d13ea28e401a80bb0193033443b82ed1f02036c0ae836f141902ae51f8a3b090211fc1ff846f14aa02ac43b82ed0d16185c526890305d2096c0a48373027d02ae227847f07f20ffc23786890d3a19a406488351226227448a80f918a636843ad8371015503261b583ff0b320d541b98a4481771a24349877f1499025652c801d1476199c04a8a1f036e0aec4ce802d0176294410382490e061bdc0b440bb8bd21afc36286890cd1025600e81a11475007604a8a1f003a032420886fb0e4e02ea0c8c32914b102ee5028a35017606444ed40bb8176068c4ce4191947e28d418c805f0a4606440d18277133a0a84060810b054626e2064c01d146a28fc18c8095143e058414b8167149213c40b586f70e2a076452681f30bb6219c1188a59038608944ed8223019108961048a05065229020ecc22503b22812112c3ff007200c452283271371076600e8a3507fe076419380c883b3025450f81d9133a016400e8a35147e2924278816b0dfa1b7c18c816102ce10041ff8405148a08944dc81f1099601bc01383a100f2025a112c13d13ea0dcc00e8a3509e205ac37e8749012a287c0b08403080226644088a5114aa149c71a41d9803a0a5c0b38063038504fe1938a44803b08940ec8a3f08fa10bc00e8313140a290400283c8803b025450f813f14a2066c4ce852702c20a5c2018401085e10c4212801d0ace139c27f85070a12292452a866f148a0e2432d837712bd007604a8a1f149a0674524842d0bb2025450f819b133a00b40b486ff0d9e13dc00e84c50b0510b62178167147e219c0fc8095143e04fc528819b133a29642f6819d149200b40b486ff0d9e29341ff84250d1629542ec801d1da20e6c6508a4507120ddc4ae41d994b204fc0ec8a50854704f44fa413f8b6228fc04a8a1f044a10b45208313098604fc1518a491246145c23544c388fa2df2235c5b303360076278801c885b025450f819b140a267400280bd13b50a8e09f8a490a2e13c404a8a1f0b6a066c00ec01d13390a2e1bd8534844b0894502413f812a067450f411b8be62962064c0c51371029651a89b90182267204ac28b07fe025427e84f709e229145268a49064e3b1c26189b8812b0a2c04a80a5000a2812052c411014a09ec51c840304ee101412b8a3f05961bec39880c8812b281420880a504f628e42018277080a095c51f82cb0df61cc404a80c98efa28d204ac13f082210b4522803913b60a2c51f809513720c9408d81ed149a03240da8a48827f276c05e899c814b28fc50280951372104437d87270dea1c1409f82a1027a27d4052810b133a088c4ed80531b4e06045248205036a28d209fc411085a291401c86f50e0a0a2c23e842f063228d400289db00a6266c6d38a51149217ac09f4095882210b452280390df61c9c37a87050516059c04a846b147e145452a84c704ee281428183ff05460a8432d81071492132c0da81f0898f11ac14584110dea1c1437d8a3f052e059c28a84050806131c51c8257059629543988431084a0bbc179831106321a243458a3514b229342f981b50cde1afa28ac1670516104437a870508d628fc2638a39012a120423782630291140e1888319146a00144ed80531336046c0c38a5103f214542f38cae898f09ec26389f5012a12041ff846f028e03a428181f1146a0c642654503800a276c02981b51b4e2922263c095090211bc74a446b89860a2a216c6ff0eb20a2c21689b9098e130c20183ff1d8e292428c846b06d614d429b85d90cb2196c52c8a4d14aa1a4c550446b88fa0ffc237846a898f0a2c02084c3933a02d406089db140a001451a446b9c160d5a216c6ff0eb21bf436a83ff008e11ac5248ec70a0626741b5802d00a21ef4216446b87fe0c9c52680470a32176429a853306d6196c7078a54885b0f0c4fa441188220ffc235428b87fe0a2c38186f7085a11ae27e84f7148a29341938cc7137110b614587030dee10466278035006227d44dc83c3827a2812145ca4104fa0ffc14587190dea0f0c6d38187149212fc6278039005a2914763899c87870ffc0008051189e05bc4ce84fd14923b1c522428b947e290413e8431052e10cc0be8295090211fc201840505ce095c51c82cd047e090400484c681930324112c33114b103260be8297090211fc2018405086210cc064800505ce0a545208257062609f451c82cd1279032629784f702d61bd4382857b052e100c218846f084a276c0648053137627d46d38a5104ee09ec51c8ebb04c6171c3378a590bda1afa111c03b080210140408f0c819300d427b847d085e276c4cd80c914a204fe1e481d4823708ec0da8a49019313c44cd8a510bda2962052c2971369023628e89bb0e0e16e2044cf790da5008e28b801d805a0dec7494005811a02240578325044e))) (q (ReplayFast.packedGroup 6 0x2441dc453798b23472296c3031a3914961978bc486630cc4608451599f209fa287c5050a1e19ba283c5730a4a1722281cfc50cd50a5615386ad0c622fc414a44fb8382225c0de44f985fa113418d84e919ed13ce2268d170532131c07c87b50dde35da14ac2a70d5a1944318866b066a067414a44e988d23872265c14d1799131e68b82991b2913160a88e808987181c32b4341885210ac296433f8d020ba2012c33f06820f1c01244bd849a32fa24fc54109cd11be2488b8e88d7166c54d8e84886717f428f8600886322ac1818886885b0ffc7d7441188ce14f431685491ee110263288294880708cc199412782660b9a07dc12701f61f42200c26d0fa2051400c8a2c87f3121c23a8e8885ab1364660418790060b540c382cf17390f0e1278610871312e425e845f0d7d0de611482fb14cd0dc6377880701aa04421b7c22905fe0d366b98dac86970b046b043498952171a163c2c70ade19aa196c5cd0ba10bc627a803306750b362e68772854b0a9405f80c715710a9656580bd16810a8e2f5838a85430bfc43f428b8dba1be40b74279899a26b2133c07d145d0966311861084a32ce42ec8b34848711641ad423184a21842112c4a70de5088e22c844083b3127c37941a190b6215c221844910bd064628c8c84830f0b545db415d9c122fe208dc2fd1b2a380206ec2c30a9d033613a86931c4102ee1658c868113081c0444095840e0252052c6f502d1025613d80898a3a060a01bc20109d100ae7988534803b00741e18094803b025451f802b146a0074509848108fe0ffc4fa8089006e0c641768a3b04b2099c1748a550d1629340f78327120610245224037806e00747348a12811300dc51f802b146a0074509808913ea02ec00e8a1304b228e423f826714aa11bc34e8877012a00740528a12817727d404a801d14260ffc1938a45017609641338a390c3e295205dc01d142600dc51f802b146a10c42198a3b063202ec1308a3901ba065450f829304f603344a040dd93ea02ec01b8a3f005628d451d8319086610944ce81290216211c066c69314b102ee51f802b146a28ec18c809507fe0c9c522803713ea10cc2128a55019a102427c884502ba04a201bc9f5003a284c04a83ff0866109418882bb147602ec1308a55006e033406e8a45081213e408d81ef02ba04a4418415d812a00ac51a801d1426057c11181af032a276c5248a1f0cb607643c78620823727d400e8a130176098452a8311057628ec01b80cd01ba2914204847f07fe11bc34e88e681bb0074509826114aa025451f802b146a100c1ff840502ee0c9c1cd8a4d09e617742c387790ef61c9439882f10596095c13b82a0819b28ec0158a35003a284c0af80950216267411180cc806f295415d8a3b0622025451f801d14260ffc3458a4d03de00dc08384cb140900de04a801d142628fc3458a4d07fe0c9c5228409006e296434480dd0dd21b343a58729069a0a941cd865b19a217bc52440bb947e27d418882bb147628e405d80d784f20b34364815c814b0ffc30f8a45014205da04ac0a5012a0074509848108de05c415d8195035e05245248a1f14760074509843108661094135825f14aa19bc51c82930cb609ec47f40a58056029205dca050322290204ac02b146a28fc00e8a1301560994044ca3b063239a2015c095133a007450980bb04d627d40158193034a06a450f8a3b1492014428c8089148a0ddc3de86d30e0a061c13d826114710226028801d142609ac4fa802b07fe1b9c1b582610f7a022451c40bb812a007450983ff085e109452a80bb032606940d48a1f14762924276865b01ae0e2c37340d7949214644ce8051003a284c52283770a6e1dac382818704f6097c51c40bb803a284c05d81a5147502ee04a899d13ea00ac00e8a1307fe042c0c981a9143e2924028851909da196c1a58a450dce0dac7434095803a069c509401d803a28ec05d81b101ae27d404a8167078607c206bc0bb003a28ec0d8801d147602ec08d89db006a035c5248a3502d21bd438281a103b314647b7411b8176025400e8a3b02ce10bc212811b140a04840ec81f100763ab46ef41d9803a28ec0d880ba8237007451d80bb006a06c405d801d147605a408d81a1833e287a09fc0411e15046e06b8a490a3202ec02086ff0eb21bd4382809502ce0ffc51a8f6f13b6046c1ad836b0bbe036a08dc4d50a12088c0fa40db89e2146429a40d7817600740db8a3a819b02fc4ed40bb817626740638a348193081c12440bb933a00b404a801d147606cc0cc81691492287c37f87591eee030c52681ed1371025605d84fb012a007451d80d7133a00b40d98a49019a313c37f875901b60254064823a81b7172c14540d7812a00740d88a3a819b14640cc8a1e8193025400e80c9147502ee05d80950236295400e8a3b01760ffc52c86650d26169a064c32b140902ee5268a55012a007451d848108fe2964196886704d2097451f89f505d200d41a486f50df61c643728731017619a41768864817711fc2408a3b14aa09741748a3904d227d451f8a59065a219c33283ff01760bb47cf890502ba240c6838f808177089c51d8a59065a219c52a826904ba28e44fa80cd147e19941ff80d7020e20cc06d82f3059a0c7c39d873d0ece1d846298917190609fc3218242815712042378148812b28d400e8a3b0586) (q (ReplayFast.packedGroup 6 0x66460a8bcd04060c5c154820884073054165820305af165c16b8171180e305424e874113fe2fac0f8809d1be230dc0ad86f50e1233345b88ddf0643031c57442d783ce0a260628b2c84070c44060cf3705ae0c3415480c0833308d411c8867046a2f340cc87a71865066611a849d0e8227fc002828916e1013e096804f191604b40cc849d0e810666027819911660fd445d419987be3052060c1711f561c5a027c12d093a1d0405b812d0a4a0c845e6804f0476080c11d827703321a8467281c90ce60302157c2470ac1013e292823b13fe127402740c1833a066c0604061834e06a4060404f92d600140278b7104ee06640998f85101201dc09e82ae809f09dc027810303120da45fc8061036a069c61e8a0917d50c86104820a814f02bc0538b7084170c346198891060a21f2104c311061a087c619420384ee04cc16582471a6230a417281e103ba077c6218beb165a33ac27b8031189e1bd437e87190e9209041788603186e19cc62342019fa230520ccc1b1034a06cc0cc8ae917d630f45fc84f10a323e4a0ffccdb16e104b605b812d0401057601d8148825b04b460a815d110e08a445c415d825a391c4438c1503fe30cc1048203041605720ffc887182a07fc603889b10e20bd416b8bcd029a0c841918829053a23ac2cc81710e2e155429e80f308c62a2a096c22704722f341988005075e2dc417a873b02662a3454788d1110e22e418e87391a120dbc47684a90d023dac7b4812d0bce301c10c8c4486df12541b7839706f223aa1d7c30d06610c260028bcc840302dc1008309066330cc33588b886132f34100830911d222e42d58c431ed61dcc47642018662080460a433184660c265468a8f0ad60eba157cfdd16590a2605c80bd165a371c57440c19efe30f205bc0b70e521274060422b90460fa441040c186120c2c61989b10e820fa415040a7916e029c43e40b7818202dc35c88d1086230cc18782b307d2231205bc525018210c4619830f11a223ac45587630f6634246198a8d151e0a24192887102e208ac05b814102761dea115c57b0b3608ac4764289855e2732060c0c1097e0cc439d8611051234dc36d42899a6e0a22308c0c1097e0cc439d83090c221e3c41588ad13f623ba308c6110d161dfa308c49b0c220a7c6ba83f50e822292308c81d05f227e45df8f008ba323542e888e4868b0d14454430991460c2c43e830318650a261848891051230ca2d5c22f182a00140f684cb96e202e459643318a4a2f342188331040323a4116888683ff07f40ff820102b9023e2b68091011e076a25fc9ff09961ca21d7c5ab0e62310a10bc4f1075d03060608217182a1dfc3c7822f042e30543bf8f9d0f1d08ae24a8690842f08ac62185ab14a607b46648e03180e2cb403e8beb00620c2c3be87a1186609dc62282170aca072c38686f90d96313c25f84f1030630f40ce8bf8845708ac3c7877e84570c2c619822b0c2222f2115c57f116a08ac440478f91761e0e17c88ac8eff0c2c619477d8616268c61940c1818214960a88bcc81831ca42928bcd0182305447480c5165a2a345478141027632cc27f85df1879149629287288ef707cc4e58091197514965e68c4301823054292877391d215fc46845258bba2642060c2270a4902de59681f7182a02dc0608b7113822ba2398c73110ed1cee0aa8bcc8e6324542bf890c8e530c2c39445758aea1a1a395c03b15151496218833086470c8c3954337947a0cda191c52506462a72395cbbd185e0ca46154729886230ca311c22d0c4514962928c328e1f31d43874727846e1adc19a4725846e278a0aecc4502ba2dc2330c6470536198238fc2470c411c76323829b19051c5630980d51be51c4e114888c8e1f3994173453185fa227218dc31b190235fa08fc11d023d009601289f281bb18cc06e432d89d60cb20a9c1530a610e96016816e85e30e9417843c38d060f0a383cc5d10b91ba601788148ae3005c3ee447788ee15c2041c0990105195615d88008b770bfc78f44398872352a23dc1330f45047e08f847a859b145c16643df845e0f7a2d9c6550876194c6e744fb94f22482256c88b014e237224fc5bb03a216ca175c4ad0caa3c8a110c2eb09f6153424f417d82fa08821a7c34f07691b8e081818905251b8617f88888db70c244b88c32898f0bf426346d38d523e82366cc751b6d184617f86108d9319447a846a185523a7a30fc61f04dd0afe0e881cf09ce009c32a82be8d170be44574671845224da335c2ff110d087e17f821e8ccf0bfc7664665846a1662321c5530f6118b610e8b4e8c4716d461242598d0219341278258868b22941a288a689f30a6427c462182e2198c30fcca704d9184617c89208c0f040c3c68cc51dfd17e60c581ba845716d417f86770455176e2da82ff045517562d08efc8ba30d144644549899a153421a431798660c5c617434b81da0d2a276c4990de50bee11a82fa87bf08a444443798c26152217dc5970a9a1802141c68907be19a20bfc22908a60a7c17d80f90c8e1bc418f837919061cdc39d87210ece1bbc1418a611cda05fc27689bd1f761c7a2e4c2fd0de116e633d8fcc8b670e4c2bc45a78ca60a422ccc55513a5161e5ef81ed161d1586241848505c9153e23884830d310cae1958c2e86630cc460a832518650cc619483308a930ae43288f708773) (ReplayFast.packedGroup 6 0xa4a026c04d08320d6a027c7090eed00de1b9820a805f04845e5402b8abe13dc64a855a80270dac1ac4007828204ec24440038026001c01581a715d2000c0cc81a715d20e6c1d681a9186e30f40c981a500c213bc0178f6717f230bc3a187490e96014428c86d680572fac003801300060e6c0158ae9006e301c0278b2d0062028c36e86f9189e13c40da8c3c809f2fac1d68c3709fa00e40da8c3d1c5201e201bc0070026336c4e384ca80572fac0158013000e000c031807b17f200dc6038199005a179c1cd83ad03da30dc27e837506761d0c38280bd16e22f3411d804f065500de003801319b6271c01b407b8056001c2b38cd9002500de5968fdd16e1001e00380130182000c009802b188600dc61e807f0331001e5f58003002600ac6218037187a01fc596803107363e4437a86fd0e0a1b7c04b800700f62dc40618ae9179a066c0028bf9036230cc6d3827d185d01fe0418beb0182020c5f5819317f201fc0d28c2e80ff014428c8f7706f61dac3b887050daa01fc7de827b1702097c6144083873600cc603856309d617642c28d490ef100de009803703522faa01bc003002600ac01b8bf901062cb428f85eb18860e6c7c886fd0dbe028c6038a6903b20ed40618ec715d1020e62181a917d600cc60384f7016e2dc405886f50ab6020a05bc033180e06a45f581b3185e02dc7098ae8816f3b5437a8705009f01445e680051866083c13e8180806715cc043402b8026000c622804f0066069c57480b7187a066428b8ae907360eb461b8f7f0ba613bc0158f66816f004c0d4803280f313c41cd83ad186e00e4157403397d6013c001839b016e30f42788079180e00cc596808d814639ec7694033873600ca03ccbeb016e02340278beb187a000c1cd89c7022a2cb403c80310516025a05bcbeb009e004c00180b7180e31140da819d15d22fe46b7826704922cb438183ad0dee055c61b40b7802606d45748013009e336c05e8b70811b013c622801300060e6c0f681e1165a301c0ff856501461b7436c86f90e12072c6b7819d18e630f2027cc430026013c61e808d016e03060d38ae8816f0234622800307360cb43bc876f016e3ddc5fc40b78326004a046cc4500060e6c19687790df21dd4384870500262fac1d28ae9011a0bc460340a38062325a046c00307360cb43bc86f917d60e94574876f0eea1c142e68163011a2fe406d8f910b7e26ec0ab836b165a00d45b88c37010a2e0402a833d01be3782046cbeb074a2ba40cd8012810f077c725404f802606a40098c43009e020e0da8ae8809f2fac27b8c45009e00dc5fc404f80263b5437a8705049226ec10d8b71061230ca01bc19d002500ce1d689fd186d004e60a8289182a0c5c1004003809e00cc05b8a8f151a000c0f680130076028c01b8c3d010e02040988cbd180e020c2f38c93041209e42548dc318f1020e5b88c450ba60ef42b28219011a080a01bc5f109fe020a001c013000607bc60a803b006d000e0098c150076000c01bc0a301020b5a001c01317d6305401d81e70132301c0608c3d0bbe000c2b3803706d604b461b833d064e1424359818517f2058402c852702b63c6c27386270b4906160fe800082b72a34547805902b60b5a000c4f10a32036c3b5876d0e0a1bdc0c28001189d056e0b0852718de2a4c78d860913dd00de7dc8c3706e604b2001cc3d09e2305462285ff04120dac3fb876b0eda1c2437b80370006313a060c1e7180e3b0461b80c1188a178c104836b1d8230dc096c3ed0c5d03060ad86f50e0a1c243bb8190802708040f680130352142c0c98c3d0b5231142e98c4517f201145d380a3180e35bc040856516e20ef4046401397d6030461e84f115d208040f68a8d151e3df4009812d070e011c28485c50d66374c1b185691b2216b2096c37b095e082409685c10bce30dc62285170a6a1db43a283ed1ecd030610081ed151a2a3c4e18ced095232c409d8bcc816f013c0608321034e2fac621832309ee02dc3b686f702d50c8e3e2823504110c860608033182a0c5e70982d7817e2dc2105c39f0c5d08261f6896e8323068c5fc40c1806603041008c43035230f40f48045197a028c60380810ac62dc40c9819117f108061908c1481832ba402780330182031c60a40c198862fac0608c37008e13dc574855b0dfe1b3c1f683f7197a08242c240c197d613dc574802d1c521ba2019cb2d04020c5c5f58033186e08047608c3d165a0304027820b09e22cb401881ff05ae3ac436e42d787da025a060c033186e03041b58b2d1886080476083a305ae0c5e0d3820a85af30f462185d9165a2fac16b8bf9033607ec300890e85af036c7478f90806700cc1448c14806700cc0d3820080672cb41058b2d01820b5c62181ff17d613f41b583a100650bc63bb820383362fe2019c03304050b5e5f584fd00660dac71482f0855f0dcc19d420b818a3052104c563180d080e3a3833a818308040608b2c823b048408e81428183030402783f3117d07fe03e807b03fe301a100cae90333030c596412d8a1237c2060c3a30742310c7dc8c36816f0dac0da819b187a2fe42ec80da814f09f46d3404f825a02dc0278199014e030464588668183029c0cc8200814f066424e813304062f340a880c1014e3c5c10587db096e0bec2148dcd055e3caa060cc1505960b5c0a880c08407))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3407a88988213042415d80e1022b26ac08a85ea821f0f5c46f410981c2042415d89ab0d72049408788d511920f9c477410f824a038408782bb093a054414e8e7d028a04bc514429d853a0aec4d580d51cc603d42d288e2868f23541f788ee824b0454070410f81c2043c15d89ab093a1ae40a8812510560d1c42a8ded07ce20821a3c0e1057626ac092882b068e03543a680f5104d0d1e070832f82a2050c24e8145025e39f415d87d103d216e2092c0e901c2043c767847b1a4904560a88dee821f0384084c1511dde0aec11985b881c3038445080e11136038408482bb021e11341fb889d0d6e1c9c17a8d550c8234841f98892821f166415d8725029a206a070c10f11da03840848115020e0aec39386b7046e19942aa81710b8226243f081250b9a005c6d487810e2d0456084841901c2041c08782bb101a192c33b88870fce23a418288e1045a16d405084931bb61ecc3db8d090f0a08cc0b88d1303e215ec2d085910d1a178469f81150c2614bc0798cdf0ca90386087810905760384392814d10510386087832f021203842db432f81423c54414430591d20b361f788d0821f043c08482bd046e1fd43f982bb07c2237c774834b11ae0f9446542bd87ee23c2087c1090c960cbc22680f9059a3e3c17a83051b461d743af853b0dde39d422681070832123c087828f05762034442888102e23acc31083e5049a0af443f410f9eaa03540878d4300c60e5c43f432f88320aec1978725059a05342218826865f03842c242cd857633cc39342bd84660aec231855903760cbc21a87e1071a14a4039810508f21592070c2bb029a169c78a8f8d057a0384392809901fa2034013428f8576100a092c019002201dc6474109821223ac092810911e620b4226856b113d0426147889b051e042415d82cd11da16fc6d687b501ea201a166c28f024a20a2147c44b02120aec188828f059a228432286771f1e368c3ad875d0ebe346c68487671bb639d407a848f0f961f3c22584a305963d5444a8a2b0c2631ac346865d05de157c2c085170e5e1da438b823d07f90b36092881a851f0424166828f07e6232c20a833987da235a166c44b024a0d1a147c44b0671042608488eb0212226c084812510520a742df839e8213042409281a1113e15ac4794109824a0684188846f06da228444c87cf0f9619146aa8677091e368c14783fb1a1a281c30b8d6d0eb61d7408480d71a361d4c68482cd07fa372c34682ef0a3613d42af8e1e86db0aec19c836d11cd0ce66d1875f0ece1bbc19c446f824a06841a3c347105d0cde15d833686db314c119836c8673280c6288756824b05342d38f15057a028419c84a313b2049219cc23301d2053415d833908de1af2301c3ed128d17ae46583f511e1173603f81f0884701b4636425598ea331401382e504aa1c3a208c275019e09ba1b6c6470ebe393c20842cd889a368c3ad8d1b1b9619143af87670eba342429d848f0cee0fec6b68617131a281c72882d10d1a1974084839d08460db4166437186e21ed22e2c2bb11f9170632784631e9d16fe1828886866f0cdc19945b9861e0cca2d6c6450c2e3c4c6d645ab891a122c46745a98246234a2d3c09d01ce3b3a07bc8ab103a22bc07b88a88b4b0fd4461459987ee2272056c4470159103e224840e873f23ac4768d8311c10a3e77c875f1f5a226207bc645089a19dc2478d6d0c2e0a3c07b82ef141e157c1cf84f51caa1cca147c6450cee185c1478e508b0b0fdc415456b9c72222a2b2cf171545158e25786bd115e219479d8dba8ab722bc1bc889e8a4f0fcc1f08527118d15261f088dc8a4f3cb446d450384ea1e540f943bd848e0c1c1538ce51f4a187a1a5c6b71c8a154c2814347903638e440c4175868e1864638417395260ef40b940f188b603c41a58eae81db03b40ba45258c6609d2288c16502be09ba279c6b119c5137e26f8b9089d7059426a815f09ca18fc137432f865e3ce20b9c17309cd132e0b88272897f0b0c0b886310cc636243068cde893f092c2d34475899e05ec2cb89ca88df05c42a489ec82eb05d413a446d86d601fa208c75f0ece0a74501852f1221100617e84f285af0a7416b43bd8d0a127a11cc23910cd0afe0b182be876b39f420043af8e0e1e2a07dccff01f50e86354841081af0c4c06b43998b46344a1cbc55913110de66a98d8a86df3e2c43a433d87c22582198c5270bfd0cb635b8e2686570be44cb4323891e0c8a193c6251ba90c8e3d68e96864331fc1aa8600862f184c237430985f216e2178c05b18c90b6e6c5889c85af191c6ce42af8572365a149ca15104d0a2e5658bad06ee2eba144c64b1bba280213cc9f904cf358c6bf425f817e0314552424981862c02111ca15115108762498e1a8417082c1e6421b8432087456a420b879610a423884b8841302f40618b088407030c05e8afe84030264637813d1d3107fe7068d2100fd079e1eb83ed12c907660f381d883fb26d46994017802e38ca0ecc0851ad1037e0aa81428137026c06f8e048353083c0028c30834b30c40028bca80af015c3ce419988e6379a0c8c4751c21056e1ff8222825b19f43fc846c809b144402641158ae23d540ed40db85b61fea060c1410732001a05bcef50ae602447df40978376149c21a4083827a187203fc72b038501ee15b8de280f33b9c0ac40618f1a) (q (ReplayFast.packedGroup 6 0x54402640d79b223a8a026c04d11d6013406b82370255035e026801509521fc43f783f711de1ac42cd85931d0a10cc6c8404d802a12a4026823301ae38dc0b880db11a20fbc23588e881af08cc00a84a9009a38dc0b8846b01c20052026c0f7009a005444d84a901ae166208acd471b11013602680f782a200a2026c0150952035c0ba80150952035c02682bb01ee221c47485bf06e2282a07bc0150952035c070c31107ee16a406dc0a1073101360268015095220a42c280d78d620aec54a8f69061d01360a68029802a013400a80d7057613cc06d802911d1036e00a82bb0052005406b84a914b61fa43f380db07ea2314119810114be009c0c4806d14ad036e147830f1dde0b3206bc2bb002a13cc09584af057613cc18883f70b5202842d181911dd501363568df6805308cc6de401580520aec08a8014805308cc00a81510d720aec4d58a5f00520ccc17a8347093a36b43d9853b1bda013446988c713ae34f4471404d87de0fd445f4029802a054452f80a11b323bac781848501ea25b200ac0290fea1fcc06b88f31a3e013435b8014809b00a415e88ec8053013401480d711d61adc3f487e71a3e0052026c2bb0052013439286b7029a0052026c04d01ae023e1f688d4809b00a407080a1046e16740fd81f71dd2129c06b8549056603dc02683b880530744182823303a223a40cc841911c2124c08f8449110e08b407b88ab1c821ecc29d81d300520284253808f065229cc31181d505aa0e3c0b881f10aea036a0e9c0a1094e3bac0a1848501aa10341a183b2811f23a444385b5045a10c401480a1094e298c60b82d502e2344c0f88575011d074608f844d091e03840cc8651057620340e884b10eb61d7468d853b1a120fdc44488d30cee0f8446d841901ee238c45683030d4a16c411981710c3e0f94463836119be15646f2826303fa262428181d31bfe0f3a0e8c11f089a123c0cc84b10eb6346c07b83f7111219dc45683030d4a16c4293411f8332047c3f387e91a3e20a208fc199023e038440681d11496347a0e8c82b07d6208a08fc0e1023e16120ccc0d702eb23ac095c3f711dd005607082b3046e194415d8555065a05c47e38655037607fc3128e67002a062c54941258946027409e8f208247027462b411f8ca20534693812b023e3baa084c3ed107d03de07082bb060e0a34070810105760c1c09987271a32394c698880d02063e147a640d781ae23b406b833901ae028407b82bd0b3a3ba41a788df07b2232a07bc0d70c8a19644738c530eb6066468d8a8881af038409280d7021203dc0a6882902ea35f43098123046e22ac46884950c8a114c15d888708621e1c1eb8a7f0f6a23642bd87670cba14bc0b88d131396204c03f41758cb2234424a82bb09b6048c11b88e10cb210c41978f11199e03546d9412391a2125418885a90afe10c453f40f781c2035c08087e90fce0aec18381331ca633946988f851755035e0928109029a038415d83110896123c6d1875d0ebe34243b380d70cf203dc0ba80f51afa26d4309868d0af615fc09182370c8a197429780e102020aec3ed81711a261f844d2417581ee035c33c844b1b461d742478dbb0a5a077444240f781ae0494247852d1101035e084814d024a07442258da30ebe1d9c3ae8d090eb6346c247865901c20aec18888a70ac619dc3228dcb0b9608dc06b8d7d0c261a3c346865d05de15ec2c0852f0a2e1cbc3b781711a2611b429a40d78896368c3ad8d1b1b9636ec32286770fae1f4c3af87670eba342429d8761091e196445480f70c2e05d46868d6d0d1a197406b82ef0afa145c3028e1e83bb34241ce82d10439074609280e105760c1c099828d0202394c67281c91a623e1406a80f5039e34343f28a96824b0a7409280f51d3a23140e88ee907ba23620e8c3f511d1049614e80a10212053432c81a111c219dc09287b3033210c46d6419981c2040425382bb060e04cc69882471f0a07440e782e50ac21a0c0cc8237100a3cbc3fe419981c20c1c099824705ca1a0c69881cf03a2129c7c2810101420aec35e880d0b8a1ff40f081dd033209bc1a88e0e824b185c24984a70a763424092429d8142123c14e833706961674689434b9bb20d2c296887f07ea222219bc29d01423c9214ec36d0212123c050829d0cf20cdc29b436d8142196407083071d66344c2ce86bc869722941fa88ac866f112c6d1875d1a1214ec24784a70c2e04960928d14853b112c0848da30eba14ec247814d0cb20aec40e88a90c2e103c0b88d1301aa3882092c40b0d1a03541a1857b1e7d04260848125067223b2092c109024a038415d8311066e0a741a582371a9e10c43228dad0f661ed429d876706da20a422988c511a20f444eb8a5f08ea23644708359094603d45158417028a050c3098429090a19741e4852f1c2626221b6c0e1053a0aec188812502120d2c11b8d4f086236b43d9853b066e0ac446288d113ae23821a5c12313050cde084812501c21964188833705ea0c1c2d482370fb60a743f388d1092a0f5c014847511b20d8440985b3065e128c07a89f1020629f2197c65909b629fc2bd8f04853b19646d58336821319647758485094e02847ab8108824b172c32c81098d7a37da070c2bb01c226ac084889d093a1ae40a881251bda0fd44a141258212228407082bb1356042444e832f01aa) (ReplayFast.packedGroup 6 0xfbc1fb897e84e3166c022423b9ce6011211ccd57008907ce0f98044846f1a04527423394b6011210ec44d07aa13a426341ff899a170a0fec7db02c6242a0fcc7db0d2e3c6424d845f0cd907de14f8a7a83bb028402241d5802a1b020e9c59d0089074668089d683830bfc6d641999dd201120c9c37315d905d633b84c6802b0054022415383f201120a8c44b0a2a3be2088c177194209d2022c04510de10640a8887508960444433815310ee368c3ad8d1b02ea3aa41588e2b10c905d60a8804510de106443a844b02a621dc6d1875f1b760bd4088886701ea128c40b817508ae3a744f48863054e072476c41759c9205420a9c04510de05446e08e488223011443780f5094605442578311022221dc69c863b01be05545cd8e0682230544022886f083221d43d38dba81db128c50d408588020914737404582ea054c022811110ce0544221848b102e314c064875b0eba1d7c4318d1b0a761d9c04288770cee3f5c43a8247055a187c07682f50d4a06642d8819301aa39f423884a71c2e1f120c9c11110ce05440ba881718a61d6c68d808510ee19dc02281530192218c3af87671fae21d415684430eba14ec24582470c3e03b417a8c670dde07046a18868810b0544088886702ea205c064886302a601146b2816d01aa1e24309808482eb054c0228151144e21ac1f28a2510d1054e43281530222219c0a8848b06dd054e432815302ea21ca0a9c5cb0222219c17c81510886122c258875b1a3619ec35186490c821a946c587650e7e1d746848659008a101c16186d30aaa21dc1768ef1063a0ebc5e4861b0a661dac3b687050dee02240b58b93170e06543738acd178e0ddc43440ed9986064c67240859ce20d22022c1d302a612a407681d102a2110c24584b10ebe1d9c3ae853b0222219c309898d01aa1f0c0ea836f10ea2194322865f02663ae414b81c7048e34b419f861f010a3e64022858a83ab18c40a9c15303a703b40e881510886122c258875d1a120444433875110ca07541b7415382a20444433887703a203b407f8443091612c43ae8d090a76101c3098ef1131a035443282470556187c0a9887504e236ec17a8fd482a70aac12380ff03a503b60a88443091612c43ad8d1b0222219c0ee80ed10ee380443140ed90c607dc4328681149e07440748eb9138a12a40a9811110ce0544221848b09621d7c3b38869150e0b0421c80ed0c2618c413f887483ef0544221848b09621d6c68d8e2a83bb0bf443140c98886122c25887650e7e1d7c377875b1a361c8417e864b01921a9a0e8c151022237a20e0c1511c5e1e220ccc86d0cce2182088c40706223ad40a8811107ee21ca088c11102a621a4159887502a2110c24581c10eba14ec1de88650a5a2182088c1c10ebe1bbc3ad8d1b10c606640888e3f10ed044609987af1aca21d406a8d5d0222205a0e0cc5302a106664328199084e05420ccc17502a2227447b8c530cf6054c47c84070eb6346c47a878706063b3432286a511f623fc2d886b708c6154c3218f2d0bee04fc685417587ee05420a9c3f302a321c433481c110ce05440ee819902a60354788874d1cd60bd414b8333047221ca0a9c8710382219c0a8849d1cfa07740cc81d11f960dac35c866910ca05d40a989f71f92218c18085ac82eb21c40e0886702a2127473e866903ba06640e88fcb06d61ae40ba8fc91db216b20bac8710382219c0a88fcb102e01940a181dd02ea06641b584c50d7629746e38fd910d5077643881c110ce1ae443a41d190e2070443381511f961ae4222844f08a221bc7c18836838321c4334867703a212740ee814f1b0e21d40e081f710ca04cc0fe86b518ba1d046e3886902923d4c06a88631f2e1b4468b41fd90e207740a78d8703a221d40e081f710ca19a433b8873045e131c43181fd10e207746c381d110ea106443784490cd2124c33b822f098e218c15681f710ca091c08081c108be1f1c3e18ce10ab2108c039802710c2134c3d9853b0c3e0fbc135857110d507f63288133093a0adc12386e31b5201dc0a4804504d907de43881dd03a221d46c386690cee07da0e0cd870cd219dc0e0886503ef0bb417c8cf710c63d4c439822f1e020c247ef87390b6221b4684879910d63cb41fa8868838312746da8d870cd219dc439822f098e218c439813308be1f1c3e18311093a12ac20c823b07ea21a4156865119c2156406e81c11f0e32943128f470a5610bc366817683bb21c40e8849d18aa21d20e8c1d1053e21c433481990f4e360a0e8c87103a23afc40b41d190e2219433482f905da074203cc0790a69075615c846701fe03a420c8dfb10de075430986311de221da0eac275035e1b220e9c6511eb237ea064c44d1d1a03e414c84f91eda362c18f811305e61cb406441d18cd234ac0ccc86f02eb3e0c0cc88670cd205d440b4199833205447e5419987ea205c33488730332115424b86bb096d06664338175853e29ec43040f78bbe03da0a6c0a11e8504ae250859e823f058c7324115822a307c2e78c20822b17642e98c2281ef175c2ee8c4a81df0e441db40e188b603bc3d440db8cee31aa026c4711e1d00a61fc8ec2802b005402686ad00520aec06d84a901c20c94318829513ce07ac08a40e1809a005435682bb066a038431889e513ce3564288880d0b1e0b1a070c30f01b70054721804d8052))) (q (ReplayFast.packedGroup 6 0x32820fbc19911aa0f5c46e41d793d623220e8c613082d071641281f7110506660e981dd046a05f60b881fa8273148c19840b780aa07f202ec1d11b5900de01b808b0622058c0cc80b7090612142bb8477012237fc7b1823500ba271c09c824f077226a209cc5fb0a820cca02ec49d016e024401b808b1d4e08d47b18dff0906066423b8577090a0c440b1805d0bfa07941dc89b70371017602680a900ba37fc1e0819908ee11f418884ab096a339c09c830d05d60cdc3298329048207ea09cc483090a15843068220816f00dc0458fc1046a02dc01b849d02c615cc77a8133060e0e3405640b7806e022c24e819902c6384c5428f631ee615cc77a8133060e0bec2f481bc815b05ec0fd4037806e0da42148163093a12dc05685ed03be02da056c0370852127425b836902c602b44e385e5016f0f2c242839508f60522056c0370852127425b836706d20c440b180ad0bd20f2c1ca8091016e1534012825502020c32056c429093a12e41b38369085e10f42fd83bf0ae612742558163016e0aec24480ad02e2075a056c163016e0aec24e84ab06120b7c0bd820103f500de63283c9079a11c42de8037096e17b42f285e9015902de04e817903f502b62388485072a024425c84830622058c20680ad02e207ec09e836d061a10d42b084bd049e09741818513023d02b6508863d0c56047a01bc3c908e236d41e685b118ca02dc22e845508c200dc0568818806f0f3409c85e90bca17b425a845508ba0f24238809118ca3a9454282ff14ba05f401b8311175a2f1c5a18319040a2f041438b94806f08a45c18bb1006e2eba0becbd317a22e2401b8bce82730f242388db5079a16c463280b702fa04e417f8b73045202e460c81df165d05f6230881908aa1174056c0ad12620fa449540ad853e2234056888482730f341e483951eca0c4418682f5016e11842d881c5027220bc11486770d4a1d543db82970e2205f46a8413998ca0f241e684711b6a16c411a82f508aa117419084a1093608a409c44a1853e126e2e88229183902de3578dfd039a10a42de8283016d072e05e81ca82bb36a40ae807688f703cc071802688eb038c07981fc86670ca414e854d0bf509062858332839b0f341e584290d29002e3848719047e090400584c9039911be040805f004d097e063825e88db091c155826c85e30154178446b856e17e2164cdff015e0e5470b8016852b0b2414a4249817e02e455641cb818e092203ec03100fa028c36e86d90df21c2462784c103950d0e1f683ef11d104561fb83f3118d036e22580da81ef03dc08a43338a0a17ea193c4ef06e6145c79942dd8686341463842bf82660c1a148c651055a0a4412382dd064e0ccc15f44598a1e18cc1374291848e0a44177cd31039e0bba0a6c7b50e460532158c4a90c62171a0e4c1dd06e213b2050c0a111d2351441540a18142238c251882b056203ac31a82ab11e207246dd88ee83930bd43c78f25048e31f40e440a1805221640508dd111d1028601480f50f260fcc4264093883610643624029802a22ec05089ff11d200a41f688d2805303a40144045812601120a7c14f00890d2e1a58044868f0d1c022402980520112095c12b0089048e0918044823f047c0224125824a011212ac2550089114673c804482e705cc02244458996011221cc4bf00890806100804488671c6c02244318e3e0112213cecb00890afe15f8044866b0cd402244178d420112199c333008910562c3804485f70bec022440d9f0a0112205ceeb0089100e6d9804487fb12ec0224329865201121fcc9cb00890fae777804487cf3dec02243d99eaa01121eac7d900890f3e6c68044877b1f2402243b994ae01121dbca5f00890bce1798044875f3b0c02243a19cee01121cfcc9100890a9e1538044873b164402243998b1e01120f7c1ef008907ae0f5804482f305e402241e383c601120f4c1e9008907b60f68044813b027402241e583ca01120f0c1e10089077e0ef804481330264022417182e201121cbc58d008908d611a804483f707ec02241f583ea01121c8c5a100890e362cb804482f705ec02241f183e201120e7c1cf00890dde310804486e3168c02240d781ae01121b7c16502be03a4162826c812705c40e781f11a620014049436d808a091c1a3414d85fa3a2a03cc51900f1027e0a680448137027c04d414f8952296a050c14f062202844ee8d450d8902860a787eb062227541b68d5d008a028423d436d93aa03a43618fa9093a34947c68df9090e00ec18e414f808a053c18886c306961b121a7c32d0cdd0d2e07486311d950d26616865b1871013e382804e868f05c4154826c8217042c033c9af00cd048e3ed812281af1f6c06b411f8fb6047a12ac7db04a905ce3ed817281e31f6c07842018fb60802096c7db0259026e3ed809a80c31f6c03043378fb616ca110c7db04410afe3ed82be866b1f6c2ea43338fb6181a197c7db07410cb63ed8d3e86531f6c54943258fb6162218ec7db08710c3e3ed854a86131f6c6a643078fb63caa181c7db12110c063ed87ec85e71f6c53e42ef8fb61e32172c7db0add0b463ed8d90859b1f6c69940e58fb60392163c7db0ff90af63ed8c9c85771f6c63742b38fb631da153c7db18b50a763ed84e6804f1f6c013429588ce19ba147c2a11165056e22c89a71e420df40ad428d87c6) (q (ReplayFast.packedGroup 6 0x3f02019c2e5065a0a52017c38f1e95008e0a18f35075d002609a80688003000460980c5165602fc5b680c70045000600a800915ce06d40008c38801300cc0618b2a8003014c5b68055005e2fdc28c8001187e00cc5958bcb000a30c40d38be902a600c40b78ef50dea1bfc16587050e321d640d88c2d04fa029c0448009186a08fc0208c27049a07f2029c033165600bc5fb8053016a2b9c0d38b2b17d2054c01881b5036230e461681690dea1c140538da7186209dc13d8791184d00ce5e5809515ce02c40178bf7185a01440008c3f006630140f48be9017a2db40028c31041e09f40c08a9f0e0502c60d9809515ce07a45f48bcb000230fc0198c05005e2fdc61c83a50dea1c14058815903522db2065cedd105502565e58001187e00cc602802f17ee07a45f481b5036230e428c84f1012a30c4002870116d902566168be9041e09f44d08182811313c41b989fd07de14d2017c19b15ce030c05e8b2b13022db2011ce1315cd00060b8802315ce02240d8802315ce02240cf81c500462b9c0448c1303f6175c0db8be9187200ec103802f1bbe0dac00040898112008c57389c1038902265f4808916fe00d44da81c500462b9c2d88153007602040658095187230ec278851702de1bec37f82750dca1d6429a836b06e6377c61a81070a1a0d6c20380d8812b0c7437a8168811330b40118ae7034a30e404a86f5011206d40f9408980462b9c01e81c500aa068c0fe8bf70196033c613827b036a304c044870302d60eec4cf4095834a30e40118ae70e0a068c5fb803d185a071410b8263184e02540da8c12863b1c243828c0503e606743bb8bf6842f01542888411042d06965f4852f09e2145c2e9816b0dfe1d64299853506920694620416b82d62fa210bc1fd0102054a0d2c36b06e6104c61a416982d22fa2011cbe9005a031c6098023033a085c5fb8c2d02d22fa40e286f50e0a33740d240238b6230e461d84f10045085e06381b3182507165b681c5017e304a0e2c21716da0c7457381df180a1c2c38686cb0336071218ec06316da02f4573421796da2cac18e81fb036a2cac18e81fb03362fa461c8b2b00622fdc10b89ba863b02d457341c593762fda0cfc19f17ed04a60e281011c11015e07e80570251095e13982750c1e095a164c45b02960c72137c2350385020601d80810591092e15682cd049609ba199c6eb08420c7a198c23301ca0c420c9c19315d60dec624419386ea064a106c20d09c50cbe31386370539079e0f38962864f16ac68e432587fa070a0fac08b010207d2190c5690d0d095e1548256850f2ff45f687011815019e016806681cf057c0b181f28137026c14380e702850c6e6ac82a68623050c0a2814b05750c3e24e8ea686130ab4204430789521a72060c14119620ea40604303968e02e458742eb8ae6159c0f942df836a1b2216cc0f5075d0b2602a802680d301a401342c78132009a15ccb5d0ba62d62149cd59058d088e01c8222850f129c04d82bb028d05ce15c817284f30bf418f87370e7a346c3b08e6f1a2d09263098432848311346a08ef282e7119c25486a9065e14f426784dd02e508ae73882b08447174c19340939ba2024a092c1dd02490816288834e83f31aac0fc42018a8a11aa0fbc0bd0491075e00a830c838b0584237415d82ca182c14e410f855210c202dc09d0401002e0878283001612743a089ff00b6208408788a50da6232414f826714c9016e00589ff033212743a0822b021e0ef4005849d0e820664087841b0da609c43408487090636fc03289ff093a1a5c30981c515e2057402d805507920f741f488cc838b17441a2864504f105ce19282d10d35043e4f5800b13fe043c417849d0e82232c0b988a105fa1c4c3784173801627fc087882f11e60a7c322819911ae05cc53288b1038a239c2488240838b002c3cd41738e26043e24e8db5001612743a08199021e075c1f488d4821f002c24e874113fe066408788211032208c0e087b30a76275c3cd8826821f191414f8fd314f621ec440887f1cba285c442400b821e002c01b86b5040a05cc46e83d103ed05ce00580370d5e0714111410f801600dc357810f0409002e1888223026626cc11184830d0608d40058ec9050e33d4194817303e50a1e111800b09063b2411a8683079617940f9815f02e5002e35782230016071675f8287038a237a143c3d70409099e114887e80171ad4111820504ce08d4143800b04520f5c499400b815e12b4341868505960c442e58b6116ae0fa41eb82d9061a203c4ba8b5f04ee0c3c0058b650ed614e2143c223046a1a0c3428483026612747648293079617940f9815f050d0a4e7648cf5050f0c1c194817b03e5099e17a8d31043d088e35a86af040a3b7410a822311e60fa40fb42238c8a088c417881d092a0bb450c82931a05088e14f82231fa61c4c5324223853e22c41338d830445099e32282671b5909061b68715082d081676e8199040a233c35786b511aa235c411829f1b060bfc44042058d6a066446a86af0332235c1028ec50332208c14f8a7b1101081635786b5033228c44408e5d1422184c46a82ff0c8a235c41188a7053e0bb418d41f783ae12746da8ec508ba19dc0cc882d03ee00dc445822905fe131c44f85571b2608d43d882051f9a16c41648c60840b0bb445781710552091c20b81f11dae) (ReplayFast.packedGroup 6 0x3360038483090a06640078a6b0066005c3cd835500a6272424e84b700ee0ca40f085bd02720d0203bc015136500fe00a82e905ce094c1864007802e127425b84291b9a10946fa8199001e29ac3cd835500663b241e383c90bce33d401f80070a160afc029c015061621e40c94007895607c409e8007019e0ca201fcef5071a0afa00bc00f0be6179400b817103e20e3401f804d80a60f2a01fc1f1093a08e4255847d090612141ca804d0122052425a81c3002a103423d80e304b60da40128ce7066e26a200dc02700be009200bc00f0be6006c00b403d82460cdc220401b83de26040de4017801e29ac2f285f3079a0f2c105836906ce120c2428d71087610f421481ef071a0e5c35a8329024a04f40b680cd046209a40ae80d2801f003c01d80170bca006c76e80768037003c00b85e51c26318200bc00f071a006a007c199072e0e34007879b1cb205c401f8017046a08e42ff81f10b7a0b8c194830f093a00f425b8a8b085609a41e1403f88c210dc25b8121023211c413a826d1d920572007c38d033217cc2f28239001e00fc76e849d00ee318472c8e1700aa0e5407282bc80ef01dc6ef83690799003e2f981f10bca0e5c0b9800f007a0c3c0ed4173938231841e683691dba01da00dc19903b20e5c0f68edd0bfe16f401d879b033239646ef807700360a740b9824f016905ce00a830b10f2306405f8b7282d7118c121416989460cc20accce1006505561c38032821b17ec34985fe81f72f641b98bd680eb01d401940f3871e037e70b8032819705c40e1407f802a08ac7ae8d3702d500ce079803301be231403f81831dba04340c189f90f761cfc17c803301960a7c3df40cb81be231476e88208067060c01980fb01be231400580cb03a63ed207dc0df118a01fc0c1800b129d00ce019815501be231467e8183001625e2079c03302aa037c4628cfd1191037e1fb80df095e079a06fc8c70da600ca03fc03302aa01fc1f588bf07de231a03fc18305060642021c651048e0ab422c8133028a038c021823300c30ab41238651026605b41488061031e0aca019c01502d203cc0b480fb00fe060c46280df02e625e4019884f1de61d6c68d815882e7055403f8a1d02e6231407d818303f21d6c68d81a5140203ec0c18169113a134c48c41a5802a03ec462817302aa01fc50e81f90eba14ec3ad8d1b02d2123c33b8247055a0a3c35181a5083a0ddc4bb41f998a63bcc42541a5802a01fc0aa828f143a03ec0c18d1109a61d7441c89270a7607e20b4c07f02d2060a0b9c07f0066060a07dc07f030603ec0b4c00b01be069446440fb81f625ec46240fb802a03ce0aa80fa80ff005403f815501e603ee24e838881e7232c0c180df01e603ec03f88c505da253c20c894d18a61d6c68d817281f7060c4be82ed12a103ce00a807f0d8605545e6407f81e608d403f40f3802a05540c1800b01be1b044be8f0712a101fe0aa807f028603cc4ea8555058605a203fc1550aaa0b0c0b8807f08ce03a407d41fd85da000a0aac18304ce05520e9c229125107161778d1882ab21fc0aa81d3030607140fe80cb0066069441541fd838a055409981d303fa127476e83e3118210641f78849081a0e3c0ee8e0a83fb07140aa8183006620820e2c15503a6060c20c81c5118a002c20f88c703fa232c33b84c7112507f6465818309a61ecc29d88c303f31124249810e838b060c0aa821d089a074c20c88c31126122c62981c50eb905ce269891a82ab055476e88c5114a07e44618c5302e61d6c4638d1b1c8221fa0fcc41903a505ce0c182f91dba23140e9836f0886122c6918379119605cc4494155802a060c45281f902aa231a0fcc67b1042074c0c184c711261064461887f1c82176c3dc82ed0ec2232c6298d3711890556005815483a7060c0e981f903cf060c06f88c88197002c06541d383a6060c41088c91dba037a0e9c1d3030623247d188a483a7060c0e981e703f3002c46341e783a63b74410887f030629e446441d3802a060c0198154833f07740e9817c8307005445941158c620b0c0fc4033918a00cc08a8c530eb6346c0cf889301be3d74464415989a624aa08ac1331186128c0758d8503ba0522019c23701be03a446482c50c620ac412c82750732142c01940df81be0fdc46240df81be056446540df81be23140148183114a0be468e848b1a72230a06fc0df114a060c08a88c4821b20f453c891a81bf27e43dc8761118a3be47c58c53091a037c428884b07aa212206fc01513f23ed446287b5053e3e2c24686ef1b3e031c08680d501be0774492415982b223120d2c191118a10640d28f5d1042232c4618ef30eba14ec247844d021d071629d810e83531554161817104dd069646281910832230c629875b1a36224c0cfca01119506460c184a91e3a23220c1c659002a2324462813302b2232c25486810306055443f85bb07c2224c46082b5076203a47b089b3048e3d220c1c159119612a409982a10306357441041838c8a1cd41248d7e829b280414c80f90299060600a815482db0274163416b82aa05b20b4c171151505666dd8015051d036e30b8dbb0896123c06d83131501036601d803f03f5033e307860904e502d609982b2816300540f383ed0679029e30982dc812b00bc65785948117077420583710321022629d8c9880d311cc52340538116)))) (q (q (ReplayFast.packedGroup 6 0xbf4500814d1b061ecc11e88ef02e214ec161861e8087040403f8edd1056010c032803308ba018c00b8407093a00a4154804502e20db420b86731d2202bc3e6804d09d605b423d8c7b039e054a026c247055219442ac8459055231a40998171081a06fc0c58090808b00a4478807f1dba20ac021806500661274014804501ca1d02022c053002e124c0d2807f1dba20ac02180650066338430988ad07be29d2021c05300fe3b7441580a105322274080829f052e127401487eb11a623bc0b8845f0ca203741ef888905fe0f5c46d804d03720184099824700861034371804480c301fc22f8017005223c42498053115a03341768a7515ca184c16f404d8ca2040404e809902da018402640a180a60f7c050410f940203e471640a180a601fc76e882b002e112401488f10cee1b8419940178142043c00b4045808a009a087c02900fe1064072879a8143238c20c802911e201fc76e882b11de0a7c53d888880ff23a403f8093014211346d1875b1a36014c47781c111110286049807f11d2043c02988ef014214c46dd410f80a6024c03f88e901b623ba049c02911e101fe01480d311d2014c049807f1159024e01488f10832238c629875b1a36280444e875d0a76110c247810e80ff00a40fe88f0805304ac02980291056024c47181450192227403f80291056024c4718053028a314c3ad8d1b115a1e0c0888fb0828b1fac08a88e8825723bc095814505ea34b40d241458c8a014c014882b053e114c0a288ad02fe0744641417f87be014a0a2c053053e0f7c532412b80a600a441588ef053e227417e812b115a1d8c532835d0f6a089c29781710dde1c8c3ab8daf05ad04ae02980291056227447782cb02fe2222088c75b1a3622b416d875b1a3622b40888d3713f223ba088c5b10eca1cfc3c1811111d21fac083829f11de18c4670812b00660c6c1f28d8f11a60604205412b89b2135c172818b06821b22091c229110d046608c82bc824315640194009846a05c400481cf03e104461ef831e8207040c55780b91585040e05e80c3160502de16880b681a3040c09182bc816f0a9c34e406d80da03a403684a9016e04740908145090e34e46d840b780da0104511806b095226d415e8d39022101b60f2804100da0d646b38db902561a0407a8de10032095a036c4a906fa0dfc10e81e51d8201046e08cb71bae133426884d50c721a742e3847f016e085c21c818f0cae01b40d8844103f602640b6847b01a209ca10bc0411d82079410e837f06fa370465b8dd7055202de31c82750d3a13442e38d890d92104424184d5016e1abc0c08233084611ea05bc0cf097204f40a980b70792085a10ec13f1b823ee210bc20f11b60f5c469420f87de0f8c466420b846a0aa43cb4207846a05c41fc402383ba008a0fcc465006507d65da85df17b1079e161826c80df0934136400980de00220f2cc9f1b8205da0edc1d50f2d076623989d083af12a46878433019d074e6e08032839b07741b881fa837307ec67d81f080af03a41ec83af0ae21f44240817900ae009a0c8ca6b006502d603680328123040412382910169020e1238133092618cc080861303ba0f6420680d504d60a4420782e902a61d3c33a857b1c4501360668caa8087117c24e80431d4900f61b08032806f1174019400f8e8200ca003c04d02e2001c01b8033093a00f40f981531c26003a01ec037006612743a08def08ba0d840268171000e12ac0b189c11b86003c6318c5f08fa02440fd80d90b7a17a409e8383084605b4041850d007a075c12a4083849a09ca01bc1cd006e0664041408785960fe2026c04d039a00dc0cc803301070fa40c1404d809a020c0b8800703320d8422e8e91146e0a8c02381fa809b001c02682350bf9013624e81cd009a120c0488393090a05c40e98147028a082c0438f630372096c1dc819083a7001c0e6804d01220e4c1ca847d13d6058c0b884ab096a08d40fd85fb027a074c21e836902da093402d41d3879a339c29081d309a2140432b8273050a09d20e9cf890539020e0e6816302e2001c0cc84ab07fe16bc24b84550f3636d404183611d22342c1a985e90bea14fc63081fb03ea04f4673803d0986326a041c79b039a05c4003808303f617b40268f250121020e2d78199010507360b88007046a07ca00ac0151179024e00a8092838f005419541a5802a1e3a0c9c0150711064600a89a8831f00540e34183802a22d20b9c01512c5057600a89228273005445b4127802a1b1a092c0151279039600a86be81a7005436140cf802a1b12066c0150615015600a88b880a7005445d403f802a228a00bc01512cd003e3a085ed18c5001e00a800f000e17bc2f181cd061a0c2c1238017078e11c42418485096e0ba4215824705520db43718474802f001c2f784291ee9003e24e80070bde178c7db81cd09fe12dc21484611b9a005c02a81b71b5215040d7800e802f001c2f185ef096e10a41e38395090a120c6e681cd0be202a402f8017132a328c1278220802f005400385e30bde12dc21483c70906049c2308fb70066005c032800b103d005e00a887915dd003e13a815d04d9001e00384850906005c0cc800f14d61e6c1aa803300a6272401f81270ac207842ff85bd049e0ca201fc0150332003c5358033002e1e6c1aa8053000e1214241830d019a00fc0f281e11e8d) (q (ReplayFast.packedGroup 6 0x12401c803b00bd00e601c804903ba005c1a183f702e6014c11781b703562ebc5c185d30bb218bc5d98bb1175a14240368d3a80bf00e4024803100be057c0b1823b0115017e01c809d057605fc024808b0061014e0ee80490076026405482a48077014c05a82a500be00ec087801707ee0c1201dc03302aa06f403081768073012401c8031021e0484067403982e23f1c024809d03ba070c05a816d057600ec5c38b8b17062e142ef8319002e02c4208803d1b9a01c404481f3047600e2038c1dd00e205a4650403b838601240ee80310076005c1a183f70c5e05cc1178bad00da034a01dc09d1f8e070c05a82bb02da06ec01d89c7008604046cd403b882207740f9823b072e00e607680e31c4204fc022800f059900c66fa8031176a031c05f80c5159e2d1c587803b03ba00e45ec81f50106005c4e381ef05f617fc5d28b8d019206140948b9880732ed40638acf035e06dc7608b8d0f2e2f5c0ab84fd00721bf43a480a30676043c1a140a387d20fcc0b9406788ea07c2018c2391bea0fd41fb83ef01b200c45ef85d917b2028c0f48b8d09ee06d405181e9171a05cc567819d173204840d98051130a2f0c14f806681472c3c06181b5159d00c61f7857b03d6078420a8b8d174a030c01880a3159e1b740da86f902de2f6206cc1dd094e2c3c1818233018637fc56740c9802603ea045c2c303a902264e3804301120114095803d0a0d02264e380d902c602d415d808302fe0752041c1f50c02005a03cc10f002d012624e8150808703dc2fd8016807f061c170800a801f020c115400b80f2005c08b8043001e01e400b800b07ea0562005c00f0832184c005803f10f60774021800f1a6e01e400b8049116222a42698449092602243d9400b8016229a021c043111d01e611a800b033e08d4021800f127e1ffc0d2400b80f20324005808a819301e40078043024a3d4c045c3ef002d010e01f808b0016010a045c00f007e010c04587d5022a22c2045c03f002e01241178174801f00fc007808b031622ac005801701920f8c4aa81c907de254a0c5c08b11560124005801714f221ea0bcc12b00da00ca064c00b002e012427d895a81170124007810702f2256c06484af0302022a0bcc049053e367c43d400f801e00fc0bc88ab002e1a240ea818b0092123c226855b020e0604105418b809222ac779875b1a36070443d4179807e003c06ac00b002d003e06a86890b9603941fa8049020e060424e800e81ab00fc457804914f20fbc48e81dd01aa050a0a8c03709710356024829f01aa1bb407a88a882330e3c0b04049903a012476e88aa81d7066400b4049903a01241f980748137046404d40a781d60872024c81d009212bc01f8043111e05440c580a7073605e2053c0e9114e0dc41e780a70045062e0a88d39115105e61f688a682a3054407e88a882a303a44b482ab03f205441f8801682a3101c0b882350649012640e8467095e01240748968829705dc2928cb68293005c0858200822f0fdc45541098352005a07ec45b1d41021623382ae809300fc44780438092010c042834b11610216021808508b635e44584085808603a445588af1152112c629875f0ece09fc02bc613084d01260218277010a077402b80fd0582012207ec8ab0d1222bc7cd80fc80af03a41d7812f03ba129c0c7841906de119c16280570fa210fc326864f02f205ec6fd8335057a008c0a6806a81930fb44a94085914e01e61f688aa8087207404288ab03fa010c03181a91156021414c80f9089a0fcc02181fd0b96090406a8ef30eb61c843af87670eca1cfc1ed891f0c8e054433086130c2a111411e80790501021604288431156113420084690962032412289590832256a042c8ab010a0fdc00b40858da622ac042884105fa112c14d8231044e05c40e68108810b1b4c45583f303a60324455844d010a255a07ec8af02a222c202dc45b01d6357c13080fd0316045c02d40fd8946116c0a589bf00d60774009404991563f0c075845b094609dc0a4812f0fa2012415e80fd1f6608fe1f9806a840300f409541a582e2080408082c30aaa06ec0c4816d03e207ec2b681a5065108e611a8016846312a43228c83063e184c39b8d1b1b8a19d4183869904e2033a115c04d025508861fa8016843b128c0a44217807a0f320fec017045e0a64226827883cb011401e803283a30f4c77941c584521c720dfc033146604420b0c03d0791030609d80c08037058400d41b99e2e07120d2c4e50495062e251831082ff053c18041378d0a04da0a6c36b06b505161b5835680670e2c019412b870600ca088c3850065043e2ab80328217154c019407380e600ca06ec5470065028629f803281270d4401940918aa200ca041c543006501fe1c0803280e30dfc019406b80d600ca032c0710065018622b803280a70d94019404d86c600ca022c463006500d601a810a80873bcc22680f905321a7a014c299021d005e03f80290066010c00b8407093a07741ee88db071e1bcc7058a71012900a60148045113900a6014807f0086369407288f100a63b74415801708920fec14c810f0512018c1af8f86808b00a403f80431b4a0394670804303ba00a403f8da501ca23c4029801709261fac76e882b089212743098083193222b43a787ab1de1010e0298093002e124c03f8edd1056010c44e82990892) (ReplayFast.packedGroup 6 0x7c0aa804b003a3b840218155012600d401e803303f20604050401f83ba010c07a801f00bd008600e809e803f012c0a68509044a050200ecee1093207741c784ed07660e440b8802f0082013c25c801f00420094002801c804312640ee838f0766010417881191dba19fa00ec1dd09320e3c1d9802f008213b41c8804f05e205c400f8025036202ec25b80a90ae204c41ce83911dc6010c01a81150136071c0a28205074e098c00e401f893207741c783b309da0e440178041009e12e425b82f102e20e7401a8095078a3b7405380a9003e0084038807f03e201dc04d800508f20544082402f82ba00bc0ee8499071e0ecc27683910216029c025807c805f126401a8167022e07740b8802f004a00140e3810282cf0774276839d19690576021819082070774021810307ea0f1401b803280cb01940c08030813f00d4041404381d6008c28f809f196900d602180ea805707e407780350055010e0ae804306e212943798ee1004505761b881dd02f902862e580a08047172c011407f8b9601fa037c2cb0429002e037800a802f069400b406d80da005a029c5cb00a500260058009002d006e00d8016826f04dc00541598596081c00b415783ae002a086c10d002d05460dc800a812b172c04a414585960c820a0c5cb03fd04ee236800a826b0db400541338742005a094c271002d049e11b800a823f047c0054125867e002a08ecea50015045e2e58192822b172c16a41118652005a087c6d3002d042e1ec800a81f739f4005407780ee002a07bcea7001503ce75c800a81df04d400540e5943a002a06ccd2d0015034e1658cd2819f1a1400540cd8d02002a065c397002d03262fa8016817f155400b40b98a82005a059c2cb0d0d02c61c68016815f0ba400540a78266002a052c2470015026e2e580e480d7172c067401d950600741698a7680cb129c08e806b00ca3f0c04d40a3806e0442050c16b0141003e022800e8143049c01840238442008a04fc4a703ba0e7407740979e4a002a011c0f3015e008a045c0a1002d005610f8014811306046bd40838b96034a040c2cb0199016e0af806b0576016c053407f865a039203ec2d9029901c60e7800a80db042c0f24061962a030c569405f87ea0552029c01706860fdc40540519652030c571404f806e11540a6404d8582013201ac0650069013603a80ca8087077c0f4809e800f001c00b403580d6009a016cf5b0015008e00b83f507c60fbc10b802d009a07b40ef81e9009e008c02181b5033a06cc02980b300be2de45aa8b4d16d6014427b8035027a2cea02fc5cf16b6084c5a9405380a62b22011c01707c60fbc1fa8217005a013402781e903be07b405e802300be01842e785d304323022030caf70bb22bca02fc19d04362b6c568870115ad013600b83e307ea085c026802d07de017c05e802315c2173c56f89c7009e086456c405f802e0f8c1fa8217009a00b41f78b690b6a013a026c22f045a0572021c02d002e010c2eb85cf0ba62d940f68b74808700b400b8b770bbe17645b481ed16f1008e016801707ea085c1f780bf009a008c02f8a6f1766010c5368c2500c2005c1f783f707c614241d6897f00da12cc09d8cb280bf005c0f4819b03da077c02f85d9050d017e5f78bff0e023032011c1b5002e0fd41f183ef017e01c403f8bb3004601fc60d81e300bd008e60181f3032e2fd4108802280e301fc0f68061983607bc02fc62f17cd013605f802d002e0fd410b83ef07c6173c2e9804d138e07b403081a300bd01864e38c010432013a02fc62d009f07744964023925a04f4011404d842e01d40268043034604840db820d1266303c0ae829f107501360cd81b503be2fec0308c08805b005c1fa83ef005a013402780bf0172017c2e785d300e22cc40da8b2480e301c4591807f035e2c843178b1080e3066c0f081b5162e2c6c030c51d1ded017e05c80bf002e2c9c0cd81a7036a2c645898b330bb21c0459b81e11639013e00b802d009a0fbc0278b09018a2da40d381b5169a2ddc2ec84f116f202340f082b8809f005c016804d0bae173c2e9804f16ea06d45b3404f802e174c2eb83f5005a01341f7804f16ca01fc0d78b630c5e2d22027c0170336069c0f081b505722d2c582806116a100b600b80c3017a072c10485cf0ba62c1c58281e103d606741018afb15fa00b402780a4809b005c02f85cf0ba601c405c81f715662ac40f081eb033a01345538701155101c600b85d30b9e097c1f78ac1154a2b1c56281e103d606740268abb157a0186109807c80bf2ad405c8ac880a7173c563404d955602e455f403b846a005c1fa80dd024202441f783f703da04ec0a083af11a202741d7801707ea26d42558037096e005c1fa80e5041e0b4434e803d037e10b41c9832e807305940af81e68057013401940258596114200dc5ed0061006601c83e907e60f740ee897f01460fd400b809d013200c400c892f045200940b88b83003617a404b81890375009601c81dd01460fcc1f4809d125e08a414b8025170605ec0d681ab00260a2a012c03903ba028c1f983e9013a0fd400b83dd12fe24bc11480990062059c00d85e90076014c4c3401b8036137c0128bb3138e02045d8802b1595014e5d48baf05da0dcc0058bad143a051201dc6d3095209c44c2844f0c8a0f9c497861304520bfc641403983ba))) (q (ReplayFast.packedGroup 6 0x26000800307de0fdc0b9822f051a0fd4022812100f607944a2807502ea214a002c00300020fbc0c1800100063b741f788230002000c1178007093a0fd401b84b701360024255800b07c60fbc46b88cd02ea00f444a865102420adc0f2812b12e601cc339800501a2056a005c00100060fd426a815f02c613840298ccb093a00dc0a984b7027a00e404d4007800600041fa83ef001600f43ef800d001e384c0018001001e0fd4003803702f200340d780b5036a01cc25480670579003e001800107ea001c01b817901ba002c0b08393001e085a006c00100060fd4003803702f20374005800d02c2085c1c98cb4801b000400183f5000e028c0b8803702f2002404880dd001612a400680df001e13741cc82eb0ae602dc0d981530ce600ea007ccb500010036000800307ea001c01b800b072a02a40068dd1037d002e001820f0001001e000800307de0fdc0b98053051a12a41fa8007001e261400581f910a629e4497400b800612a401e81790ff2002c31480dd01ad002e2a7800b0d31003e001803d0c6201142a7869902f2002e09680de800f000400183f5051a00f400340098002000c1fa803100920a3401e8083000f01ac022812102f1001600187c0800300d40028107000e06040038009021e12a400080a701f6055c093811d02fe18e431482631bd609ac09281df023e063405c81ba800300240948689001e002c000823902e22e1c27b879f0dfe1b3c2c1855d010d003e0048129002600440a18e0703be0974007401180260024254812904b609a46c78011028d004e004814f095204a4009826904ca0f9a009c0090252039c00384a902860064179400b8016004c0408314802700240948e070c72356c097848503b2050c1db814f0952006c0f481df010215e414983b48017000c00580090252004c4ef8d8f0ce609ac099801b019202040e38b8917a62f3c5ea8bd1161a0e8c111401381c6002409480070472039c00c816c8023077c007c081007d002e00484a902521a6c4e78697179a01a40ec82631bd62eec3cb82d303be2e92004c00901ea002c072800f02ca058c1a38e4d007d003e076812f000e001408380890132027411c8019004d002e0038005020e0602004c00907da000c00588d68013002c00480071326003c009894a801f002c0028007001e00444c784491272000c17e8007130e001407c829907ae08a44c585c9005e1baa008c003001e001407c8299089a16ac258875f0dde0044089400f800600140058009020e001c4c981a10b5612c43b2873f07b624ea005c009000a001c005800f002a19c40ba401580160744002400f801600140e8800b000a003c2248005005200460318108801f00140038935045205d2005c003002a063c0028107002e02fc161823902e204247e381bb00b2007c312802100221014071800b0cfe052c0f382ed00de393406980b3003a003c0ac80c11789008600180bf058608e40b881091f8e06ec02c8005020e001c0b681fb027e003c0118181076d003e05f82c304723f1c0b881090376016400f862503f6003c088401f800a041c1cf84110cfe05b4022801f03f6032c1024017802a002400180070c06252200ac005020e001c1548013047206040ed4013817e0ab411c8fc7002d002632c8005020e001c0c081d5006100160198005002a004c01080ef06de03a40044021806a001c091803505f20bb404082391821004e0018015000e234424a8035000e1f9c475802111c2357c30980131a5e2e843d240138006116c31e8d5f0c56128c4df8097008e004c012829d01160264015402581de0ffc0c780cf026e0b240784021800e23ac0108035000e19aa010c05d004900560018035000e2344476810f1a7223ac47084470042055c00a8613110e19ac0e2889a804334e400388e1006a27e43d9853b01d20b0420183170049002670a810902da0022002c0050065005607480a701e6033409d80a503c602ba002c003000a1064010802d002a0fb44678eed112900560108014805b000c002810f0671008600282c506de119c07480ff010a00b411f808102020c2424f818f02da02ac6788111032a08e40fd4005800603a40108005137e128c22d863d002a03fc15580fd01c2004c02d81c70275005610f8034800b008417a8035000a005406c821e802b00840028041006a0bf4021801501b62262021c0e9026900160018041089600d42d584b10eba3424010800705ee001401a8f0911090086020844b006a03a4010804305da015c19140438006008402080431a720ce2021c003064d00860018041089603a400380a7008600842d584b10eb61d7c68d87670c8a3e9c6e285b10cea012c07981570c2601dc32e81df0a5e0432025c00311ae0f9401240219a720fb401040439b760106001808e806b001c02a800307da060a019c00710520fb40018822800f000c00380d50305001e1eb800701aa04e2017c06300d9009611c80790099008e0e181bb00b219fa010c00311ad007e05880ac803b01140a440058006221c4468881021e12340e38d1d1115000e0758023006a007404183f5000600740ee806480070774021839b02e200840308003156e2bd406284f10bb2014457c81e1011a2b72001c0430042017c00f800303ba031c06180bd006201441288b0b03c20eac0028b1f165e0b3c07b401f8086) (q (ReplayFast.packedGroup 1 0xc0b982ff125d001e000800307ee0fbc0028173000e261c11780830012261400589451b5a0d343dd82ed0e7e04d418f80e9053e214a005c29b0235) (ReplayFast.packedGroup 0 0x20fdc1f78005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23212 : (runProg 6 (evenMask 217) (s23212,get4 s23212 0) p23212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4544,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1152,Z6220,Z1152,Z1152⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7573,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u104 104)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5227 u15 15) u79 79) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1384,Z6560,Z1384,Z1384⟩,(R u109 Z2324 109),(R u109 Z3141 109)⟩,⟨⟨(R u107 Z554 107),(R Z5455 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1585 63),Z6889,(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨(R Z957 u20 20),Z5819,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1879,(R (R Z7264 u64 64) u94 94),Z1879,Z1879⟩,Z2751,Z3825⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4928 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1170,Z6352,Z1170,Z1170⟩,⟨(R u43 Z2224 43),Z7679,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u78 Z293 78),(R (R Z5256 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1434 u20 20) u26 26),Z6692,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,(R u109 Z2361 109),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨Z608,(R Z5540 u87 87),Z608,Z608⟩,⟨Z1657,Z6975,Z1657,Z1657⟩,(R u113 Z2603 113),Z3572⟩,⟨⟨(R u84 Z1024 84),Z5984,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1956 40),(R Z7324 u16 16),(R u40 Z1956 40),(R u40 Z1956 40)⟩,Z2779,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5009,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1276 u26 26),Z6418,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2241 107),(R Z7792 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2999⟩,⟨⟨(R u8 Z365 8),(R (R Z5278 u15 15) u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6736,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,(R u49 Z2491 49),(R Z3313 u127 127)⟩,⟨⟨(R u78 Z712 78),Z5670,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7056 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u84 Z2661 84),Z3620⟩,⟨⟨(R u84 Z1040 84),Z6064,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z2035,(R Z7355 u16 16),Z2035,Z2035⟩,(R (R Z2835 u87 87) u127 127),(R (R (R Z4193 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5208 u15 15) u22 22) u79 79) u87 87),Z139,Z139⟩,⟨(R u90 Z1342 90),(R Z6460 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u107 Z2275 107),(R Z3077 u64 64)⟩,⟨⟨(R u90 Z488 90),(R (R Z5298 u15 15) u79 79),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1513 u94 94),Z6826,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2517 113),Z3392⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5761,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z7110,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2686 49),Z3762⟩,⟨⟨Z1125,Z6128,Z1125,Z1125⟩,⟨(R u40 (R u8 Z2058 8) 40),Z7398,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,(R Z2862 u64 64),(R (R Z4224 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4612,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1156,(R Z6256 u16 16),Z1156,Z1156⟩,⟨Z2175,Z7623,Z2175,Z2175⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5231 u15 15) u79 79) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1397,(R Z6588 u94 94),Z1397,Z1397⟩,(R u109 Z2328 109),Z3158⟩,⟨⟨Z568,(R Z5473 u22 22),Z568,Z568⟩,⟨(R (R Z1621 u79 79) u127 127),Z6898,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,(R u113 Z2554 113),Z3517⟩,⟨⟨(R u84 Z970 84),Z5843,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1887,(R Z7299 u16 16),Z1887,Z1887⟩,Z2762,Z3833⟩⟩,⟨⟨⟨Z35,(R (R Z4932 u15 15) u79 79),Z35,Z35⟩,⟨(R u8 Z1209 8),Z6372,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2228 107),(R (R Z7704 u64 64) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5262 u15 15) u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6717,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,(R u109 (R u78 Z2365 78) 109),Z3301⟩,⟨⟨Z615,(R Z5555 u87 87),Z615,Z615⟩,⟨Z1661,(R Z6981 u64 64),Z1661,Z1661⟩,(R u113 Z2616 113),Z3586⟩,⟨⟨(R u84 Z1028 84),Z6016,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1979,(R (R Z7334 u16 16) u94 94),Z1979,Z1979⟩,Z2783,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5021,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1283 90),Z6430,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2246 43),Z7798,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5282 u15 15) u79 79),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u84 Z1459 84),Z6745,(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u49 Z2499 49),Z3318⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5699,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1754,Z7070,Z1754,Z1754⟩,Z2665,Z3639⟩,⟨⟨(R Z1064 u22 22),Z6076,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z2044 u104 104),(R (R Z7365 u16 16) u94 94),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R (R Z2839 u87 87) u127 127),(R (R (R Z4200 u15 15) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z5213 u15 15) u22 22) u79 79),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1349 90),Z6468,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u45 Z2300 45),Z3099⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5303 u15 15) u79 79),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1517 u94 94),(R (R Z6855 u64 64) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2522,Z3420⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z5779,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u107 Z1828 107),Z7115,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2712 113),Z3769⟩,⟨⟨Z1133,Z6144,Z1133,Z1133⟩,⟨(R u40 (R u8 Z2062 8) 40),(R Z7457 u94 94),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,Z2871,(R (R Z4236 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4700,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R (R Z6292 u16 16) u64 64),Z1160,Z1160⟩,⟨Z2179,(R Z7652 u94 94),Z2179,Z2179⟩,Z2942⟩,⟨⟨(R u65 Z239 65),(R (R Z5248 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,Z6612,Z1409,Z1409⟩,(R u45 Z2334 45),(R Z3182 u64 64)⟩,⟨⟨(R Z588 u16 16),(R Z5494 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1625,Z6934,Z1625,Z1625⟩,(R u113 Z2558 113),Z3540⟩,⟨⟨(R Z988 u87 87),Z5864,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1924 109),(R Z7308 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2770,Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4960 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1223 u20 20) u22 22),Z6392,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R u107 Z2233 107),(R Z7772 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z5266 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1445,Z6726,Z1445,Z1445⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3305⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5563 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1671,Z7027,Z1671,Z1671⟩,Z2645,Z3602⟩,⟨⟨(R u84 Z1032 84),Z6036,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1990 u104 104),(R Z7339 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2787,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5027,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1290 90),Z6438,(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u43 Z2251 43),(R u107 Z3035 107)⟩,⟨⟨(R u65 Z446 65),(R (R Z5287 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1469,Z6790,Z1469,Z1469⟩,(R u113 Z2508 113),Z3339⟩,⟨⟨(R u78 Z819 78),Z5722,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1769,Z7090,Z1769,Z1769⟩,(R u84 Z2670 84),Z3713⟩,⟨⟨Z1077,Z6096,Z1077,Z1077⟩,⟨(R u40 Z2050 40),(R Z7372 u16 16),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2844,(R (R Z4208 u15 15) u79 79)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5217 u15 15) u22 22) u79 79),Z182,Z182⟩,⟨(R (R u90 Z1356 90) u94 94),Z6488,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u109 Z2315 109),Z3103⟩,⟨⟨(R u90 Z501 90),(R (R Z5308 u15 15) u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z6868 u64 64),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u49 Z2526 49),Z3437⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z5797,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1847,(R (R Z7144 u64 64) u94 94),Z1847,Z1847⟩,(R u113 Z2719 113),Z3799⟩,⟨⟨(R Z1142 u94 94),(R Z6168 u64 64),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u40 Z2066 40),Z7489,(R u40 Z2066 40),(R u40 Z2066 40)⟩,Z2879,(R (R Z4244 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R Z6316 u94 94),Z1164,Z1164⟩,⟨Z2204,(R Z7666 u64 64),Z2204,Z2204⟩,Z2960⟩,⟨⟨(R u78 Z281 78),(R (R Z5252 u15 15) u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1419,Z6648,Z1419,Z1419⟩,(R u109 Z2357 109),(R Z3207 u94 94)⟩,⟨⟨Z602,(R Z5523 u87 87),Z602,Z602⟩,⟨Z1636,Z6956,Z1636,Z1636⟩,(R u49 Z2579 49),Z3553⟩,⟨⟨(R u84 Z1020 84),Z5964,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1939,(R (R Z7319 u16 16) u64 64),Z1939,Z1939⟩,Z2774,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4970 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1245 84),Z6406,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u107 Z2237 107),(R Z7787 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5272 u15 15) u79 79),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1449,(R Z6732 u16 16),Z1449,Z1449⟩,(R Z2483 u104 104),Z3309⟩,⟨⟨(R u78 Z698 78),(R Z5579 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1677 u94 94),(R Z7033 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R Z2653 u20 20),Z3615⟩,⟨⟨(R u84 Z1036 84),Z6050,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1994,(R Z7345 u16 16),Z1994,Z1994⟩,Z2810,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5043,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1335 90),(R Z6446 u64 64),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u107 Z2271 107),Z3052⟩,⟨⟨(R Z483 u26 26),(R (R Z5293 u15 15) u79 79),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1505,Z6806,Z1505,Z1505⟩,(R u113 Z2512 113),Z3372⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5741,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,Z7102,Z1780,Z1780⟩,(R u84 Z2674 84),Z3756⟩,⟨⟨(R Z1091 u87 87),Z6116,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u40 Z2054 40),(R (R Z7391 u16 16) u64 64),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u40 Z2852 40),(R (R Z4212 u15 15) u79 79)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5223 u15 15) u79 79) u87 87),Z194,Z194⟩,⟨Z1361,Z6508,Z1361,Z1361⟩,(R u109 Z2320 109),(R u45 Z3115 45)⟩,⟨⟨(R u43 Z522 43),(R Z5445 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u63 Z1576 63),(R Z6880 u64 64),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u49 Z2530 49),Z3491⟩,⟨⟨(R u90 Z926 90),Z5811,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u40 Z1854 40),Z7167,(R u40 Z1854 40),(R u40 Z1854 40)⟩,Z2731,Z3813⟩,⟨⟨(R Z1146 u94 94),Z6188,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2102,(R (R Z7538 u64 64) u94 94),Z2102,Z2102⟩,Z2888,(R Z4352 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4560,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,(R Z6236 u16 16),Z1153,Z1153⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7575,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5228 u15 15) u79 79) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1385,(R Z6570 u94 94),Z1385,Z1385⟩,(R u109 Z2325 109),(R u109 Z3150 109)⟩,⟨⟨(R u107 Z558 107),(R Z5458 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 Z1587 63),Z6893,(R u63 Z1587 63),(R u63 Z1587 63)⟩,(R u113 Z2551 113),Z3500⟩,⟨⟨(R Z958 u20 20),Z5828,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1884 u104 104),(R Z7295 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R Z2756 u22 22),Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4929 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,Z6356,Z1172,Z1172⟩,⟨(R (R u43 Z2225 43) u47 47),Z7682,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z2973⟩,⟨⟨(R Z296 u72 72),(R (R Z5258 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1435 u20 20) u26 26),Z6696,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,(R u109 (R u78 Z2362 78) 109),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨Z612,(R Z5544 u87 87),Z612,Z612⟩,⟨Z1658,Z6977,Z1658,Z1658⟩,(R u113 Z2605 113),Z3575⟩,⟨⟨(R u84 Z1025 84),Z5992,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1959 40),(R Z7329 u16 16),(R u40 Z1959 40),(R u40 Z1959 40)⟩,Z2780,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1278 u26 26),Z6420,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2243 43),(R (R Z7793 u64 64) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z5279 u15 15) u79 79),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z6740,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,(R u49 Z2492 49),(R Z3314 u127 127)⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5677,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1731,(R Z7061 u16 16),Z1731,Z1731⟩,Z2662,Z3632⟩,⟨⟨(R u84 Z1041 84),(R Z6068 u94 94),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2038,(R (R Z7361 u16 16) u64 64),Z2038,Z2038⟩,(R Z2836 u87 87),(R (R (R Z4194 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5210 u15 15) u22 22) u79 79),Z141,Z141⟩,⟨(R u90 Z1343 90),Z6462,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u107 Z2276 107),Z3089⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5299 u15 15) u79 79),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1514 u94 94),(R Z6828 u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2518 113),Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5763,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z7111,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2688 49),Z3763⟩,⟨⟨Z1127,Z6132,Z1127,Z1127⟩,⟨(R u40 (R u8 Z2059 8) 40),Z7400,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,Z2867,(R (R Z4228 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4630,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1157,(R (R Z6260 u16 16) u94 94),Z1157,Z1157⟩,⟨Z2176,Z7624,Z2176,Z2176⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5232 u15 15) u79 79) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,(R Z6592 u94 94),Z1403,Z1403⟩,(R u45 Z2330 45),Z3176⟩,⟨⟨Z579,(R Z5477 u22 22),Z579,Z579⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z6900 u64 64),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,(R u113 Z2555 113),Z3519⟩,⟨⟨(R u84 Z971 84),Z5845,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1888 u104 104),(R Z7302 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2763,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4933 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1210,Z6376,Z1210,Z1210⟩,⟨(R u107 Z2229 107),(R Z7733 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5263 u15 15) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 Z1442 90),Z6718,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3302⟩,⟨⟨Z616,(R Z5556 u87 87),Z616,Z616⟩,⟨Z1668,(R Z7005 u94 94),Z1668,Z1668⟩,(R u113 Z2617 113),Z3598⟩,⟨⟨(R u84 Z1029 84),Z6020,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1986,(R Z7335 u16 16),Z1986,Z1986⟩,Z2784,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5023,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1284 90),Z6432,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2248 43),Z7843,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨Z406,(R (R Z5283 u15 15) u79 79),Z406,Z406⟩,⟨Z1466,(R Z6767 u16 16),Z1466,Z1466⟩,(R u49 Z2505 49),Z3322⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z5700,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1755,Z7077,Z1755,Z1755⟩,Z2666,Z3641⟩,⟨⟨(R Z1065 u22 22),Z6084,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2046 u104 104),(R (R Z7366 u16 16) u94 94),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2840,(R (R Z4205 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5214 u15 15) u22 22) u79 79),Z176,Z176⟩,⟨(R u90 Z1353 90),Z6480,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R (R u45 Z2312 45) u47 47),Z3100⟩,⟨⟨(R u78 Z498 78),(R (R Z5304 u15 15) u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1518,Z6856,Z1518,Z1518⟩,(R u49 Z2523 49),Z3432⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z5789,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1837,Z7134,Z1837,Z1837⟩,(R u113 Z2713 113),Z3793⟩,⟨⟨Z1134,Z6152,Z1134,Z1134⟩,⟨(R u40 Z2063 40),(R (R Z7460 u64 64) u94 94),(R u40 Z2063 40),(R u40 Z2063 40)⟩,Z2873,(R (R Z4238 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z6298,Z1161,Z1161⟩,⟨Z2201,(R Z7656 u94 94),Z2201,Z2201⟩,Z2946⟩,⟨⟨Z244,(R (R Z5249 u15 15) u79 79),Z244,Z244⟩,⟨Z1410,Z6620,Z1410,Z1410⟩,(R u45 Z2335 45),Z3195⟩,⟨⟨(R Z590 u16 16),(R Z5495 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1626,Z6943,Z1626,Z1626⟩,Z2574,Z3545⟩,⟨⟨(R u84 Z1016 84),Z5866,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u109 Z1930 109),(R (R Z7311 u16 16) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2771,Z3848⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4961 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1238 84),Z6396,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2234 107),(R (R Z7775 u64 64) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5268 u15 15) u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1446,Z6727,Z1446,Z1446⟩,Z2477,Z3306⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5569 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1672 u94 94),Z7028,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R Z2650 u20 20),Z3604⟩,⟨⟨(R u84 Z1033 84),(R Z6040 u16 16),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1991 u104 104),(R Z7340 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u63 Z2795 63),Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5031,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1293,Z6440,Z1293,Z1293⟩,(R u43 Z2252 43),(R u107 Z3041 107)⟩,⟨⟨Z455,(R (R Z5288 u15 15) u79 79),Z455,Z455⟩,⟨Z1471,(R Z6792 u64 64),Z1471,Z1471⟩,(R u113 Z2509 113),Z3351⟩,⟨⟨Z822,Z5729,Z822,Z822⟩,⟨Z1771,Z7091,Z1771,Z1771⟩,Z2671,Z3716⟩,⟨⟨Z1078,(R Z6100 u64 64),Z1078,Z1078⟩,⟨(R u40 Z2051 40),(R Z7373 u16 16),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u40 Z2846 40),(R (R Z4209 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5218 u15 15) u22 22) u79 79),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6490 u64 64),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u109 Z2316 109),Z3104⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5310 u15 15) u79 79),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6875,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u49 Z2527 49),Z3439⟩,⟨⟨(R u84 Z922 84),Z5798,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 Z1849 40),(R Z7151 u64 64),(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u113 Z2720 113),Z3800⟩,⟨⟨(R Z1143 u94 94),Z6180,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z7508,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,Z2881,(R (R Z4246 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4925 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1166,Z6320,Z1166,Z1166⟩,⟨Z2206,Z7670,Z2206,Z2206⟩,Z2963⟩,⟨⟨(R u78 Z282 78),(R (R Z5253 u15 15) u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1420,Z6676,Z1420,Z1420⟩,(R u109 Z2358 109),(R Z3208 u94 94)⟩,⟨⟨Z604,(R Z5533 u87 87),Z604,Z604⟩,⟨(R (R Z1648 u16 16) u64 64),Z6966,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2587 49),Z3555⟩,⟨⟨(R u84 Z1021 84),Z5976,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1943,(R Z7320 u16 16),Z1943,Z1943⟩,Z2775,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4972 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6410,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2238 107),(R Z7788 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u8 Z359 8),(R (R Z5273 u15 15) u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6733,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,Z2484,Z3310⟩,⟨⟨(R u78 Z699 78),(R Z5584 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7050,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2654 u20 20),Z3616⟩,⟨⟨(R u84 Z1037 84),Z6052,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1995 u104 104),(R (R Z7352 u16 16) u64 64),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2816,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5044,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1336 90),(R Z6448 u64 64),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u107 Z2272 107),Z3067⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5294 u15 15) u79 79),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1506,Z6815,Z1506,Z1506⟩,(R u113 Z2513 113),Z3373⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5750,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z7103,Z1781,Z1781⟩,Z2675,Z3758⟩,⟨⟨(R Z1094 u87 87),Z6118,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u40 Z2055 40),(R Z7392 u16 16),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2853,(R (R Z4216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5224 u15 15) u79 79) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,Z6524,Z1362,Z1362⟩,(R u109 Z2321 109),(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u107 Z542 107),(R Z5447 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1577,Z6886,Z1577,Z1577⟩,(R u49 Z2531 49),Z3493⟩,⟨⟨(R u90 Z927 90),Z5812,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u40 Z1856 40),Z7170,(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2734,Z3814⟩,⟨⟨(R Z1147 u94 94),Z6204,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7557,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2889 u104 104),(R Z4404 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4576,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1154,(R Z6242 u16 16),Z1154,Z1154⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7601 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2916⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5229 u15 15) u79 79) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,(R Z6572 u94 94),Z1390,Z1390⟩,(R u109 Z2326 109),(R u109 Z3151 109)⟩,⟨⟨(R Z559 u79 79),(R Z5459 u22 22),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u63 Z1590 63),Z6896,(R u63 Z1590 63),(R u63 Z1590 63)⟩,(R u113 Z2552 113),Z3501⟩,⟨⟨(R Z959 u20 20),Z5829,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1885 u104 104),(R Z7297 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R Z2757 u22 22),Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4930 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1173,Z6360,Z1173,Z1173⟩,⟨(R u107 Z2226 107),(R Z7686 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2976 90)⟩,⟨⟨Z300,(R (R Z5259 u15 15) u79 79),Z300,Z300⟩,⟨(R (R Z1439 u20 20) u26 26),Z6713,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,(R u109 Z2363 109),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨Z613,(R Z5551 u87 87),Z613,Z613⟩,⟨Z1659,Z6978,Z1659,Z1659⟩,(R u113 Z2613 113),Z3583⟩,⟨⟨(R u84 Z1026 84),(R Z5996 u94 94),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1962,(R (R Z7331 u16 16) u64 64),Z1962,Z1962⟩,Z2781,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5015,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1279 u26 26),Z6422,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z7795 u64 64) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z5280 u15 15) u79 79),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u90 Z1455 90),Z6743,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2495 49),(R Z3315 u127 127)⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5682,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1742,(R Z7065 u16 16),Z1742,Z1742⟩,(R u84 Z2663 84),Z3633⟩,⟨⟨Z1042,Z6070,Z1042,Z1042⟩,⟨Z2041,(R (R Z7362 u16 16) u94 94),Z2041,Z2041⟩,(R (R Z2837 u87 87) u127 127),(R (R (R Z4195 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R Z5211 u15 15) u22 22) u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1347 90),Z6464,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u107 Z2277 107),Z3091⟩,⟨⟨(R u78 Z492 78),(R (R Z5300 u15 15) u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1515 u94 94),(R Z6848 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2519 113),Z3417⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z7113,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2694 49),Z3764⟩,⟨⟨Z1128,(R Z6136 u94 94),Z1128,Z1128⟩,⟨(R u40 Z2060 40),Z7412,(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z2868,(R (R Z4232 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4640,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1158,(R Z6264 u16 16),Z1158,Z1158⟩,⟨Z2177,Z7627,Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5233 u15 15) u79 79) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1407,(R (R Z6598 u64 64) u94 94),Z1407,Z1407⟩,(R u45 Z2331 45),(R Z3179 u64 64)⟩,⟨⟨(R Z586 u16 16),(R Z5483 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z6924 u16 16),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,(R u113 Z2556 113),Z3521⟩,⟨⟨(R u84 Z972 84),Z5854,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1889 u104 104),(R (R Z7306 u16 16) u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2764,Z3840⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4934 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1211 8),Z6384,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u107 Z2230 107),(R Z7737 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2983⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5264 u15 15) u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1443 90),Z6719,(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u109 (R u107 Z2419 107) 109),Z3303⟩,⟨⟨Z617,(R Z5559 u87 87),Z617,Z617⟩,⟨Z1669,(R (R Z7008 u64 64) u94 94),Z1669,Z1669⟩,Z2626,Z3599⟩,⟨⟨(R u84 Z1030 84),Z6024,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1988,(R Z7336 u16 16),Z1988,Z1988⟩,Z2785,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5025,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1286 90),Z6434,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2249 43),Z7846,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u1 Z414 1),(R (R Z5285 u15 15) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1467,(R (R Z6770 u16 16) u94 94),Z1467,Z1467⟩,(R u113 Z2506 113),Z3326⟩,⟨⟨(R u78 Z815 78),Z5719,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1756,Z7079,Z1756,Z1756⟩,(R u84 Z2667 84),Z3708⟩,⟨⟨(R Z1067 u22 22),Z6088,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2047 u104 104),(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2841,(R (R Z4206 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R Z5215 u15 15) u22 22) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u90 Z1354 90) u94 94),Z6482,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u109 Z2313 109),Z3101⟩,⟨⟨(R u90 Z499 90),(R (R Z5305 u15 15) u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1523,Z6858,Z1523,Z1523⟩,(R u49 Z2524 49),Z3433⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z5791,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1840,(R Z7141 u94 94),Z1840,Z1840⟩,(R u113 Z2714 113),Z3794⟩,⟨⟨Z1137,Z6156,Z1137,Z1137⟩,⟨(R u40 (R u8 Z2064 8) 40),Z7480,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,Z2875,(R (R Z4240 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1162,Z6300,Z1162,Z1162⟩,⟨Z2202,(R (R Z7659 u64 64) u94 94),Z2202,Z2202⟩,Z2957⟩,⟨⟨Z247,(R (R Z5250 u15 15) u79 79),Z247,Z247⟩,⟨Z1411,(R Z6628 u64 64),Z1411,Z1411⟩,(R u45 Z2337 45),Z3205⟩,⟨⟨(R Z591 u16 16),(R Z5499 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1627,(R Z6945 u64 64),Z1627,Z1627⟩,Z2575,Z3546⟩,⟨⟨(R u84 Z1018 84),Z5956,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1931 109),(R Z7313 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2772,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4962 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1240 84),Z6402,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2235 107),(R Z7778 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u8 Z354 8),(R (R Z5269 u15 15) u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u84 Z1447 84),Z6728,(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2480,Z3307⟩,⟨⟨(R u109 Z663 109),(R Z5572 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1673 u94 94),(R Z7030 u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R Z2651 u20 20),Z3613⟩,⟨⟨(R u84 Z1034 84),Z6044,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1992 u104 104),(R (R Z7342 u16 16) u64 64),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u63 Z2796 63),Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5033,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1299,Z6442,Z1299,Z1299⟩,(R u107 Z2269 107),(R u107 Z3045 107)⟩,⟨⟨Z459,(R (R Z5289 u15 15) u79 79),Z459,Z459⟩,⟨Z1477,Z6793,Z1477,Z1477⟩,(R u113 Z2510 113),Z3357⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z5735,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1778,Z7092,Z1778,Z1778⟩,(R u84 Z2672 84),Z3719⟩,⟨⟨(R Z1089 u87 87),(R Z6108 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u40 Z2052 40),(R Z7374 u16 16),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2847,(R (R Z4210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5219 u15 15) u22 22) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6492 u64 64),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u109 Z2317 109),Z3105⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5419 u22 22) u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1572,(R Z6877 u64 64),Z1572,Z1572⟩,(R u49 Z2528 49),Z3488⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5799,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u40 Z1850 40),Z7163,(R u40 Z1850 40),(R u40 Z1850 40)⟩,(R u113 Z2725 113),Z3810⟩,⟨⟨Z1144,Z6182,Z1144,Z1144⟩,⟨(R u40 (R u8 Z2068 8) 40),Z7509,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,Z2884,(R (R Z4248 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4926 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R Z6348 u64 64),Z1167,Z1167⟩,⟨(R u43 Z2213 43),(R Z7672 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u78 Z290 78),(R (R Z5254 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1423,Z6680,Z1423,Z1423⟩,(R u109 (R u78 Z2359 78) 109),(R Z3209 u94 94)⟩,⟨⟨Z605,(R Z5534 u87 87),Z605,Z605⟩,⟨(R (R Z1649 u16 16) u64 64),Z6968,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2588 49),Z3557⟩,⟨⟨(R u84 Z1022 84),Z5978,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1949,(R Z7321 u16 16),Z1949,Z1949⟩,Z2776,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5003,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z6412,Z1254,Z1254⟩,⟨(R u107 Z2239 107),(R (R Z7790 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R (R Z5275 u15 15) u79 79),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u90 Z1451 90),Z6734,(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R Z2485 u104 104),(R Z3311 u127 127)⟩,⟨⟨(R u78 Z708 78),Z5653,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7054 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2659,Z3618⟩,⟨⟨(R u84 Z1038 84),Z6056,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u40 Z2006 40),(R (R Z7353 u16 16) u94 94),(R u40 Z2006 40),(R u40 Z2006 40)⟩,Z2819,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5047,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1337 90),Z6452,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u107 Z2273 107),(R Z3073 u64 64)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5295 u15 15) u79 79),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1507,(R Z6817 u64 64),Z1507,Z1507⟩,(R u113 Z2515 113),Z3375⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5757,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z7104,Z1782,Z1782⟩,Z2681,Z3759⟩,⟨⟨Z1122,Z6120,Z1122,Z1122⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z7393 u16 16),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R u40 Z2856 40),(R (R Z4220 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5225 u15 15) u79 79) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1365,(R Z6536 u94 94),Z1365,Z1365⟩,(R u109 Z2322 109),(R u109 Z3137 109)⟩,⟨⟨(R u107 Z547 107),(R Z5450 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 Z1579 63),Z6887,(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨Z936,Z5814,Z936,Z936⟩,⟨Z1867,(R Z7171 u64 64),Z1867,Z1867⟩,Z2742,Z3817⟩,⟨⟨Z1149,Z6208,Z1149,Z1149⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7558,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2890 u104 104),(R Z4412 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4580,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R Z6248 u16 16),Z1155,Z1155⟩,⟨Z2155,(R (R Z7604 u64 64) u94 94),Z2155,Z2155⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5230 u15 15) u79 79) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1391,(R Z6576 u94 94),Z1391,Z1391⟩,(R u109 Z2327 109),(R Z3153 u127 127)⟩,⟨⟨Z565,(R Z5461 u22 22),Z565,Z565⟩,⟨Z1599,Z6897,Z1599,Z1599⟩,(R u113 Z2553 113),Z3506⟩,⟨⟨(R Z960 u20 20),Z5830,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1886 u104 104),(R (R Z7298 u16 16) u94 94),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R Z2760 u22 22),Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4931 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,(R Z6368 u94 94),Z1201,Z1201⟩,⟨(R u107 Z2227 107),(R Z7701 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2978⟩,⟨⟨(R u8 Z310 8),(R (R Z5260 u15 15) u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1440 90),Z6716,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u109 (R u78 Z2364 78) 109),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨Z614,(R Z5553 u87 87),Z614,Z614⟩,⟨Z1660,Z6979,Z1660,Z1660⟩,(R u113 Z2614 113),Z3585⟩,⟨⟨(R u84 Z1027 84),Z6000,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1975,(R Z7333 u16 16),Z1975,Z1975⟩,Z2782,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5019,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1281 90),Z6424,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2245 43),(R (R Z7796 u64 64) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R Z5281 u15 15) u79 79),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u84 Z1457 84),Z6744,(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u49 Z2496 49),Z3316⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z5684,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1748,(R (R Z7067 u16 16) u64 64),Z1748,Z1748⟩,(R u84 Z2664 84),Z3635⟩,⟨⟨(R Z1063 u22 22),Z6072,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2043 u104 104),(R (R Z7363 u16 16) u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R (R Z2838 u87 87) u127 127),(R (R (R Z4196 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5212 u15 15) u22 22) u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1348 90),Z6466,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u107 Z2278 107),Z3096⟩,⟨⟨(R u78 Z496 78),(R (R Z5301 u15 15) u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1516 u94 94),(R Z6852 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2521 113),Z3418⟩,⟨⟨Z883,Z5775,Z883,Z883⟩,⟨(R u107 Z1827 107),Z7114,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2708 113),Z3767⟩,⟨⟨Z1131,Z6140,Z1131,Z1131⟩,⟨(R u40 Z2061 40),Z7431,(R u40 Z2061 40),(R u40 Z2061 40)⟩,Z2870,(R (R Z4234 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4662,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,(R Z6284 u16 16),Z1159,Z1159⟩,⟨Z2178,Z7648,Z2178,Z2178⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z5247 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1408,(R (R Z6600 u64 64) u94 94),Z1408,Z1408⟩,(R u45 Z2332 45),(R Z3181 u64 64)⟩,⟨⟨(R Z587 u16 16),(R Z5484 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R Z6931 u16 16) u64 64),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,(R u113 Z2557 113),Z3524⟩,⟨⟨Z982,Z5855,Z982,Z982⟩,⟨(R u109 Z1918 109),(R Z7307 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2769,Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4935 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1221 8),Z6388,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2232 107),(R (R Z7740 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2984⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5265 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u84 Z1444 84),Z6723,(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2435,Z3304⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5561 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1670,(R Z7015 u64 64),Z1670,Z1670⟩,Z2628,Z3601⟩,⟨⟨(R u84 Z1031 84),Z6032,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1989,(R Z7338 u16 16),Z1989,Z1989⟩,Z2786,Z3880⟩⟩,⟨⟨⟨Z88,Z5026,Z88,Z88⟩,⟨(R u90 Z1287 90),Z6436,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u43 Z2250 43),(R u107 Z3033 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z5286 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R (R Z6778 u16 16) u64 64),Z1468,Z1468⟩,(R u113 Z2507 113),Z3328⟩,⟨⟨(R u78 Z816 78),Z5721,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1768,Z7083,Z1768,Z1768⟩,(R u84 Z2669 84),Z3710⟩,⟨⟨Z1076,Z6092,Z1076,Z1076⟩,⟨Z2048,(R Z7370 u16 16),Z2048,Z2048⟩,(R u40 Z2843 40),(R (R Z4207 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5216 u15 15) u22 22) u79 79),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6484,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u109 Z2314 109),Z3102⟩,⟨⟨Z500,(R (R Z5307 u15 15) u79 79),Z500,Z500⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z6862 u64 64),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u49 Z2525 49),Z3434⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5792,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1841,(R Z7142 u94 94),Z1841,Z1841⟩,(R u113 Z2718 113),Z3795⟩,⟨⟨Z1140,Z6160,Z1140,Z1140⟩,⟨(R u40 (R u8 Z2065 8) 40),Z7483,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,Z2877,(R (R Z4242 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4922 u15 15) u22 22) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,Z6304,Z1163,Z1163⟩,⟨Z2203,Z7664,Z2203,Z2203⟩,Z2958⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5251 u15 15) u79 79),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1413,Z6640,Z1413,Z1413⟩,(R u109 Z2356 109),(R Z3206 u94 94)⟩,⟨⟨Z596,(R Z5500 u22 22),Z596,Z596⟩,⟨Z1630,Z6954,Z1630,Z1630⟩,(R u49 Z2576 49),Z3547⟩,⟨⟨(R u84 Z1019 84),Z5960,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1936 109),(R Z7317 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2773,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4963 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1242,Z6404,Z1242,Z1242⟩,⟨(R u107 Z2236 107),(R (R Z7781 u64 64) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2989⟩,⟨⟨(R u8 Z356 8),(R (R Z5270 u15 15) u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u84 Z1448 84),(R Z6730 u64 64),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R Z2482 u104 104),Z3308⟩,⟨⟨(R u109 Z664 109),(R Z5578 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1674 u94 94),Z7031,(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R Z2652 u20 20),Z3614⟩,⟨⟨(R u84 Z1035 84),Z6048,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1993 u104 104),(R (R Z7344 u16 16) u94 94),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u63 Z2807 63),Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5042,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1306,Z6444,Z1306,Z1306⟩,(R u107 Z2270 107),(R Z3047 u127 127)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5290 u15 15) u79 79),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1503,Z6803,Z1503,Z1503⟩,(R u113 Z2511 113),Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5740,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,Z7095,Z1779,Z1779⟩,(R u84 Z2673 84),Z3735⟩,⟨⟨(R Z1090 u87 87),Z6112,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u40 (R u8 Z2053 8) 40),(R (R Z7382 u16 16) u64 64),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,(R u40 Z2850 40),(R (R Z4211 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z5220 u15 15) u22 22) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1360,Z6502,Z1360,Z1360⟩,(R u109 Z2319 109),(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R u90 Z505 90),(R Z5443 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1574,Z6878,Z1574,Z1574⟩,(R u49 Z2529 49),Z3489⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5803,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1853,Z7164,Z1853,Z1853⟩,(R u113 Z2726 113),Z3811⟩,⟨⟨(R Z1145 u94 94),Z6184,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z7535 u94 94),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R Z2887 u104 104),(R Z4350 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4927 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,Z6350,Z1168,Z1168⟩,⟨(R u43 Z2214 43),Z7678,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u78 Z291 78),(R (R Z5255 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1432,Z6684,Z1432,Z1432⟩,(R u109 Z2360 109),(R Z3210 u94 94)⟩,⟨⟨Z606,(R Z5539 u87 87),Z606,Z606⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6970 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2602 113),Z3561⟩,⟨⟨(R u84 Z1023 84),Z5980,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u40 Z1955 40),(R (R Z7323 u16 16) u94 94),(R u40 Z1955 40),(R u40 Z1955 40)⟩,Z2778,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5004,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1275 u26 26),(R Z6414 u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2240 107),(R Z7791 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2993⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (R Z5277 u15 15) u79 79),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u90 Z1452 90),Z6735,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u49 Z2490 49),(R Z3312 u127 127)⟩,⟨⟨(R u78 Z710 78),Z5655,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7055 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2660,Z3619⟩,⟨⟨(R u84 Z1039 84),Z6060,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2034,(R Z7354 u16 16),Z2034,Z2034⟩,(R Z2834 u127 127),Z4104⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5048,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1341 90),Z6456,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u107 Z2274 107),(R Z3075 u64 64)⟩,⟨⟨(R u78 Z486 78),(R (R Z5296 u15 15) u79 79),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1510,Z6825,Z1510,Z1510⟩,(R u113 Z2516 113),Z3378⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5758,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z7107,Z1784,Z1784⟩,(R u49 Z2682 49),Z3760⟩,⟨⟨Z1124,Z6124,Z1124,Z1124⟩,⟨(R u40 Z2057 40),(R (R Z7394 u16 16) u64 64),(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R u40 Z2859 40),(R (R Z4222 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5226 u15 15) u79 79) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1383,Z6540,Z1383,Z1383⟩,(R u109 Z2323 109),(R u109 Z3139 109)⟩,⟨⟨(R u107 Z548 107),(R Z5451 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u63 Z1581 63),Z6888,(R u63 Z1581 63),(R u63 Z1581 63)⟩,(R u113 Z2549 113),Z3496⟩,⟨⟨Z954,Z5818,Z954,Z954⟩,⟨Z1878,(R Z7261 u94 94),Z1878,Z1878⟩,Z2748,Z3823⟩,⟨⟨Z1151,Z6216,Z1151,Z1151⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7561,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u104 104),Z4522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23212 ok23212)
